import Bundled

/-! Triangular sampling of a tagged oracle and the missing-path trees.
    The recovery proof is adapted from the RandomOT.Tree section of the
    Random OT formalization by Guy Zyskind and OpenAI Codex. -/
noncomputable section
namespace VariablePacking.Oracle
open Classical
variable {T K : Type} {Y : T → Type}
abbrev Values (Y : T → Type) := (t : T) → Y t
abbrev Tables (K : Type) (Y : T → Type) := (t : T) → K → Y t

/-- Each tag's address is fixed by strictly earlier answers. -/
def Causal (level : T → ℕ) (addr : Values Y → T → K) :=
  ∀ t v v', (∀ s, level s < level t → v s = v' s) → addr v t = addr v' t

def pairSwap (addr : Values Y → T → K) (p : Values Y × Tables K Y) :
    Values Y × Tables K Y :=
  (fun t => p.2 t (addr p.1 t), fun t k => if k = addr p.1 t then p.1 t else p.2 t k)

theorem installed (addr : Values Y → T → K) (p : Values Y × Tables K Y) (t : T) :
    (pairSwap addr p).2 t (addr p.1 t) = p.1 t := by simp [pairSwap]

theorem unique_answers {level : T → ℕ} {addr : Values Y → T → K}
    (causal : Causal level addr) (p q : Values Y × Tables K Y)
    (he : (pairSwap addr p).2 = (pairSwap addr q).2) : p.1 = q.1 := by
  have aux (l : ℕ) : ∀ t, level t < l → p.1 t = q.1 t := by
    induction l with
    | zero => intro t h; omega
    | succ l ih =>
      intro t ht
      have h := causal t p.1 q.1 fun s hs => ih s (by omega)
      rw [← installed addr p t,← installed addr q t,h,he]
  exact funext fun t => aux _ t (lt_add_one _)

theorem uniform_installation [Finite (Values Y × Tables K Y)] {level : T → ℕ}
    {addr : Values Y → T → K} (causal : Causal level addr) :
    Function.Bijective (pairSwap addr) := by
  apply Finite.injective_iff_bijective.mp
  intro p q h
  have h₂ := congrArg Prod.snd h
  have h₁ := congrArg Prod.fst h
  have hv := unique_answers causal p q h₂
  refine Prod.ext hv ?_
  funext t k
  by_cases hk : k = addr p.1 t
  · subst k
    simpa [pairSwap,hv] using congrFun h₁ t
  simpa [pairSwap,← hv,hk] using congrFun (congrFun h₂ t) k
end VariablePacking.Oracle

namespace VariablePacking.Tree
open Batch

lemma kcancel {L : Type} (a b : Key L) : a + b + b = a := by
  funext i
  simp [bcancel']


abbrev Path (n : ℕ) := Fin n → B
abbrev Children (L : Type) := (n : ℕ) → Path n → B → Key L → Key L
abbrev Levels (L : Type) := (n : ℕ) → Path n → Key L

variable {L : Type}
def path (b : ℕ → B) (n : ℕ) : Path n := fun i => b i.val

def push {n : ℕ} (i : Path n) (a : B) : Path (n+1) :=
  Fin.snoc (α := fun _ => B) i a

def prev {n : ℕ} (i : Path (n+1)) : Path n := Fin.init (α := fun _ => B) i

lemma last_push {n : ℕ} (i : Path n) (a : B) : push i a (Fin.last n) = a :=
  Fin.snoc_last (α := fun _ => B) _ _

lemma prev_push {n : ℕ} (i : Path n) (a : B) : prev (push i a) = i :=
  Fin.init_snoc (α := fun _ => B) _ _

lemma push_prev {n : ℕ} (i : Path (n+1)) : push (prev i) (i (Fin.last n)) = i :=
  Fin.snoc_init_self (α := fun _ => B) i

lemma push_path (b : ℕ → B) (n : ℕ) : push (path b n) (b n) = path b (n+1) :=
  push_prev (path b (n+1))

def nodes (root : Key L) (child : Children L) : Levels L
  | 0, _ => root
  | n+1, i => child n (prev i) (i (Fin.last n)) (nodes root child n (prev i))

def total (b : ℕ → B) (R : Levels L) (n : ℕ) :=
  ∑ i : Path n, R (n+1) (push i (b n + 1))

lemma outside (b : ℕ → B) (n : ℕ) (i : Path n) : push i (b n + 1) ≠ path b (n+1) := by
  intro he
  have h := congrFun he (Fin.last n)
  rw [last_push] at h
  exact one_ne_zero (add_left_cancel (show b n + 1 = b n + 0 by rw [add_zero]; exact h))

theorem total_omits (b : ℕ → B) (R S : Levels L) (n : ℕ)
    (h : ∀ i, i ≠ path b (n+1) → R (n+1) i = S (n+1) i) :
    total b R n = total b S n :=
  Fintype.sum_congr _ _ fun i => h _ (outside b n i)

def recover (b : ℕ → B) (msg : ℕ → Key L) (child : Children L) : Levels L
  | 0, _ => 0
  | n+1, i =>
    if prev i = path b n then
      msg n + ∑ j ∈ Finset.univ.erase (path b n),
        child n j (b n + 1) (recover b msg child n j)
    else child n (prev i) (i (Fin.last n)) (recover b msg child n (prev i))

theorem recover_all (b : ℕ → B) (root : Key L) (child : Children L)
    (n : ℕ) (i : Path n) (hi : i ≠ path b n) :
    recover b (total b (nodes root child)) child n i = nodes root child n i := by
  induction n with
  | zero => exact False.elim (hi (funext fun j => Fin.elim0 j))
  | succ n ih =>
    rw [recover]
    split
    · rename_i hp
      have hn : i (Fin.last n) ≠ b n := fun e =>
        hi ((push_prev i).symm.trans (by rw [hp,e,push_path]))
      have he : i (Fin.last n) = b n + 1 := by
        rcases bcases (i (Fin.last n)) with a|a <;> rcases bcases (b n) with c|c <;>
          simp_all [badd]
      have hs : push (path b n) (b n+1) = i := by
        simpa only [hp,he] using push_prev i
      let f := fun j : Path n => nodes root child (n+1) (push j (b n+1))
      have hc : (∑ j ∈ Finset.univ.erase (path b n),
          child n j (b n+1) (recover b (total b (nodes root child)) child n j)) =
          ∑ j ∈ Finset.univ.erase (path b n), f j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih j (Finset.mem_erase.mp hj).1]
        unfold f
        rw [nodes,prev_push,last_push]
      rw [hc,show total b (nodes root child) n = ∑ j, f j from rfl,
        ← Finset.add_sum_erase _ f (Finset.mem_univ (path b n)),kcancel]
      unfold f
      rw [hs]
    · rename_i hp
      rw [ih (prev i) hp,nodes]




abbrev Vertex (I : Type) (w : ℕ) := I × (Σ l : Fin (w+1), Path l.val)

def layerPath {I A J : Type} [Fintype J] {w : ℕ} (D : Frame I A J (Fin w))
    (x : Key J) (i : I) (n : ℕ) : B :=
  if h : n < w then mat (D.p i) x ⟨n,h⟩ else 0

def step {I : Type} {w : ℕ} (v : Vertex I w) (c : B) : Option (Vertex I w) :=
  if h : v.2.1.val < w then some (v.1,⟨⟨v.2.1.val+1,Nat.succ_lt_succ h⟩,push v.2.2 c⟩)
  else none

def binary {I A J : Type} [Fintype J] {w : ℕ} (D : Frame I A J (Fin w)) :
    Forest D (Vertex I w) where
  path x v := v.2.2 = path (layerPath D x v.1) v.2.1.val
  child := step
  leaf i y := (i,⟨Fin.last w,y⟩)
  below := by
    rintro x ⟨i,⟨l,p⟩⟩ c m hn he
    unfold step at he
    split at he
    · cases Option.some.inj he
      intro hp
      apply hn
      have h := congrArg prev hp
      rw [prev_push,← push_path,prev_push] at h
      exact h
    contradiction
  missing := by
    intro x i
    change mat (D.p i) x = path (layerPath D x i) w
    funext j
    simp [path,layerPath,j.isLt]

theorem has_edits {I A J : Type} [Fintype I] [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] {w : ℕ} (D : Frame I A J (Fin w)) (valid : D.Valid)
    (bg : Batch.Tag (Vertex I w) A → Key J → Answer I J (Fin w)) :
    (game D (binary D) bg).Edits (fun _ => shift D) :=
  edits D (binary D) bg valid

end VariablePacking.Tree
#print axioms VariablePacking.Tree.has_edits

namespace VariablePacking.Frame
variable {I A J W H : Type} [Fintype I] [Fintype A] [Fintype J] [Fintype W]
  [DecidableEq W] [DecidableEq A] [DecidableEq J] [Fintype H] [DecidableEq H]
  (D : Frame I A J W)

def repeated (H : Type) [DecidableEq H] : Frame (H × I) (H × A) J W where
  g i a := δ i.1 a.1 * D.g i.2 a.2
  p i := D.p i.2
  m i s j l r := δ i.1 s.1 * D.m i.2 s.2 j l r

omit [Fintype A] [Fintype J] [DecidableEq W] in
theorem repeated_valid (valid : D.Valid) :
    (D.repeated H).Valid := by
  rintro ⟨h,a⟩ ⟨k,s⟩ t
  have he : (D.repeated H).coeff (h,a) (k,s) t =
      if h = k then D.coeff a s t else 0 := by
    funext i j
    by_cases hx : h = k
    · subst h
      simp [coeff,repeated,Fintype.sum_prod_type,δ,ite_mul,pull]
    simp [coeff,repeated,Fintype.sum_prod_type,δ,ite_mul,pull,hx,Ne.symm hx]
  rw [he]
  by_cases hx : h = k
  · subst h
    simpa [δ] using valid a s t
  simp [hx,Norm,δ]

omit [Fintype I] [DecidableEq A] [DecidableEq J] in
theorem visible_packet (u : A → B) (x : J → B) (z : Batch.Streams I W) (i : I) :
    ∑ y, D.fill u x z i y = D.packet u z i := by
  simp only [fill,packet,complete_parity,Finset.sum_add_distrib]
  simp [δ,ite_mul]




end VariablePacking.Frame


#print axioms VariablePacking.Oracle.uniform_installation
#print axioms VariablePacking.Tree.total_omits
#print axioms VariablePacking.Tree.recover_all
#print axioms VariablePacking.Frame.repeated_valid
#print axioms VariablePacking.Frame.visible_packet


namespace VariablePacking.Tree
open Batch

variable {I A J W H : Type} [Fintype J] [DecidableEq H]
  (D : Frame I A J W) {w : ℕ} (order : Fin w ≃ W)

/-- List label bits in the public order of the tree. -/
def ordered : Frame I A J (Fin w) where
  g := D.g
  p i l := D.p i (order l)
  m i a j l r := D.m i a j (order l) (order r)

/-- The table index includes a block number, but the seed vertices do not.
    The output vector at a single leaf contains one bit from each block. -/
def shared (H : Type) [DecidableEq H] : Forest (D.repeated H) (Vertex I w) where
  path := (binary (ordered D order)).path
  child := step
  leaf i y := (binary (ordered D order)).leaf i.2 (y ∘ order)
  below := (binary (ordered D order)).below
  missing := fun x i => (binary (ordered D order)).missing x i.2

theorem shared_bundle [Fintype I] [Fintype W] [Fintype A] [Fintype H] [DecidableEq W]
    [DecidableEq A] [DecidableEq J] {P : Type} (valid : D.Valid)
    (bg : P → Tag (Vertex I w) (H × A) → Key J → Answer (H × I) J W) :
    let g := Adaptive.Game.bundle fun i =>
      game (D.repeated H) (shared D order H) (bg i)
    g.Edits (Adaptive.Game.single (fun _ => shift (D.repeated H))) ∧
      g.Private (fun s x y => ∀ i, allowed (Adaptive.Game.part s i) (x i) (y i)) := by
  let G (i : P) := game (D.repeated H) (shared D order H) (bg i)
  have h : (D.repeated H).Valid := D.repeated_valid valid
  exact ⟨Adaptive.Game.bundled_edits G (fun i => edits _ (shared D order H) (bg i) h),
    Adaptive.Game.bundled_private G (fun i => private_batch _ (shared D order H) (bg i) h)⟩
end VariablePacking.Tree

#print axioms VariablePacking.Tree.shared_bundle
