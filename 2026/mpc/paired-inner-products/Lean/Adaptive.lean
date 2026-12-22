import VariablePacking

/-! An adaptive observer, with a fixed private tape, may alternate exposures and
    queries. A query sees an installed cell exactly when it guesses its address
    and the cell is released, or when running with all cells installed. -/
noncomputable section
namespace VariablePacking.Adaptive
open Classical

variable {E V T R J Ω X : Type}
local notation "K" => J → B

inductive Test (E V T R J : Type) where
  | done (answer : Bool)
  | see (e : E) (next : V → Test E V T R J)
  | ask (t : T) (k : J → B) (next : R → Test E V T R J)

abbrev Record (E T J : Type) := Set E × T × (J → B)

structure Game (E V T R J Ω X : Type) where
  view : X → Ω → E → V
  cell : X → Ω → T → (J → B) × R
  hidden : X → Ω → Set E → T → Prop
  back : T → (J → B) → R

def Budget : Test E V T R J → ℕ → Prop
  | .done _, _ => True
  | .see _ f, q => ∀ v, Budget (f v) q
  | .ask _ _ f, q => 0 < q ∧ ∀ r, Budget (f r) (q-1)

namespace Game
variable (g : Game E V T R J Ω X)

def reply (real : Bool) (x : X) (w : Ω) (s : Set E) (t : T) (k : K) : R :=
  if (real = true ∨ ¬g.hidden x w s t) ∧ k = (g.cell x w t).1
  then (g.cell x w t).2 else g.back t k

def run (real : Bool) (x : X) (w : Ω) : Test E V T R J → Set E → Bool
  | .done b, _ => b
  | .see e f, s => run real x w (f (g.view x w e)) (insert e s)
  | .ask t k f, s => run real x w (f (g.reply real x w s t k)) s

def record (x : X) (w : Ω) : Test E V T R J → Set E → ℕ → Option (Record E T J)
  | .done _, _, _ => none
  | .see e f, s, i => record x w (f (g.view x w e)) (insert e s) i
  | .ask t k f, s, i => if i = 0 then some (s,t,k)
    else record x w (f (g.reply false x w s t k)) s (i-1)

/-- The definition covers previously asked queries at any smaller exposure set. -/
def Agree (x : X) (w : Ω) (y : X) (z : Ω) (s : Set E) : Prop :=
  (∀ e ∈ s, g.view x w e = g.view y z e) ∧
  ∀ s' ⊆ s, ∀ t k, g.reply false x w s' t k = g.reply false y z s' t k

theorem history {x : X} {w z : Ω} {u : Set E} {t : T} {k : K}
    (same : g.Agree x w x z u) (a : Test E V T R J) (s : Set E) (i : ℕ)
    (h : g.record x w a s i = some (u,t,k)) :
    s ⊆ u ∧ g.record x z a s i = some (u,t,k) := by
  induction a generalizing s i with
  | done => simp [record] at h
  | see e f ih =>
    rw [record] at h ⊢
    obtain ⟨hs,hz⟩ := ih _ (insert e s) i h
    rw [← same.1 e (hs (Set.mem_insert _ _))]
    exact ⟨Set.Subset.trans (Set.subset_insert _ _) hs,hz⟩
  | ask t' k' f ih =>
    rw [record] at h ⊢
    by_cases hi : i = 0
    · simp only [hi, ite_true] at h ⊢
      exact ⟨(congrArg Prod.fst (Option.some.inj h)).subset,h⟩
    simp only [hi, ite_false] at h ⊢
    obtain ⟨hs,hz⟩ := ih _ s _ h
    rw [← same.2 s hs t' k']
    exact ⟨hs,hz⟩

theorem first_difference (x : X) (w : Ω) (a : Test E V T R J) (s : Set E) (q : ℕ)
    (b : Budget a q) (ne : g.run true x w a s ≠ g.run false x w a s) :
    ∃ i < q, ∃ u t k, g.record x w a s i = some (u,t,k) ∧
      g.hidden x w u t ∧ k = (g.cell x w t).1 := by
  induction a generalizing s q with
  | done => simp [run] at ne
  | see e f ih =>
    rw [Budget] at b
    rw [run,run] at ne
    simpa only [record] using ih _ _ q (b _) ne
  | ask t k f ih =>
    rw [Budget] at b
    rw [run,run] at ne
    by_cases h : g.hidden x w s t ∧ k = (g.cell x w t).1
    · exact ⟨0,b.1,s,t,k,by simp [record],h⟩
    have he : g.reply true x w s t k = g.reply false x w s t k := by
      by_cases he : k = (g.cell x w t).1
      · have hh : ¬ g.hidden x w s t := fun hh => h ⟨hh,he⟩
        simp [reply,he,hh]
      simp [reply,he]
    rw [he] at ne
    obtain ⟨i,hi,u,t',k',hr,hh⟩ := ih _ _ _ (b.2 _) ne
    exact ⟨i+1,by omega,u,t',k',by simpa [record] using hr,hh⟩

def Edits (change : X → Set E → T → K → Ω → Ω) : Prop :=
  ∀ x s t d w, g.hidden x w s t →
    g.Agree x w x (change x s t d w) s ∧
    (g.cell x (change x s t d w) t).1 = (g.cell x w t).1 + d ∧
    change x s t d (change x s t d w) = w

theorem adaptive_bound [Fintype Ω] [Fintype J] {change : X → Set E → T → K → Ω → Ω}
    (ed : g.Edits change) (x : X) (a : Test E V T R J) (q : ℕ) (b : Budget a q) :
    Nat.card {w // g.run true x w a ∅ ≠ g.run false x w a ∅} * 2 ^ Fintype.card J ≤
      q * Fintype.card Ω := by
  let r (i : Fin q) (w : Ω) := g.record x w a ∅ i.val
  let ok (i : Fin q) (w : Ω) := ∃ s t k, r i w = some (s,t,k) ∧ g.hidden x w s t
  let guess (i : Fin q) (w : Ω) := (r i w).elim (0 : K) fun z => z.2.2
  let addr (i : Fin q) (w : Ω) := (r i w).elim (0 : K) fun z => (g.cell x w z.2.1).1
  let edit (i : Fin q) (w : Ω) (d : K) := (r i w).elim w fun z => change x z.1 z.2.1 d w
  have facts (i : Fin q) (w : Ω) (how : ok i w) (d : K) :
      guess i (edit i w d) = guess i w ∧
      addr i (edit i w d) = addr i w + d ∧ edit i (edit i w d) d = w := by
    obtain ⟨s,t,k,hr,hh⟩ := how
    obtain ⟨ha,ht,he⟩ := ed x s t d w hh
    have hr' : r i (change x s t d w) = some (s,t,k) := (g.history ha a ∅ i.val hr).2
    have h : edit i w d = change x s t d w := by simp [edit,hr]
    rw [h]
    simp [guess,addr,edit,hr,hr',ht,he]
  apply Charge.all_queries ok guess addr edit
    (fun i w h _ d => (facts i w h d).1)
    (fun i w h _ d => (facts i w h d).2.1)
    (fun i w h _ d => (facts i w h d).2.2)
  intro w h
  obtain ⟨i,hi,u,t,k,hr,hh,he⟩ := g.first_difference x w a ∅ q b h
  have hr' : r ⟨i,hi⟩ w = some (u,t,k) := hr
  exact ⟨⟨i,hi⟩,⟨u,t,k,hr',hh⟩,by simp [guess,addr,hr',he]⟩

end Game
end VariablePacking.Adaptive
#print axioms VariablePacking.Adaptive.Game.history
#print axioms VariablePacking.Adaptive.Game.first_difference
#print axioms VariablePacking.Adaptive.Game.adaptive_bound
