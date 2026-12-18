import Mathlib

/-! ## GeometryBase -/
section
/-! Two-block Jensen tests and directed graphs with variable register sizes. -/

noncomputable section
namespace PrivateSampling

section
variable {X Y : Type}

abbrev Pair (X Y : Type) := (X → ℝ) × (Y → ℝ)

structure SepConv [Fintype X] [Fintype Y] (g : Pair X Y → ℝ) : Prop where
  cont : Continuous g
  left : ∀ y, ConvexOn ℝ Set.univ (fun x => g (x,y))
  right : ∀ x, ConvexOn ℝ Set.univ (fun y => g (x,y))

def Hull [Fintype X] [Fintype Y] (T : Set (Pair X Y)) (x : X → ℝ) (y : Y → ℝ) : Prop :=
  ∀ g : Pair X Y → ℝ, SepConv g → (∀ z ∈ T, g z ≤ 0) → g (x,y) ≤ 0

end

abbrev Idx {I : Type} (m : I → ℕ) := Σ i, Fin (m i)
abbrev Reg {I : Type} (m : I → ℕ) (i : I) := Fin (m i) → ℝ
abbrev RawX {I : Type} (m : I → ℕ) := Idx m → ℝ

structure Graph (I : Type) [Fintype I] [DecidableEq I] (m : I → ℕ) where
  out : I → Finset I
  M : (i k : I) → Reg m i →ₗ[ℝ] Reg m k
  c : ℝ
  pos : 0 < c
  small : ∀ i, c * (out i).card < 1
  loopless : ∀ i, i ∉ out i
  norev : ∀ {i k}, k ∈ out i → i ∉ out k
  siblings : ∀ {i j k}, j ∈ out i → k ∈ out i → j ∉ out k
  preserve : ∀ {i k}, k ∈ out i → ∀ b, ∑ a, M i k b a = ∑ a, b a

namespace Graph

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ}

def e (i : I) : I → ℝ := Pi.single i 1
def f {i : I} (a : Fin (m i)) : Reg m i := Pi.single a 1

def block (i : I) : RawX m →ₗ[ℝ] Reg m i where
  toFun x a := x ⟨i,a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def E (i : I) : Reg m i →ₗ[ℝ] RawX m where
  toFun b j := if h : j.1 = i then b (h ▸ j.2) else 0
  map_add' x y := by ext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' x y := by ext j; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

def S (i : I) (b : Reg m i) : Pair (Idx m) I := (E i b,e i)

variable (G : Graph I m)

def C (i : I) : ℝ := G.c * (G.out i).card

def X (i : I) : Reg m i →ₗ[ℝ] RawX m :=
  (1 - G.C i)⁻¹ • (E i - G.c • ∑ k ∈ G.out i, (E k).comp (G.M i k))

def Y (i k : I) : I → ℝ := (2:ℝ) • e i - e k

def A (i : I) (a : Fin (m i)) : Pair (Idx m) I := (G.X i (f a),e i)
def B (i k : I) (a : Fin (m k)) : Pair (Idx m) I := (E k (f a),Y i k)

def terminals : Set (Pair (Idx m) I) :=
  {p | (∃ i a, p = G.A i a) ∨ ∃ i k, k ∈ G.out i ∧ ∃ a, p = B i k a}

/-- The finite paths include the empty path. -/
inductive Reach (i : I) (b : Reg m i) : (k : I) → Reg m k → Prop
  | start : Reach i b i b
  | step {j : I} {v : Reg m j} {k : I} : Reach i b j v → k ∈ G.out j →
      Reach i b k (G.M j k v)

def Legal (i : I) (b : Reg m i) : Prop :=
  ∀ ⦃k⦄ ⦃v⦄, G.Reach i b k v → (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1

end Graph
end PrivateSampling
end
end

/-! ## OpWalk -/
section
/-!
A finite-alphabet walk with two coordinates. A transition can change only
one coordinate, and preserves its conditional mean. The coordinates may be
raw signed registers, before conversion to posterior probabilities.
-/
noncomputable section
namespace PrivateSampling

structure Walk (X Y Z S K : Type) [Fintype K] where
  posn : S → Pair X Y
  mark : S → Option Z
  next : S → K → S
  w : S → K → ℝ
  nonneg : ∀ s k, 0 ≤ w s k
  total : ∀ s, mark s = none → ∑ k, w s k = 1
  split : ∀ s, mark s = none →
    ((∀ x, ∑ k, w s k * (posn (next s k)).1 x = (posn s).1 x) ∧
      ∀ k, 0 < w s k → (posn (next s k)).2 = (posn s).2) ∨
    ((∀ y, ∑ k, w s k * (posn (next s k)).2 y = (posn s).2 y) ∧
      ∀ k, 0 < w s k → (posn (next s k)).1 = (posn s).1)

namespace Walk

variable {X Y Z S K : Type} [Fintype K] (W : Walk X Y Z S K)

structure Ranking (r : S → ℝ) : Prop where
  leaf : ∀ s z, W.mark s = some z → r s = 0
  active : ∀ s, W.mark s = none → 1 ≤ r s
  drift : ∀ s, W.mark s = none → ∑ k, W.w s k * r (W.next s k) ≤ (3/4 : ℝ) * r s

structure Prediction [DecidableEq Z] (L : S → Z → ℝ) : Prop where
  leaf : ∀ s z, W.mark s = some z → ∀ j, L s j = if z = j then 1 else 0
  avg : ∀ s, W.mark s = none → ∀ j, ∑ k, W.w s k * L (W.next s k) j = L s j
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ s z, |L s z| ≤ B

end Walk
end PrivateSampling
end
end

/-! ## OpCore -/
section
/-!
A public transcript is a list in reverse order. Arbitrary countable message
alphabets and arbitrarily deep paths are allowed. The law of a terminal event
is tested on all finite truncations in both alphabet and depth.
-/
noncomputable section
namespace PrivateSampling
open Finset

structure IsProb {X : Type} [Fintype X] (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

structure IsPosProb {X : Type} [Fintype X] (p : X → ℝ) : Prop extends IsProb p where
  pos : ∀ x, 0 < p x

variable {K X Y Z : Type} [Fintype Z]

/-- The likelihoods a and b of the two parties' local transcript restrictions.
A sender partitions its own likelihood while the other side stays fixed. -/
structure Protocol (X Y Z K : Type) [Fintype Z] where
  stop : List K → Bool
  a : List K → X → ℝ
  b : List K → Y → ℝ
  rootA : ∀ x, a [] x = 1
  rootB : ∀ y, b [] y = 1
  nnA : ∀ t x, 0 ≤ a t x
  nnB : ∀ t y, 0 ≤ b t y
  step : ∀ t, stop t = false →
    ((∀ x, HasSum (fun k => a (k::t) x) (a t x)) ∧ ∀ k, b (k::t) = b t) ∨
    ((∀ y, HasSum (fun k => b (k::t) y) (b t y)) ∧ ∀ k, a (k::t) = a t)
  oa : List K → X → Z → ℝ
  ob : List K → Y → Z → ℝ
  outA : ∀ t x, IsProb (oa t x)
  outB : ∀ t y, IsProb (ob t y)

namespace Protocol

variable [DecidableEq K] (P : Protocol X Y Z K)

/-- All complete transcripts from t, using at most n further messages in F. -/
def cut (F : Finset K) : ℕ → List K → Finset (List K)
  | 0, t => if P.stop t then {t} else ∅
  | n+1, t => if P.stop t then {t} else F.biUnion (fun k => cut F n (k::t))

theorem cut_stop (F : Finset K) (n : ℕ) {t : List K} (ht : P.stop t = true) :
    P.cut F n t = {t} := by
  cases n <;> simp [cut, ht]

theorem cut_mem {F : Finset K} {n : ℕ} {t s : List K}
    (hs : s ∈ P.cut F n t) : P.stop s = true ∧ t <:+ s := by
  induction n generalizing t with
  | zero =>
    by_cases h : P.stop t = true
    · simp only [cut, h, ite_true, mem_singleton] at hs
      subst s
      exact ⟨h,List.suffix_refl _⟩
    · simp [cut, h] at hs
  | succ n ih =>
    by_cases h : P.stop t = true
    · simp only [cut, h, ite_true, mem_singleton] at hs
      subst s
      exact ⟨h,List.suffix_refl _⟩
    · simp only [cut, ite_eq_right h, mem_biUnion] at hs
      obtain ⟨k, _, hk⟩ := hs
      obtain ⟨hu,hv⟩ := ih hk
      exact ⟨hu, (show t <:+ k :: t from ⟨[k],rfl⟩).trans hv⟩

theorem cut_succ (F : Finset K) (n : ℕ) {t : List K}
    (ht : P.stop t = false) (f : List K → ℝ) :
    ∑ s ∈ P.cut F (n+1) t, f s = ∑ k ∈ F, ∑ s ∈ P.cut F n (k::t), f s := by
  simp only [cut, ht, Bool.false_eq_true, ite_false]
  refine sum_biUnion ?_
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro s hi hj
  have ha := List.suffix_iff_eq_drop.mp (P.cut_mem hi).2
  have hb := List.suffix_iff_eq_drop.mp (P.cut_mem hj).2
  simp only [List.length_cons] at ha hb
  exact hij (List.cons.inj (ha.trans hb.symm)).1

def reach (t : List K) (x : X) (y : Y) : ℝ := P.a t x * P.b t y

omit [DecidableEq K] in
theorem reach_nn (t : List K) (x : X) (y : Y) : 0 ≤ P.reach t x y :=
  mul_nonneg (P.nnA _ _) (P.nnB _ _)

omit [DecidableEq K] in
theorem sum_reach_le (F : Finset K) {t : List K} (ht : P.stop t = false)
    (x : X) (y : Y) : ∑ k ∈ F, P.reach (k::t) x y ≤ P.reach t x y := by
  unfold reach
  rcases P.step t ht with ⟨h,q⟩ | ⟨h,q⟩
  · simp only [q, ← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_hasSum F (fun k _ => P.nnA (k::t) x) (h x)) (P.nnB t y)
  · simp only [q, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_hasSum F (fun k _ => P.nnB (k::t) y) (h y)) (P.nnA t x)

theorem cut_bound (F : Finset K) (n : ℕ) (t : List K) (x : X) (y : Y) :
    ∑ s ∈ P.cut F n t, P.reach s x y ≤ P.reach t x y := by
  induction n generalizing t with
  | zero =>
    cases h : P.stop t <;> simp [cut, h, P.reach_nn]
  | succ n ih =>
    cases h : P.stop t with
    | true => simp [cut, h]
    | false =>
      rw [P.cut_succ F n h]
      exact (sum_le_sum (fun k _ => ih (k::t))).trans (P.sum_reach_le F h x y)

theorem root_bound (F : Finset K) (n : ℕ) (x : X) (y : Y) :
    ∑ s ∈ P.cut F n [], P.reach s x y ≤ 1 := by
  simpa only [reach, P.rootA, P.rootB, mul_one] using P.cut_bound F n [] x y

/-- The path law places arbitrarily high mass on actual finite terminal paths.
The cut can be chosen simultaneously for all pairs since the inputs are finite. -/
def Terminates : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (F : Finset K) (n : ℕ), ∀ x y,
    1 - δ ≤ ∑ t ∈ P.cut F n [], P.reach t x y

def Law (f : List K → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ (∀ F n, ∑ t ∈ P.cut F n [], f t ≤ 1) ∧
    ∀ δ : ℝ, 0 < δ → ∃ F n, 1 - δ ≤ ∑ t ∈ P.cut F n [], f t

def joint (x : X) (y : Y) (t : List K) (z z' : Z) : ℝ :=
  P.reach t x y * P.oa t x z * P.ob t y z'

def report (x : X) (y : Y) (t : List K) (z : Z) : ℝ :=
  P.reach t x y * P.oa t x z

omit [DecidableEq K] in
theorem report_eq (x : X) (y : Y) (t : List K) (z : Z) :
    ∑ z', P.joint x y t z z' = P.report x y t z := by
  simp only [joint, report, ← mul_sum, (P.outB t y).total, mul_one]

variable [DecidableEq Z]

def Error (G : X → Y → Z → ℝ) (ε : ℝ) (x : X) (y : Y) (U : Z → List K → ℝ) : Prop :=
  ∀ F n, (∑ t ∈ P.cut F n [], ∑ z, ∑ j,
    |P.joint x y t z j - (if z = j then G x y z * U z t else 0)|) ≤ 2 * ε

def Simulates (G : X → Y → Z → ℝ) (ε : ℝ) : Prop :=
  ∃ (U : X → Z → List K → ℝ) (V : Y → Z → List K → ℝ),
    (∀ x z, P.Law (U x z)) ∧ (∀ y z, P.Law (V y z)) ∧
    (∀ x y, P.Error G ε x y (U x)) ∧ (∀ x y, P.Error G ε x y (V y))

theorem Error.project {G : X → Y → Z → ℝ} {ε : ℝ} {x : X} {y : Y}
    {U : Z → List K → ℝ} (h : P.Error G ε x y U) (F : Finset K) (n : ℕ) :
    ∑ z, ∑ t : ↥(P.cut F n []), |P.report x y t.val z - G x y z * U z t.val| ≤ 2 * ε := by
  rw [sum_comm]
  specialize h F n
  rw [← sum_attach] at h
  refine le_trans (sum_le_sum ?_) h
  intro t _
  refine sum_le_sum ?_
  intro z _
  simpa only [sum_sub_distrib, P.report_eq, sum_ite_eq, mem_univ, ite_true] using
    abs_sum_le_sum_abs (fun j => P.joint x y t.val z j -
      (if z = j then G x y z * U z t.val else 0)) univ

end Protocol

variable [DecidableEq Z]

def Achieves (G : X → Y → Z → ℝ) (ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Countable K) (_ : DecidableEq K)
    (P : Protocol X Y Z K), P.Terminates ∧ P.Simulates G ε

def Statistical (G : X → Y → Z → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Achieves G ε

def Perfect (G : X → Y → Z → ℝ) : Prop := Achieves G 0

theorem Perfect.statistical {G : X → Y → Z → ℝ} (h : Perfect G) : Statistical G := by
  obtain ⟨K,hk,hd,P,ht,U,V,hu,hv,hA,hB⟩ := h
  intro ε hε
  refine ⟨K,hk,hd,P,ht,U,V,hu,hv,?_,?_⟩
  · exact fun x y F n => (hA x y F n).trans (by linarith)
  · exact fun x y F n => (hB x y F n).trans (by linarith)

end PrivateSampling
end
end

/-! ## OpModel -/
section
/-! Positive kernels from signed product barycenters. -/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z : Type}

def embed (u x₀ : X → ℝ) (η : ℝ) (x : X → ℝ) : X → ℝ :=
  fun i => u i + η * (x i - x₀ i)

def embedPair (o root : Pair X Y) (η : ℝ) (p : Pair X Y) : Pair X Y :=
  (embed o.1 root.1 η p.1, embed o.2 root.2 η p.2)

def kernel (u : X → ℝ) (v : Y → ℝ) (mass : Z → ℝ) (target : Z → Pair X Y) :
    X → Y → Z → ℝ :=
  fun x y z => mass z * (target z).1 x * (target z).2 y / (u x * v y)

@[simp] theorem embed_root (u x₀ : X → ℝ) (η : ℝ) : embed u x₀ η x₀ = u := by
  ext i
  simp [embed]

@[simp] theorem embedPair_root (o root : Pair X Y) (η : ℝ) :
    embedPair o root η root = o := by
  simp [embedPair]

theorem embed_bounds {u x₀ x : X → ℝ} {η B : ℝ} {i : X}
    (hu : 0 < u i) (hη : 0 ≤ η) (hB : |x i - x₀ i| ≤ B)
    (hsmall : η * B ≤ u i / 2) :
    u i / 2 ≤ embed u x₀ η x i ∧ embed u x₀ η x i ≤ 2 * u i := by
  have hh := (mul_le_mul_of_nonneg_left hB hη).trans hsmall
  rw [← abs_of_nonneg hη, ← abs_mul, abs_le] at hh
  unfold embed
  constructor <;> linarith

variable [Fintype X]

theorem embed_total {u x₀ x : X → ℝ} {η : ℝ} (hu : ∑ i, u i = 1)
    (h₀ : ∑ i, x₀ i = 1) (hx : ∑ i, x i = 1) : ∑ i, embed u x₀ η x i = 1 := by
  simp [embed, sum_add_distrib, ← mul_sum, sum_sub_distrib, hu, h₀, hx]

theorem embed_prob {u x₀ x : X → ℝ} {η : ℝ} (hu : ∑ i, u i = 1)
    (h₀ : ∑ i, x₀ i = 1) (hx : ∑ i, x i = 1)
    (hp : ∀ i, 0 < embed u x₀ η x i) : IsPosProb (embed u x₀ η x) :=
  ⟨⟨fun i => (hp i).le, embed_total hu h₀ hx⟩, hp⟩

variable [Fintype Y] [Fintype Z]

structure Model (G : X → Y → Z → ℝ) (u : X → ℝ) (v : Y → ℝ)
    (mass : Z → ℝ) (target : Z → Pair X Y) : Prop where
  hu : IsPosProb u
  hv : IsPosProb v
  hg : ∀ x y, IsPosProb (G x y)
  hmass : IsPosProb mass
  hp : ∀ z, IsPosProb (target z).1
  hq : ∀ z, IsPosProb (target z).2
  bayes : ∀ x y z, u x * v y * G x y z = mass z * (target z).1 x * (target z).2 y

theorem embed_barycenter (u : X → ℝ) (v : Y → ℝ) (mass : Z → ℝ)
    (root : Pair X Y) (target : Z → Pair X Y) (η : ℝ)
    (hm : ∑ z, mass z = 1) (hxs : ∀ z, ∑ x, (target z).1 x = 1)
    (hys : ∀ z, ∑ y, (target z).2 y = 1)
    (hx : ∑ x, root.1 x = 1) (hy : ∑ y, root.2 y = 1)
    (ht : ∀ x y, ∑ z, mass z * (target z).1 x * (target z).2 y = root.1 x * root.2 y)
    (x : X) (y : Y) :
    ∑ z, mass z * embed u root.1 η (target z).1 x * embed v root.2 η (target z).2 y =
    u x * v y := by
  have hx' : ∑ z, mass z * (target z).1 x = root.1 x := by
    have h := congrArg (fun f : Y → ℝ => ∑ j, f j) (funext (ht x))
    rw [sum_comm] at h
    simpa only [← mul_sum, hys, hy, mul_one] using h
  have hy' : ∑ z, mass z * (target z).2 y = root.2 y := by
    have h := congrArg (fun f : X → ℝ => ∑ i, f i) (funext (fun i => ht i y))
    rw [sum_comm] at h
    simpa only [← sum_mul, ← mul_sum, hxs, hx, one_mul, mul_one] using h
  let a := u x - η * root.1 x
  let b := v y - η * root.2 y
  calc
    _ = ∑ z, (a * b * mass z + η * b * (mass z * (target z).1 x) +
        η * a * (mass z * (target z).2 y) +
        η^2 * (mass z * (target z).1 x * (target z).2 y)) := by
      refine sum_congr rfl fun z _ => ?_
      unfold embed a b
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, hm, hx', hy', ht]
      unfold a b
      ring

theorem Model.of_raw (u : X → ℝ) (v : Y → ℝ) (mass : Z → ℝ)
    (root : Pair X Y) (target : Z → Pair X Y) (η : ℝ)
    (hu : IsPosProb u) (hv : IsPosProb v) (hmass : IsPosProb mass)
    (hxs : ∀ z, ∑ x, (target z).1 x = 1) (hys : ∀ z, ∑ y, (target z).2 y = 1)
    (hx : ∑ x, root.1 x = 1) (hy : ∑ y, root.2 y = 1)
    (ht : ∀ x y, ∑ z, mass z * (target z).1 x * (target z).2 y = root.1 x * root.2 y)
    (hpx : ∀ z x, 0 < embed u root.1 η (target z).1 x)
    (hpy : ∀ z y, 0 < embed v root.2 η (target z).2 y) :
    Model (kernel u v mass (embedPair (u,v) root η ∘ target)) u v mass
      (embedPair (u,v) root η ∘ target) := by
  refine ⟨hu, hv, ?_, hmass, fun z => embed_prob hu.total hx (hxs z) (hpx z),
    fun z => embed_prob hv.total hy (hys z) (hpy z), ?_⟩
  · intro x y
    have hp := mul_pos (hu.pos x) (hv.pos y)
    have hpos (z : Z) : 0 < kernel u v mass (embedPair (u,v) root η ∘ target) x y z :=
      div_pos (mul_pos (mul_pos (hmass.pos z) (hpx z x)) (hpy z y)) hp
    refine ⟨⟨fun z => (hpos z).le, ?_⟩, hpos⟩
    simp only [kernel, Function.comp_apply, embedPair, ← sum_div]
    rw [embed_barycenter u v mass root target η hmass.total hxs hys hx hy ht,
      div_self hp.ne']
  · intro x y z
    exact mul_div_cancel₀ _ (mul_pos (hu.pos x) (hv.pos y)).ne'

end PrivateSampling
end
end

/-! ## OpBayes -/
section
/-! Build a genuine local protocol from posterior splits, by Bayesian updating. -/
noncomputable section
namespace PrivateSampling.Walk
open Finset

variable {X Y Z S K : Type} [Fintype K] (W : Walk X Y Z S K)

def state (s₀ : S) : List K → S
  | [] => s₀
  | k::t => W.next (state s₀ t) k

def chance (s₀ : S) : List K → ℝ
  | [] => 1
  | k::t => chance s₀ t * W.w (W.state s₀ t) k

theorem chance_nn (s₀ : S) (t : List K) : 0 ≤ W.chance s₀ t := by
  induction t with
  | nil => exact zero_le_one
  | cons k t ih => exact mul_nonneg ih (W.nonneg _ _)

def left (s : S) : Prop :=
  ((∀ x, ∑ k, W.w s k * (W.posn (W.next s k)).1 x = (W.posn s).1 x) ∧
   ∀ k, 0 < W.w s k → (W.posn (W.next s k)).2 = (W.posn s).2)

def moveA (s : S) (k : K) (x : X) : ℝ := by
  classical
  exact if W.left s then W.w s k * (W.posn (W.next s k)).1 x / (W.posn s).1 x else 1

def moveB (s : S) (k : K) (y : Y) : ℝ := by
  classical
  exact if W.left s then 1 else W.w s k * (W.posn (W.next s k)).2 y / (W.posn s).2 y

def likeA (s₀ : S) : List K → X → ℝ
  | [], _ => 1
  | k::t, x => likeA s₀ t x * W.moveA (W.state s₀ t) k x

def likeB (s₀ : S) : List K → Y → ℝ
  | [], _ => 1
  | k::t, y => likeB s₀ t y * W.moveB (W.state s₀ t) k y

variable [Fintype X] [Fintype Y]

structure Interior : Prop where
  pa : ∀ s, IsPosProb (W.posn s).1
  pb : ∀ s, IsPosProb (W.posn s).2

variable {W}

theorem Interior.nnA (h : W.Interior) (s₀ : S) (t : List K) (x : X) :
    0 ≤ W.likeA s₀ t x := by
  induction t with
  | nil => exact zero_le_one
  | cons k t ih =>
    rw [likeA]
    apply mul_nonneg ih
    unfold moveA
    split
    · exact div_nonneg (mul_nonneg (W.nonneg _ _) ((h.pa _).nn _)) ((h.pa _).nn _)
    · exact zero_le_one

theorem Interior.nnB (h : W.Interior) (s₀ : S) (t : List K) (y : Y) :
    0 ≤ W.likeB s₀ t y := by
  induction t with
  | nil => exact zero_le_one
  | cons k t ih =>
    rw [likeB]
    apply mul_nonneg ih
    unfold moveB
    split
    · exact zero_le_one
    · exact div_nonneg (mul_nonneg (W.nonneg _ _) ((h.pb _).nn _)) ((h.pb _).nn _)

theorem Interior.step (h : W.Interior) (s₀ : S) (t : List K)
    (ht : W.mark (W.state s₀ t) = none) :
    ((∀ x, HasSum (fun k => W.likeA s₀ (k::t) x) (W.likeA s₀ t x)) ∧
      ∀ k, W.likeB s₀ (k::t) = W.likeB s₀ t) ∨
    ((∀ y, HasSum (fun k => W.likeB s₀ (k::t) y) (W.likeB s₀ t y)) ∧
      ∀ k, W.likeA s₀ (k::t) = W.likeA s₀ t) := by
  by_cases hl : W.left (W.state s₀ t)
  · left
    refine ⟨fun x => ?_,fun k => by ext y; simp [likeB,moveB,hl]⟩
    simpa only [likeA,moveA,ite_eq_left hl,← mul_sum,← sum_div,hl.1,
      div_self ((h.pa _).pos _).ne',mul_one] using
        hasSum_fintype (fun k => W.likeA s₀ (k::t) x)
  · right
    have hr := (W.split _ ht).resolve_left hl
    refine ⟨fun y => ?_,fun k => by ext x; simp [likeA,moveA,hl]⟩
    simpa only [likeB,moveB,ite_eq_right hl,← mul_sum,← sum_div,hr.1,
      div_self ((h.pb _).pos _).ne',mul_one] using
        hasSum_fintype (fun k => W.likeB s₀ (k::t) y)

theorem Interior.joint_move (h : W.Interior) (s : S) (k : K) (x : X) (y : Y)
    (ha : W.mark s = none) :
    (W.posn s).1 x * (W.posn s).2 y * W.moveA s k x * W.moveB s k y =
      W.w s k * (W.posn (W.next s k)).1 x * (W.posn (W.next s k)).2 y := by
  have hpx := (h.pa s).pos x
  have hpy := (h.pb s).pos y
  rcases (W.nonneg s k).eq_or_lt with hz|hp
  · by_cases hl : W.left s <;> simp [moveA, moveB, hl, ← hz]
  · by_cases hl : W.left s
    · simp only [moveA, moveB, ite_eq_left hl, hl.2 k hp, mul_one]
      field_simp
    · have hr := (W.split s ha).resolve_left hl
      simp only [moveA, moveB, ite_eq_right hl, hr.2 k hp, mul_one]
      field_simp

variable [Fintype Z] [DecidableEq Z]

def deterministic (z : Z) (j : Z) : ℝ := if z = j then 1 else 0

theorem deterministic_prob (z : Z) : IsProb (deterministic z) :=
  ⟨fun j => by unfold deterministic; split <;> norm_num, by simp [deterministic]⟩

def protocol (h : W.Interior) (s₀ : S) (z₀ : Z) : Protocol X Y Z K where
  stop t := (W.mark (W.state s₀ t)).isSome
  a := W.likeA s₀
  b := W.likeB s₀
  rootA _ := rfl
  rootB _ := rfl
  nnA := h.nnA s₀
  nnB := h.nnB s₀
  step t ht := h.step s₀ t (by simpa using ht)
  oa t _ := deterministic ((W.mark (W.state s₀ t)).getD z₀)
  ob t _ := deterministic ((W.mark (W.state s₀ t)).getD z₀)
  outA _ _ := deterministic_prob _
  outB _ _ := deterministic_prob _

end PrivateSampling.Walk
end
end

/-! ## OpConverge -/
section
/-! The drift bound implies convergence to the prescribed exit masses. -/
noncomputable section
namespace PrivateSampling
open Finset Filter Topology

variable {X Y Z S K : Type} [Fintype Z] [DecidableEq K]

theorem Protocol.cut_mono (P : Protocol X Y Z K) {F H : Finset K} (h : F ⊆ H)
    {n m : ℕ} (hn : n ≤ m) (t : List K) : P.cut F n t ⊆ P.cut H m t := by
  induction n generalizing t m with
  | zero =>
    cases hh : P.stop t
    · simp [Protocol.cut,hh]
    · rw [P.cut_stop F _ hh, P.cut_stop H _ hh]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases hh : P.stop t
      · simp only [Protocol.cut,hh,Bool.false_eq_true,ite_false]
        intro s hs
        obtain ⟨k,hk,hk'⟩ := mem_biUnion.mp hs
        exact mem_biUnion.mpr ⟨k,h hk,ih (Nat.le_of_succ_le_succ hn) (k::t) hk'⟩
      · rw [P.cut_stop F _ hh,P.cut_stop H _ hh]

namespace Walk
variable [Fintype K] [DecidableEq Z] (W : Walk X Y Z S K)

def exitMass (s₀ : S) (z : Z) (t : List K) : ℝ :=
  if W.mark (W.state s₀ t) = some z then W.chance s₀ t else 0

omit [Fintype Z] [DecidableEq K] in
theorem exitMass_nn (s₀ : S) (z : Z) (t : List K) : 0 ≤ W.exitMass s₀ z t := by
  unfold exitMass
  split
  · exact W.chance_nn _ _
  · exact le_rfl

variable [Fintype X] [Fintype Y]
  {W} (h : W.Interior) (s₀ : S) (z₀ : Z) {r : S → ℝ} {L : S → Z → ℝ}

set_option maxHeartbeats 600000 in
theorem stopped_bound (hr : W.Ranking r) (hl : W.Prediction L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ s z, |L s z| ≤ B) (z : Z)
    (n : ℕ) (t : List K) :
    |W.chance s₀ t * L (W.state s₀ t) z -
        ∑ v ∈ (protocol h s₀ z₀).cut univ n t, W.exitMass s₀ z v| ≤
      W.chance s₀ t * r (W.state s₀ t) * B * (3/4:ℝ)^n := by
  let P := protocol h s₀ z₀
  have stopped (m : ℕ) (t : List K) (j : Z) (he : W.mark (W.state s₀ t) = some j) :
      |W.chance s₀ t * L (W.state s₀ t) z -
        ∑ v ∈ P.cut univ m t, W.exitMass s₀ z v| ≤
        W.chance s₀ t * r (W.state s₀ t) * B * (3/4:ℝ)^m := by
    rw [P.cut_stop _ _ (t := t) (by simp [P,protocol,he]),sum_singleton,
      hl.leaf _ _ he,hr.leaf _ _ he]
    by_cases hj : j = z <;> simp [exitMass,he,hj]
  induction n generalizing t with
  | zero =>
    cases he : W.mark (W.state s₀ t) with
    | some j => exact stopped _ _ _ he
    | none =>
      have hn := W.chance_nn s₀ t
      have hs : P.stop t = false := by simp [P,protocol,he]
      have hzero : P.cut univ 0 t = ∅ := by simp [Protocol.cut,hs]
      rw [hzero,sum_empty,sub_zero,abs_mul,abs_of_nonneg hn,pow_zero,mul_one]
      exact (mul_le_mul_of_nonneg_left (hb _ _) hn).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn (hr.active _ he)) hB)
  | succ n ih =>
    cases he : W.mark (W.state s₀ t) with
    | some j => exact stopped _ _ _ he
    | none =>
      have hn := W.chance_nn s₀ t
      have hs : P.stop t = false := by simp [P,protocol,he]
      have hsum : W.chance s₀ t * L (W.state s₀ t) z =
          ∑ k, W.chance s₀ (k::t) * L (W.state s₀ (k::t)) z := by
        simp only [chance,state,mul_assoc,← mul_sum,hl.avg _ he]
      rw [P.cut_succ univ n hs,hsum,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ih (k::t)).trans ?_)
      have hq : 0 ≤ (3/4:ℝ)^n := by positivity
      rw [← sum_mul,← sum_mul]
      have hs' : ∑ k, W.chance s₀ (k::t) * r (W.state s₀ (k::t)) =
          W.chance s₀ t * (∑ k, W.w (W.state s₀ t) k * r (W.next (W.state s₀ t) k)) := by
        simp only [chance,state,mul_assoc,← mul_sum]
      rw [hs']
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hr.drift _ he) hn) hB) hq).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem tendsto_exit (hr : W.Ranking r) (hl : W.Prediction L) (z : Z) :
    Tendsto (fun n => ∑ v ∈ (protocol h s₀ z₀).cut univ n [], W.exitMass s₀ z v)
      atTop (𝓝 (L s₀ z)) := by
  obtain ⟨B,hB,hb⟩ := hl.bounded
  have ht : Tendsto (fun n : ℕ => r s₀ * B * (3/4 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=r s₀ * B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt ?_ hn
  simpa only [chance,state,one_mul] using stopped_bound h s₀ z₀ hr hl hB hb z n []

theorem law_of_tendsto {f : List K → ℝ} (hf : ∀ t, 0 ≤ f t)
    (ht : Tendsto (fun n => ∑ t ∈ (protocol h s₀ z₀).cut univ n [], f t) atTop (𝓝 1)) :
    (protocol h s₀ z₀).Law f := by
  refine ⟨hf,?_,?_⟩
  · intro F n
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [eventually_ge_atTop n] with m hm
    exact sum_le_sum_of_subset_of_nonneg
      ((protocol h s₀ z₀).cut_mono (subset_univ F) hm []) (fun t _ _ => hf t)
  · intro δ hd
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (show 1-δ < (1:ℝ) by linarith))).exists
    exact ⟨univ,n,le_of_lt hn⟩

end Walk
end PrivateSampling
end
end

/-! ## OpExact -/
section
/-!
Terminal-by-terminal full output laws and passive transcript simulation.
The protocol itself uses the local transitions defined in OpBayes.
-/
noncomputable section
namespace PrivateSampling
open Finset Filter Topology

variable {X Y Z K S : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K]
  [Fintype K] {G : X → Y → Z → ℝ}

theorem exact_of_atoms (P : Protocol X Y Z K)
    (hg : ∀ x y, IsProb (G x y)) (U : Z → List K → ℝ)
    (hu : ∀ z, P.Law (U z))
    (ht : ∀ z, Tendsto (fun n => ∑ t ∈ P.cut univ n [], U z t) atTop (𝓝 1))
    (ha : ∀ x y F n, ∀ t ∈ P.cut F n [], ∀ z j,
      P.joint x y t z j = if z = j then G x y z * U z t else 0)
    [Fintype X] [Fintype Y] : P.Terminates ∧ P.Simulates G 0 := by
  have law (x : X) (y : Y) :
      Tendsto (fun n => ∑ t ∈ P.cut univ n [], P.reach t x y) atTop (𝓝 1) := by
    have he (n : ℕ) : ∑ t ∈ P.cut univ n [], P.reach t x y =
        ∑ z, G x y z * ∑ t ∈ P.cut univ n [], U z t := by
      simp_rw [mul_sum]
      rw [sum_comm (f := fun z t => G x y z * U z t)]
      refine sum_congr rfl fun t hmem => ?_
      have h : ∑ z, ∑ j, P.joint x y t z j = P.reach t x y := by
        simp only [P.report_eq,Protocol.report,← mul_sum,(P.outA t x).total,mul_one]
      rw [← h]
      simp only [ha x y _ _ t hmem, sum_ite_eq, mem_univ, ite_true]
    simp_rw [he]
    simpa only [mul_one, (hg x y).total] using
      tendsto_finsetSum univ (fun z _ => (tendsto_const_nhds (x:=G x y z)).mul (ht z))
  have sim (x : X) (y : Y) : P.Error G 0 x y U := by
    intro F n
    have hh : (∑ t ∈ P.cut F n [], ∑ z, ∑ j,
        |P.joint x y t z j - (if z = j then G x y z * U z t else 0)|) = 0 :=
      sum_eq_zero fun t hmem => by simp only [ha x y _ _ t hmem, sub_self, abs_zero,
        sum_const_zero]
    rw [hh,mul_zero]
  refine ⟨?_, fun _ => U, fun _ => U, fun _ => hu, fun _ => hu, sim, sim⟩
  intro δ hd
  have ev : ∀ᶠ n in atTop, ∀ x y, 1 - δ ≤ ∑ t ∈ P.cut univ n [], P.reach t x y := by
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro y
    exact (law x y).eventually (le_mem_nhds (show 1 - δ < (1:ℝ) by linarith))
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨univ,n,hn⟩

namespace Walk
variable [Fintype X] [Fintype Y] {W : Walk X Y Z S K}
  (h : W.Interior) (s₀ : S) (z₀ : Z)

theorem likelihood_on_cut (x : X) (y : Y) (F : Finset K) (n : ℕ)
    (t : List K) (ht : t ∈ (protocol h s₀ z₀).cut F n []) :
    (W.posn s₀).1 x * (W.posn s₀).2 y * (protocol h s₀ z₀).reach t x y =
      W.chance s₀ t * (W.posn (W.state s₀ t)).1 x * (W.posn (W.state s₀ t)).2 y := by
  let P := protocol h s₀ z₀
  let J (w : List K) := (W.posn s₀).1 x * (W.posn s₀).2 y * P.reach w x y =
      W.chance s₀ w * (W.posn (W.state s₀ w)).1 x * (W.posn (W.state s₀ w)).2 y
  have step (v : List K) (k : K) (ha : P.stop v = false) (hj : J v) : J (k::v) := by
    have hc := h.joint_move (W.state s₀ v) k x y (by simpa [P,protocol] using ha)
    have hr : P.reach (k::v) x y = P.reach v x y *
        W.moveA (W.state s₀ v) k x * W.moveB (W.state s₀ v) k y := by
      simp only [P,protocol,Protocol.reach,likeA,likeB]
      ring
    unfold J at hj ⊢
    rw [hr,← mul_assoc,← mul_assoc,hj,chance,state]
    linear_combination W.chance s₀ v * hc
  have extend (d : ℕ) (v : List K) (hj : J v) (hm : t ∈ P.cut F d v) : J t := by
    induction d generalizing v with
    | zero =>
      by_cases hv : P.stop v = true
      · rw [P.cut_stop _ _ hv, mem_singleton] at hm
        exact hm.symm ▸ hj
      · simp [Protocol.cut,hv] at hm
    | succ d ih =>
      cases hv : P.stop v
      · simp only [Protocol.cut,hv,Bool.false_eq_true,ite_false,mem_biUnion] at hm
        obtain ⟨k,_,hk⟩ := hm
        exact ih _ (step v k hv hj) hk
      · rw [P.cut_stop _ _ hv,mem_singleton] at hm
        exact hm.symm ▸ hj
  exact extend n [] (by simp [J,P,protocol,chance,state,Protocol.reach,likeA,likeB]) ht

variable {u : X → ℝ} {v : Y → ℝ} {mass : Z → ℝ} {target : Z → Pair X Y}

theorem terminal_atoms (M : Model G u v mass target)
    (start : W.posn s₀ = (u,v)) (leaf : ∀ s z, W.mark s = some z → W.posn s = target z)
    (x : X) (y : Y) (F : Finset K) (n : ℕ)
    (t : List K) (ht : t ∈ (protocol h s₀ z₀).cut F n []) (z j : Z) :
    (protocol h s₀ z₀).joint x y t z j =
      if z = j then G x y z * (W.exitMass s₀ z t / mass z) else 0 := by
  have hs := ((protocol h s₀ z₀).cut_mem ht).1
  have hr := likelihood_on_cut h s₀ z₀ x y F n t ht
  cases he : W.mark (W.state s₀ t) with
  | none => simp [protocol,he] at hs
  | some l =>
    rw [start,leaf _ _ he] at hr
    have hreach : (protocol h s₀ z₀).reach t x y = G x y l * (W.chance s₀ t / mass l) := by
      apply mul_left_cancel₀ (mul_pos (M.hu.pos x) (M.hv.pos y)).ne'
      rw [hr,← mul_assoc,M.bayes]
      have hpos := M.hmass.pos l
      field_simp
    rw [Protocol.joint,hreach]
    by_cases hz : l = z
    · subst l
      by_cases hj : z = j <;>
        simp [protocol, he, deterministic, exitMass, hj]
    · simp [protocol, he, deterministic, exitMass, hz]

theorem exact_walk (M : Model G u v mass target)
    (start : W.posn s₀ = (u,v)) (leaf : ∀ s z, W.mark s = some z → W.posn s = target z)
    {r : S → ℝ} {L : S → Z → ℝ} (hr : W.Ranking r) (hl : W.Prediction L)
    (h₀ : ∀ z, L s₀ z = mass z) :
    (protocol h s₀ z₀).Terminates ∧ (protocol h s₀ z₀).Simulates G 0 := by
  let U (z : Z) (t : List K) := W.exitMass s₀ z t / mass z
  have ht (z : Z) : Tendsto
      (fun n => ∑ t ∈ (protocol h s₀ z₀).cut univ n [], U z t) atTop (𝓝 1) := by
    simpa only [U,← sum_div,h₀ z,div_self (M.hmass.pos z).ne'] using
      (tendsto_exit h s₀ z₀ hr hl z).div_const (mass z)
  exact exact_of_atoms _ (fun x y => (M.hg x y).toIsProb) U
    (fun z => law_of_tendsto h s₀ z₀ (fun t => div_nonneg
      (W.exitMass_nn s₀ z t) (M.hmass.nn z)) (ht z))
    ht (terminal_atoms h s₀ z₀ M start leaf)

end Walk
end PrivateSampling
end
end

/-! ## OpCost -/
section
/-!
Bounds on the error after truncation and on the number of communicated bits.
A code can vary with the transcript. All supported next letters at a fixed
transcript have the same length, so a decoder knows when one message ends.
-/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z K S : Type} [Fintype Z]

def bitCount (d : List K → ℕ) : List K → ℕ
  | [] => 0
  | _::t => bitCount d t + d t

namespace Protocol

variable (P : Protocol X Y Z K)

def Codes (d : List K → ℕ) : Prop :=
  ∀ t, P.stop t = false → 1 ≤ d t ∧ d t ≤ 4 ∧
    ∃ enc : K → (Fin (d t) → Bool), Set.InjOn enc {k | ∃ x y, 0 < P.reach (k::t) x y}

variable [DecidableEq K]

def Expected (d : List K → ℕ) (B : ℝ) : Prop :=
  ∀ x y F n, ∑ t ∈ P.cut F n [], P.reach t x y * (bitCount d t : ℝ) ≤ B

def Tail [Fintype K] : Prop :=
  ∀ x y n, 1 - ∑ t ∈ P.cut univ n [], P.reach t x y ≤ 4 * (3/4:ℝ)^n

theorem bitCount_bound {d : List K → ℕ} (hd : P.Codes d) (F : Finset K) (n : ℕ)
    (t v : List K) (hv : v ∈ P.cut F n t) :
    bitCount d v ≤ bitCount d t + 4 * n := by
  induction n generalizing t with
  | zero =>
    cases ht : P.stop t <;> simp [cut,ht] at hv
    subst v
    simp
  | succ n ih =>
    cases ht : P.stop t
    · simp only [cut,ht,Bool.false_eq_true,ite_false,mem_biUnion] at hv
      obtain ⟨k,_,hk⟩ := hv
      have hl := (hd t ht).2.1
      specialize ih (k::t) hk
      rw [bitCount] at ih
      omega
    · rw [P.cut_stop _ _ ht,mem_singleton] at hv
      subst v
      omega

end Protocol

namespace Walk
variable [Fintype K] [Fintype X] [Fintype Y] [DecidableEq Z] [DecidableEq K]
  {W : Walk X Y Z S K} (h : W.Interior) (s₀ : S) (z₀ : Z)

def Dominated : Prop :=
  ∀ x y F n, ∀ t ∈ (protocol h s₀ z₀).cut F n [],
    (protocol h s₀ z₀).reach t x y ≤ 4 * W.chance s₀ t

theorem dominated_of_coords
    (leaf : ∀ s z, W.mark s = some z →
      (∀ x, (W.posn s).1 x ≤ 2 * (W.posn s₀).1 x) ∧
      (∀ y, (W.posn s).2 y ≤ 2 * (W.posn s₀).2 y)) :
    Dominated h s₀ z₀ := by
  intro x y F n t ht
  have hs := ((protocol h s₀ z₀).cut_mem ht).1
  cases he : W.mark (W.state s₀ t) with
  | none => simp [protocol,he] at hs
  | some z =>
    obtain ⟨hx,hy⟩ := leaf _ z he
    apply le_of_mul_le_mul_left _ (mul_pos ((h.pa s₀).pos x) ((h.pb s₀).pos y))
    rw [likelihood_on_cut h s₀ z₀ x y F n t ht]
    calc
      _ ≤ W.chance s₀ t * (2 * (W.posn s₀).1 x) * (2 * (W.posn s₀).2 y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hx x) (W.chance_nn _ _)) (hy y)
          ((h.pb _).nn y) (mul_nonneg (W.chance_nn _ _) (mul_nonneg (by norm_num) ((h.pa _).nn _)))
      _ = _ := by ring

theorem chance_bounds {r : S → ℝ} (hr : W.Ranking r) (n : ℕ) (t : List K) :
    (∑ v ∈ (protocol h s₀ z₀).cut univ n t, W.chance s₀ v ≤ W.chance s₀ t) ∧
    W.chance s₀ t - ∑ v ∈ (protocol h s₀ z₀).cut univ n t, W.chance s₀ v ≤
      W.chance s₀ t * r (W.state s₀ t) * (3/4:ℝ)^n := by
  let P := protocol h s₀ z₀
  have stopped (m : ℕ) (t : List K) (j : Z) (he : W.mark (W.state s₀ t) = some j) :
      (∑ v ∈ P.cut univ m t, W.chance s₀ v ≤ W.chance s₀ t) ∧
      W.chance s₀ t - ∑ v ∈ P.cut univ m t, W.chance s₀ v ≤
        W.chance s₀ t * r (W.state s₀ t) * (3/4:ℝ)^m := by
    rw [P.cut_stop _ _ (t := t) (by simp [P,protocol,he]),sum_singleton,hr.leaf _ _ he]
    simp
  induction n generalizing t with
  | zero =>
    cases he : W.mark (W.state s₀ t) with
    | some j => exact stopped _ _ _ he
    | none =>
      have hn := W.chance_nn s₀ t
      have hs : P.stop t = false := by simp [P,protocol,he]
      have hzero : P.cut univ 0 t = ∅ := by simp [Protocol.cut,hs]
      rw [hzero,sum_empty,sub_zero,pow_zero,mul_one]
      exact ⟨hn,le_mul_of_one_le_right hn (hr.active _ he)⟩
  | succ n ih =>
    cases he : W.mark (W.state s₀ t) with
    | some j => exact stopped _ _ _ he
    | none =>
      have hs : P.stop t = false := by simp [P,protocol,he]
      have ht : ∑ k, W.chance s₀ (k::t) = W.chance s₀ t := by
        simp only [chance,← mul_sum,W.total _ he,mul_one]
      rw [P.cut_succ univ n hs]
      refine ⟨(sum_le_sum fun k _ => (ih (k::t)).1).trans_eq ht,?_⟩
      nth_rw 1 [← ht]
      rw [← sum_sub_distrib]
      refine (sum_le_sum fun k _ => (ih (k::t)).2).trans ?_
      rw [← sum_mul]
      simp only [chance,state,mul_assoc,← mul_sum]
      rw [← mul_assoc]
      have hq : 0 ≤ (3/4:ℝ)^n := by positivity
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr.drift _ he)
        (W.chance_nn _ _)) hq).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem geometric {r : S → ℝ} (hr : W.Ranking r) (h₀ : r s₀ = 1)
    (ht : (protocol h s₀ z₀).Terminates) (hd : Dominated h s₀ z₀) :
    (protocol h s₀ z₀).Tail := by
  let P := protocol h s₀ z₀
  intro x y n
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨F,m,hm⟩ := ht δ hδ
  let R := P.cut univ n []
  let T := P.cut univ (max n m) []
  have hsub : R ⊆ T := P.cut_mono (Subset.refl _) (le_max_left _ _) []
  have hlarge : 1-δ ≤ ∑ t ∈ T, P.reach t x y := (hm x y).trans
    (sum_le_sum_of_subset_of_nonneg
      (P.cut_mono (subset_univ _) (le_max_right n m) []) fun t _ _ => P.reach_nn t x y)
  have h1 := (chance_bounds h s₀ z₀ hr (max n m) []).1
  have h2 := (chance_bounds h s₀ z₀ hr n []).2
  simp only [chance,state,h₀,one_mul] at h1 h2
  have hh : ∑ t ∈ T \ R, P.reach t x y ≤ ∑ t ∈ T \ R, 4 * W.chance s₀ t :=
    sum_le_sum fun t hmem => hd x y _ _ t (mem_sdiff.mp hmem).1
  rw [← mul_sum,sum_sdiff_eq_sub hsub,sum_sdiff_eq_sub hsub] at hh
  change 1 - ∑ t ∈ R, P.reach t x y ≤ _
  linarith only [h1,h2,hh,hlarge]

end Walk
end PrivateSampling
end
end

/-! ## OpBudget -/
section
/-!
A potential pays the remaining communication under the prior. Charging one
bit separately avoids paying the factor four on the initial message.
-/
noncomputable section
namespace PrivateSampling.Walk
open Finset

variable {X Y Z K S : Type} [Fintype K] (W : Walk X Y Z S K)

structure Budget (d : S → ℕ) (B : S → ℝ) : Prop where
  leaf : ∀ s z, W.mark s = some z → 0 ≤ B s
  live : ∀ s, W.mark s = none → 1 ≤ B s
  drift : ∀ s, W.mark s = none → d s + ∑ k, W.w s k * B (W.next s k) ≤ B s
  range : ∀ s, 1 ≤ d s ∧ d s ≤ 4
  code : ∀ s, W.mark s = none →
    ∃ enc : K → (Fin (d s) → Bool), Set.InjOn enc {k | 0 < W.w s k}

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  {W} (h : W.Interior) (s₀ : S) (z₀ : Z) {d : S → ℕ} {B : S → ℝ}

theorem binary_code (hb : W.Budget d B) :
    (protocol h s₀ z₀).Codes (d ∘ W.state s₀) := by
  intro t ht
  have ha : W.mark (W.state s₀ t) = none := by simpa [protocol] using ht
  obtain ⟨enc,he⟩ := hb.code _ ha
  refine ⟨(hb.range _).1,(hb.range _).2,enc,he.mono ?_⟩
  rintro k ⟨x,y,hk⟩
  apply lt_of_le_of_ne (W.nonneg _ _)
  intro hz
  by_cases hl : W.left (W.state s₀ t) <;>
    simp [protocol,Protocol.reach,likeA,likeB,moveA,moveB,hl,←hz] at hk

variable [DecidableEq K]

theorem budget_cut (hb : W.Budget d B) (n : ℕ) (t : List K) :
    ∑ v ∈ (protocol h s₀ z₀).cut univ n t,
      W.chance s₀ v * ((bitCount (d ∘ W.state s₀) v : ℝ) - 1) ≤
      W.chance s₀ t * ((bitCount (d ∘ W.state s₀) t : ℝ) - 1 + B (W.state s₀ t)) := by
  let P := protocol h s₀ z₀
  let C (v : List K) := (bitCount (d ∘ W.state s₀) v : ℝ) - 1
  have stopped (m : ℕ) (v : List K) (z : Z) (hv : W.mark (W.state s₀ v) = some z) :
      ∑ u ∈ P.cut univ m v, W.chance s₀ u * C u ≤
        W.chance s₀ v * (C v + B (W.state s₀ v)) := by
    rw [P.cut_stop _ _ (t := v) (by simp [P,protocol,hv]),sum_singleton]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb.leaf _ _ hv)) (W.chance_nn _ _)
  induction n generalizing t with
  | zero =>
    cases he : W.mark (W.state s₀ t) with
    | some z => exact stopped _ _ _ he
    | none =>
      have hzero : P.cut univ 0 t = ∅ := by simp [Protocol.cut,P,protocol,he]
      rw [hzero,sum_empty]
      apply mul_nonneg (W.chance_nn _ _)
      linarith only [hb.live _ he,Nat.cast_nonneg (α:=ℝ) (bitCount (d ∘ W.state s₀) t)]
  | succ n ih =>
    cases he : W.mark (W.state s₀ t) with
    | some z => exact stopped _ _ _ he
    | none =>
      have ht : P.stop t = false := by simp [P,protocol,he]
      rw [P.cut_succ _ _ ht]
      refine (sum_le_sum fun k _ => ih (k::t)).trans ?_
      have hC (k : K) : C (k::t) = C t + d (W.state s₀ t) := by
        simp only [C,bitCount,Function.comp_apply,Nat.cast_add]
        ring
      change ∑ k, W.chance s₀ (k::t) * (C (k::t) + B (W.state s₀ (k::t))) ≤
        W.chance s₀ t * (C t + B (W.state s₀ t))
      simp only [hC,chance,state,mul_assoc,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (W.chance_nn _ _)
      simp only [mul_add,sum_add_distrib,← sum_mul,W.total _ he,one_mul]
      linarith only [hb.drift _ he]

theorem expected (hb : W.Budget d B) (h₀ : W.mark s₀ = none) (hd : Dominated h s₀ z₀) :
    (protocol h s₀ z₀).Expected (d ∘ W.state s₀) (1 + 4 * (B s₀ - 1)) := by
  let P := protocol h s₀ z₀
  let C := bitCount (d ∘ W.state s₀)
  intro x y F n
  have hm : ∀ t ∈ P.cut univ n [], (1:ℝ) ≤ C t := by
    intro t ht
    cases t with
    | nil =>
      have he := (P.cut_mem ht).1
      simp [P,protocol,state,h₀] at he
    | cons k v =>
      norm_cast
      simp only [C,bitCount,Function.comp_apply]
      exact le_add_left (hb.range _).1
  have hbudget : ∑ t ∈ P.cut univ n [], W.chance s₀ t * ((C t:ℝ)-1) ≤ B s₀ - 1 := by
    simpa only [C,P,state,chance,bitCount,Nat.cast_zero,zero_sub,one_mul,add_comm,zero_add,add_zero,
      sub_eq_add_neg] using budget_cut h s₀ z₀ hb n []
  calc
    _ ≤ ∑ t ∈ P.cut univ n [], P.reach t x y * C t :=
      sum_le_sum_of_subset_of_nonneg (P.cut_mono (subset_univ _) le_rfl [])
        fun t _ _ => mul_nonneg (P.reach_nn _ _ _) (Nat.cast_nonneg _)
    _ ≤ ∑ t ∈ P.cut univ n [], (P.reach t x y + 4 * (W.chance s₀ t * ((C t:ℝ)-1))) := by
      apply sum_le_sum
      intro t ht
      have hq := mul_le_mul_of_nonneg_right (hd x y _ _ t ht) (sub_nonneg.mpr (hm t ht))
      change P.reach t x y * ((C t:ℝ)-1) ≤ _ at hq
      linarith only [hq]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (P.root_bound _ _ _ _) (mul_le_mul_of_nonneg_left hbudget (by norm_num))

end PrivateSampling.Walk
end
end

/-! ## Encoding -/
section
noncomputable section
namespace PrivateSampling.Reduction

abbrev Letter := Fin 7
abbrev Dist := Fin 7 → ℝ
abbrev Signed := Fin 8 → ℝ
abbrev Memory := Dist × ℝ
def wt (p : Dist) := ∑ i, p i
def Prob (p : Dist) := (∀ i, 0 ≤ p i) ∧ wt p = 1

lemma Prob.le {p : Dist} (h : Prob p) (i : Fin 7) : p i ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (f:=p) (fun j _ => h.1 j) (Finset.mem_univ i)

def send (v : Memory) : Signed :=
  let p := v.1
  let h := v.2
  let w := wt p
  ![(w/7-p 0+16*h)/32,(w+p 1)/32,(w+p 2)/32,(w+p 3)/32,(w+p 4)/32,(w+p 5)/32,
    (w+h)/32,w-((w/7-p 0+16*h)+(w+p 1)+(w+p 2)+(w+p 3)+(w+p 4)+(w+p 5)+(w+h))/32]

def undo (b : Signed) : Memory :=
  let w := ∑ i, b i
  let h := 32*b 6-w
  let u := w/7+16*h-32*b 0
  (![u,32*b 1-w,32*b 2-w,32*b 3-w,32*b 4-w,32*b 5-w,
    w-(u+(32*b 1-w)+(32*b 2-w)+(32*b 3-w)+(32*b 4-w)+(32*b 5-w))],h)

lemma sum_send (v : Memory) : ∑ i, send v i = wt v.1 := by
  simp [Fin.sum_univ_succ,send]
  ring

def encoding : Memory ≃ₗ[ℝ] Signed where
  toFun := send
  invFun := undo
  left_inv v := by
    simp only [undo,sum_send]
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [send,wt,Fin.sum_univ_succ] <;> ring
    · simp [send]; ring
  right_inv b := by
    have hw : wt (undo b).1 = ∑ i, b i := by simp [wt,undo,Fin.sum_univ_succ]; ring
    funext i
    simp only [send,hw]
    fin_cases i <;> simp [undo,Fin.sum_univ_succ] <;> ring
  map_add' u v := by
    funext i
    fin_cases i <;> simp [send,wt,Finset.sum_add_distrib] <;> ring
  map_smul' t u := by
    funext i
    fin_cases i <;> simp [send,wt,← Finset.mul_sum] <;> ring

lemma enc_sum (v : Memory) : ∑ i, encoding v i = wt v.1 := sum_send v

lemma enc_first (v : Memory) : encoding v 0 = (wt v.1/7-v.1 0+16*v.2)/32 := rfl

lemma enc_lower (p : Dist) (h : ℝ) (hp : ∀ j, 0 ≤ p j) (hh : 0 ≤ h)
    (hw : h ≤ wt p) (a : Fin 8) :
    (wt p / 7 - p 0 + 16*h)/32 ≤ encoding (p,h) a ∨
    wt p /32 ≤ encoding (p,h) a := by
  have hpw : 0 ≤ wt p := Finset.sum_nonneg fun j _ => hp j
  by_cases ha : a=0
  · subst a; exact Or.inl le_rfl
  right
  change _ ≤ send (p,h) a
  fin_cases a
  · exact False.elim (ha rfl)
  all_goals
    simp only [send]
    norm_num
    have he : wt p = p 0 + (p 1 + (p 2 + (p 3 + (p 4 + (p 5 + p 6))))) := by
      simp [wt,Fin.sum_univ_succ]
    linarith [hp 0,hp 1,hp 2,hp 3,hp 4,hp 5,hp 6]

lemma enc_nonneg (p : Dist) (h : ℝ) (hp : Prob p) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hc : p 0 ≤ 1/7) (a : Fin 8) : 0 ≤ encoding (p,h) a := by
  rcases enc_lower p h hp.1 hh (hp.2.symm ▸ hu) a with h|h <;> linarith [hp.2]

end PrivateSampling.Reduction
end
end

/-! ## Clock -/
section
noncomputable section
namespace PrivateSampling.Reduction

/-- Column-stochastic matrices act on probability columns. -/
structure Machine where
  P : Fin 6 → Dist →ₗ[ℝ] Dist
  pos : ∀ j p, (∀ i, 0 ≤ p i) → ∀ i, 0 ≤ P j p i
  mass : ∀ j p, wt (P j p) = wt p
  rat : ∀ j p, (∀ i, ∃ q : ℚ, (q : ℝ) = p i) → ∀ i, ∃ q : ℚ, (q : ℝ) = P j p i

namespace Machine
variable (A : Machine)
def act (j : Letter) : Dist →ₗ[ℝ] Dist := Fin.cases LinearMap.id A.P j

@[simp] lemma act_zero : A.act 0 = LinearMap.id := rfl
@[simp] lemma act_succ (j : Fin 6) : A.act j.succ = A.P j := rfl

lemma positive (j : Letter) (p : Dist) (hp : ∀ i, 0 ≤ p i) :
    ∀ i, 0 ≤ A.act j p i := by
  cases j using Fin.cases with
  | zero => exact hp
  | succ j => exact A.pos j p hp

@[simp] lemma preserve (j : Letter) (p : Dist) : wt (A.act j p) = wt p := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact A.mass j p

def tick (j : Letter) : Memory →ₗ[ℝ] Memory :=
  (A.act j).prodMap ((2:ℝ)⁻¹ • LinearMap.id)

def M (j : Letter) : Signed →ₗ[ℝ] Signed :=
  encoding.toLinearMap.comp ((A.tick j).comp encoding.symm.toLinearMap)

@[simp] lemma M_send (j : Letter) (v : Memory) :
    A.M j (encoding v) = encoding (A.act j v.1,v.2/2) := by
  simp [M,tick,div_eq_mul_inv,mul_comm]

@[simp] lemma decode_M (j : Letter) (b : Signed) :
    encoding.symm (A.M j b) = (A.act j (encoding.symm b).1,(encoding.symm b).2/2) := by
  conv_lhs => rw [← encoding.apply_symm_apply b, M_send,encoding.symm_apply_apply]

lemma M_sum (j : Letter) (b : Signed) : ∑ i, A.M j b i = ∑ i, b i := by
  obtain ⟨v,rfl⟩ := encoding.surjective b
  rw [M_send,enc_sum,enc_sum,A.preserve]

/-- Lists record the last letter first. -/
def run : List Letter → Dist → Dist
  | [], p => p
  | j::s, p => A.act j (run s p)

def raw : List (Fin 6) → Dist → Dist
  | [], p => p
  | j::s, p => A.P j (raw s p)

def Safe (π : Dist) := ∀ s, A.raw s π 0 ≤ 1/7

def read (s : List Letter) (π : Dist) := encoding (A.run s π,(1/2)^s.length)

@[simp] lemma read_cons (j : Letter) (s : List Letter) (π : Dist) :
    A.read (j::s) π = A.M j (A.read s π) := by
  simp [read,run,pow_succ,div_eq_mul_inv]

lemma run_prob (s : List Letter) (π : Dist) (h : Prob π) : Prob (A.run s π) := by
  induction s with
  | nil => exact h
  | cons j s ih => exact ⟨A.positive j _ ih.1,(A.preserve _ _).trans ih.2⟩

lemma project (s : List Letter) (π : Dist) : ∃ w, A.run s π = A.raw w π := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons j s ih =>
    obtain ⟨w,hw⟩ := ih
    cases j using Fin.cases with
    | zero => exact ⟨w,hw⟩
    | succ j => exact ⟨j::w,congrArg (A.P j) hw⟩

lemma lift (w : List (Fin 6)) (π : Dist) (n : ℕ) :
    ∃ s : List Letter, n ≤ s.length ∧ A.run s π = A.raw w π := by
  induction n with
  | zero =>
    refine ⟨w.map Fin.succ,Nat.zero_le _,?_⟩
    induction w with
    | nil => rfl
    | cons j w ih => exact congrArg (A.P j) ih
  | succ n ih =>
    obtain ⟨s,hs,he⟩ := ih
    exact ⟨0::s,Nat.succ_le_succ hs,he⟩

theorem clock (π : Dist) (hp : Prob π) :
    A.Safe π ↔ ∀ s a, 0 ≤ A.read s π a := by
  constructor
  · intro h s a
    obtain ⟨w,hw⟩ := A.project s π
    refine enc_nonneg _ _ (A.run_prob s π hp) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) ?_ a
    rw [hw]; exact h w
  · intro h w
    by_contra! ht
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < (A.raw w π 0 - 1/7)/16 by linarith) (show (1/2:ℝ) < 1 by norm_num)
    obtain ⟨s,hs,he⟩ := A.lift w π n
    have hx := h s 0
    rw [read,enc_first] at hx
    have hp' := (A.run_prob s π hp).2
    have hle := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hs
    dsimp only at hx
    rw [hp',he] at hx
    linarith

end Machine
end PrivateSampling.Reduction
end
end

/-! ## GeometryRational -/
section
/-!
Rational points in finite real coordinate spaces. Restrict a rationality-preserving
linear map to the vector space over ℚ. Injectivity there gives surjectivity.
-/
noncomputable section
namespace PrivateSampling

def IsR (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace IsR
lemma rat (q : ℚ) : IsR (q : ℝ) := ⟨q,rfl⟩
lemma zero : IsR 0 := ⟨0,by simp⟩
lemma one : IsR 1 := ⟨1,by simp⟩
lemma nat (n : ℕ) : IsR (n : ℝ) := ⟨n,by simp⟩
lemma ofNat (n : ℕ) [n.AtLeastTwo] : IsR (OfNat.ofNat n : ℝ) := ⟨n,by simp only [Rat.cast_natCast]; rfl⟩
lemma int (n : ℤ) : IsR (n : ℝ) := ⟨n,by simp⟩
variable {x y : ℝ}

lemma add (h : IsR x) (k : IsR y) : IsR (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a+b,by simp⟩

lemma neg (h : IsR x) : IsR (-x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨-a,by simp⟩

lemma sub (h : IsR x) (k : IsR y) : IsR (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : IsR x) (k : IsR y) : IsR (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a*b,by simp⟩

lemma inv (h : IsR x) : IsR x⁻¹ := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a⁻¹,by simp⟩

lemma div (h : IsR x) (k : IsR y) : IsR (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

lemma ite {p : Prop} [Decidable p] (h : IsR x) (k : IsR y) : IsR (if p then x else y) := by
  split <;> assumption

lemma sum {I : Type} (s : Finset I) {f : I → ℝ} (h : ∀ i ∈ s, IsR (f i)) :
    IsR (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma sum_all {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, IsR (f i)) :
    IsR (∑ i, f i) := sum _ fun i _ => h i

end IsR

theorem rational_inverse {I : Type} [Fintype I]
    (L : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (hr : ∀ x, (∀ i, IsR (x i)) → ∀ j, IsR (L x j))
    (hi : Function.Injective L) (x : I → ℝ) (hx : ∀ i, IsR (L x i)) :
    ∀ i, IsR (x i) := by
  let cast (b : I → ℚ) : I → ℝ := fun i => (b i : ℝ)
  have hrestrict (b : I → ℚ) (i : I) : ∃ q : ℚ, (q : ℝ) = L (cast b) i :=
    hr _ (fun j => IsR.rat _) i
  choose F hF using hrestrict
  have hadd (a b : I → ℚ) : F (a+b) = F a + F b := by
    have hc : cast (a+b) = cast a + cast b := by ext i; simp [cast]
    ext i
    apply Rat.cast_injective (α := ℝ)
    simp only [Pi.add_apply,Rat.cast_add,hF,hc,map_add]
  have hmul (c : ℚ) (a : I → ℚ) : F (c • a) = c • F a := by
    have hc : cast (c • a) = (c : ℝ) • cast a := by ext i; simp [cast]
    ext i
    apply Rat.cast_injective (α := ℝ)
    simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,hF,hc,map_smul]
  let A : (I → ℚ) →ₗ[ℚ] (I → ℚ) :=
    ⟨⟨F,hadd⟩,fun c a => by simpa using hmul c a⟩
  have hA (b : I → ℚ) : cast (A b) = L (cast b) := funext (hF b)
  have hcast : Function.Injective cast :=
    fun _ _ h => funext fun i => Rat.cast_injective (α := ℝ) (congrFun h i)
  have hinj : Function.Injective A := by
    intro a b hab
    apply hcast
    apply hi
    rw [← hA,← hA,hab]
  unfold IsR at hx
  choose r hr' using hx
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hinj r
  have he : cast a = x := hi (by rw [← hA,ha]; exact funext hr')
  exact fun i => ⟨a i,congrFun he i⟩

end PrivateSampling
end
end

/-! ## GeometryLabels -/
section
/-! One distinct output label for each terminal description. -/
noncomputable section
namespace PrivateSampling.Graph

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)

abbrev Succ (i : I) := {k // k ∈ G.out i}
abbrev Label := Idx m ⊕ (Σ i : I, Σ k : G.Succ i, Fin (m k.val))

def labelA (i : I) (a : Fin (m i)) : G.Label := .inl ⟨i,a⟩
def labelB (i : I) (k : G.Succ i) (a : Fin (m k.val)) : G.Label := .inr ⟨i,k,a⟩

def target : G.Label → Pair (Idx m) I
  | .inl ⟨i,a⟩ => G.A i a
  | .inr ⟨i,k,a⟩ => B i k.val a

@[simp] theorem target_labelA (i : I) (a : Fin (m i)) :
    G.target (G.labelA i a) = G.A i a := rfl

@[simp] theorem target_labelB (i : I) (k : G.Succ i) (a : Fin (m k.val)) :
    G.target (G.labelB i k a) = B i k.val a := rfl

theorem terminal_range : G.terminals = Set.range G.target := by
  ext p
  constructor
  · rintro (⟨i,a,rfl⟩|⟨i,k,hk,a,rfl⟩)
    · exact ⟨G.labelA i a,rfl⟩
    · exact ⟨G.labelB i ⟨k,hk⟩ a,rfl⟩
  · rintro ⟨⟨i,a⟩|⟨i,k,a⟩,rfl⟩
    · exact Or.inl ⟨i,a,rfl⟩
    · exact Or.inr ⟨i,k.val,k.property,a,rfl⟩

theorem terminals_finite : G.terminals.Finite := by
  rw [G.terminal_range]
  exact Set.finite_range _

theorem A_mem (i : I) (a : Fin (m i)) : G.A i a ∈ G.terminals := Or.inl ⟨i,a,rfl⟩

theorem B_mem (i : I) (k : I) (hk : k ∈ G.out i) (a : Fin (m k)) :
    B i k a ∈ G.terminals := Or.inr ⟨i,k,hk,a,rfl⟩

end PrivateSampling.Graph
end
end

/-! ## Flow -/
section
/-! The linear flow identity on every graph, including a source vertex.
A two-sided inverse is needed only for the residual of the continuation map. -/
noncomputable section
namespace PrivateSampling.Graph
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)

def advance (i : I) : Reg m i →ₗ[ℝ] RawX m :=
  (G.c/2) • ∑ k : G.Succ i, (E k.val).comp (G.M i k.val)

def transition : RawX m →ₗ[ℝ] RawX m :=
  ∑ i : I, (G.advance i).comp (block i)

def residual : RawX m →ₗ[ℝ] RawX m := LinearMap.id - G.transition

def payout (z : G.Label) : RawX m →ₗ[ℝ] ℝ :=
  match z with
  | .inl ⟨i,a⟩ => (1-G.C i) • ((LinearMap.proj a).comp (block i))
  | .inr ⟨i,k,a⟩ => (G.c/2) • ((LinearMap.proj a).comp ((G.M i k.val).comp (block i)))

omit [Fintype I] in
lemma read_self (i : I) (b : Reg m i) : (block i) (E i b) = b := by
  ext a; simp [block,E]

omit [Fintype I] in
lemma read_away {i j : I} (h : i ≠ j) (b : Reg m j) : block i (E j b) = 0 := by
  ext a; simp [block,E,h]

lemma reconstruct (x : RawX m) : (∑ i : I, E i (block i x)) = x := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j.1]
  · cases j; simp [E,block]
  · intro i _ hi; simp [E, Ne.symm hi]
  · simp

lemma residual_E (i : I) (b : Reg m i) :
    G.residual (E i b) = E i b - G.advance i b := by
  simp only [residual,transition,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single i]
  · rw [read_self]
  · intro j _ h; rw [read_away h, map_zero]
  · simp

def instant (i : I) (z : G.Label) (b : Reg m i) : ℝ :=
  (∑ a, ((1-G.C i)*b a) * (if G.labelA i a = z then 1 else 0)) +
  ∑ k : G.Succ i, (G.c/2) *
    (∑ a, G.M i k.val b a * (if G.labelB i k a = z then 1 else 0))

lemma payout_E (i : I) (b : Reg m i) (z : G.Label) :
    G.payout z (E i b) = G.instant i z b := by
  rcases z with ⟨j,a⟩|⟨j,k,a⟩
  · by_cases h : j=i
    · subst j; simp [payout,instant,labelA,labelB,read_self]
    · simp [payout,instant,labelA,labelB,read_away h,Ne.symm h]
  · by_cases h : j=i
    · subst j
      simp only [instant,labelA,labelB,Sum.inr.injEq,
        reduceCtorEq,↓reduceIte,mul_zero,Finset.sum_const_zero,zero_add]
      rw [Finset.sum_eq_single k]
      · simp [payout,read_self]
      · intro l _ hl
        have hn (c : Fin (m l.val)) : (⟨i,l,c⟩ : Σ j : I, Σ k : G.Succ j, Fin (m k.val)) ≠
            ⟨i,k,a⟩ := by
          intro he
          cases he
          exact hl rfl
        simp [hn]
      · simp
    · simp [payout,instant,labelA,labelB,read_away h,Ne.symm h]

def prediction (W : RawX m →ₗ[ℝ] RawX m) (i : I) (z : G.Label) :
    Reg m i →ₗ[ℝ] ℝ := (G.payout z).comp (W.comp (E i))

theorem prediction_rec (W : RawX m →ₗ[ℝ] RawX m)
    (hi : ∀ x, W (G.residual x) = x) (i : I) (z : G.Label) (b : Reg m i) :
    G.prediction W i z b =
    (∑ a, ((1-G.C i)*b a) * (if G.labelA i a = z then 1 else 0)) +
    ∑ k : G.Succ i, G.c * ((1/2 : ℝ) * (∑ a, G.M i k.val b a *
      (if G.labelB i k a = z then 1 else 0)) +
      (1/2 : ℝ) * G.prediction W k.val z (G.M i k.val b)) := by
  have hi' := hi (E i b)
  rw [residual_E,map_sub,sub_eq_iff_eq_add] at hi'
  change G.payout z (W (E i b)) = _
  rw [hi', map_add, payout_E, instant, add_assoc]
  apply congrArg (_ + ·)
  simp only [advance,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [prediction,LinearMap.comp_apply,← Finset.mul_sum]
  ring

end PrivateSampling.Graph
end
end

/-! ## GeometryState -/
section
/-!
Legal synchronized states, two intermediate splits, and terminal leaves.
The register on the two intermediate states is already the successor register.
-/
noncomputable section
namespace PrivateSampling.Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} {G : Graph I m}

theorem Reach.trans {i k j : I} {b : Reg m i} {d : Reg m k} {a : Reg m j}
    (p : G.Reach i b k d) (q : G.Reach k d j a) : G.Reach i b j a := by
  induction q with
  | start => exact p
  | step _ e ih => exact ih.step e

theorem Legal.next {i k : I} {b : Reg m i} (h : G.Legal i b) (e : k ∈ G.out i) :
    G.Legal k (G.M i k b) :=
  fun _ _ hr => h ((Reach.start.step e).trans hr)

theorem Legal.simplex {i : I} {b : Reg m i} (h : G.Legal i b) :
    (∀ a, 0 ≤ b a) ∧ ∑ a, b a = 1 := h Reach.start

variable (G : Graph I m)

inductive State
  | sync (i : I) (b : Reg m i) (h : G.Legal i b)
  | afterA (i : I) (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b)
  | afterB (i : I) (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b)
  | stop (z : G.Label)

abbrev Action (_G : Graph I m) := Idx m ⊕ I ⊕ Bool

def point : G.State → Pair (Idx m) I
  | .sync i b _ => S i b
  | .afterA i k b _ => (E k.val b,e i)
  | .afterB i k b _ => (E k.val b,Y i k.val)
  | .stop z => G.target z

def mark : G.State → Option G.Label
  | .stop z => some z
  | _ => none

def act : G.State → G.Action → G.State
  | .sync _ _ _, .inl ⟨j,a⟩ => .stop (G.labelA j a)
  | .sync i b h, .inr (.inl k) =>
    if hk : k ∈ G.out i then .afterA i ⟨k,hk⟩ (G.M i k b) (h.next hk) else .sync i b h
  | .afterA _ k b h, .inr (.inr true) => .sync k.val b h
  | .afterA i k b h, .inr (.inr false) => .afterB i k b h
  | .afterB i k b h, .inl ⟨j,a⟩ =>
    if e : j = k.val then .stop (G.labelB i k (e ▸ a)) else .afterB i k b h
  | s, _ => s

def weight : G.State → G.Action → ℝ
  | .sync i b _, .inl ⟨j,a⟩ => if e : j = i then (1-G.C i)*b (e ▸ a) else 0
  | .sync i _ _, .inr (.inl k) => if k ∈ G.out i then G.c else 0
  | .afterA _ _ _ _, .inr (.inr _) => 1/2
  | .afterB _ k b _, .inl ⟨j,a⟩ => if e : j = k.val then b (e ▸ a) else 0
  | _, _ => 0

lemma avg_sync (i : I) (b : Reg m i) (h : G.Legal i b) (v : G.State → ℝ) :
    ∑ j, G.weight (.sync i b h) j * v (G.act (.sync i b h) j) =
    (∑ a, ((1-G.C i)*b a) * v (.stop (G.labelA i a))) +
    ∑ k : G.Succ i, G.c * v (.afterA i k (G.M i k.val b) (h.next k.property)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hb : (∑ j : Bool, G.weight (.sync i b h) (.inr (.inr j)) *
      v (G.act (.sync i b h) (.inr (.inr j)))) = 0 := by simp [weight]
  rw [hb,add_zero]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [act,weight]
    · intro j _ hj
      simp [weight,hj]
    · simp
  · let q (k : I) := G.weight (.sync i b h) (.inr (.inl k)) *
        v (G.act (.sync i b h) (.inr (.inl k)))
    have hsub : ∑ k, q k = ∑ k ∈ G.out i, q k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp [q,weight,hk]
    rw [hsub, Finset.sum_subtype (G.out i) (p := fun k => k ∈ G.out i) (by simp)]
    apply Finset.sum_congr rfl
    intro k _
    simp [q,weight,act,k.property]

lemma avg_afterA (i : I) (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b)
    (v : G.State → ℝ) :
    ∑ j, G.weight (.afterA i k b h) j * v (G.act (.afterA i k b h) j) =
    (1/2:ℝ) * v (.afterB i k b h) + (1/2:ℝ) * v (.sync k.val b h) := by
  simp [Fintype.sum_sum_type,weight,act,add_comm]

lemma avg_afterB (i : I) (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b)
    (v : G.State → ℝ) :
    ∑ j, G.weight (.afterB i k b h) j * v (G.act (.afterB i k b h) j) =
    ∑ a, b a * v (.stop (G.labelB i k a)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have hb : (∑ j : I ⊕ Bool, G.weight (.afterB i k b h) (.inr j) *
      v (G.act (.afterB i k b h) (.inr j))) = 0 := by simp [weight]
  rw [hb,add_zero,Finset.sum_eq_single k.val]
  · simp [act,weight]
  · intro j _ hj
    simp [weight,hj]
  · simp

end PrivateSampling.Graph
end
end

/-! ## GeometrySplit -/
section
/-! The exact conditional means of the three splits. -/
noncomputable section
namespace PrivateSampling.Graph
variable {I : Type} {m : I → ℕ}

@[simp] lemma f_apply {i : I} (a a' : Fin (m i)) :
    f a a' = if a' = a then 1 else 0 := by
  simp [f,Pi.single_apply]

lemma expand_basis {i : I} (b : Reg m i) : ∑ a, b a • f a = b := by
  ext a
  simp [Finset.sum_apply, mul_ite]

variable [DecidableEq I]

@[simp] lemma e_apply (i j : I) : e i j = if j = i then 1 else 0 := by
  simp [e,Pi.single_apply]

@[simp] lemma block_self (i : I) (b : Reg m i) :
    block i (E i b) = b := by ext a; simp [block,E]

@[simp] lemma block_other {i j : I} (h : j ≠ i) (b : Reg m i) :
    block j (E i b) = 0 := by ext a; simp [block,E,h]

lemma splitE {i : I} (b : Reg m i) (x : Idx m) :
    ∑ a, b a * (E i (f a)) x = E i b x := by
  have hh := congrArg (E (m:=m) i) (expand_basis b)
  rw [map_sum] at hh
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hh x

lemma splitY (i k j : I) : (1/2:ℝ) * Y i k j + (1/2:ℝ) * e k j = e i j := by
  simp only [Y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [Fintype I] (G : Graph I m)

lemma one_sub_C_pos (i : I) : 0 < 1 - G.C i := sub_pos.mpr (G.small i)

lemma sum_out {V : Type} [AddCommMonoid V] (i : I) (f : I → V) :
    ∑ k ∈ G.out i, f k = ∑ k : G.Succ i, f k.val :=
  Finset.sum_subtype (G.out i) (p := fun k => k ∈ G.out i) (by simp) f

lemma mass_out (i : I) : ∑ _k : G.Succ i, G.c = G.C i := by
  rw [← G.sum_out i (fun _ => G.c)]
  simp [C,mul_comm]

lemma first_total (i : I) (b : Reg m i) (hs : ∑ a, b a = 1) :
    (∑ a, (1-G.C i)*b a) + ∑ _k : G.Succ i, G.c = 1 := by
  rw [← Finset.mul_sum,hs,G.mass_out]
  ring

lemma X_apply (i : I) (b : Reg m i) :
    G.X i b = (1-G.C i)⁻¹ •
      (E i b - G.c • ∑ k ∈ G.out i, E k (G.M i k b)) := by
  simp [X,LinearMap.sum_apply]

lemma splitX_vec (i : I) (b : Reg m i) :
    (∑ a, ((1-G.C i)*b a) • (G.X i (f a))) +
      ∑ k : G.Succ i, G.c • E k.val (G.M i k.val b) = E i b := by
  have hs : ∑ a, b a • G.X i (f a) = G.X i b := by
    simp_rw [← map_smul]
    rw [← map_sum,expand_basis]
  simp_rw [mul_smul]
  rw [← Finset.smul_sum,hs,G.X_apply,smul_inv_smul₀ (G.one_sub_C_pos i).ne',
    ← Finset.smul_sum, G.sum_out]
  abel

lemma splitX (i : I) (b : Reg m i) (x : Idx m) :
    (∑ a, ((1-G.C i)*b a) * (G.X i (f a)) x) +
      ∑ k : G.Succ i, G.c * (E k.val (G.M i k.val b)) x = E i b x := by
  simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using congrFun (G.splitX_vec i b) x

end PrivateSampling.Graph
end
end

/-! ## Moment -/
section
/-! The output tensor identity follows from the flow equations even for
signed registers. It holds without the all-words condition. -/
noncomputable section
namespace PrivateSampling.Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
open scoped Classical

def moment (x : Idx m) (y : I) : RawX m →ₗ[ℝ] ℝ :=
  ∑ i : I, (e i y) • ((LinearMap.proj x).comp ((E i).comp (block i)))

lemma moment_E (x : Idx m) (y i : I) (b : Reg m i) :
    moment x y (E i b) = E i b x * e i y := by
  simp only [moment,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ h; simp [read_away h]
  · simp

def response (w : G.Label → ℝ) : RawX m →ₗ[ℝ] ℝ :=
  ∑ z, w z • G.payout z

lemma response_E (w : G.Label → ℝ) (i : I) (b : Reg m i) :
    G.response w (E i b) =
    (∑ a, ((1-G.C i)*b a) * w (G.labelA i a)) +
    ∑ k : G.Succ i, (G.c/2) * ∑ a, G.M i k.val b a * w (G.labelB i k a) := by
  simp only [response,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,payout_E,instant,
    mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite,mul_comm]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    simp [mul_ite,mul_comm,mul_left_comm]

lemma response_moment (x : Idx m) (y i : I) (b : Reg m i) :
    G.response (fun z => (G.target z).1 x * (G.target z).2 y) (E i b) =
      moment x y (G.residual (E i b)) := by
  rw [response_E,residual_E,map_sub,moment_E]
  simp only [target_labelA,target_labelB,A,B,← mul_assoc,← Finset.sum_mul,splitE]
  rw [← G.splitX i b x,add_mul]
  simp only [advance, LinearMap.smul_apply, LinearMap.sum_apply,LinearMap.comp_apply,
    map_smul,map_sum,smul_eq_mul,moment_E]
  rw [add_sub_assoc,add_left_cancel_iff, Finset.sum_mul, Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Y, Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem normalize_tensor (h : RawX m) (i : I) (b : Reg m i) (hf : G.residual h = E i b)
    (x : Idx m) (y : I) :
    (∑ z, (G.payout z h * (G.target z).1 x) * (G.target z).2 y) = E i b x * e i y := by
  let w := fun z => (G.target z).1 x * (G.target z).2 y
  calc
    _ = G.response w h := by
      simp only [response,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,w]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = moment x y (G.residual h) := by
      rw [← reconstruct h,map_sum,map_sum,map_sum]
      exact Finset.sum_congr rfl fun j _ => G.response_moment x y j _
    _ = _ := by rw [hf,moment_E]

lemma sum_E (i : I) (b : Reg m i) : ∑ x, E i b x = ∑ a, b a := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [E]
  · intro j _ h; simp [E,h]
  · simp

lemma sum_X (i : I) (b : Reg m i) : ∑ x, G.X i b x = ∑ a, b a := by
  simp only [G.X_apply, Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.sum_apply,
    ← Finset.mul_sum,Finset.sum_sub_distrib,sum_E]
  rw [Finset.sum_comm]
  simp_rw [sum_E]
  have hh : ∀ k ∈ G.out i, ∑ a, G.M i k b a = ∑ a, b a := fun k hk => G.preserve hk b
  have he : (∑ k ∈ G.out i, ∑ a, G.M i k b a) = (G.out i).card * (∑ a, b a) := by
    rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul]
  rw [he,← mul_assoc,← C,← one_sub_mul,inv_mul_cancel_left₀ (G.one_sub_C_pos i).ne']

theorem sum_target_x (z : G.Label) : ∑ x, (G.target z).1 x = 1 := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩ <;> simp [target,A,B,sum_X,sum_E]

theorem sum_target_y (z : G.Label) : ∑ y, (G.target z).2 y = 1 := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩ <;>
    norm_num [target,A,B,Y,Finset.sum_sub_distrib]

theorem normalize_mass (h : RawX m) (i : I) (b : Reg m i) (hf : G.residual h = E i b)
    (hb : ∑ a, b a = 1) : ∑ z, G.payout z h = 1 := by
  have hs (x : Idx m) : ∑ z, G.payout z h * (G.target z).1 x = E i b x := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun y _ => G.normalize_tensor h i b hf x y)
    rw [Finset.sum_comm] at he
    simpa only [← Finset.mul_sum,sum_target_y,show ∑ y, e i y = 1 by simp,mul_one] using he
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hs x)
  rw [Finset.sum_comm] at he
  simpa only [← Finset.mul_sum,sum_target_x,sum_E,hb,mul_one] using he

end PrivateSampling.Graph
end
end

/-! ## Network -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

abbrev Level := Fin 3
abbrev Node := Level × Letter
abbrev Vertex := Option Node
abbrev size : Vertex → ℕ
  | none => 1
  | some _ => 8
abbrev first : Node := (0,0)
abbrev src : Vertex := none
abbrev seed : Reg size src := fun _ => 1
def links : Vertex → Finset Vertex
  | none => {some first}
  | some v => Finset.univ.image (fun j => some (v.1+1,j))

@[simp] theorem link_src (v : Vertex) : v ∈ links src ↔ v = some first := by simp [links]
@[simp] theorem link_core (v w : Node) :
    some w ∈ links (some v) ↔ w.1 = v.1+1 := by simp [links,Prod.ext_iff,eq_comm]
@[simp] theorem no_in (i : Vertex) : src ∉ links i := by cases i <;> simp [links]
@[simp] theorem links_card (v : Node) : (links (some v)).card = 7 := by
  unfold links
  rw [Finset.card_image_of_injective _ (by intro i j h; simpa using h)]
  simp [Letter]

/-- Fixed rational edge probability, common to all starting laws. -/
class Speed where
  c : ℝ
  pos : 0 < c
  small : c ≤ 1/56
  rat : IsR c

abbrev standard : Speed := ⟨1/56,by norm_num,le_rfl, IsR.one.div (IsR.ofNat 56)⟩

/- An instance fixes a common rational edge weight for the whole family. -/
set_option linter.concreteInstances false
variable [Speed]
def τ : ℝ := Speed.c / 2
theorem tau_pos : 0 < τ := half_pos Speed.pos
theorem tau_le : τ ≤ 1/112 := by unfold τ; linarith [Speed.small]
theorem tau_rat : IsR τ := Speed.rat.div (IsR.ofNat 2)
theorem tau_one : τ ≤ 1 := by linarith [tau_le]
theorem tau_four : τ^4/448 ≤ 1 := by
  have h := pow_le_one₀ tau_pos.le tau_one (n:=4)
  linarith

namespace Machine
variable (A : Machine)
def edge (π : Dist) : (i k : Vertex) → Reg size i →ₗ[ℝ] Reg size k
  | none, some _ => (LinearMap.proj (0 : Fin 1)).smulRight (encoding (π,1))
  | some _, some v => A.M v.2
  | _, none => 0

omit [Speed] in
theorem edge_sum {π : Dist} (hπ : Prob π) {i k : Vertex}
    (h : k ∈ links i) (b : Reg size i) : ∑ a, A.edge π i k b a = ∑ a, b a := by
  cases k with
  | none => exact absurd h (no_in _)
  | some v =>
    cases i with
    | none =>
      change ∑ a, (b 0 • encoding (π,1)) a = ∑ a : Fin 1, b a
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,enc_sum,hπ.2,mul_one,Fin.sum_univ_one]
    | some u => exact A.M_sum _ _

def network (π : Dist) (hπ : Prob π) : Graph Vertex size where
  out := links
  M := A.edge π
  c := Speed.c
  pos := Speed.pos
  small i := by cases i with
    | none => norm_num [links]; linarith [Speed.small]
    | some v => rw [links_card]; norm_num; linarith [Speed.small]
  loopless i := by
    cases i with
    | none => exact no_in _
    | some v => simp
  norev := by
    rintro (_|⟨i,u⟩) (_|⟨k,v⟩) <;> simp [links]
    revert k; revert i; decide
  siblings := by
    rintro (_|⟨i,u⟩) (_|⟨j,v⟩) (_|⟨k,w⟩) <;> simp [links,first]
    · rintro rfl rfl rfl rfl; decide
    · revert k; revert j; revert i; decide
  preserve := A.edge_sum hπ

variable {π : Dist} (hπ : Prob π)

theorem small_C (i : Vertex) : (A.network π hπ).C i ≤ 3/8 := by
  change Speed.c * (links i).card ≤ 3/8
  cases i with
  | none => norm_num [links]; linarith [Speed.small]
  | some v => rw [links_card]; norm_num; linarith [Speed.small]

lemma core_step (v : Node) (j : Letter) :
    some (v.1+1,j) ∈ (A.network π hπ).out (some v) := (link_core _ _).mpr rfl

lemma reachable (s : List Letter) :
    ∃ v : Node, (A.network π hπ).Reach src seed (some v) (A.read s π) := by
  induction s with
  | nil =>
    refine ⟨first,?_⟩
    have h := Reach.step (G:=A.network π hπ) (Reach.start (i:=src) (b:=seed))
      (show some first ∈ (A.network π hπ).out src by exact (link_src _).mpr rfl)
    have he : (A.network π hπ).M src (some first) seed = A.read [] π := by
      change (1:ℝ) • encoding (π,1) = _
      simp [read,run]
    rwa [he] at h
  | cons j s ih =>
    obtain ⟨v,hv⟩ := ih
    rw [read_cons]
    refine ⟨(v.1+1,j),?_⟩
    exact Reach.step hv (A.core_step hπ v j)

def during : (i : Vertex) → Reg size i → Prop
  | none,b => b = seed
  | some _,b => ∃ s, b = A.read s π

lemma path {i : Vertex} {b : Reg size i} (h : (A.network π hπ).Reach src seed i b) :
    A.during (π:=π) i b := by
  induction h with
  | start => exact rfl
  | @step j u k _ h ih =>
    cases k with
    | none => exact absurd h (no_in _)
    | some v =>
      cases j with
      | none =>
        change u = seed at ih
        subst u
        refine ⟨[],?_⟩
        change (1:ℝ) • encoding (π,1) = _
        simp [read,run]
      | some w =>
        obtain ⟨s,rfl⟩ := ih
        exact ⟨v.2::s,(A.read_cons _ _ _).symm⟩

theorem path_iff : (A.network π hπ).Legal src seed ↔ A.Safe π := by
  rw [A.clock π hπ]
  constructor
  · intro h s
    obtain ⟨v,hv⟩ := A.reachable hπ s
    exact (h hv).1
  · intro h i b hb
    have hw := A.path hπ hb
    cases i with
    | none =>
      change b = seed at hw
      subst b
      simp [seed,size]
    | some v =>
      obtain ⟨s,rfl⟩ := hw
      refine ⟨h s,?_⟩
      exact (enc_sum _).trans (A.run_prob s π hπ).2

end Machine
end PrivateSampling.Reduction
end
end

/-! ## Balance -/
section
noncomputable section
namespace PrivateSampling.Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)

lemma transition_block (h : RawX m) (k : I) : block k (G.transition h) =
    (G.c/2) • ∑ i, if k ∈ G.out i then G.M i k (block i h) else 0 := by
  simp only [transition,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [advance,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    map_smul,map_sum]
  congr 1
  rw [← Finset.sum_subtype (G.out i) (p:=fun l => l ∈ G.out i) (by simp)
    (fun l => block k (E l (G.M i l (block i h))))]
  by_cases hk : k ∈ G.out i
  · rw [ite_eq_left hk,Finset.sum_eq_single_of_mem k hk,read_self]
    exact fun j _ hj => read_away (Ne.symm hj) _
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj => read_away (by rintro rfl; contradiction) _

end PrivateSampling.Graph

namespace PrivateSampling.Reduction
open PrivateSampling.Graph
abbrev Tot := RawX size
abbrev Core := Node → Memory
def dec (h : Tot) (v : Node) := encoding.symm (block (some v) h)
def flag (v : Node) : ℝ := if v = first then 1 else 0

set_option linter.concreteInstances false
variable [Speed]

namespace Machine
variable (A : Machine)
def coreFlow (π : Dist) (r : ℝ) (u : Core) :=
  ∀ v : Node, u v = τ • (flag v • (r • (π,(1:ℝ))) +
      ∑ j : Letter, A.tick v.2 (u (v.1-1,j)))

variable {π : Dist} (hp : Prob π)
lemma tau : (A.network π hp).c / 2 = τ := rfl

lemma source (h : Tot) : block src ((A.network π hp).residual h) = block src h := by
  simp only [Graph.residual,LinearMap.sub_apply,LinearMap.id_apply,map_sub,transition_block]
  simp [show ∀ i, src ∉ (A.network π hp).out i from no_in]

lemma incoming (h : Tot) (v : Node) :
    block (some v) ((A.network π hp).transition h) =
    τ • (flag v • (block src h 0 • encoding (π,1)) +
      ∑ j : Letter, A.M v.2 (block (some (v.1-1,j)) h)) := by
  rw [transition_block,A.tau hp,Fintype.sum_option,Fintype.sum_prod_type]
  congr 1
  apply congrArg₂ (· + ·)
  · change (if some v ∈ links src then _ else _) = _
    by_cases he : v=first
    · rw [ite_eq_left ((link_src _).mpr (congrArg some he)),flag,ite_eq_left he,one_smul]
      rfl
    · rw [ite_eq_right (by simpa using he),flag,ite_eq_right he,zero_smul]
  · rw [Finset.sum_eq_single (v.1-1)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [ite_eq_left (show some v ∈ (A.network π hp).out (some (v.1-1,j)) from
        (link_core _ _).mpr (sub_add_cancel _ _).symm)]
      rfl
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (show some v ∉ (A.network π hp).out (some (l,j)) from
        fun hh => hl (eq_sub_iff_add_eq.mpr ((link_core _ _).mp hh).symm))]
    · simp

lemma flow_to_core (h : Tot) (b : Reg size src)
    (hh : (A.network π hp).residual h = E src b) :
    A.coreFlow π (b 0) (dec h) := by
  have hs : block src h = b := by rw [← A.source hp,hh,read_self]
  intro v
  have he := congrArg (block (some v)) hh
  rw [Graph.residual,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
    read_away (by simp : some v ≠ src),sub_eq_zero,A.incoming hp,hs] at he
  unfold dec
  conv_lhs => rw [he]
  simp only [map_smul,map_add,encoding.symm_apply_apply,map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [decode_M]
  simp [tick,div_eq_mul_inv,mul_comm]

end Machine
end PrivateSampling.Reduction
end
end

/-! ## RealData -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

lemma enc_rat (p : Dist) (h : ℝ) (hp : ∀ i, IsR (p i)) (hh : IsR h) (a : Fin 8) :
    IsR (encoding (p,h) a) := by
  have hw : IsR (wt p) := IsR.sum_all hp
  change IsR (send (p,h) a)
  fin_cases a <;> simp [send] <;>
    repeat' first | exact hw | exact hh | exact hp _ | exact IsR.ofNat _
                  | apply IsR.div | apply IsR.mul | apply IsR.sub | apply IsR.add

lemma dec_rat (b : Signed) (hb : ∀ a, IsR (b a)) :
    (∀ i, IsR ((encoding.symm b).1 i)) ∧ IsR (encoding.symm b).2 := by
  have hw := IsR.sum_all hb
  change (∀ i, IsR ((undo b).1 i)) ∧ IsR (undo b).2
  constructor
  · intro i
    fin_cases i <;> simp [undo] <;>
      repeat' first | exact hw | exact hb _ | exact IsR.ofNat _
                    | apply IsR.div | apply IsR.mul | apply IsR.sub | apply IsR.add
  · exact ((IsR.ofNat 32).mul (hb 6)).sub hw

namespace Machine
variable (A : Machine)

lemma act_rat (j : Letter) (p : Dist) (hp : ∀ i, IsR (p i)) : ∀ i, IsR (A.act j p i) := by
  cases j using Fin.cases with
  | zero => exact hp
  | succ j => exact A.rat j p hp

lemma edge_rat (π : Dist) (hπ : ∀ i, IsR (π i)) (i k : Vertex)
    (b : Reg size i) (hb : ∀ a, IsR (b a)) (a : Fin (size k)) : IsR (A.edge π i k b a) := by
  cases k with
  | none => cases i <;> exact IsR.zero
  | some v =>
    cases i with
    | none => exact (hb 0).mul (enc_rat π 1 hπ IsR.one a)
    | some u =>
      obtain ⟨hd,hh⟩ := dec_rat b hb
      change IsR (A.M v.2 b a)
      rw [← encoding.apply_symm_apply b, M_send]
      exact enc_rat _ _ (A.act_rat _ _ hd) (hh.div (IsR.ofNat 2)) _

set_option linter.concreteInstances false
variable [Speed]

lemma residual_rat (π : Dist) (hp : Prob π) (hπ : ∀ i, IsR (π i))
    (x : Tot) (hx : ∀ i, IsR (x i)) (j : Idx size) :
    IsR ((A.network π hp).residual x j) := by
  rcases j with ⟨k,a⟩
  change IsR (x ⟨k,a⟩ - block k ((A.network π hp).transition x) a)
  rw [transition_block,A.tau hp,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  refine (hx _).sub ((tau_rat).mul (IsR.sum_all ?_))
  intro i
  split
  · exact A.edge_rat π hπ i k (block i x) (fun _ => hx _) a
  · exact IsR.zero

end Machine
end PrivateSampling.Reduction
end
end

/-! ## OpJensen -/
section
/-!
Jensen with missing mass. A fixed test is shifted down so it is nonpositive
on the two probability simplices. The contribution of an omitted branch can
then be dropped, even when the message alphabet is countable.
-/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y K : Type} [Fintype X]
def wt (a : X → ℝ) := ∑ x, a x

def post (u a : X → ℝ) : X → ℝ :=
  if wt a = 0 then u else fun x => a x / wt a

theorem wt_nn {a : X → ℝ} (h : ∀ x, 0 ≤ a x) : 0 ≤ wt a :=
  sum_nonneg fun x _ => h x

theorem wt_add (a b : X → ℝ) : wt (a+b) = wt a + wt b := by
  simp [wt, sum_add_distrib]

theorem wt_mul_post (u : X → ℝ) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (x : X) :
    wt a * post u a x = a x := by
  by_cases hz : wt a = 0
  · have hle : a x ≤ wt a := single_le_sum (fun i _ => ha i) (mem_univ x)
    rw [hz, zero_mul]
    exact le_antisymm (ha x) (hle.trans hz.le)
  · simp [post, hz, mul_div_cancel₀ _ hz]

theorem post_prob {u a : X → ℝ} (hu : IsProb u) (ha : ∀ x, 0 ≤ a x) :
    IsProb (post u a) := by
  by_cases hz : wt a = 0
  · simpa [post,hz] using hu
  · refine ⟨fun x => ?_, ?_⟩
    · simpa [post, hz] using div_nonneg (ha x) (wt_nn ha)
    · simp only [post, hz, ite_false, ← sum_div]
      exact div_self hz

theorem post_self {u : X → ℝ} (hu : IsProb u) : post u u = u := by
  simp [post,wt,hu.total]

theorem weighted_subadd {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (u : X → ℝ) (f : (X → ℝ) → ℝ) (hc : ConvexOn ℝ Set.univ f) :
    wt (a+b) * f (post u (a+b)) ≤ wt a * f (post u a) + wt b * f (post u b) := by
  have h₁ := wt_nn ha
  have h₂ := wt_nn hb
  have hn := wt_add a b
  by_cases h : wt (a+b) = 0
  · have az : wt a = 0 := by linarith
    have bz : wt b = 0 := by linarith
    rw [h, az, bz, zero_mul, zero_mul, zero_mul, add_zero]
  have hp : 0 < wt (a+b) := lt_of_le_of_ne (by linarith) (Ne.symm h)
  have hj := hc.2 (Set.mem_univ (post u a)) (Set.mem_univ (post u b))
    (div_nonneg h₁ hp.le) (div_nonneg h₂ hp.le)
    (by rw [← add_div, ← hn, div_self h])
  have he : (wt a / wt (a+b)) • post u a + (wt b / wt (a+b)) • post u b = post u (a+b) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ h
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h, ← mul_assoc, mul_div_cancel₀ _ h,
      wt_mul_post u ha, wt_mul_post u hb,
      wt_mul_post (a:=a+b) u (fun j => add_nonneg (ha j) (hb j))]
    rfl
  rw [he, smul_eq_mul, smul_eq_mul] at hj
  have hf := mul_le_mul_of_nonneg_left hj hp.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h, ← mul_assoc, mul_div_cancel₀ _ h] at hf
  exact hf

theorem weighted_split {u a : X → ℝ} (hu : IsProb u)
    (F : Finset K) (d : K → X → ℝ) (hd : ∀ k x, 0 ≤ d k x)
    (hle : ∀ x, ∑ k ∈ F, d k x ≤ a x)
    (f : (X → ℝ) → ℝ) (hc : ConvexOn ℝ Set.univ f)
    (hn : ∀ x, IsProb x → f x ≤ 0) :
    wt a * f (post u a) ≤ ∑ k ∈ F, wt (d k) * f (post u (d k)) := by
  classical
  have app (s : Finset K) (x : X) : (∑ k ∈ s, d k) x = ∑ k ∈ s, d k x := by
    simp
  have nn (s : Finset K) : ∀ x, 0 ≤ (∑ k ∈ s, d k) x := by
    intro x
    rw [app]
    exact sum_nonneg fun k _ => hd k x
  have hfin (s : Finset K) : wt (∑ k ∈ s, d k) * f (post u (∑ k ∈ s, d k)) ≤
      ∑ k ∈ s, wt (d k) * f (post u (d k)) := by
    induction s using Finset.induction_on with
    | empty => simp [wt]
    | @insert k s hk ih =>
      rw [sum_insert hk, sum_insert hk]
      exact (weighted_subadd (hd k) (nn s) u f hc).trans (add_le_add le_rfl ih)
  let r := a - ∑ k ∈ F, d k
  have hr : ∀ x, 0 ≤ r x := by
    intro x
    simp only [r, Pi.sub_apply, app]
    exact sub_nonneg.mpr (hle x)
  have hh := weighted_subadd hr (nn F) u f hc
  rw [show r + ∑ k ∈ F, d k = a from sub_add_cancel _ _] at hh
  exact hh.trans ((add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos (wt_nn hr) (hn _ (post_prob hu hr)))).trans (hfin F))

variable [Fintype Y]

def val (u : X → ℝ) (v : Y → ℝ) (g : Pair X Y → ℝ) (a : X → ℝ) (b : Y → ℝ) : ℝ :=
  wt a * wt b * g (post u a, post v b)

variable {u : X → ℝ} {v : Y → ℝ} {g : Pair X Y → ℝ}

theorem val_left (hu : IsProb u) (hv : IsProb v) (hg : SepConv g)
    (hs : ∀ p q, IsProb p → IsProb q → g (p,q) ≤ 0)
    (a : X → ℝ) {b : Y → ℝ} (hb : ∀ i, 0 ≤ b i) (F : Finset K)
    (d : K → X → ℝ) (hd : ∀ k x, 0 ≤ d k x) (hle : ∀ x, ∑ k ∈ F, d k x ≤ a x) :
    val u v g a b ≤ ∑ k ∈ F, val u v g (d k) b := by
  have h := weighted_split hu F d hd hle (fun p => g (p, post v b))
    (hg.left _) (fun p hp => hs p _ hp (post_prob hv hb))
  have h' := mul_le_mul_of_nonneg_right h (wt_nn hb)
  rw [sum_mul] at h'
  simpa only [val, mul_right_comm _ (wt b), mul_assoc, mul_comm, mul_left_comm] using h'

theorem val_right (hu : IsProb u) (hv : IsProb v) (hg : SepConv g)
    (hs : ∀ p q, IsProb p → IsProb q → g (p,q) ≤ 0)
    {a : X → ℝ} (ha : ∀ i, 0 ≤ a i) (b : Y → ℝ) (F : Finset K)
    (d : K → Y → ℝ) (hd : ∀ k y, 0 ≤ d k y) (hle : ∀ y, ∑ k ∈ F, d k y ≤ b y) :
    val u v g a b ≤ ∑ k ∈ F, val u v g a (d k) := by
  have h := weighted_split hv F d hd hle (fun q => g (post u a, q))
    (hg.right _) (fun q hq => hs _ q (post_prob hu ha) hq)
  have h' := mul_le_mul_of_nonneg_left h (wt_nn ha)
  rw [mul_sum] at h'
  simpa only [val, mul_assoc] using h'

end PrivateSampling
end
end

/-! ## OpProgress -/
section
/-! The posterior martingale bound for arbitrary finite truncations. -/
noncomputable section
namespace PrivateSampling.Protocol
open Finset

variable {X Y Z K : Type} [Fintype Z] (P : Protocol X Y Z K)

def ax (u : X → ℝ) (t : List K) : X → ℝ := fun x => u x * P.a t x
def byy (v : Y → ℝ) (t : List K) : Y → ℝ := fun y => v y * P.b t y
def reported (u : X → ℝ) (t : List K) (z : Z) : X → ℝ :=
  fun x => P.ax u t x * P.oa t x z

variable {u : X → ℝ} {v : Y → ℝ}

theorem ax_nn [Fintype X] (hu : IsProb u) (t : List K) (x : X) : 0 ≤ P.ax u t x :=
  mul_nonneg (hu.nn x) (P.nnA _ _)

theorem byy_nn [Fintype Y] (hv : IsProb v) (t : List K) (y : Y) : 0 ≤ P.byy v t y :=
  mul_nonneg (hv.nn y) (P.nnB _ _)

theorem reported_nn [Fintype X] (hu : IsProb u) (t : List K) (z : Z) (x : X) :
    0 ≤ P.reported u t z x :=
  mul_nonneg (P.ax_nn hu _ _) ((P.outA _ _).nn _)

theorem reported_product (x : X) (y : Y) (t : List K) (z : Z) :
    P.reported u t z x * P.byy v t y = (u x * v y) * P.report x y t z := by
  unfold reported ax byy report reach
  ring

variable [Fintype X] [Fintype Y] {g : Pair X Y → ℝ}

theorem step_val (hu : IsProb u) (hv : IsProb v) (hg : SepConv g)
    (hs : ∀ p q, IsProb p → IsProb q → g (p,q) ≤ 0)
    (F : Finset K) (t : List K) (ht : P.stop t = false) :
    val u v g (P.ax u t) (P.byy v t) ≤
      ∑ k ∈ F, val u v g (P.ax u (k::t)) (P.byy v (k::t)) := by
  rcases P.step t ht with ⟨h,q⟩ | ⟨h,q⟩
  · have e (k : K) : P.byy v (k::t) = P.byy v t := by ext y; simp only [byy,q]
    simp only [e]
    refine val_left hu hv hg hs _ (P.byy_nn hv t) F (fun k => P.ax u (k::t))
      (fun k => P.ax_nn hu (k::t)) ?_
    intro x
    unfold ax
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_hasSum F (fun k _ => P.nnA (k::t) x) (h x)) (hu.nn x)
  · have e (k : K) : P.ax u (k::t) = P.ax u t := by ext x; simp only [ax,q]
    simp only [e]
    refine val_right hu hv hg hs (P.ax_nn hu t) _ F (fun k => P.byy v (k::t))
      (fun k => P.byy_nn hv (k::t)) ?_
    intro y
    unfold byy
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_hasSum F (fun k _ => P.nnB (k::t) y) (h y)) (hv.nn y)

theorem report_val (hu : IsProb u) (hv : IsProb v) (hg : SepConv g)
    (hs : ∀ p q, IsProb p → IsProb q → g (p,q) ≤ 0) (t : List K) :
    val u v g (P.ax u t) (P.byy v t) ≤
      ∑ z, val u v g (P.reported u t z) (P.byy v t) := by
  refine val_left hu hv hg hs _ (P.byy_nn hv t) univ (P.reported u t)
    (P.reported_nn hu t) ?_
  intro x
  simp only [reported, ← mul_sum, (P.outA t x).total, mul_one, le_refl]

variable [DecidableEq K]

theorem cut_val (hu : IsProb u) (hv : IsProb v) (hg : SepConv g)
    (hs : ∀ p q, IsProb p → IsProb q → g (p,q) ≤ 0)
    (F : Finset K) (n : ℕ) (t : List K) :
    val u v g (P.ax u t) (P.byy v t) ≤
      ∑ s ∈ P.cut F n t, ∑ z, val u v g (P.reported u s z) (P.byy v s) := by
  induction n generalizing t with
  | zero =>
    cases h : P.stop t with
    | false =>
      simp only [cut, h, Bool.false_eq_true, ite_false, sum_empty]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (wt_nn (P.ax_nn hu t)) (wt_nn (P.byy_nn hv t)))
        (hs _ _ (post_prob hu (P.ax_nn hu t)) (post_prob hv (P.byy_nn hv t)))
    | true =>
      rw [P.cut_stop F _ h, sum_singleton]
      exact P.report_val hu hv hg hs t
  | succ n ih =>
    cases h : P.stop t with
    | true =>
      rw [P.cut_stop F _ h, sum_singleton]
      exact P.report_val hu hv hg hs t
    | false =>
      rw [P.cut_succ F n h]
      exact (P.step_val hu hv hg hs F t h).trans (sum_le_sum fun k _ => ih (k::t))

theorem root_val (hu : IsProb u) (hv : IsProb v) (hg : SepConv g)
    (hs : ∀ p q, IsProb p → IsProb q → g (p,q) ≤ 0)
    (F : Finset K) (n : ℕ) :
    g (u,v) ≤ ∑ z, ∑ t : ↥(P.cut F n []),
        val u v g (P.reported u t.val z) (P.byy v t.val) := by
  have hh := P.cut_val hu hv hg hs F n []
  have ha : P.ax u [] = u := by ext x; simp [ax,P.rootA]
  have hb : P.byy v [] = v := by ext y; simp [byy,P.rootB]
  rw [ha,hb,← sum_attach, sum_comm] at hh
  have ht : val u v g u v = g (u,v) := by
    simp only [val,post_self hu,post_self hv,wt,hu.total,hv.total,one_mul]
  rw [ht] at hh
  exact hh

end PrivateSampling.Protocol
end
end

/-! ## Posterior -/
section
/-!
Finite probability estimates for marked posterior trees.
All distances below use the ℓ¹ normalization.
-/
namespace PrivateSampling

open Finset

variable {Z T I : Type} [Fintype Z] [Fintype T] [Fintype I]

/-- A triangle inequality for finite arrays. -/
private theorem array_triangle (P Q R : Z → T → ℝ) :
    ∑ z, ∑ t, |P z t - R z t| ≤
      (∑ z, ∑ t, |P z t - Q z t|) + ∑ z, ∑ t, |Q z t - R z t| := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun t _ => abs_sub_le _ _ _

/-- At a fixed Alice input, compare an arbitrary Bob input and a reference input.
The matrices P, P₀ are real joint transcript and Alice output laws.
The weighted simulator arrays have form g z * U z t or g₀ z * W z t.
The conclusion lets the target law use the same reference simulator W. -/
theorem common_transcript
    (P P₀ U W : Z → T → ℝ) (g g₀ : Z → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hg : ∀ z, 0 ≤ g z) (hg₀ : ∀ z, γ ≤ g₀ z)
    (hprob : ∑ z, g z = 1)
    (a : ∑ z, ∑ t, |P z t - g z * U z t| ≤ 2 * ε)
    (a₀ : ∑ z, ∑ t, |g₀ z * U z t - P₀ z t| ≤ 2 * ε)
    (b₀ : ∑ z, ∑ t, |P₀ z t - g₀ z * W z t| ≤ 2 * ε) :
    ∑ z, ∑ t, |P z t - g z * W z t| ≤ 2 * ε + 4 * ε / γ := by
  have h0 := (array_triangle (fun z t => g₀ z * U z t) P₀
    (fun z t => g₀ z * W z t)).trans (add_le_add a₀ b₀)
  have localBound (z : Z) : ∑ t, |U z t - W z t| ≤ 4 * ε / γ := by
    have hz : (∑ t, |g₀ z * U z t - g₀ z * W z t|) ≤ 2 * ε + 2 * ε :=
      le_trans (single_le_sum (f := fun i => ∑ t, |g₀ i * U i t - g₀ i * W i t|)
        (fun i _ => by positivity) (mem_univ z)) h0
    have hpos : 0 ≤ g₀ z := hγ.le.trans (hg₀ z)
    simp only [← mul_sub, abs_mul, abs_of_nonneg hpos, ← mul_sum] at hz
    apply (le_div_iff₀' hγ).2
    exact (mul_le_mul_of_nonneg_right (hg₀ z) (by positivity)).trans (by linarith)
  refine (array_triangle P (fun z t => g z * U z t)
    (fun z t => g z * W z t)).trans (add_le_add a ?_)
  calc
    _ ≤ ∑ z, g z * (4 * ε / γ) := by
      refine sum_le_sum fun z _ => ?_
      simp only [← mul_sub, abs_mul, abs_of_nonneg (hg z), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (localBound z) (hg z)
    _ = _ := by rw [← sum_mul, hprob, one_mul]

/-- No division by the real transcript mass, even for zero-probability leaves. -/
theorem leaf_bound (p r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = 1) (q : ℝ) :
    |(∑ i, p i) - q| + (∑ i, |p i - (∑ j, p j) * r i|) ≤
      3 * ∑ i, |p i - q * r i| := by
  have hl : |(∑ i, p i) - q| ≤ ∑ i, |p i - q * r i| := by
    simpa only [sum_sub_distrib, ← mul_sum, hs, mul_one] using
      (abs_sum_le_sum_abs (fun i => p i - q * r i) univ)
  have ht : (∑ i, |p i - (∑ j, p j) * r i|) ≤
      (∑ i, |p i - q * r i|) + |(∑ j, p j) - q| := by
    calc
      _ ≤ ∑ i, (|p i - q * r i| + |q * r i - (∑ j, p j) * r i|) :=
        sum_le_sum fun i _ => abs_sub_le _ _ _
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        simp only [← sub_mul, abs_mul, abs_of_nonneg (hr _), ← mul_sum, hs, mul_one]
        exact abs_sub_comm _ _
  linarith

/-- Joint ℓ¹ distance controls both the mark masses and the weighted posterior
error. The leaf index is a pair consisting of a label z and transcript t. -/
theorem posterior_bound (P : Z → T → I → ℝ) (r : Z → I → ℝ) (q : Z → T → ℝ)
    (hr : ∀ z i, 0 ≤ r z i) (hs : ∀ z, ∑ i, r z i = 1) :
    (∑ z, |(∑ t, ∑ i, P z t i) - ∑ t, q z t|) +
      (∑ z, ∑ t, ∑ i, |P z t i - (∑ j, P z t j) * r z i|) ≤
    3 * ∑ z, ∑ t, ∑ i, |P z t i - q z t * r z i| := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine (add_le_add_left (abs_sum_le_sum_abs (fun t => (∑ i, P z t i) - q z t) univ) _).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun t _ => leaf_bound (P z t) (r z) (hr z) (hs z) (q z t)

/-- The finite posterior discrepancy estimate for the two projected simulation
comparisons. The index i is a pair of inputs. For each such pair, the reference
comparison (a₀, b₀) uses the same Alice input and the fixed reference Bob input.
The identity hfactor is the Bayes factorization of the ideal joint law. -/
theorem discrepancy_bound
    (α : I → ℝ) (g g₀ : I → Z → ℝ) (P P₀ U : I → Z → T → ℝ) (W : Z → T → ℝ)
    (q : Z → T → ℝ) (r : Z → I → ℝ) (γ ε : ℝ)
    (hp : ∀ i, 0 ≤ α i) (hone : ∑ i, α i = 1)
    (hg : ∀ i z, 0 ≤ g i z) (hprob : ∀ i, ∑ z, g i z = 1)
    (hγ : 0 < γ) (hg₀ : ∀ i z, γ ≤ g₀ i z)
    (hr : ∀ z i, 0 ≤ r z i) (hs : ∀ z, ∑ i, r z i = 1)
    (hfactor : ∀ z t i, q z t * r z i = α i * (g i z * W z t))
    (a : ∀ i, ∑ z, ∑ t, |P i z t - g i z * U i z t| ≤ 2 * ε)
    (a₀ : ∀ i, ∑ z, ∑ t, |g₀ i z * U i z t - P₀ i z t| ≤ 2 * ε)
    (b₀ : ∀ i, ∑ z, ∑ t, |P₀ i z t - g₀ i z * W z t| ≤ 2 * ε) :
    (∑ z, |(∑ t, ∑ i, α i * P i z t) - ∑ t, q z t|) +
    (∑ z, ∑ t, ∑ i, |α i * P i z t - (∑ j, α j * P j z t) * r z i|) ≤
      6 * (1 + 2 / γ) * ε := by
  have actual (i : I) : ∑ z, ∑ t, |α i * P i z t - q z t * r z i| ≤
      α i * (2 * ε + 4 * ε / γ) := by
    simp only [hfactor, ← mul_sub, abs_mul, abs_of_nonneg (hp i), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (common_transcript (P i) (P₀ i) (U i) W
      (g i) (g₀ i) γ ε hγ (hg i) (hg₀ i) (hprob i) (a i) (a₀ i) (b₀ i)) (hp i)
  refine (posterior_bound (fun z t i => α i * P i z t) r q hr hs).trans ?_
  have swap (f : Z → T → I → ℝ) :
      (∑ z, ∑ t, ∑ i, f z t i) = ∑ i, ∑ z, ∑ t, f z t i := by
    rw [sum_comm (f := fun i z => ∑ t, f z t i)]
    exact sum_congr rfl (fun z _ => sum_comm)
  rw [swap]
  have havg := sum_le_sum (s := univ) fun i _ => actual i
  rw [← sum_mul, hone, one_mul] at havg
  apply (mul_le_mul_of_nonneg_left havg (show (0 : ℝ) ≤ 3 by norm_num)).trans
  exact le_of_eq (by ring)

/-- Converse finite estimate. W is the prior transcript law given each mark.
The identity hleaf remains valid for any choice of W on absent marks. -/
theorem simulation_bound (P : Z → T → I → ℝ) (r : Z → I → ℝ) (W : Z → T → ℝ)
    (mass : Z → ℝ) (hr : ∀ z i, 0 ≤ r z i) (hs : ∀ z, ∑ i, r z i = 1)
    (hw : ∀ z t, 0 ≤ W z t) (ht : ∀ z, ∑ t, W z t = 1)
    (hleaf : ∀ z t, (∑ i, P z t i) = (∑ s, ∑ i, P z s i) * W z t) :
    (∑ z, ∑ t, ∑ i, |P z t i - mass z * W z t * r z i|) ≤
    (∑ z, |(∑ t, ∑ i, P z t i) - mass z|) +
      ∑ z, ∑ t, ∑ i, |P z t i - (∑ j, P z t j) * r z i| := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hm (t : T) :
      (∑ i, |(∑ j, P z t j) * r z i - mass z * W z t * r z i|) =
        |(∑ s, ∑ j, P z s j) - mass z| * W z t := by
    rw [hleaf z t]
    simp only [← sub_mul, abs_mul, abs_of_nonneg (hr z _),
      abs_of_nonneg (hw z t), ← mul_sum, hs, mul_one]
  calc
    _ ≤ ∑ t, ∑ i, (|P z t i - (∑ j, P z t j) * r z i| +
          |(∑ j, P z t j) * r z i - mass z * W z t * r z i|) :=
      sum_le_sum fun t _ => sum_le_sum fun i _ => abs_sub_le _ _ _
    _ = _ := by
      simp only [sum_add_distrib, hm, ← mul_sum, ht, mul_one]
      exact add_comm _ _

end PrivateSampling
end

/-! ## OpEstimate -/
section
/-! Project the two passive comparisons to arbitrary finite completed subtrees. -/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z K : Type} [Fintype X]

theorem IsProb.nonempty {p : X → ℝ} (h : IsProb p) : Nonempty X := by
  by_contra h'
  let : IsEmpty X := not_nonempty_iff.mp h'
  simpa using h.total

def pairMass (u : X → ℝ) (v : Y → ℝ) : X × Y → ℝ := fun i => u i.1 * v i.2

variable [Fintype Y]

theorem pair_sum (a : X → ℝ) (b : Y → ℝ) :
    ∑ i, pairMass a b i = wt a * wt b := by
  rw [Fintype.sum_prod_type]
  simp only [pairMass, wt, ← mul_sum, ← sum_mul]

theorem IsProb.pair {u : X → ℝ} {v : Y → ℝ} (hu : IsProb u) (hv : IsProb v) :
    IsProb (pairMass u v) := by
  refine ⟨fun i => mul_nonneg (hu.nn i.1) (hv.nn i.2), ?_⟩
  simp only [pair_sum, wt, hu.total, hv.total, one_mul]

variable [Fintype Z] {u : X → ℝ} {v : Y → ℝ} {mass : Z → ℝ}
  {target : Z → Pair X Y} {G : X → Y → Z → ℝ}

theorem Model.floor (M : Model G u v mass target) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x y z, γ ≤ G x y z := by
  have := M.hu.toIsProb.nonempty
  have := M.hv.toIsProb.nonempty
  have := M.hmass.toIsProb.nonempty
  obtain ⟨⟨x,y,z⟩,_,h⟩ := exists_min_image (univ : Finset (X × Y × Z))
    (fun i => G i.1 i.2.1 i.2.2) univ_nonempty
  exact ⟨G x y z, (M.hg x y).pos z, fun a b c => h (a,b,c) (mem_univ _)⟩

namespace Protocol
variable (P : Protocol X Y Z K)

def leafMass (u : X → ℝ) (v : Y → ℝ) (t : List K) (z : Z) : ℝ :=
  wt (P.reported u t z) * wt (P.byy v t)

def leafError (u : X → ℝ) (v : Y → ℝ) (target : Z → Pair X Y) (t : List K) (z : Z) : ℝ :=
  ∑ i : X × Y, |P.reported u t z i.1 * P.byy v t i.2 -
    P.leafMass u v t z * pairMass (target z).1 (target z).2 i|

theorem leaf_mass_sum (t : List K) (z : Z) :
    ∑ i : X × Y, pairMass u v i * P.report i.1 i.2 t z = P.leafMass u v t z := by
  rw [leafMass, ← pair_sum]
  exact sum_congr rfl fun i _ => (P.reported_product i.1 i.2 t z).symm

variable [DecidableEq K]

theorem cut_mass (F : Finset K) (n : ℕ) :
    ∑ z, ∑ t : ↥(P.cut F n []), P.leafMass u v t.val z =
      ∑ i : X × Y, pairMass u v i * ∑ t ∈ P.cut F n [], P.reach t i.1 i.2 := by
  simp_rw [← P.leaf_mass_sum]
  rw [sum_comm]
  have h (t : ↥(P.cut F n [])) :
      (∑ z, ∑ i : X × Y, pairMass u v i * P.report i.1 i.2 t.val z) =
      ∑ i : X × Y, pairMass u v i * P.reach t.val i.1 i.2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [report, ← mul_sum, (P.outA _ _).total, mul_one]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact congrArg _ (sum_attach (P.cut F n []) (fun t => P.reach t i.1 i.2))

theorem cut_mass_lower (hu : IsProb u) (hv : IsProb v) (F : Finset K) (n : ℕ) (δ : ℝ)
    (hl : ∀ x y, 1 - δ ≤ ∑ t ∈ P.cut F n [], P.reach t x y) :
    1 - δ ≤ ∑ z, ∑ t : ↥(P.cut F n []), P.leafMass u v t.val z := by
  rw [P.cut_mass]
  calc
    _ = ∑ i, pairMass u v i * (1-δ) := by rw [← sum_mul, (hu.pair hv).total,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (hl i.1 i.2) ((hu.pair hv).nn _)

variable [DecidableEq Z]

set_option maxHeartbeats 600000 in
theorem cut_error (M : Model G u v mass target) {ε γ : ℝ} (hg : 0 < γ)
    (hlo : ∀ x y z, γ ≤ G x y z) (h : P.Simulates G ε)
    (F : Finset K) (n : ℕ) :
    ∑ z, ∑ t : ↥(P.cut F n []), P.leafError u v target t.val z ≤
      6 * (1 + 2/γ) * ε := by
  obtain ⟨U,V,_,_,ha,hb⟩ := h
  obtain ⟨y₀⟩ := M.hv.toIsProb.nonempty
  let T := ↥(P.cut F n [])
  let a := M.hu.toIsProb.pair M.hv.toIsProb
  let r (z : Z) := pairMass (target z).1 (target z).2
  have hr (z : Z) : IsProb (r z) := (M.hp z).toIsProb.pair (M.hq z).toIsProb
  have hd := discrepancy_bound (pairMass u v)
    (fun i => G i.1 i.2) (fun i => G i.1 y₀)
    (fun i z (t : T) => P.report i.1 i.2 t.val z)
    (fun i z (t : T) => P.report i.1 y₀ t.val z)
    (fun i z (t : T) => U i.1 z t.val)
    (fun z (t : T) => V y₀ z t.val)
    (fun z (t : T) => mass z * V y₀ z t.val)
    r γ ε a.nn a.total
    (fun i => (M.hg i.1 i.2).nn) (fun i => (M.hg i.1 i.2).total)
    hg (fun i => hlo i.1 y₀) (fun z => (hr z).nn) (fun z => (hr z).total)
    (by
      intro z t i
      unfold r pairMass
      linear_combination - V y₀ z t.val * M.bayes i.1 i.2 z)
    (fun i => (ha i.1 i.2).project P F n)
    (fun i => by simpa only [abs_sub_comm] using (ha i.1 y₀).project P F n)
    (fun i => (hb i.1 y₀).project P F n)
  have hd' := (le_add_of_nonneg_left
    (show 0 ≤ ∑ z, |(∑ t : T, ∑ i : X × Y, pairMass u v i * P.report i.1 i.2 t.val z) -
      ∑ t : T, mass z * V y₀ z t.val| from sum_nonneg fun _ _ => abs_nonneg _)).trans hd
  refine le_trans (le_of_eq ?_) hd'
  refine sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
  rw [P.leaf_mass_sum]
  exact sum_congr rfl fun i _ => by
    rw [P.reported_product]
    rfl

end Protocol
end PrivateSampling
end
end

/-! ## OpCompact -/
section
/-!
Uniform control of the terminal test by the unnormalised posterior error.
The product array determines each factor on the probability simplex.
-/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y : Type} [Fintype X]

theorem IsProb.le_one {p : X → ℝ} (h : IsProb p) (i : X) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun j _ => h.nn j) (mem_univ i)).trans h.total.le

theorem compact_isProb : IsCompact {p : X → ℝ | IsProb p} := by
  have he : {p : X → ℝ | IsProb p} =
      Set.Icc (0:X → ℝ) 1 ∩ {p : X → ℝ | ∑ i, p i = 1} := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.nn,hp.le_one⟩,hp.total⟩,
      fun hp => ⟨hp.1.1,hp.2⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

variable [Fintype Y]

def prodGap (p q : Pair X Y) : ℝ :=
  ∑ i : X × Y, |p.1 i.1 * p.2 i.2 - q.1 i.1 * q.2 i.2|

theorem prodGap_nn (p q : Pair X Y) : 0 ≤ prodGap p q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem prodGap_eq {p q : Pair X Y} (hp : IsProb p.1) (hr : IsProb p.2)
    (hq : IsProb q.1) (hs : IsProb q.2) (he : prodGap p q = 0) : p = q := by
  have hv (x : X) (y : Y) : p.1 x * p.2 y = q.1 x * q.2 y := by
    have h := (sum_eq_zero_iff_of_nonneg
      (fun i _ => abs_nonneg (p.1 i.1 * p.2 i.2 - q.1 i.1 * q.2 i.2))).mp he
    exact sub_eq_zero.mp (abs_eq_zero.mp (h (x,y) (mem_univ _)))
  apply Prod.ext
  · ext x
    simpa only [← mul_sum, hr.total, hs.total, mul_one] using
      (sum_congr (rfl : (univ : Finset Y) = univ) fun y _ => hv x y)
  · ext y
    simpa only [← sum_mul, hp.total, hq.total, one_mul] using
      (sum_congr (rfl : (univ : Finset X) = univ) fun x _ => hv x y)

variable {Z : Type} [Fintype Z]

set_option maxHeartbeats 1200000 in
theorem gap_bound {g : Pair X Y → ℝ} (hc : Continuous g)
    (p₀ : Pair X Y) (h₀ : IsProb p₀.1) (h₁ : IsProb p₀.2)
    (target : Z → Pair X Y) (hp : ∀ z, IsProb (target z).1)
    (hq : ∀ z, IsProb (target z).2) (ht : ∀ z, g (target z) ≤ 0)
    (δ : ℝ) (hd : 0 < δ) (hstart : δ ≤ g p₀) (z₀ : Z) :
    ∃ B L : ℝ, δ ≤ B ∧ 0 ≤ L ∧
      (∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → g p ≤ B) ∧
      (∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → ∀ z,
        g p ≤ δ + L * prodGap p (target z)) := by
  let D := {x : X → ℝ | IsProb x} ×ˢ {y : Y → ℝ | IsProb y}
  have hD : IsCompact D := compact_isProb.prod compact_isProb
  obtain ⟨b, _, hb⟩ := hD.exists_isMaxOn ⟨p₀,h₀,h₁⟩ hc.continuousOn
  have hB : δ ≤ g b := hstart.trans (hb (show p₀ ∈ D from ⟨h₀,h₁⟩))
  let A := (D ∩ {p | δ ≤ g p}) ×ˢ Set.range target
  have hA : IsCompact A :=
    (hD.inter_right (isClosed_le continuous_const hc)).prod (Set.finite_range target).isCompact
  obtain ⟨⟨p,t⟩,⟨⟨⟨hx,hy⟩,hgp⟩,⟨z,rfl⟩⟩,hm⟩ :=
    hA.exists_isMinOn ⟨(p₀,target z₀),⟨⟨h₀,h₁⟩,hstart⟩,z₀,rfl⟩
      (f := fun a => prodGap a.1 a.2) (by unfold prodGap; fun_prop)
  have hpos : 0 < prodGap p (target z) := by
    refine lt_of_le_of_ne (prodGap_nn _ _) ?_
    intro he
    have he' : p = target z := prodGap_eq hx hy (hp z) (hq z) he.symm
    change δ ≤ g p at hgp
    rw [he'] at hgp
    exact (hd.trans_le (hgp.trans (ht z))).false
  have hq' := div_nonneg (hd.le.trans hB) hpos.le
  refine ⟨g b,g b / prodGap p (target z),hB,hq', fun a ha ha' =>
    hb (show a ∈ D from ⟨ha,ha'⟩), ?_⟩
  intro a ha ha' j
  by_cases hh : δ ≤ g a
  · have hlo : prodGap p (target z) ≤ prodGap a (target j) :=
      hm (show (a,target j) ∈ A from ⟨⟨⟨ha,ha'⟩,hh⟩,j,rfl⟩)
    have hk := mul_le_mul_of_nonneg_left hlo hq'
    rw [div_mul_cancel₀ _ hpos.ne'] at hk
    exact (hb (show a ∈ D from ⟨ha,ha'⟩)).trans
      (hk.trans (le_add_of_nonneg_left hd.le))
  · exact (le_of_not_ge hh).trans (le_add_of_nonneg_right
      (mul_nonneg hq' (prodGap_nn _ _)))

theorem scaled_gap {a u : X → ℝ} {b v : Y → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (t : Pair X Y) :
    wt a * wt b * prodGap (post u a, post v b) t =
      ∑ i : X × Y, |a i.1 * b i.2 - (wt a * wt b) * (t.1 i.1 * t.2 i.2)| := by
  rw [prodGap, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← abs_of_nonneg (mul_nonneg (wt_nn ha) (wt_nn hb)), ← abs_mul,
    abs_of_nonneg (mul_nonneg (wt_nn ha) (wt_nn hb)), mul_sub]
  have he : wt a * wt b * (post u a i.1 * post v b i.2) = a i.1 * b i.2 := by
    rw [mul_mul_mul_comm, wt_mul_post u ha, wt_mul_post v hb]
  exact congrArg abs (congrArg (fun x => x - wt a * wt b * (t.1 i.1 * t.2 i.2)) he)

end PrivateSampling
end
end

/-! ## GeometryHull -/
section
/-! Compactness, strict conditional implications and localization by separately convex tests. -/
noncomputable section
namespace PrivateSampling
open Set Topology

variable {I J : Type} {T : Set (Pair I J)} {x : I → ℝ} {y : J → ℝ}

def ParallelPair (A B : Pair I J) : Prop := A.1 = B.1 ∨ A.2 = B.2

lemma ParallelPair.symm {A B : Pair I J} (h : ParallelPair A B) : ParallelPair B A :=
  h.imp Eq.symm Eq.symm

def BiAffine (g : Pair I J → ℝ) : Prop :=
  ∀ ⦃A B : Pair I J⦄, ParallelPair A B → ∀ ⦃a b : ℝ⦄, a+b=1 →
    g (a • A + b • B) = a * g A + b * g B

lemma BiAffine.sub_const {g : Pair I J → ℝ} (hg : BiAffine g) (c : ℝ) :
    BiAffine (fun A => g A - c) := by
  intro A B h a b hab
  dsimp only
  rw [hg h hab]
  linear_combination c * hab

variable [Fintype I] [Fintype J]

lemma SepConv.mix {f : Pair I J → ℝ} (hf : SepConv f) {A B : Pair I J} (h : ParallelPair A B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    f (a • A + b • B) ≤ a * f A + b * f B := by
  rcases A with ⟨x,y⟩
  rcases B with ⟨u,v⟩
  rcases h with h|h
  · change x = u at h
    subst u
    change f (a • x+b • x, a • y+b • v) ≤ _
    rw [← add_smul,hab,one_smul]
    exact (hf.right x).2 (mem_univ y) (mem_univ v) ha hb hab
  · change y = v at h
    subst v
    change f (a • x+b • u, a • y+b • y) ≤ _
    rw [← add_smul,hab,one_smul]
    exact (hf.left y).2 (mem_univ x) (mem_univ u) ha hb hab

lemma SepConv.mk_mix {f : Pair I J → ℝ} (hc : Continuous f)
    (h : ∀ ⦃A B : Pair I J⦄, ParallelPair A B → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b=1 →
      f (a • A + b • B) ≤ a * f A + b * f B) : SepConv f := by
  refine ⟨hc, fun y => ⟨convex_univ,?_⟩,fun x => ⟨convex_univ,?_⟩⟩
  · intro x _ u _ a b ha hb hab
    have hh := h (A := (x,y)) (B := (u,y)) (Or.inr rfl) ha hb hab
    change f (a • x+b • u, a • y+b • y) ≤ _ at hh
    rw [← add_smul,hab,one_smul] at hh
    exact hh
  · intro y _ v _ a b ha hb hab
    have hh := h (A := (x,y)) (B := (x,v)) (Or.inl rfl) ha hb hab
    change f (a • x+b • x, a • y+b • v) ≤ _ at hh
    rw [← add_smul,hab,one_smul] at hh
    exact hh

lemma BiAffine.sepConv {f : Pair I J → ℝ} (h : BiAffine f) (hc : Continuous f) : SepConv f :=
  SepConv.mk_mix hc fun _ _ he _ _ _ _ hab => (h he hab).le

lemma SepConv.max {f g : Pair I J → ℝ} (hf : SepConv f) (hg : SepConv g) :
    SepConv (fun A => max (f A) (g A)) := by
  apply SepConv.mk_mix (hf.cont.max hg.cont)
  intro A B h a b ha hb hab
  exact max_le ((hf.mix h ha hb hab).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    ((hg.mix h ha hb hab).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

lemma SepConv.sub_const {g : Pair I J → ℝ} (hg : SepConv g) (c : ℝ) :
    SepConv (fun A => g A - c) := by
  apply SepConv.mk_mix (hg.cont.sub continuous_const)
  intro A B h a b ha hb hab
  simp only [Pi.sub_apply]
  linear_combination hg.mix h ha hb hab + c * hab

lemma SepConv.constant_mul {g : Pair I J → ℝ} (hg : SepConv g) {c : ℝ} (hc : 0 ≤ c) :
    SepConv (fun A => c * g A) := by
  apply SepConv.mk_mix (continuous_const.mul hg.cont)
  intro A B h a b ha hb hab
  simp only [Pi.mul_apply]
  exact (mul_le_mul_of_nonneg_left (hg.mix h ha hb hab) hc).trans_eq (by ring)

lemma sepNorm : SepConv (fun A : Pair I J => ‖A‖) := by
  apply SepConv.mk_mix continuous_norm
  intro A B _ a b ha hb _
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])

lemma hull_closed (T : Set (Pair I J)) :
    IsClosed {z : Pair I J | Hull T z.1 z.2} := by
  have he : {z : Pair I J | Hull T z.1 z.2} =
      ⋂ f : {g : Pair I J → ℝ // SepConv g ∧ ∀ p ∈ T, g p ≤ 0}, {A | f.val A ≤ 0} := by
    ext A
    simp only [Hull,mem_ofPred_eq,Prod.mk.eta,mem_iInter,Subtype.forall]
    exact ⟨fun h f hh => h f hh.1 hh.2, fun h f hf ht => h f ⟨hf,ht⟩⟩
  rw [he]
  exact isClosed_iInter fun f => isClosed_le f.property.1.cont continuous_const

lemma hull_compact (hf : T.Finite) : IsCompact {z : Pair I J | Hull T z.1 z.2} := by
  obtain ⟨C,hC⟩ := (hf.image (fun z => ‖z‖)).bddAbove
  apply (isCompact_closedBall (0 : Pair I J) C).of_isClosed_subset (hull_closed T)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact sub_nonpos.mp (hz _ (sepNorm.sub_const C) fun p hp =>
    sub_nonpos.mpr (hC (mem_image_of_mem _ hp)))

private lemma gate_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    max (a * u + b * v) 0 ≤ a * max u 0 + b * max v 0 :=
  max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

private lemma gate (l : (I → ℝ) →ₗ[ℝ] ℝ) (r : (J → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) :
    SepConv (fun z : Pair I J => max (l z.1 - a) 0 * max (r z.2 - b) 0) := by
  refine ⟨?_,fun y => ⟨convex_univ,?_⟩,fun x => ⟨convex_univ,?_⟩⟩
  · exact (((l.continuous_of_finiteDimensional.comp continuous_fst).sub continuous_const).max
      continuous_const).mul (((r.continuous_of_finiteDimensional.comp continuous_snd).sub
        continuous_const).max continuous_const)
  · intro x _ u _ c d hc hd he
    have he' : c * l x + d * l u - a = c * (l x - a) + d * (l u - a) := by
      linear_combination a * he
    simp only [map_add,map_smul,smul_eq_mul,he']
    exact (mul_le_mul_of_nonneg_right (gate_mix hc hd (l x - a) (l u - a))
      (le_max_right (r y - b) 0)).trans_eq (by ring)
  · intro y _ v _ c d hc hd he
    have he' : c * r y + d * r v - b = c * (r y - b) + d * (r v - b) := by
      linear_combination b * he
    simp only [map_add,map_smul,smul_eq_mul,he']
    exact (mul_le_mul_of_nonneg_left (gate_mix hc hd (r y - b) (r v - b))
      (le_max_right (l x - a) 0)).trans_eq (by ring)

lemma Hull.prod (h : Hull T x y) (l : (I → ℝ) →ₗ[ℝ] ℝ) (r : (J → ℝ) →ₗ[ℝ] ℝ)
    (a b : ℝ) (ht : ∀ p ∈ T, a < l p.1 → r p.2 ≤ b) (hx : a < l x) : r y ≤ b := by
  have hm := h _ (gate l r a b) (by
    intro p hpt
    rcases le_or_gt (l p.1) a with h1|h1
    · simp [max_eq_right (sub_nonpos.mpr h1)]
    · simp [max_eq_right (sub_nonpos.mpr (ht p hpt h1))])
  by_contra! hr
  exact (not_le.mpr (mul_pos (lt_max_of_lt_left (sub_pos.mpr hx))
    (lt_max_of_lt_left (sub_pos.mpr hr)))) hm

lemma Hull.prod' (h : Hull T x y) (l : (I → ℝ) →ₗ[ℝ] ℝ) (r : (J → ℝ) →ₗ[ℝ] ℝ)
    (a b : ℝ) (ht : ∀ p ∈ T, b < r p.2 → l p.1 ≤ a) (hy : b < r y) : l x ≤ a := by
  by_contra! hx
  exact (not_le.mpr hy) (h.prod l r a b (fun p hp hx' =>
    le_of_not_gt fun hy' => (not_le.mpr hx') (ht p hp hy')) hx)

end PrivateSampling
end
end

/-! ## OpNecessity -/
section
/-! Statistical feasibility forces every continuous separately convex test. -/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {u : X → ℝ} {v : Y → ℝ} {mass : Z → ℝ}
  {target : Z → Pair X Y} {G : X → Y → Z → ℝ}

namespace Protocol

theorem terminal_test (P : Protocol X Y Z K) (hu : IsProb u) (hv : IsProb v)
    {g : Pair X Y → ℝ} {δ B L : ℝ}
    (h : ∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → ∀ z,
      g p ≤ δ + L * prodGap p (target z))
    (t : List K) (z : Z) :
    val u v (fun p => g p - B) (P.reported u t z) (P.byy v t) ≤
      (δ - B) * P.leafMass u v t z + L * P.leafError u v target t z := by
  let a := P.reported u t z
  let b := P.byy v t
  have ha := P.reported_nn hu t z
  have hb := P.byy_nn hv t
  have hh := h (post u a, post v b) (post_prob hu ha) (post_prob hv hb) z
  have hw := mul_nonneg (wt_nn ha) (wt_nn hb)
  have he : wt a * wt b * prodGap (post u a, post v b) (target z) = P.leafError u v target t z :=
    scaled_gap ha hb (target z)
  rw [← he]
  change wt a * wt b * (g (post u a,post v b) - B) ≤
    (δ-B)*(wt a*wt b) + L * (wt a*wt b*prodGap _ _)
  calc
    _ ≤ wt a * wt b * ((δ + L * prodGap (post u a,post v b) (target z)) - B) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hh B) hw
    _ = _ := by ring

variable [DecidableEq K] [DecidableEq Z]

set_option maxHeartbeats 650000 in
theorem test_bound (P : Protocol X Y Z K) (M : Model G u v mass target)
    {g : Pair X Y → ℝ} (hc : SepConv g) {B L δ γ ε : ℝ}
    (hd : δ ≤ B) (hL : 0 ≤ L)
    (hB : ∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → g p ≤ B)
    (hg : ∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → ∀ z,
        g p ≤ δ + L * prodGap p (target z))
    (hγ : 0 < γ) (hlo : ∀ x y z, γ ≤ G x y z) (hε : 0 < ε)
    (ht : P.Terminates) (h : P.Simulates G ε) :
    g (u,v) ≤ δ + (B - δ + L * (6 * (1 + 2/γ))) * ε := by
  obtain ⟨F,n,hF⟩ := ht ε hε
  have hu := M.hu.toIsProb
  have hv := M.hv.toIsProb
  have hw := P.cut_mass_lower hu hv F n ε hF
  have he := P.cut_error M hγ hlo h F n
  have hj := P.root_val hu hv (hc.sub_const B)
    (fun p q hp hq => sub_nonpos.mpr (hB (p,q) hp hq)) F n
  have hs : g (u,v) - B ≤ ∑ z, ∑ t : ↥(P.cut F n []),
      ((δ-B)*P.leafMass u v t.val z + L * P.leafError u v target t.val z) :=
    hj.trans (sum_le_sum fun z _ => sum_le_sum fun t _ =>
      P.terminal_test hu hv hg t.val z)
  simp only [sum_add_distrib, ← mul_sum] at hs
  have ht' := hs.trans (add_le_add
    (mul_le_mul_of_nonpos_left hw (sub_nonpos.mpr hd)) (mul_le_mul_of_nonneg_left he hL))
  linarith only [ht']

end Protocol

variable [DecidableEq Z]

theorem Statistical.hull (M : Model G u v mass target) (h : Statistical G) :
    Hull (Set.range target) u v := by
  intro g hc ht
  by_contra! hpos
  let δ := g (u,v) / 2
  have hd : 0 < δ := half_pos hpos
  obtain ⟨z₀⟩ := M.hmass.toIsProb.nonempty
  obtain ⟨B,L,hB,hL,hb,hl⟩ := gap_bound hc.cont (u,v) M.hu.toIsProb M.hv.toIsProb
    target (fun z => (M.hp z).toIsProb) (fun z => (M.hq z).toIsProb)
    (fun z => ht _ ⟨z,rfl⟩) δ hd (half_le_self hpos.le) z₀
  obtain ⟨γ,hγ,hlo⟩ := M.floor
  let D := B - δ + L * (6 * (1 + 2/γ))
  have hD : 0 ≤ D := add_nonneg (sub_nonneg.mpr hB) (by positivity)
  let ε := δ / (D+1)
  have hε : 0 < ε := div_pos hd (by positivity)
  obtain ⟨K,hk,he,P,hT,hP⟩ := h ε hε
  have hh : g (u,v) ≤ δ + D * ε := P.test_bound M hc hB hL hb hl hγ hlo hε hT hP
  have hrel : (D+1) * ε = δ := mul_div_cancel₀ _ (show D+1 ≠ 0 by positivity)
  have hh' : g (u,v) = 2*δ := by unfold δ; ring
  linarith only [hh,hrel,hε,hh']

end PrivateSampling
end
end

/-! ## GeometryCut -/
section
/-! Boundary localization on a full product space. -/
noncomputable section
namespace PrivateSampling
open Set Topology
variable {I J : Type} [Fintype I] [Fintype J]
  {T : Set (Pair I J)} {x : I → ℝ} {y : J → ℝ}

private def splice (D f g : Pair I J → ℝ) (A : Pair I J) :=
  if 0 < D A then max (f A) (g A) else f A

private lemma splice_cross {D f g : Pair I J → ℝ} (hD : BiAffine D)
    (hf : SepConv f) (hg : BiAffine g) (bd : ∀ z, D z = 0 → g z ≤ f z)
    {A B : Pair I J} (h : ParallelPair A B) {a b : ℝ} (hb : 0 ≤ b)
    (hA : 0 < D A) (hB : D B ≤ 0) (hm : 0 < a * D A + b * D B) :
    a * g A + b * g B ≤ a * splice D f g A + b * splice D f g B := by
  let t := D A - D B
  have ht : 0 < t := by unfold t; linarith
  have ht' : -D B / t + D A / t = 1 := by rw [← add_div, div_eq_iff ht.ne']; unfold t; ring
  have hp := bd ((-D B / t) • A + (D A / t) • B)
    (by rw [hD h ht']; field_simp; ring)
  rw [hg h ht'] at hp
  have hj := hp.trans (hf.mix h (div_nonneg (neg_nonneg.mpr hB) ht.le)
    (div_nonneg hA.le ht.le) ht')
  field_simp at hj
  have h1 : -D B * g A + D A * g B ≤ -D B * max (f A) (g A) + D A * f B := by
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (neg_nonneg.mpr hB)) (D A * f B))
    linarith only [hj]
  simp only [splice, hA, not_lt.mpr hB, ↓reduceIte]
  apply le_of_mul_le_mul_left _ hA
  linarith only [mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left (le_max_right (f A) (g A)) hm.le]

private lemma splice_sep {D f g : Pair I J → ℝ} (hD : BiAffine D)
    (hf : SepConv f) (hg : BiAffine g) (bd : ∀ z, D z = 0 → g z ≤ f z)
    (cd : Continuous D) (cg : Continuous g) : SepConv (splice D f g) := by
  have hcont : Continuous (splice D f g) := by
    have hi : Continuous (fun z => if D z ≤ 0 then f z else max (f z) (g z)) :=
      Continuous.if_le hf.cont (hf.cont.max cg) cd continuous_const
        (fun z hz => (max_eq_left (bd z hz)).symm)
    convert hi using 1
    ext z
    unfold splice
    split <;> split <;> first | rfl | linarith
  apply SepConv.mk_mix hcont
  intro A B h a b ha hb hab
  have hdom (z) : f z ≤ splice D f g z := by
    unfold splice
    split
    · exact le_max_left _ _
    · rfl
  have hf' := (hf.mix h ha hb hab).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hdom A) ha) (mul_le_mul_of_nonneg_left (hdom B) hb))
  unfold splice at *
  rw [hD h hab]
  split
  case isFalse => exact hf'
  case isTrue hm =>
    refine max_le hf' ?_
    rw [hg h hab]
    rcases lt_or_ge 0 (D A) with hA|hA <;> rcases lt_or_ge 0 (D B) with hB|hB
    · simp only [hA, hB, ↓reduceIte]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    · exact splice_cross hD hf hg bd h hb hA hB hm
    · simpa only [splice, add_comm] using
        (splice_cross hD hf hg bd h.symm ha hB hA (a := b) (by rwa [add_comm]))
    · exact False.elim ((not_le.mpr hm) (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha hA) (mul_nonpos_of_nonneg_of_nonpos hb hB)))

private def Valid (T : Set (Pair I J)) (f : Pair I J → ℝ) :=
  SepConv f ∧ ∀ p ∈ T, f p ≤ 0

private lemma valid_max {f g : Pair I J → ℝ} (hf : Valid T f) (hg : Valid T g) :
    Valid T (fun A => max (f A) (g A)) :=
  ⟨hf.1.max hg.1, fun p hp => max_le (hf.2 p hp) (hg.2 p hp)⟩

private lemma valid_zero (T : Set (Pair I J)) : Valid T (fun _ => 0) :=
  ⟨SepConv.mk_mix continuous_const (fun _ _ _ _ _ _ _ _ => by simp), fun _ _ => le_rfl⟩

private lemma dominate {S : Set (Pair I J)} (hs : IsCompact S)
    {g : Pair I J → ℝ} (hg : Continuous g) (hn : ∀ A ∈ S, Hull T A.1 A.2 → g A < 0) :
    ∃ f, Valid T f ∧ ∀ A ∈ S, g A ≤ f A := by
  refine hs.induction_on (p := fun V => ∃ f, Valid T f ∧ ∀ A ∈ V, g A ≤ f A)
    ⟨_, valid_zero T, by simp⟩ ?_ ?_ ?_
  · rintro V W hsub ⟨f,hf,h⟩
    exact ⟨f,hf,fun A hA => h A (hsub hA)⟩
  · rintro V W ⟨f,hf,h⟩ ⟨k,hk,hk'⟩
    refine ⟨_,valid_max hf hk,fun A hA => ?_⟩
    rcases hA with hp|hp
    · exact le_max_of_le_left (h A hp)
    · exact le_max_of_le_right (hk' A hp)
  · intro A hA
    have hex : ∃ f, Valid T f ∧ g A < f A := by
      by_cases h : Hull T A.1 A.2
      · exact ⟨_,valid_zero T, hn A hA h⟩
      unfold Hull at h
      push Not at h
      obtain ⟨f,hf,ht,hpos⟩ := h
      have hpos' : 0 < f A := hpos
      obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, 0 ≤ c ∧ g A < c * f A := by
        refine ⟨max (g A / f A + 1) 0, le_max_right _ _, (div_lt_iff₀ hpos').mp ?_⟩
        exact lt_max_of_lt_left (by linarith)
      exact ⟨fun B => c * f B, ⟨hf.constant_mul hc,fun p hp =>
        mul_nonpos_of_nonneg_of_nonpos hc (ht p hp)⟩, hc'⟩
    obtain ⟨f,hf,hlt⟩ := hex
    exact ⟨{z | g z < f z}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt hg hf.1.cont).mem_nhds hlt),
      f, hf, fun z hz => (show g z < f z from hz).le⟩

private lemma boundary (hf : T.Finite) {D g : Pair I J → ℝ}
    (hD : BiAffine D) (hg : BiAffine g) (cd : Continuous D) (cg : Continuous g)
    (ht : ∀ p ∈ T, 0 < D p → g p ≤ 0)
    {A : Pair I J} (ha : Hull T A.1 A.2) (hd : 0 < D A) (hpos : 0 < g A) :
    ∃ B : Pair I J, Hull T B.1 B.2 ∧ D B = 0 ∧ 0 ≤ g B := by
  by_contra! he
  obtain ⟨C,hC⟩ := (hf.image (fun p => g p + ‖p‖)).bddAbove
  have hbar : Valid T (fun z => g z + ‖z‖ - C) := by
    have hn : SepConv (fun z => g z + ‖z‖) := by
      refine SepConv.mk_mix (cg.add continuous_norm) ?_
      intro X Y h a b h1 h2 hab
      rw [hg h hab]
      exact (add_le_add (le_refl _) (sepNorm.mix h h1 h2 hab)).trans_eq (by ring)
    exact ⟨hn.sub_const C,fun p hp => sub_nonpos.mpr (hC (mem_image_of_mem _ hp))⟩
  obtain ⟨f,hf',hdom⟩ := dominate
    ((isCompact_closedBall (0 : Pair I J) C).inter_right (isClosed_eq cd continuous_const))
    cg (T := T) (fun z hz h => he z h hz.2)
  let F := fun z => max (f z) (g z + ‖z‖ - C)
  have vF : Valid T F := valid_max hf' hbar
  have bd : ∀ z, D z = 0 → g z ≤ F z := by
    intro z hz
    by_cases hb : z ∈ Metric.closedBall 0 C
    · exact le_max_of_le_left (hdom z ⟨hb,hz⟩)
    · rw [Metric.mem_closedBall,dist_zero_right] at hb
      exact le_max_of_le_right (by linarith)
  have vv : Valid T (splice D F g) := by
    refine ⟨splice_sep hD vF.1 hg bd cd cg, ?_⟩
    intro p hp
    unfold splice
    split
    · exact max_le (vF.2 p hp) (ht p hp ‹_›)
    · exact vF.2 p hp
  have hh : splice D F g A ≤ 0 := ha _ vv.1 vv.2
  simp only [splice,hd,↓reduceIte] at hh
  exact (not_le.mpr hpos) ((le_max_right _ _).trans hh)

/-- Closed half-spaces in the first coordinate inherited on the positive side. -/
def LeftFace (T : Set (Pair I J)) (j : J) (x : I → ℝ) : Prop :=
  ∀ (l : (I → ℝ) →ₗ[ℝ] ℝ) (a : ℝ), (∀ p ∈ T, 0 < p.2 j → l p.1 ≤ a) → l x ≤ a

lemma Hull.leftFace (h : Hull T x y) {j : J} (hy : 0 < y j) : LeftFace T j x :=
  fun l a ht => h.prod' l (LinearMap.proj j) a 0 ht hy

omit [Fintype J] in
lemma leftFace_closed (T : Set (Pair I J)) (j : J) :
    IsClosed {A : Pair I J | LeftFace T j A.1} := by
  have he : {A : Pair I J | LeftFace T j A.1} =
      ⋂ (l : (I → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (_ : ∀ p ∈ T, 0 < p.2 j → l p.1 ≤ a),
        {A : Pair I J | l A.1 ≤ a} := by
    ext A
    simp only [LeftFace,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (l.continuous_of_finiteDimensional.comp continuous_fst) continuous_const

lemma Hull.cut (h : Hull T x y) (hf : T.Finite) (j : J)
    (g : Pair I J → ℝ) (hg : BiAffine g) (cg : Continuous g)
    (ht : ∀ p ∈ T, 0 < p.2 j → g p ≤ 0) (hy : 0 < y j) (hp : 0 < g (x,y)) :
    ∃ z : Pair I J, Hull T z.1 z.2 ∧ z.2 j = 0 ∧ LeftFace T j z.1 ∧
                   g (x,y)/2 ≤ g z := by
  let c := g (x,y)/2
  let d := fun z : Pair I J => z.2 j
  let S := {z : Pair I J | Hull T z.1 z.2 ∧ 0 < d z ∧ c ≤ g z}
  have hd : BiAffine d := by intro A B _ a b _; rfl
  have cd : Continuous d := (continuous_apply j).comp continuous_snd
  have hc : 0 < c := half_pos hp
  have hs : (x,y) ∈ S := ⟨h,hy,(half_lt_self hp).le⟩
  have hb : closure S ⊆ {z : Pair I J | Hull T z.1 z.2} :=
    closure_minimal (fun _ h' => h'.1) (hull_closed T)
  have hk := (hull_compact hf).of_isClosed_subset isClosed_closure hb
  obtain ⟨A,hA,hmin⟩ := hk.exists_isMinOn ⟨(x,y),subset_closure hs⟩ cd.continuousOn
  have hd' : 0 ≤ d A := closure_minimal (t := {B | 0 ≤ d B})
    (fun _ (h' : _ ∈ S) => h'.2.1.le) (isClosed_le continuous_const cd) hA
  have hm' : c ≤ g A := closure_minimal (t := {B | c ≤ g B})
    (fun _ (h' : _ ∈ S) => h'.2.2) (isClosed_le continuous_const cg) hA
  have hzero : d A = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hd'
    let δ := d A / 2
    have hδ : 0 < δ := half_pos hpos
    have hδ' : δ < d A := half_lt_self hpos
    have ht' : ∀ p ∈ T, 0 < d p - δ → g p - c ≤ 0 := by
      intro p htp hdp
      exact sub_nonpos.mpr ((ht p htp (hδ.trans (sub_pos.mp hdp))).trans hc.le)
    obtain ⟨B,hB,hBd,hBm⟩ := boundary hf (hd.sub_const δ) (hg.sub_const c)
      (cd.sub continuous_const) (cg.sub continuous_const) ht' (A := (x,y)) h
      (sub_pos.mpr (hδ'.trans_le (hmin (subset_closure hs))))
      (sub_pos.mpr (half_lt_self hp))
    have he : d B = δ := sub_eq_zero.mp hBd
    have hsB : B ∈ S := ⟨hB,he.symm ▸ hδ,sub_nonneg.mp hBm⟩
    exact (not_le.mpr hδ') ((hmin (subset_closure hsB)).trans_eq he)
  refine ⟨A,hb hA,hzero,?_,hm'⟩
  exact closure_minimal (s := S) (fun B hB => hB.1.leftFace (j := j) hB.2.1)
    (leftFace_closed T j) hA

end PrivateSampling
end
end

/-! ## GeometryBlocks -/
section
/-! Block sums, supports and signed-coordinate inequalities on the positive side. -/
noncomputable section
namespace PrivateSampling

variable {U V : Type} {T : Set (Pair U V)} {j : V} {x : U → ℝ} {y : V → ℝ}

lemma LeftFace.nonneg (h : LeftFace T j x) (l : (U → ℝ) →ₗ[ℝ] ℝ)
    (ht : ∀ p ∈ T, 0 < p.2 j → 0 ≤ l p.1) : 0 ≤ l x := by
  simpa using h (-l) 0 (fun p hp hy => by simpa using ht p hp hy)

lemma LeftFace.eq_zero (h : LeftFace T j x) (l : (U → ℝ) →ₗ[ℝ] ℝ)
    (ht : ∀ p ∈ T, 0 < p.2 j → l p.1 = 0) : l x = 0 :=
  le_antisymm (h l 0 fun p hp hy => (ht p hp hy).le)
    (h.nonneg l fun p hp hy => (ht p hp hy).ge)

lemma LeftFace.eq_one (h : LeftFace T j x) (l : (U → ℝ) →ₗ[ℝ] ℝ)
    (ht : ∀ p ∈ T, 0 < p.2 j → l p.1 = 1) : l x = 1 := by
  refine le_antisymm (h l 1 fun p hp hy => (ht p hp hy).le) ?_
  have hn := h (-l) (-1) (fun p hp hy => by simp [ht p hp hy])
  simpa using hn

namespace Graph
variable {I : Type} {m : I → ℕ}

def mass (i : I) : RawX m →ₗ[ℝ] ℝ :=
  ∑ a : Fin (m i), (LinearMap.proj a : Reg m i →ₗ[ℝ] ℝ).comp (block i)

lemma mass_apply (i : I) (x : RawX m) : mass i x = ∑ a, block i x a := by
  simp [mass,LinearMap.sum_apply]

lemma blocks_ext {x y : RawX m} (h : ∀ i, block i x = block i y) : x = y :=
  funext fun ⟨i,a⟩ => congrFun (h i) a

variable [DecidableEq I]

@[simp] lemma mass_self (i : I) (b : Reg m i) : mass i (E i b) = ∑ a, b a := by
  rw [mass_apply,block_self]

@[simp] lemma mass_other {i j : I} (h : j ≠ i) (b : Reg m i) : mass j (E i b) = 0 := by
  simp [mass_apply,block_other h]

@[simp] lemma Y_self {i k : I} (h : k ≠ i) : Y i k i = 2 := by simp [Y,h.symm]

@[simp] lemma Y_target {i k : I} (h : k ≠ i) : Y i k k = -1 := by simp [Y,h]

lemma Y_other {i k j : I} (h : j ≠ i) (h' : j ≠ k) : Y i k j = 0 := by simp [Y,h,h']

variable [Fintype I]

def totalX : RawX m →ₗ[ℝ] ℝ := ∑ i : I, mass i
def totalY : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i : I, LinearMap.proj i

omit [DecidableEq I] in
lemma totalX_apply (x : RawX m) : totalX x = ∑ i, mass i x := by
  simp [totalX,LinearMap.sum_apply]

omit [DecidableEq I] in
lemma totalY_apply (y : I → ℝ) : totalY y = ∑ i, y i := by
  simp [totalY,LinearMap.sum_apply]

@[simp] lemma totalX_E (i : I) (b : Reg m i) : totalX (E i b) = ∑ a, b a := by
  rw [totalX_apply, Finset.sum_eq_single i]
  · exact mass_self _ _
  · exact fun _ _ h => mass_other h _
  · simp

@[simp] lemma totalY_e (i : I) : totalY (e i) = 1 := by simp [totalY_apply]

omit [DecidableEq I] [Fintype I] in
@[simp] lemma basis_sum {i : I} (a : Fin (m i)) : ∑ j, f a j = 1 := by simp

variable (G : Graph I m)

lemma ne_edge {i k : I} (h : k ∈ G.out i) : k ≠ i := by
  rintro rfl
  exact G.loopless _ h

lemma block_X_off {i j : I} (h : j ≠ i) (hn : j ∉ G.out i) (b : Reg m i) :
    block j (G.X i b) = 0 := by
  rw [G.X_apply,map_smul,map_sub,block_other h,map_smul,map_sum]
  have he : ∀ k ∈ G.out i, block j (E k (G.M i k b)) = 0 := by
    intro k hk
    exact block_other (show j ≠ k from fun hj => hn (hj ▸ hk)) _
  rw [Finset.sum_eq_zero he]
  simp

lemma block_X_self (i : I) (b : Reg m i) :
    block i (G.X i b) = (1-G.C i)⁻¹ • b := by
  rw [G.X_apply,map_smul,map_sub,block_self,map_smul,map_sum]
  have he : ∀ k ∈ G.out i, block i (E k (G.M i k b)) = 0 :=
    fun k hk => block_other (G.ne_edge hk).symm _
  rw [Finset.sum_eq_zero he]
  simp

lemma block_X_next {i k : I} (h : k ∈ G.out i) (b : Reg m i) :
    block k (G.X i b) = (1-G.C i)⁻¹ • (-(G.c • G.M i k b)) := by
  rw [G.X_apply,map_smul,map_sub,block_other (G.ne_edge h),map_smul,map_sum,
    Finset.sum_eq_single_of_mem k h,block_self,zero_sub]
  exact fun _ _ hj => block_other hj.symm _

lemma X_sum (i : I) (b : Reg m i) : totalX (G.X i b) = ∑ a, b a := by
  rw [G.X_apply,map_smul,map_sub,totalX_E,map_smul,map_sum]
  have he : ∑ k ∈ G.out i, totalX (E k (G.M i k b)) =
      ∑ _k ∈ G.out i, ∑ a, b a := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [totalX_E,G.preserve hk]
  rw [he,Finset.sum_const,nsmul_eq_mul,smul_eq_mul,smul_eq_mul]
  have hc := G.one_sub_C_pos i
  rw [← mul_assoc,← C,← one_sub_mul]
  exact inv_mul_cancel_left₀ hc.ne' _

lemma terminal_totals (p : Pair (Idx m) I) (hp : p ∈ G.terminals) :
    totalX p.1 = 1 ∧ totalY p.2 = 1 := by
  rcases hp with ⟨i,a,rfl⟩|⟨i,k,_,a,rfl⟩
  · simp [A,G.X_sum]
  · norm_num [B,Y]

lemma hull_totals {x : RawX m} {y : I → ℝ} (h : Hull G.terminals x y) :
    totalX x = 1 ∧ totalY y = 1 := by
  constructor
  · apply le_antisymm
    · exact h.prod' totalX 0 1 (-1) (fun p hp _ => (G.terminal_totals p hp).1.le) (by simp)
    · have hn := h.prod' (-totalX) 0 (-1) (-1)
        (fun p hp _ => by simp [(G.terminal_totals p hp).1]) (by simp)
      simpa using hn
  · apply le_antisymm
    · exact h.prod 0 totalY (-1) 1 (fun p hp _ => (G.terminal_totals p hp).2.le) (by simp)
    · have hn := h.prod 0 (-totalY) (-1) (-1)
        (fun p hp _ => by simp [(G.terminal_totals p hp).2]) (by simp)
      simpa using hn

end Graph
end PrivateSampling
end
end

/-! ## GeometryFaces -/
section
/-! Half-space restrictions replacing an explicit convex-hull computation. -/
noncomputable section
namespace PrivateSampling.Graph

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
variable {x : RawX m} {y : I → ℝ} {i k : I}

lemma terminal_pos_y (p : Pair (Idx m) I) (hp : p ∈ G.terminals) (hy : 0 < p.2 i) :
    (∃ a, p = G.A i a) ∨ ∃ k, k ∈ G.out i ∧ ∃ a, p = B i k a := by
  rcases hp with ⟨j,a,rfl⟩|⟨j,k,hk,a,rfl⟩
  · by_cases h : i = j
    · subst j
      exact Or.inl ⟨a,rfl⟩
    · simp [A,h] at hy
  · by_cases h : i = j
    · subst j
      exact Or.inr ⟨k,hk,a,rfl⟩
    by_cases h' : i = k
    · subst k
      norm_num [B,Y_target h] at hy
    · simp [B,Y_other h h'] at hy

lemma terminal_pos_mass (p : Pair (Idx m) I) (hp : p ∈ G.terminals) (hm : 0 < mass i p.1) :
    p.2 = e i ∨ ∃ j, i ∈ G.out j ∧ p.2 = Y j i := by
  rcases hp with ⟨j,a,rfl⟩|⟨j,k,hk,a,rfl⟩
  · by_cases h : i = j
    · subst j
      exact Or.inl rfl
    change 0 < mass i (G.X j (f a)) at hm
    rw [mass_apply] at hm
    by_cases he : i ∈ G.out j
    · simp only [G.block_X_next he,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_neg_distrib, G.preserve he,basis_sum,mul_one] at hm
      exact False.elim (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr (G.one_sub_C_pos j).le) (neg_nonpos.mpr G.pos.le)) hm)
    · simp [G.block_X_off h he] at hm
  · by_cases h : i = k
    · subst k
      exact Or.inr ⟨j,hk,rfl⟩
    · simp [B,mass_other h] at hm

lemma face_nonneg (hf : LeftFace G.terminals i x) (a : Fin (m i)) :
    0 ≤ block i x a := by
  apply hf.nonneg ((LinearMap.proj a).comp (block i))
  intro p hp hy
  change 0 ≤ block i p.1 a
  rcases G.terminal_pos_y p hp hy with ⟨l,rfl⟩|⟨k,hk,l,rfl⟩
  · change 0 ≤ block i (G.X i (f l)) a
    rw [G.block_X_self,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (G.one_sub_C_pos i).le) (by simp; split <;> norm_num)
  · simp [B,block_other (G.ne_edge hk).symm]

lemma face_off (hf : LeftFace G.terminals i x) (hne : k ≠ i) (hn : k ∉ G.out i) :
    block k x = 0 := by
  ext a
  apply hf.eq_zero ((LinearMap.proj a).comp (block k))
  intro p hp hy
  change block k p.1 a = 0
  rcases G.terminal_pos_y p hp hy with ⟨l,rfl⟩|⟨j,hj,l,rfl⟩
  · simp [A,G.block_X_off hne hn]
  · have hkj : k ≠ j := fun he => hn (he ▸ hj)
    simp [B,block_other hkj]

lemma residual_X (hk : k ∈ G.out i) (b : Reg m i) :
    block k (G.X i b) + G.c • G.M i k (block i (G.X i b)) = 0 := by
  rw [G.block_X_next hk,G.block_X_self,map_smul]
  module

lemma face_successor_nonneg (hf : LeftFace G.terminals i x)
    (hz : block i x = 0) (hk : k ∈ G.out i) (a : Fin (m k)) :
    0 ≤ block k x a := by
  let F : RawX m →ₗ[ℝ] Reg m k := block k + G.c • (G.M i k).comp (block i)
  have he : F x = block k x := by simp [F,hz]
  rw [← he]
  apply hf.nonneg ((LinearMap.proj a).comp F)
  intro p hp hy
  change 0 ≤ F p.1 a
  rcases G.terminal_pos_y p hp hy with ⟨l,rfl⟩|⟨j,hj,l,rfl⟩
  · have h : F (G.X i (f l)) = 0 := G.residual_X hk _
    simp [A,h]
  · change 0 ≤ F (E j (f l)) a
    have h : F (E j (f l)) = block k (E j (f l)) := by
      simp [F,block_other (G.ne_edge hj).symm]
    rw [h]
    by_cases hkj : k = j
    · subst j
      rw [block_self]
      simp
      split <;> norm_num
    · simp [block_other hkj]

lemma hull_mass_nonneg (h : Hull G.terminals x y) (hm : 0 < mass i x) (hki : k ≠ i) :
    0 ≤ y k := by
  let r : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  have ht : ∀ p ∈ G.terminals, 0 < mass i p.1 → 0 ≤ r p.2 := by
    intro p hp hx
    change 0 ≤ p.2 k
    rcases G.terminal_pos_mass p hp hx with he|⟨j,_,he⟩
    · simp [he,hki]
    · simp [he,Y,hki]
      split <;> norm_num
  have hn := h.prod (mass i) (-r) 0 0 (fun p hp hx => by simpa using ht p hp hx) hm
  simpa [r] using hn

lemma hull_mass_zero (h : Hull G.terminals x y) (hm : 0 < mass i x) (hki : k ≠ i)
    (hn : i ∉ G.out k) : y k = 0 := by
  let r : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  refine le_antisymm (h.prod (mass i) r 0 0 ?_ hm) (G.hull_mass_nonneg h hm hki)
  intro p hp hx
  change p.2 k ≤ 0
  rcases G.terminal_pos_mass p hp hx with he|⟨j,hj,he⟩
  · simp [he,hki]
  · have hkj : k ≠ j := fun he => hn (he ▸ hj)
    simp [he,Y_other hkj hki]

end PrivateSampling.Graph
end
end

/-! ## GeometryPenalty -/
section
/-! Excluding all competing predecessors by a scalar penalty on the cut. -/
noncomputable section
namespace PrivateSampling
open Set

theorem remove_penalty {Z : Type} [TopologicalSpace Z] {B : Set Z}
    (hB : IsCompact B) (L R : Z → ℝ) (hl : Continuous L) (hr : Continuous R)
    (hn : ∀ z ∈ B, 0 ≤ R z) (a : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ z ∈ B, a + t * R z ≤ L z) :
    ∃ z ∈ B, R z = 0 ∧ a ≤ L z := by
  let S := B ∩ {z | a ≤ L z}
  have hc : IsCompact S := hB.inter_right (isClosed_le continuous_const hl)
  obtain ⟨z, hz, hz'⟩ := h 0 le_rfl
  have hne : S.Nonempty := ⟨z, hz, by simpa using hz'⟩
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne hr.continuousOn
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne hl.continuousOn
  by_cases he : R y = 0
  · exact ⟨y,hy.1,he,hy.2⟩
  have hp := lt_of_le_of_ne (hn y hy.1) (Ne.symm he)
  let t := (L x - a + 1) / R y
  have hxa : a ≤ L x := hx.2
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  obtain ⟨w,hw,hw'⟩ := h t ht
  have hws : w ∈ S := ⟨hw, le_trans (le_add_of_nonneg_right (mul_nonneg ht (hn w hw))) hw'⟩
  have hlo : R y ≤ R w := hmin hws
  have hup : L w ≤ L x := hmax hws
  have hmul : t * R y = L x - a + 1 := div_mul_cancel₀ _ he
  linarith [mul_le_mul_of_nonneg_left hlo ht]

namespace Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
variable {x : RawX m} {y : I → ℝ} {i k : I}

def outside (i : I) := Finset.univ.filter fun j => j ≠ i ∧ j ∉ G.out i

@[simp] lemma outside_iff (i j : I) : j ∈ G.outside i ↔ j ≠ i ∧ j ∉ G.out i := by
  simp [outside]

def tax (i : I) : (I → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ G.outside i, LinearMap.proj j

lemma tax_apply (i : I) (y : I → ℝ) : G.tax i y = ∑ j ∈ G.outside i, y j := by
  simp [tax,LinearMap.sum_apply]

@[simp] lemma tax_e (i : I) : G.tax i (e i) = 0 := by simp [G.tax_apply]

lemma tax_Y (hk : k ∈ G.out i) : G.tax i (Y i k) = 0 := by
  simp [Y,G.tax_apply,hk]

lemma tax_nonneg_coord (h : Hull G.terminals x y) (hf : LeftFace G.terminals i x)
    (hk : k ∈ G.outside i) : 0 ≤ y k := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < mass j x := by
    by_contra! he
    have hsum := Finset.sum_nonpos (s := Finset.univ) (fun j _ => he j)
    rw [← totalX_apply, (G.hull_totals h).1] at hsum
    exact one_pos.not_ge hsum
  apply G.hull_mass_nonneg h hj
  intro he
  subst j
  obtain ⟨hne,hn⟩ := (G.outside_iff _ _).mp hk
  simp [mass_apply,G.face_off hf hne hn] at hj

lemma tax_nonneg (h : Hull G.terminals x y) (hf : LeftFace G.terminals i x) :
    0 ≤ G.tax i y := by
  rw [G.tax_apply]
  exact Finset.sum_nonneg fun _ hj => G.tax_nonneg_coord h hf hj

lemma tax_zero_coord (h : Hull G.terminals x y) (hf : LeftFace G.terminals i x)
    (hz : G.tax i y = 0) (hk : k ∈ G.outside i) : y k = 0 := by
  have hl := Finset.single_le_sum (f := fun j => y j) (fun j hj => G.tax_nonneg_coord h hf hj) hk
  rw [← G.tax_apply,hz] at hl
  exact le_antisymm hl (G.tax_nonneg_coord h hf hk)

def front (i : I) : Set (Pair (Idx m) I) :=
  {z | Hull G.terminals z.1 z.2 ∧ z.2 i = 0 ∧ LeftFace G.terminals i z.1}

lemma compact_front (i : I) : IsCompact (G.front i) := by
  have cd : Continuous (fun z : Pair (Idx m) I => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (hull_compact G.terminals_finite).inter_right
    ((isClosed_eq cd continuous_const).inter (leftFace_closed G.terminals i))

lemma vanish_tax (h : Hull G.terminals x y) (hy : 0 < y i)
    (L : Pair (Idx m) I → ℝ) (hl : BiAffine L) (cl : Continuous L)
    (hp : 0 < L (x,y)) (htax : G.tax i y = 0)
    (ht : ∀ p ∈ G.terminals, 0 < p.2 i → L p = 0) :
    ∃ z ∈ G.front i, G.tax i z.2 = 0 ∧ 0 < L z := by
  let R : Pair (Idx m) I → ℝ := fun z => G.tax i z.2
  have cr : Continuous R := (G.tax i).continuous_of_finiteDimensional.comp continuous_snd
  have hn : ∀ z ∈ G.front i, 0 ≤ R z := fun _ hz => G.tax_nonneg hz.1 hz.2.2
  have hall : ∀ t : ℝ, 0 ≤ t → ∃ z ∈ G.front i, L (x,y)/2 + t * R z ≤ L z := by
    intro t _
    let g (p : Pair (Idx m) I) := L p - t * R p
    have cg : Continuous g := cl.sub (continuous_const.mul cr)
    have hg : BiAffine g := by
      intro A B hab a b he
      have hr : R (a • A + b • B) = a * R A + b * R B := by
        change G.tax i (a • A.2+b • B.2) = _
        rw [map_add,map_smul,map_smul]
        rfl
      simp only [g,hl hab he,hr]
      ring
    have hv : g (x,y) = L (x,y) := by simp [g,R,htax]
    have hz : ∀ p ∈ G.terminals, 0 < p.2 i → g p ≤ 0 := by
      intro p hp' hi
      have he : R p = 0 := by
        rcases G.terminal_pos_y p hp' hi with ⟨a,rfl⟩|⟨k,hk,a,rfl⟩
        · exact G.tax_e _
        · exact G.tax_Y hk
      simp [g,he,ht p hp' hi]
    obtain ⟨z,hz₁,hz₂,hz₃,hz₄⟩ :=
      h.cut G.terminals_finite i g hg cg hz hy (hv.symm ▸ hp)
    rw [hv] at hz₄
    exact ⟨z,⟨hz₁,hz₂,hz₃⟩,le_sub_iff_add_le.mp hz₄⟩
  obtain ⟨z,hz,he,hl'⟩ := remove_penalty (G.compact_front i) L R cl cr hn _ hall
  exact ⟨z,hz,he,(half_pos hp).trans_le hl'⟩

end Graph
end PrivateSampling
end
end

/-! ## GeometryEdge -/
section
/-! A functional test for each individual outgoing edge. -/
noncomputable section
namespace PrivateSampling.Graph
open Set

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
variable {x : RawX m} {y : I → ℝ} {i k : I}

omit [Fintype I] [DecidableEq I] in
lemma block_zero (hn : ∀ a, 0 ≤ block i x a) (hm : mass i x ≤ 0) : block i x = 0 := by
  rw [mass_apply] at hm
  ext a
  exact le_antisymm ((Finset.single_le_sum (f := block i x)
    (fun j _ => hn j) (Finset.mem_univ a)).trans hm) (hn a)

lemma isolate (hk : k ∈ G.out i)
    (h : Hull G.terminals x y) (hi : y i = 0) (hf : LeftFace G.terminals i x)
    (ht : G.tax i y = 0) (hy : y k ≠ 0) :
    x = E k (block k x) ∧ y = e k := by
  have hz : block i x = 0 := by
    apply block_zero (G.face_nonneg hf)
    exact le_of_not_gt fun hm => hy (G.hull_mass_zero h hm (G.ne_edge hk) (G.norev hk))
  have hother (j : I) (hj : j ≠ k) : block j x = 0 := by
    by_cases hji : j = i
    · subst j
      exact hz
    by_cases hjs : j ∈ G.out i
    · exact block_zero (G.face_successor_nonneg hf hz hjs)
        (le_of_not_gt fun hm => hy (G.hull_mass_zero h hm hj.symm (G.siblings hjs hk)))
    exact G.face_off hf hji hjs
  have he : x = E k (block k x) := by
    apply blocks_ext
    intro j
    by_cases hj : j = k
    · subst j
      rw [block_self]
    · rw [hother j hj,block_other hj]
  have hm : 0 < mass k x := by
    have hs := (G.hull_totals h).1
    rw [he,totalX_E] at hs
    rw [mass_apply,hs]
    exact one_pos
  have hrest (j : I) (hj : j ≠ k) : y j = 0 := by
    by_cases hji : j = i
    · exact hji.symm ▸ hi
    by_cases hjs : j ∈ G.out i
    · exact G.hull_mass_zero h hm hj (G.siblings hk hjs)
    exact G.tax_zero_coord h hf ht ((G.outside_iff _ _).mpr ⟨hji,hjs⟩)
  have hyk := (G.hull_totals h).2
  rw [totalY_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun j _ hj => hrest j hj)] at hyk
  refine ⟨he,funext fun j => ?_⟩
  by_cases hj : j = k
  · subst j
    simp [hyk]
  · simp [hrest j hj,hj]

def test (i k : I) (l : Reg m k →ₗ[ℝ] ℝ) (z : Pair (Idx m) I) : ℝ :=
  l (block k z.1) * (z.2 k + z.2 i/2) + G.c * l (G.M i k (block i z.1)) * z.2 i/2

lemma test_continuous (i k : I) (l : Reg m k →ₗ[ℝ] ℝ) : Continuous (G.test i k l) := by
  have hk := (l.comp (block (m:=m) k)).continuous_of_finiteDimensional.comp
    (continuous_fst : Continuous (Prod.fst : Pair (Idx m) I → RawX m))
  have hi := ((l.comp (G.M i k)).comp (block (m:=m) i)).continuous_of_finiteDimensional.comp
    (continuous_fst : Continuous (Prod.fst : Pair (Idx m) I → RawX m))
  have hv (j : I) : Continuous (fun z : Pair (Idx m) I => z.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact (hk.mul ((hv k).add ((hv i).div_const _))).add
    (((continuous_const.mul hi).mul (hv i)).div_const _)

lemma test_affine (i k : I) (l : Reg m k →ₗ[ℝ] ℝ) : BiAffine (G.test i k l) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h a b hab
  have hpair : a • (x,y) + b • (u,v) = (a • x+b • u,a • y+b • v) := rfl
  rw [hpair]
  rcases h with h|h
  · change x = u at h
    subst u
    rw [← add_smul,hab,one_smul]
    simp only [test,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · change y = v at h
    subst v
    rw [← add_smul,hab,one_smul]
    simp only [test,map_add,map_smul,smul_eq_mul]
    ring

lemma test_terminal (hk : k ∈ G.out i) (l : Reg m k →ₗ[ℝ] ℝ)
    (p : Pair (Idx m) I) (hp : p ∈ G.terminals) (hy : 0 < p.2 i) :
    G.test i k l p = 0 := by
  rcases G.terminal_pos_y p hp hy with ⟨a,rfl⟩|⟨j,hj,a,rfl⟩
  · simp only [test,A,G.block_X_next hk,G.block_X_self,map_smul,map_neg,smul_eq_mul]
    simp [G.ne_edge hk]
    ring
  · by_cases he : k = j
    · subst j
      norm_num [test,B,Y_self (G.ne_edge hk),Y_target (G.ne_edge hk),
        block_other (G.ne_edge hk).symm]
    · simp [test,B,block_other he,block_other (G.ne_edge hj).symm]

lemma witness {b : Reg m i} (h : Hull G.terminals (E i b) (e i))
    (hk : k ∈ G.out i) (l : Reg m k →ₗ[ℝ] ℝ) (hp : 0 < l (G.M i k b)) :
    ∃ b' : Reg m k, Hull G.terminals (E k b') (e k) ∧ 0 < l b' := by
  have ht : 0 < G.test i k l (E i b,e i) := by
    simp [test,block_other (G.ne_edge hk)]
    exact mul_pos G.pos hp
  obtain ⟨⟨x,y⟩,⟨hxy,hi,hface⟩,hr,hl⟩ :=
    G.vanish_tax h (i:=i) (by simp) _ (G.test_affine i k l) (G.test_continuous i k l)
      ht (G.tax_e i) (G.test_terminal hk l)
  change y i = 0 at hi
  simp only [test,hi,zero_div,add_zero,mul_zero] at hl
  have hne : y k ≠ 0 := by
    intro he
    simp [he] at hl
  obtain ⟨he,hv⟩ := G.isolate hk hxy hi hface hr hne
  refine ⟨block k x,?_,?_⟩
  · rw [← he,← hv]
    exact hxy
  · change y = e k at hv
    simpa [hv] using hl

lemma hull_sum {b : Reg m i} (h : Hull G.terminals (E i b) (e i)) : ∑ a, b a = 1 := by
  simpa using (G.hull_totals h).1

lemma slice_convex (i : I) :
    Convex ℝ {b : Reg m i | Hull G.terminals (E i b) (e i)} := by
  intro b hb v hv a d ha hd had g hg ht
  rw [map_add,map_smul,map_smul]
  exact ((hg.left (e i)).2 (mem_univ _) (mem_univ _) ha hd had).trans
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hb g hg ht))
      (mul_nonpos_of_nonneg_of_nonpos hd (hv g hg ht)))

lemma slice_closed (i : I) :
    IsClosed {b : Reg m i | Hull G.terminals (E i b) (e i)} := by
  have he : Continuous (fun b : Reg m i => (E i b,e i)) :=
    (E (m:=m) i).continuous_of_finiteDimensional.prodMk continuous_const
  exact (hull_closed G.terminals).preimage he

/-- One specific edge, without restricting any competing predecessors. -/
theorem edge {b : Reg m i} (h : Hull G.terminals (E i b) (e i)) (hk : k ∈ G.out i) :
    Hull G.terminals (E k (G.M i k b)) (e k) := by
  by_contra hn
  obtain ⟨l,r,hl,hgt⟩ := geometric_hahn_banach_closed_point (G.slice_convex k)
    (G.slice_closed k) (x:=G.M i k b) hn
  let s : Reg m k →ₗ[ℝ] ℝ := ∑ a : Fin (m k), LinearMap.proj a
  have hs (v : Reg m k) : s v = ∑ a, v a := by simp [s,LinearMap.sum_apply]
  let L := l.toLinearMap - r • s
  have hpos : 0 < L (G.M i k b) := by
    simpa [L,smul_eq_mul,hs,G.preserve hk,G.hull_sum h] using sub_pos.mpr hgt
  obtain ⟨v,hv,hL⟩ := G.witness h hk L hpos
  have hh : r < l v := by simpa [L,smul_eq_mul,hs,G.hull_sum hv] using hL
  exact (hl v hv).not_ge hh.le

theorem necessary {b : Reg m i} (h : Hull G.terminals (E i b) (e i)) : G.Legal i b := by
  intro j v p
  have hv : Hull G.terminals (E j v) (e j) := by
    induction p with
    | start => exact h
    | step _ he ih => exact G.edge ih he
  refine ⟨fun a => ?_,G.hull_sum hv⟩
  simpa using G.face_nonneg (hv.leftFace (j:=j) (by simp)) a

end PrivateSampling.Graph
end
end

/-! ## OpTransfer -/
section
/-! Pull back the statistical constraints through the inverse affine map. -/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z : Type}

theorem embed_mix (u o x y : X → ℝ) (η a b : ℝ) (hab : a+b=1) :
    embed u o η (a • x + b • y) = a • embed u o η x + b • embed u o η y := by
  ext i
  simp only [embed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (η * o i - u i) * hab

theorem embedPair_mix (u o x y : Pair X Y) (η a b : ℝ) (hab : a+b=1) :
    embedPair u o η (a • x + b • y) = a • embedPair u o η x + b • embedPair u o η y :=
  Prod.ext (embed_mix _ _ _ _ _ _ _ hab) (embed_mix _ _ _ _ _ _ _ hab)

theorem embed_inverse (u o x : X → ℝ) {η : ℝ} (he : η ≠ 0) :
    embed o u η⁻¹ (embed u o η x) = x := by
  ext i
  simp only [embed,add_sub_cancel_left,inv_mul_cancel_left₀ he,add_sub_cancel]

theorem embedPair_inverse (u o x : Pair X Y) {η : ℝ} (he : η ≠ 0) :
    embedPair o u η⁻¹ (embedPair u o η x) = x :=
  Prod.ext (embed_inverse _ _ _ he) (embed_inverse _ _ _ he)

variable [Fintype X] [Fintype Y]

theorem SepConv.embedPair_comp {g : Pair X Y → ℝ} (hg : SepConv g)
    (u o : Pair X Y) (η : ℝ) : SepConv (g ∘ embedPair u o η) := by
  refine SepConv.mk_mix (hg.cont.comp ?_) ?_
  · unfold embedPair embed
    fun_prop
  · intro x y h a b ha hb hab
    simp only [Function.comp_apply, embedPair_mix _ _ _ _ _ _ _ hab]
    apply hg.mix _ ha hb hab
    rcases h with h|h
    · exact Or.inl (congrArg (embed u.1 o.1 η) h)
    · exact Or.inr (congrArg (embed u.2 o.2 η) h)

variable [Fintype Z] [DecidableEq Z]

theorem Statistical.raw_hull {G : X → Y → Z → ℝ} {u : X → ℝ} {v : Y → ℝ}
    {mass : Z → ℝ} {root : Pair X Y} {target : Z → Pair X Y} {η : ℝ}
    (M : Model G u v mass (embedPair (u,v) root η ∘ target)) (he : 0 < η)
    (h : Statistical G) : Hull (Set.range target) root.1 root.2 := by
  intro g hg ht
  have hh := h.hull M _ (hg.embedPair_comp root (u,v) η⁻¹) (by
    rintro _ ⟨z,rfl⟩
    simp only [Function.comp_apply,embedPair_inverse _ _ _ he.ne']
    exact ht _ ⟨z,rfl⟩)
  simpa only [Function.comp_apply, embedPair_root] using hh

namespace Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ}
    (G : Graph I m)

theorem statistical_legal {F : Idx m → I → G.Label → ℝ} {u : RawX m} {v : I → ℝ}
    {mass : G.Label → ℝ} {i : I} {b : Reg m i} {η : ℝ}
    (M : Model F u v mass (embedPair (u,v) (S i b) η ∘ G.target)) (he : 0 < η)
    (h : Statistical F) : G.Legal i b := by
  apply G.necessary
  rw [G.terminal_range]
  exact h.raw_hull M he

end Graph
end PrivateSampling
end
end

/-! ## GeometryWalk -/
section
/-! The split process is a finite alphabet walk, with explicit drift. -/
noncomputable section
namespace PrivateSampling.Graph

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)

lemma weight_nonneg (s : G.State) (a : G.Action) : 0 ≤ G.weight s a := by
  cases s with
  | sync i b h =>
    rcases a with ⟨j,a⟩|k|k
    · simp only [weight]
      split
      · exact mul_nonneg (G.one_sub_C_pos _).le (h.simplex.1 _)
      · exact le_rfl
    · simp only [weight]
      split <;> first | exact G.pos.le | exact le_rfl
    · exact le_rfl
  | afterA i k b h =>
    rcases a with a|j|v <;> norm_num [weight]
  | afterB i k b h =>
    rcases a with ⟨j,a⟩|v
    · simp only [weight]
      split
      · exact h.simplex.1 _
      · exact le_rfl
    · exact le_rfl
  | stop => exact le_rfl

lemma weight_total (s : G.State) (hs : G.mark s = none) : ∑ a, G.weight s a = 1 := by
  cases s with
  | sync i b h =>
    simpa only [mul_one,G.first_total i b h.simplex.2] using G.avg_sync i b h (fun _ => 1)
  | afterA i k b h =>
    have := G.avg_afterA i k b h (fun _ => 1)
    norm_num only [mul_one] at this
    exact this
  | afterB i k b h =>
    simpa only [mul_one,h.simplex.2] using G.avg_afterB i k b h (fun _ => 1)
  | stop => contradiction

def walk : Walk (Idx m) I G.Label G.State G.Action where
  posn := G.point
  mark := G.mark
  next := G.act
  w := G.weight
  nonneg := G.weight_nonneg
  total := G.weight_total
  split := by
    intro s hs
    cases s with
    | sync i b h =>
      left
      constructor
      · intro x
        have he := G.avg_sync i b h (fun t => (G.point t).1 x)
        exact he.trans (G.splitX i b x)
      · rintro (⟨j,a⟩|k|k) hp
        · by_cases hij : j = i
          · subst j
            rfl
          · simp [weight,hij] at hp
        · simp only [act]
          split <;> rfl
        · rfl
    | afterA i k b h =>
      right
      constructor
      · intro y
        exact (G.avg_afterA i k b h (fun t => (G.point t).2 y)).trans (splitY i k.val y)
      · rintro (a|j|u) _
        · rfl
        · rfl
        · cases u <;> rfl
    | afterB i k b h =>
      left
      constructor
      · intro x
        exact (G.avg_afterB i k b h (fun t => (G.point t).1 x)).trans (splitE b x)
      · rintro (⟨j,a⟩|k') _
        · simp only [act]
          split <;> rfl
        · rfl
    | stop => contradiction

def potential : G.State → ℝ
  | .sync _ _ _ => 1
  | .afterA _ _ _ _ => 2
  | .afterB _ _ _ _ => 1
  | .stop _ => 0

theorem ranking (hc : ∀ i, G.C i ≤ 3/8) : G.walk.Ranking G.potential := by
  constructor
  · intro s z h
    cases s <;> simp_all [walk,mark,potential]
  · intro s h
    cases s <;> norm_num [walk,mark,potential] at *
  · intro s hs
    change G.mark s = none at hs
    change ∑ k, G.weight s k * G.potential (G.act s k) ≤ _
    cases s with
    | sync i b h =>
      rw [G.avg_sync]
      simp only [potential,mul_zero,Finset.sum_const_zero,zero_add,← Finset.sum_mul,G.mass_out]
      linarith only [hc i]
    | afterA i k b h => rw [G.avg_afterA]; norm_num [potential]
    | afterB i k b h => rw [G.avg_afterB]; norm_num [potential]
    | stop => contradiction

end PrivateSampling.Graph
end
end

/-! ## OpPrediction -/
section
/-! Extend linear forecasts at synchronized states to all protocol states. -/
noncomputable section
namespace PrivateSampling.Graph
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ}
    (G : Graph I m) (H : (i : I) → G.Label → Reg m i →ₗ[ℝ] ℝ)

def Recursion : Prop :=
  ∀ i z (b : Reg m i), H i z b =
    (∑ a, ((1-G.C i)*b a) * (if G.labelA i a = z then 1 else 0)) +
    ∑ k : G.Succ i, G.c * ((1/2 : ℝ) * (∑ a, G.M i k.val b a *
      (if G.labelB i k a = z then 1 else 0)) +
      (1/2 : ℝ) * H k.val z (G.M i k.val b))

def resolve (i : I) (k : G.Succ i) (b : Reg m k.val) (z : G.Label) : ℝ :=
  ∑ a, b a * (if G.labelB i k a = z then 1 else 0)

def forecast : G.State → G.Label → ℝ
  | .sync i b _, z => H i z b
  | .afterA i k b _, z => 1/2 * G.resolve i k b z + 1/2 * H k.val z b
  | .afterB i k b _, z => G.resolve i k b z
  | .stop j, z => if j = z then 1 else 0

theorem resolve_bound (i : I) (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b)
    (z : G.Label) : |G.resolve i k b z| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← h.simplex.2]
  refine sum_le_sum fun a _ => ?_
  split <;> simp [abs_of_nonneg (h.simplex.1 a), h.simplex.1 a]

theorem forecast_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ s z, |G.forecast H s z| ≤ B := by
  let M := ∑ i, ∑ z, ∑ a, |H i z (f a)|
  have hn : 0 ≤ M := by unfold M; positivity
  have hb (i : I) (z : G.Label) (a : Fin (m i)) : |H i z (f a)| ≤ M := by
    unfold M
    apply le_trans _ (single_le_sum (f := fun j => ∑ y, ∑ a, |H j y (f a)|)
      (fun j _ => by positivity) (mem_univ i))
    apply le_trans _ (single_le_sum (f := fun y => ∑ a, |H i y (f a)|)
      (fun y _ => by positivity) (mem_univ z))
    exact single_le_sum (f := fun b => |H i z (f b)|) (fun b _ => abs_nonneg _) (mem_univ a)
  have hi (i : I) (z : G.Label) (b : Reg m i) (h : G.Legal i b) : |H i z b| ≤ M := by
    calc
      _ = |∑ a, b a * H i z (f a)| := by
        have he := congrArg (H i z) (expand_basis b)
        simp only [map_sum, map_smul, smul_eq_mul] at he
        exact congrArg abs he.symm
      _ ≤ ∑ a, |b a * H i z (f a)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, b a * M := by
        refine sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (h.simplex.1 a)]
        exact mul_le_mul_of_nonneg_left (hb i z a) (h.simplex.1 a)
      _ = M := by rw [← sum_mul, h.simplex.2, one_mul]
  refine ⟨M+1, by linarith, ?_⟩
  intro s z
  cases s with
  | sync i b h => exact (hi i z b h).trans (by linarith)
  | afterA i k b h =>
    simp only [forecast]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    linarith [G.resolve_bound i k b h z, hi k.val z b h]
  | afterB i k b h => exact (G.resolve_bound i k b h z).trans (by linarith)
  | stop j =>
    simp only [forecast]
    split <;> norm_num <;> linarith

theorem forecast_prediction (hr : G.Recursion H) : G.walk.Prediction (G.forecast H) := by
  refine ⟨?_, ?_, G.forecast_bounded H⟩
  · intro s z he j
    cases s <;> simp [walk,mark] at he
    subst z
    rfl
  · intro s he z
    change G.mark s = none at he
    change ∑ k, G.weight s k * G.forecast H (G.act s k) z = _
    cases s with
    | sync i b h =>
      exact (G.avg_sync i b h (fun t => G.forecast H t z)).trans (hr i z b).symm
    | afterA i k b h => exact G.avg_afterA i k b h (fun t => G.forecast H t z)
    | afterB i k b h => exact G.avg_afterB i k b h (fun t => G.forecast H t z)
    | stop => contradiction

end PrivateSampling.Graph
end
end

/-! ## OpEmbedWalk -/
section
/-! Coordinatewise conversion of a raw graph walk into probability vectors. -/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z K S : Type} [Fintype K]

theorem embed_avg (w : K → ℝ) (u x₀ x : X → ℝ) (p : K → X → ℝ)
    (η : ℝ) (hw : ∑ k, w k = 1) (h : ∀ i, ∑ k, w k * p k i = x i) (i : X) :
    ∑ k, w k * embed u x₀ η (p k) i = embed u x₀ η x i := by
  calc
    _ = ∑ k, ((u i - η * x₀ i) * w k + η * (w k * p k i)) := by
      refine sum_congr rfl fun k _ => ?_
      unfold embed
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hw,h]; unfold embed; ring

theorem mix_pos [Fintype X] (w : K → ℝ) (hw : IsProb w)
    (u x₀ x : X → ℝ) (p : K → X → ℝ) (η : ℝ)
    (h : ∀ i, ∑ k, w k * p k i = x i)
    (hp : ∀ k, IsPosProb (embed u x₀ η (p k))) :
    IsPosProb (embed u x₀ η x) := by
  have he := embed_avg w u x₀ x p η hw.total h
  have hh (i : X) : 0 < embed u x₀ η x i := by
    rw [← he]
    by_contra! hneg
    have hn (k : K) : 0 ≤ w k * embed u x₀ η (p k) i :=
      mul_nonneg (hw.nn k) ((hp k).nn i)
    have hz : ∀ k, w k = 0 := by
      intro k
      have hle := (single_le_sum (f:=fun j => w j * embed u x₀ η (p j) i)
        (fun j _ => hn j) (mem_univ k)).trans hneg
      exact (mul_eq_zero.mp (le_antisymm hle (hn k))).resolve_right ((hp k).pos i).ne'
    simpa only [hz,sum_const_zero,zero_ne_one] using hw.total
  refine ⟨⟨fun i => (hh i).le, ?_⟩,hh⟩
  simp_rw [← he]
  rw [sum_comm]
  simp only [← mul_sum,(hp _).total,mul_one,hw.total]

def Walk.shift (W : Walk X Y Z S K) (o root : Pair X Y) (η : ℝ) : Walk X Y Z S K where
  posn s := embedPair o root η (W.posn s)
  mark := W.mark
  next := W.next
  w := W.w
  nonneg := W.nonneg
  total := W.total
  split s hs := by
    rcases W.split s hs with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · left
      exact ⟨embed_avg _ _ _ _ (fun k => (W.posn (W.next s k)).1) _ (W.total s hs) ha,
        fun k hk => congrArg (embed o.2 root.2 η) (hb k hk)⟩
    · right
      exact ⟨embed_avg _ _ _ _ (fun k => (W.posn (W.next s k)).2) _ (W.total s hs) hb,
        fun k hk => congrArg (embed o.1 root.1 η) (ha k hk)⟩

namespace Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
  {u : RawX m} {v : I → ℝ} {mass : G.Label → ℝ} {root : Pair (Idx m) I}
  {η : ℝ} {F : Idx m → I → G.Label → ℝ}

set_option maxHeartbeats 850000 in
theorem interior (M : Model F u v mass (embedPair (u,v) root η ∘ G.target)) :
    (G.walk.shift (u,v) root η).Interior := by
  have hB (i : I) (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b) :
      IsPosProb (embed u root.1 η (E k.val b)) := by
    refine mix_pos b ⟨h.simplex.1,h.simplex.2⟩ u root.1 _
      (fun a => E k.val (f a)) η (splitE b) ?_
    exact fun a => M.hp (G.labelB i k a)
  have hA (i : I) (b : Reg m i) (h : G.Legal i b) :
      IsPosProb (embed u root.1 η (E i b)) := by
    let w : Fin (m i) ⊕ G.Succ i → ℝ := Sum.elim (fun a => (1-G.C i)*b a) (fun _ => G.c)
    let p : Fin (m i) ⊕ G.Succ i → RawX m :=
      Sum.elim (fun a => G.X i (f a)) (fun k => E k.val (G.M i k.val b))
    have hw : IsProb w := by
      constructor
      · rintro (a|k)
        · exact mul_nonneg (G.one_sub_C_pos i).le (h.simplex.1 a)
        · exact G.pos.le
      · rw [Fintype.sum_sum_type]
        exact G.first_total i b h.simplex.2
    refine mix_pos w hw u root.1 _ p η ?_ ?_
    · intro j
      rw [Fintype.sum_sum_type]
      exact G.splitX i b j
    · rintro (a|k)
      · exact M.hp (G.labelA i a)
      · exact hB i k _ (h.next k.property)
  have he (i : I) (b : Reg m i) (h : G.Legal i b) :
      IsPosProb (embed v root.2 η (e i)) := by
    have hb : IsProb b := ⟨h.simplex.1,h.simplex.2⟩
    obtain ⟨a⟩ := hb.nonempty
    exact M.hq (G.labelA i a)
  constructor
  · rintro (⟨i,b,h⟩|⟨i,k,b,h⟩|⟨i,k,b,h⟩|⟨z⟩)
    · exact hA i b h
    · exact hB i k b h
    · exact hB i k b h
    · exact M.hp z
  · intro s
    cases s with
    | sync i b h => exact he i b h
    | afterA i k b h =>
      have hb : IsProb b := ⟨h.simplex.1,h.simplex.2⟩
      obtain ⟨a⟩ := hb.nonempty
      refine mix_pos (fun _ : Bool => (1/2:ℝ)) ?_ v root.2 (e i)
        (fun j => if j then Y i k.val else e k.val) η ?_ ?_
      · exact ⟨fun _ => by norm_num,by norm_num⟩
      · intro j
        simpa using splitY i k.val j
      · rintro (_|_)
        · exact he k.val b h
        · exact M.hq (G.labelB i k a)
    | afterB i k b h =>
      have hb : IsProb b := ⟨h.simplex.1,h.simplex.2⟩
      obtain ⟨a⟩ := hb.nonempty
      exact M.hq (G.labelB i k a)
    | stop z => exact M.hq z

end Graph
end PrivateSampling
end
end

/-! ## Operational -/
section
/-!
The operational equivalence for every finite signed graph of the construction.
The data assumptions are the public kernel identities, a positive affine
scale, the chosen bound on outgoing weight and the linear prediction recursion.
-/
noncomputable section
namespace PrivateSampling.Graph

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ}
    (G : Graph I m) {F : Idx m → I → G.Label → ℝ} {u : RawX m} {v : I → ℝ}
    {mass : G.Label → ℝ} {i : I} {b : Reg m i} {η : ℝ}

set_option maxHeartbeats 900000 in
theorem legal_perfect
    (M : Model F u v mass (embedPair (u,v) (S i b) η ∘ G.target))
    (hc : ∀ j, G.C j ≤ 3/8)
    (H : (j : I) → G.Label → Reg m j →ₗ[ℝ] ℝ)
    (hr : G.Recursion H) (hs : ∀ z, H i z b = mass z)
    (h : G.Legal i b) : Perfect F := by
  let W := G.walk.shift (u,v) (S i b) η
  let s₀ : G.State := .sync i b h
  have hW : W.Interior := G.interior M
  obtain ⟨z₀⟩ := M.hmass.toIsProb.nonempty
  have hstart : W.posn s₀ = (u,v) := embedPair_root _ _ _
  have hleaf : ∀ s z, W.mark s = some z →
      W.posn s = (embedPair (u,v) (S i b) η ∘ G.target) z := by
    intro s z he
    change G.mark s = some z at he
    cases s <;> simp [mark] at he
    subst z
    rfl
  have rank : W.Ranking G.potential := by
    have hh := G.ranking hc
    exact ⟨hh.leaf,hh.active,hh.drift⟩
  have pred : W.Prediction (G.forecast H) := by
    have hh := G.forecast_prediction H hr
    exact ⟨hh.leaf,hh.avg,hh.bounded⟩
  exact ⟨G.Action, inferInstance, inferInstance, Walk.protocol hW s₀ z₀,
    Walk.exact_walk hW s₀ z₀ M hstart hleaf rank pred hs⟩

theorem operational_iff
    (M : Model F u v mass (embedPair (u,v) (S i b) η ∘ G.target))
    (he : 0 < η) (hc : ∀ j, G.C j ≤ 3/8)
    (H : (j : I) → G.Label → Reg m j →ₗ[ℝ] ℝ)
    (hr : G.Recursion H) (hs : ∀ z, H i z b = mass z) :
    (Perfect F ↔ G.Legal i b) ∧ (Statistical F ↔ G.Legal i b) := by
  have forward := G.legal_perfect M hc H hr hs
  have reverse := G.statistical_legal M he
  exact ⟨⟨fun hp => reverse hp.statistical, forward⟩,
    ⟨reverse,fun h => (forward h).statistical⟩⟩

end PrivateSampling.Graph
end
end

/-! ## BridgeBase -/
section
/-! A fixed family of tables on a common finite pair of input alphabets. -/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph Finset

abbrev Out := Idx size ⊕ (Σ i : Vertex, Σ k : {k // k ∈ links i}, Fin (size k.val))

def unifX : Tot := fun _ => (Fintype.card (Idx size) : ℝ)⁻¹
def unifY : Vertex → ℝ := fun _ => (Fintype.card Vertex : ℝ)⁻¹

lemma uniform_prob (D : Type) [Fintype D] (d : D) :
    IsPosProb (fun _ : D => (Fintype.card D : ℝ)⁻¹) := by
  have : Nonempty D := ⟨d⟩
  have hn : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨⟨fun _ => (inv_pos.mpr hn).le, by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']⟩, fun _ => inv_pos.mpr hn⟩

lemma probX : IsPosProb unifX := uniform_prob _ ⟨src,0⟩
lemma probY : IsPosProb unifY := uniform_prob _ src
lemma ratX (x : Idx size) : IsR (unifX x) := (IsR.nat _).inv
lemma ratY (y : Vertex) : IsR (unifY y) := (IsR.nat _).inv

lemma ratE (i : Vertex) (b : Reg size i) (hb : ∀ a, IsR (b a)) (x : Idx size) :
    IsR (E i b x) := by
  simp only [E,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · exact hb _
  · exact IsR.zero

lemma rat_e (i y : Vertex) : IsR (e i y) := by
  rw [e_apply]
  exact IsR.ite IsR.one IsR.zero

lemma rat_f {i : Vertex} (a a' : Fin (size i)) : IsR (f (m:=size) (i:=i) a a') := by
  rw [f_apply]
  exact IsR.ite IsR.one IsR.zero

namespace Machine
variable (A : Machine)

set_option linter.concreteInstances false
variable [Speed]

def law (π : Dist) (hp : Prob π) (h : Tot) (η : ℝ) :
    Idx size → Vertex → Out → ℝ :=
  kernel unifX unifY (fun z => (A.network π hp).payout z h)
    (embedPair (unifX,unifY) (S src seed) η ∘ (A.network π hp).target)

variable (π : Dist) (hp : Prob π)

lemma c_rat : IsR (A.network π hp).c := Speed.rat

lemma C_rat (i : Vertex) : IsR ((A.network π hp).C i) :=
  (A.c_rat π hp).mul (IsR.nat _)

lemma target_rat_x (hπ : ∀ i, IsR (π i)) (z : Out) (x : Idx size) :
    IsR (((A.network π hp).target z).1 x) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · change IsR ((A.network π hp).X i (f a) x)
    rw [X_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
    refine (IsR.one.sub (A.C_rat π hp i)).inv.mul
      ((ratE i _ (rat_f a) x).sub ((A.c_rat π hp).mul (IsR.sum _ ?_)))
    intro k _
    exact ratE k _ (A.edge_rat π hπ i k _ (rat_f a)) x
  · exact ratE k.val _ (rat_f a) x

lemma target_rat_y (z : Out) (y : Vertex) : IsR (((A.network π hp).target z).2 y) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · exact rat_e _ _
  · exact ((IsR.ofNat 2).mul (rat_e i y)).sub (rat_e k.val y)

lemma payout_rat (hπ : ∀ i, IsR (π i)) (h : Tot) (hh : ∀ i, IsR (h i)) (z : Out) :
    IsR ((A.network π hp).payout z h) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · exact (IsR.one.sub (A.C_rat π hp i)).mul (hh ⟨i,a⟩)
  · exact ((A.c_rat π hp).div (IsR.ofNat 2)).mul
      (A.edge_rat π hπ i k.val (block i h) (fun b => hh ⟨i,b⟩) a)

theorem law_rational (h : Tot) (η : ℝ) (he : IsR η) (hπ : ∀ i, IsR (π i))
    (hh : ∀ i, IsR (h i)) (x : Idx size) (y : Vertex) (z : Out) :
    IsR (A.law π hp h η x y z) := by
  have hx := (ratX x).add (he.mul ((A.target_rat_x π hp hπ z x).sub
    (ratE src seed (fun _ => IsR.one) x)))
  have hy := (ratY y).add (he.mul ((A.target_rat_y π hp z y).sub (rat_e src y)))
  exact (((A.payout_rat π hp hπ h hh z).mul hx).mul hy).div ((ratX x).mul (ratY y))

end Machine
end PrivateSampling.Reduction
end
end

/-! ## BridgeAffine -/
section
/-! The dependence on the starting law is affine. The only moving terminal
has fixed mass. All other output locations are constant. -/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph Finset

theorem mix_constant {D : Type} [AddCommMonoid D] [Module ℝ D]
    (α : Dist) (hs : ∑ j, α j = 1) (x : D) : x = ∑ j, α j • x := by
  rw [← sum_smul,hs,one_smul]

theorem mix_scalar (α : Dist) (hs : ∑ j, α j = 1) (a b : ℝ) (t : Dist) :
    a + b * (∑ j, α j * t j) = ∑ j, α j * (a + b * t j) := by
  have he : a = ∑ j, α j * a := mix_constant α hs a
  calc
    _ = (∑ j, α j * a) + ∑ j, b * (α j * t j) :=
      congrArg₂ (· + ·) he (mul_sum _ _ _)
    _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

theorem mix_encoding (π : Dist) (α : Dist) (π' : Letter → Dist)
    (hs : ∑ j, α j = 1) (hm : π = ∑ j, α j • π' j) :
    encoding (π,1) = ∑ j, α j • encoding (π' j,1) := by
  have he : (π,(1:ℝ)) = ∑ j, α j • (π' j,(1:ℝ)) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.smul_fst] using hm
    · simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,mul_one,hs]
  rw [he,map_sum]
  simp only [map_smul]

namespace Machine
variable (A : Machine) (π : Dist) (hp : Prob π)

theorem edge_core (v : Node) (k : Vertex) (q : Dist) :
    A.edge π (some v) k = A.edge q (some v) k := by cases k <;> rfl

def tag (z : Out) : Vertex → ℝ :=
  match z with
  | .inl ⟨i,_⟩ => e i
  | .inr ⟨i,k,_⟩ => Y i k.val
set_option linter.concreteInstances false
variable [Speed]

theorem target_tag (z : Out) : ((A.network π hp).target z).2 = tag z := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩ <;> rfl

/-- Removing the proof argument of network instances before comparing two
different starts keeps every comparison in one fixed finite space. -/
def rawPoint (z : Out) : Tot :=
  match z with
  | .inl ⟨i,a⟩ => (1 - Speed.c * (links i).card : ℝ)⁻¹ •
      (E i (f a) - (Speed.c:ℝ) • ∑ k ∈ links i, E k (A.edge π i k (f a)))
  | .inr ⟨_,k,a⟩ => E k.val (f a)

theorem rawPoint_eq (z : Out) : ((A.network π hp).target z).1 = A.rawPoint π z := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · exact (A.network π hp).X_apply i (f a)
  · rfl

def pay (h : Tot) (z : Out) : ℝ :=
  match z with
  | .inl ⟨i,a⟩ => (1 - Speed.c * (links i).card) * h ⟨i,a⟩
  | .inr ⟨i,k,a⟩ => (Speed.c / 2) * (A.edge π i k.val (block i h)) a

theorem pay_eq (h : Tot) (z : Out) : (A.network π hp).payout z h = A.pay π h z := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩ <;> rfl

theorem law_formula (h : Tot) (η : ℝ) (x : Idx size) (y : Vertex) (z : Out) :
    A.law π hp h η x y z =
    A.pay π h z * embed unifX (E src seed) η (A.rawPoint π z) x *
      embed unifY (e src) η (tag z) y / (unifX x * unifY y) := by
  change (A.network π hp).payout z h *
    embed unifX (E src seed) η ((A.network π hp).target z).1 x *
    embed unifY (e src) η ((A.network π hp).target z).2 y / _ = _
  rw [A.rawPoint_eq,A.target_tag,A.pay_eq]

omit [Speed] in
theorem edge_mix (i k : Vertex) (b : Reg size i) (α : Dist) (π' : Letter → Dist)
    (hs : ∑ j, α j = 1) (hm : π = ∑ j, α j • π' j) :
    A.edge π i k b = ∑ j, α j • A.edge (π' j) i k b := by
  cases i with
  | none =>
    cases k with
    | none => exact mix_constant α hs _
    | some k =>
      change b 0 • encoding (π,1) = ∑ j, α j • b 0 • encoding (π' j,1)
      rw [mix_encoding π α π' hs hm,Finset.smul_sum]
      exact sum_congr rfl (fun j _ => smul_comm _ _ _)
  | some v =>
    calc
      _ = ∑ j, α j • A.edge π (some v) k b := mix_constant α hs _
      _ = _ := by
        exact sum_congr rfl fun j _ => by rw [A.edge_core π v k (π' j)]

theorem rawPoint_mix (α : Dist) (π' : Letter → Dist)
    (hs : ∑ j, α j = 1) (hm : π = ∑ j, α j • π' j) (z : Out) :
    A.rawPoint π z = ∑ j, α j • A.rawPoint (π' j) z := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · let d := (1-Speed.c*(links i).card)⁻¹
    let e₀ := E (m:=size) i (f a)
    let w (q : Dist) := ∑ k ∈ links i, E k (A.edge q i k (f a))
    have hw : w π = ∑ j, α j • w (π' j) := by
      unfold w
      simp_rw [Finset.smul_sum]
      rw [sum_comm (f:=fun j k => α j • E k (A.edge (π' j) i k (f a)))]
      refine sum_congr rfl fun k _ => ?_
      rw [A.edge_mix π i k (f a) α π' hs hm,map_sum]
      simp only [map_smul]
    change d • (e₀ - (Speed.c:ℝ) • w π) =
      ∑ j, α j • d • (e₀ - (Speed.c:ℝ) • w (π' j))
    ext x
    rw [hw]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Finset.sum_apply]
    have ht := mix_scalar α hs (d * e₀ x) (-(d * (Speed.c)))
      (fun j => w (π' j) x)
    calc
      _ = d * e₀ x + -(d * (Speed.c)) * (∑ j, α j * w (π' j) x) := by ring
      _ = _ := ht.trans (sum_congr rfl fun j _ => by ring)
  · exact mix_constant α hs (E k.val (f a))

theorem rawPoint_core (q : Dist) (v : Node) (a : Fin (size (some v))) :
    A.rawPoint π (.inl ⟨some v,a⟩) = A.rawPoint q (.inl ⟨some v,a⟩) := by
  simp only [rawPoint]
  have he (k : Vertex) := A.edge_core π v k q
  simp_rw [he]

theorem pay_mix (h : Tot) (α : Dist) (π' : Letter → Dist) (h' : Letter → Tot)
    (hs : ∑ j, α j = 1) (hm : π = ∑ j, α j • π' j)
    (hh : h = ∑ j, α j • h' j)
    (hsrc : block src h = seed) (hsrc' : ∀ j, block src (h' j) = seed) (z : Out) :
    A.pay π h z = ∑ j, α j * A.pay (π' j) (h' j) z := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · simp only [pay,hh,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp only [pay]
    have hed : A.edge π i k.val (block i h) =
        ∑ j, α j • A.edge (π' j) i k.val (block i (h' j)) := by
      cases i with
      | none =>
        change A.edge π src k.val (block src h) =
          ∑ j, α j • A.edge (π' j) src k.val (block src (h' j))
        simp_rw [hsrc,hsrc']
        exact A.edge_mix π src k.val seed α π' hs hm
      | some v =>
        rw [hh,map_sum,map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_smul,map_smul,A.edge_core π v k.val (π' j)]
    rw [hed]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring

end Machine
end PrivateSampling.Reduction
end
end

/-! ## BridgeMix -/
section
/-! Prescribed tables are rational mixtures of the seven unit-start tables. -/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph Finset

theorem mix_product (α : Dist) (a b c d : ℝ) (u v : Dist)
    (ha : a = ∑ j, α j * u j) (hb : b = ∑ j, α j * v j)
    (hc : (∀ j, u j = a) ∨ (∀ j, v j = b)) :
    a*b*c/d = ∑ j, α j * (u j * v j * c / d) := by
  rcases hc with h|h
  · simp_rw [h]
    rw [hb,mul_sum,sum_mul,sum_div]
    exact sum_congr rfl fun j _ => by ring
  · simp_rw [h]
    rw [ha,sum_mul,sum_mul,sum_div]
    exact sum_congr rfl fun j _ => by ring

def atom (j : Letter) : Dist := fun i => if i = j then 1 else 0
theorem atom_prob (j : Letter) : Prob (atom j) :=
  ⟨fun i => by unfold atom; split <;> norm_num,by simp [atom,wt]⟩
theorem atom_mix (π : Dist) : π = ∑ j, π j • atom j := by
  ext j
  simp [Finset.sum_apply,atom,mul_ite]

set_option linter.concreteInstances false
variable [Speed]

namespace Machine
variable (A : Machine) (π : Dist) (hp : Prob π)

theorem law_affine (h : Tot) (η : ℝ) (α : Dist) (π' : Letter → Dist)
    (hp' : ∀ j, Prob (π' j)) (h' : Letter → Tot)
    (hs : ∑ j, α j = 1) (hm : π = ∑ j, α j • π' j)
    (hh : h = ∑ j, α j • h' j)
    (hsrc : block src h = seed) (hsrc' : ∀ j, block src (h' j) = seed)
    (x : Idx size) (y : Vertex) (z : Out) :
    A.law π hp h η x y z = ∑ j, α j * A.law (π' j) (hp' j) (h' j) η x y z := by
  simp only [A.law_formula]
  refine mix_product α _ _ _ _ (fun j => A.pay (π' j) (h' j) z)
    (fun j => embed unifX (E src seed) η (A.rawPoint (π' j) z) x)
    (A.pay_mix π h α π' h' hs hm hh hsrc hsrc' z) ?_ ?_
  · have hx : ∀ i, ∑ j, α j * A.rawPoint (π' j) z i = A.rawPoint π z i := by
      intro i
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        (congrFun (A.rawPoint_mix π α π' hs hm z) i).symm
    exact (embed_avg α unifX (E src seed) (A.rawPoint π z)
      (fun j => A.rawPoint (π' j) z) η hs hx x).symm
  · rcases z with ⟨(_|v),a⟩|⟨i,k,a⟩
    · left
      intro j
      have hz : h' j ⟨src,a⟩ = h ⟨src,a⟩ := congrFun ((hsrc' j).trans hsrc.symm) a
      exact congrArg ((1-Speed.c*(links src).card)*·) hz
    · right
      intro j
      rw [A.rawPoint_core (π' j) π v a]
    · exact Or.inr (fun _ => rfl)

end Machine
end PrivateSampling.Reduction
end
end

/-! ## Bridge -/
section
/-!
One rational scale for the entire closed simplex of starts.
The finite set of tests defining the scale consists of the seven corners.
-/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph Finset

theorem finite_scale {D : Type} [Finite D] (gap : D → ℝ) (a : ℝ) (ha : 0 < a) :
    ∃ η : ℝ, IsR η ∧ 0 < η ∧ ∀ i, η * |gap i| ≤ a := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => |gap i|)).bddAbove
  have h : 0 < |B|+1 := by positivity
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_pos ha h)
  refine ⟨q,IsR.rat q,hq,?_⟩
  intro i
  have hle : |gap i| ≤ B := hB ⟨i,rfl⟩
  exact (mul_le_mul_of_nonneg_left
    (hle.trans ((le_abs_self B).trans (by linarith))) hq.le).trans
    ((lt_div_iff₀ h).mp hq').le

set_option linter.concreteInstances false
variable [Speed]

namespace Machine
variable (A : Machine)

def Scaled (η : ℝ) : Prop :=
  (∀ π, Prob π → ∀ z x,
    unifX x / 2 ≤ embed unifX (E src seed) η (A.rawPoint π z) x ∧
    embed unifX (E src seed) η (A.rawPoint π z) x ≤ 2 * unifX x) ∧
  ∀ z y, unifY y / 2 ≤ embed unifY (e src) η (tag z) y ∧
    embed unifY (e src) η (tag z) y ≤ 2 * unifY y

theorem exists_scale : ∃ η : ℝ, IsR η ∧ 0 < η ∧ A.Scaled η := by
  let gap : (Letter × Out × Idx size) ⊕ (Out × Vertex) → ℝ :=
    Sum.elim (fun p => A.rawPoint (atom p.1) p.2.1 p.2.2 - E src seed p.2.2)
      (fun p => tag p.1 p.2 - e src p.2)
  let μ := min (unifX ⟨src,0⟩ / 2) (unifY src / 2)
  have hμ : 0 < μ := lt_min (half_pos (probX.pos _)) (half_pos (probY.pos _))
  obtain ⟨η,he,hη,hB⟩ := finite_scale gap μ hμ
  refine ⟨η,he,hη,?_,?_⟩
  · intro π hp z x
    have hb (j : Letter) : unifX x / 2 ≤ embed unifX (E src seed) η (A.rawPoint (atom j) z) x ∧
        embed unifX (E src seed) η (A.rawPoint (atom j) z) x ≤ 2 * unifX x :=
      embed_bounds (probX.pos _) hη.le le_rfl
        ((hB (.inl (j,z,x))).trans (min_le_left _ _))
    have hx : ∀ i, ∑ j, π j * A.rawPoint (atom j) z i = A.rawPoint π z i := by
      intro i
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        (congrFun (A.rawPoint_mix π π atom hp.2 (atom_mix π) z) i).symm
    rw [← embed_avg π unifX (E src seed) (A.rawPoint π z)
      (fun j => A.rawPoint (atom j) z) η hp.2 hx x]
    constructor
    · calc
        _ = ∑ j, π j * (unifX x/2) := mix_constant π hp.2 _
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j).1 (hp.1 j)
    · calc
        _ ≤ ∑ j, π j * (2*unifX x) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j).2 (hp.1 j)
        _ = _ := (mix_constant π hp.2 _).symm
  · intro z y
    exact embed_bounds (probY.pos _) hη.le le_rfl
      ((hB (.inr (z,y))).trans (min_le_right _ _))

theorem scaled_model {η : ℝ} (hη : A.Scaled η) (π : Dist) (hp : Prob π) (h : Tot)
    (hflow : (A.network π hp).residual h = E src seed)
    (hpos : ∀ z, 0 < (A.network π hp).payout z h) :
    Model (A.law π hp h η) unifX unifY (fun z => (A.network π hp).payout z h)
      (embedPair (unifX,unifY) (S src seed) η ∘ (A.network π hp).target) := by
  have hseed : ∑ a, seed a = 1 := by simp [seed,size]
  have hm : IsPosProb (fun z => (A.network π hp).payout z h) :=
    ⟨⟨fun z => (hpos z).le,(A.network π hp).normalize_mass h src seed hflow hseed⟩,hpos⟩
  apply Model.of_raw unifX unifY _ (S src seed) _ η probX probY hm
    (A.network π hp).sum_target_x (A.network π hp).sum_target_y
    ((sum_E src seed).trans hseed) (by simp [S]) ((A.network π hp).normalize_tensor h src seed hflow)
  · intro z x
    rw [A.rawPoint_eq π hp z]
    exact (half_pos (probX.pos x)).trans_le (hη.1 π hp z x).1
  · intro z y
    rw [A.target_tag π hp z]
    exact (half_pos (probY.pos y)).trans_le (hη.2 z y).1

theorem scaled_lower {η : ℝ} (hη : A.Scaled η) (π : Dist) (hp : Prob π) (h : Tot)
    (hpos : ∀ z, 0 < (A.network π hp).payout z h) (x : Idx size) (y : Vertex) (z : Out) :
    (A.network π hp).payout z h / 4 ≤ A.law π hp h η x y z := by
  have hm := hpos z
  rw [A.pay_eq] at hm
  rw [A.law_formula,A.pay_eq,le_div_iff₀ (mul_pos (probX.pos x) (probY.pos y))]
  calc
    _ = A.pay π h z * (unifX x/2) * (unifY y/2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hη.1 π hp z x).1 hm.le)
      (hη.2 z y).1 (half_pos (probY.pos y)).le
      (mul_nonneg hm.le ((half_pos (probX.pos x)).le.trans (hη.1 π hp z x).1))

theorem common_scale : ∃ η : ℝ, IsR η ∧ 0 < η ∧
    ∀ (π : Dist) (hp : Prob π) (h : Tot),
      (A.network π hp).residual h = E src seed →
      (∀ z, 0 < (A.network π hp).payout z h) →
      Model (A.law π hp h η) unifX unifY (fun z => (A.network π hp).payout z h)
        (embedPair (unifX,unifY) (S src seed) η ∘ (A.network π hp).target) ∧
      ∀ x y z, (A.network π hp).payout z h / 4 ≤ A.law π hp h η x y z := by
  obtain ⟨η,he,hp,hη⟩ := A.exists_scale
  exact ⟨η,he,hp,fun π hh h hf hl =>
    ⟨A.scaled_model hη π hh h hf hl,A.scaled_lower hη π hh h hl⟩⟩

end Machine
end PrivateSampling.Reduction
end
end

/-! ## BridgeCode -/
section
/-! One bit at the source, four bits for a core choice, one bit for
the second split, three for the last. -/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph Finset

theorem code_range {K D : Type} [Fintype D] (U : Set K) (f : D → K) (n : ℕ)
    (hp : U ⊆ Set.range f) (hc : Fintype.card D ≤ 2 ^ n) :
    ∃ enc : K → (Fin n → Bool), Set.InjOn enc U := by
  classical
  let R := univ.image f
  have h : Fintype.card ↥R ≤ Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (card_image_le.trans (card_univ.trans_le hc))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let enc (k : K) := if hk : k ∈ R then e ⟨k,hk⟩ else fun _ => false
  have hr : ∀ k ∈ U, k ∈ R := by
    intro k hk
    obtain ⟨d,rfl⟩ := hp hk
    exact mem_image.mpr ⟨d,mem_univ _,rfl⟩
  refine ⟨enc,?_⟩
  intro a ha b hb he
  simp only [enc,hr a ha,hr b hb,dite_true] at he
  exact congrArg Subtype.val (e.injective he)

variable (G : Graph Vertex size)

def width : G.State → ℕ
  | .sync i _ _ => if i = src then 1 else 4
  | .afterA _ _ _ _ => 1
  | .afterB _ _ _ _ => 3
  | .stop _ => 1

set_option linter.concreteInstances false
variable [Speed]

def credit : G.State → ℝ
  | .sync i _ _ => if i = src then 1 + (24/5)*Speed.c else 23/5
  | .afterA _ _ _ _ => 24/5
  | .afterB _ _ _ _ => 3
  | .stop _ => 0

omit [Speed] in
lemma code_at (hout : G.out = links)
    (s : G.State) (ha : G.mark s = none) :
    ∃ enc : G.Action → (Fin (width G s) → Bool), Set.InjOn enc {k | 0 < G.weight s k} := by
  cases s with
  | sync i b h =>
    let f : Fin (size i) ⊕ G.Succ i → G.Action :=
      Sum.elim (fun a => .inl ⟨i,a⟩) (fun k => .inr (.inl k.val))
    refine code_range _ f _ ?_ ?_
    · rintro (⟨j,a⟩|k|u) hk
      · by_cases e : j = i
        · subst j
          exact ⟨.inl a,rfl⟩
        · simp [weight,e] at hk
      · by_cases e : k ∈ G.out i
        · exact ⟨.inr ⟨k,e⟩,rfl⟩
        · simp [weight,e] at hk
      · simp [weight] at hk
    · rw [Fintype.card_sum,Fintype.card_fin,show Fintype.card (G.Succ i) = (G.out i).card
        from Fintype.card_coe _,hout]
      cases i with
      | none => norm_num [links,size,width]
      | some v => rw [links_card]; norm_num [size,width]
  | afterA i k b h =>
    refine code_range _ (fun u : Bool => .inr (.inr u)) _ ?_ (by norm_num [width])
    rintro (a|j|u) hk
    · simp [weight] at hk
    · simp [weight] at hk
    · exact ⟨u,rfl⟩
  | afterB i k b h =>
    refine code_range _ (fun a => .inl ⟨k.val,a⟩) _ ?_ ?_
    · rintro (⟨j,a⟩|p) hk
      · by_cases e : j = k.val
        · subst j
          exact ⟨a,rfl⟩
        · simp [weight,e] at hk
      · simp [weight] at hk
    · rw [Fintype.card_fin,width]
      have hl : ∀ j, size j ≤ 8 := by rintro (_|v) <;> norm_num [size]
      exact hl k.val
  | stop => contradiction

lemma budget (hout : G.out = links) (hc : G.c = Speed.c) :
    G.walk.Budget (width G) (credit G) where
  leaf := by
    intro s z h
    cases s <;> simp_all [walk,mark,credit]
  live := by
    intro s h
    cases s <;> norm_num [walk,mark,credit] at *
    split <;> norm_num; linarith [Speed.pos]
  range := by
    intro s
    cases s <;> norm_num [width]
    split <;> norm_num
  code := code_at G hout
  drift := by
    intro s h
    change G.mark s = none at h
    change (width G s : ℝ) + ∑ k, G.weight s k * credit G (G.act s k) ≤ _
    cases s with
    | sync i b hb =>
      rw [G.avg_sync]
      simp only [credit,width,mul_zero,sum_const_zero,zero_add,← sum_mul]
      rw [G.mass_out,C,hout,hc]
      cases i with
      | none => norm_num [links]; linarith
      | some v => rw [links_card]; norm_num; linarith [Speed.small]
    | afterA i k b hb =>
      rw [G.avg_afterA]
      norm_num [width,credit]
      split <;> norm_num; linarith [Speed.small]
    | afterB i k b hb => rw [G.avg_afterB]; norm_num [width,credit]
    | stop => contradiction

end PrivateSampling.Reduction
end
end

/-! ## BridgeRat -/
section
/-! Rational likelihoods give rational transition probabilities by division
on all non-null histories. All terminal decisions in this protocol are deterministic. -/
noncomputable section
namespace PrivateSampling

variable {X Y Z K S : Type} [Fintype Z]

structure Protocol.Rational (P : Protocol X Y Z K) : Prop where
  la : ∀ t x, IsR (P.a t x)
  lb : ∀ t y, IsR (P.b t y)
  oa : ∀ t x z, IsR (P.oa t x z)
  ob : ∀ t y z, IsR (P.ob t y z)

theorem Protocol.Rational.transitions {P : Protocol X Y Z K} (h : P.Rational)
    (t : List K) (k : K) (x : X) (y : Y) :
    IsR (P.a (k::t) x / P.a t x) ∧ IsR (P.b (k::t) y / P.b t y) :=
  ⟨(h.la _ _).div (h.la _ _),(h.lb _ _).div (h.lb _ _)⟩

namespace Walk
variable [Fintype K] [Fintype X] [Fintype Y] [DecidableEq Z]
  {W : Walk X Y Z S K} (h : W.Interior) (s₀ : S) (z₀ : Z)

theorem rational (Q : S → Prop) (hs : Q s₀) (hq : ∀ s, Q s → ∀ k, Q (W.next s k))
    (hw : ∀ s, Q s → ∀ k, IsR (W.w s k))
    (hx : ∀ s, Q s → ∀ x, IsR ((W.posn s).1 x))
    (hy : ∀ s, Q s → ∀ y, IsR ((W.posn s).2 y)) :
    (protocol h s₀ z₀).Rational := by
  classical
  have qt (t : List K) : Q (W.state s₀ t) := by
    induction t with
    | nil => exact hs
    | cons k t ih => exact hq _ ih k
  refine ⟨?_,?_,fun _ _ _ => IsR.ite IsR.one IsR.zero,fun _ _ _ => IsR.ite IsR.one IsR.zero⟩
  · intro t x
    change IsR (W.likeA s₀ t x)
    induction t with
    | nil => exact IsR.one
    | cons k t ih => exact ih.mul (IsR.ite
        (((hw _ (qt t) k).mul (hx _ (hq _ (qt t) k) x)).div (hx _ (qt t) x)) IsR.one)
  · intro t y
    change IsR (W.likeB s₀ t y)
    induction t with
    | nil => exact IsR.one
    | cons k t ih => exact ih.mul (IsR.ite IsR.one
        (((hw _ (qt t) k).mul (hy _ (hq _ (qt t) k) y)).div (hy _ (qt t) y)))

end Walk

namespace Reduction
open PrivateSampling.Graph
variable (G : Graph Vertex size)

def qstate : G.State → Prop
  | .sync _ b _ => ∀ a, IsR (b a)
  | .afterA _ _ b _ => ∀ a, IsR (b a)
  | .afterB _ _ b _ => ∀ a, IsR (b a)
  | .stop _ => True

lemma qstate_next (he : ∀ i k b, (∀ a, IsR (b a)) → ∀ j, IsR (G.M i k b j))
    (s : G.State) (hs : qstate G s) (k : G.Action) : qstate G (G.act s k) := by
  cases s with
  | sync i b h =>
    rcases k with ⟨j,a⟩|k|u
    · exact True.intro
    · rw [act]
      split
      · exact he i k b hs
      · exact hs
    · exact hs
  | afterA i l b h =>
    rcases k with a|j|u
    · exact hs
    · exact hs
    · cases u <;> exact hs
  | afterB i l b h =>
    rcases k with ⟨j,a⟩|u
    · rw [act]
      split
      · exact True.intro
      · exact hs
    · exact hs
  | stop z => exact True.intro

lemma qstate_weight (hc : IsR G.c)
    (s : G.State) (hs : qstate G s) (k : G.Action) : IsR (G.weight s k) := by
  cases s with
  | sync i b h =>
    rcases k with ⟨j,a⟩|k|u
    · rw [weight]
      split
      · exact (IsR.one.sub (hc.mul (IsR.nat _))).mul (hs _)
      · exact IsR.zero
    · exact IsR.ite hc IsR.zero
    · exact IsR.zero
  | afterA i l b h =>
    rcases k with a|j|u
    · exact IsR.zero
    · exact IsR.zero
    · exact IsR.one.div (IsR.ofNat 2)
  | afterB i l b h =>
    rcases k with ⟨j,a⟩|u
    · rw [weight]
      split
      · exact hs _
      · exact IsR.zero
    · exact IsR.zero
  | stop z => exact IsR.zero

lemma qstate_x (ht : ∀ z x, IsR ((G.target z).1 x)) (s : G.State)
    (hs : qstate G s) (x : Idx size) : IsR ((G.point s).1 x) := by
  cases s with
  | sync i b h => exact ratE i b hs x
  | afterA i k b h => exact ratE k.val b hs x
  | afterB i k b h => exact ratE k.val b hs x
  | stop z => exact ht z x

lemma qstate_y (ht : ∀ z y, IsR ((G.target z).2 y)) (s : G.State)
    (y : Vertex) : IsR ((G.point s).2 y) := by
  cases s with
  | sync i b h => exact rat_e i y
  | afterA i k b h => exact rat_e i y
  | afterB i k b h => exact ((IsR.ofNat 2).mul (rat_e i y)).sub (rat_e k.val y)
  | stop z => exact ht z y

lemma qprotocol {η : ℝ} (hr : IsR η) (hc : IsR G.c)
    (he : ∀ i k b, (∀ a, IsR (b a)) → ∀ j, IsR (G.M i k b j))
    (hx : ∀ z x, IsR ((G.target z).1 x)) (hy : ∀ z y, IsR ((G.target z).2 y))
    (h : (G.walk.shift (unifX,unifY) (Graph.S src seed) η).Interior)
    (hs : G.Legal src seed) (z₀ : G.Label) :
    (Walk.protocol h (.sync src seed hs) z₀).Rational := by
  apply Walk.rational h (.sync src seed hs) z₀ (qstate G) (show ∀ a, IsR (seed a) from fun _ => IsR.one)
    (qstate_next G he) (qstate_weight G hc)
  · intro s hq x
    exact (ratX x).add (hr.mul ((qstate_x G hx s hq x).sub
      (ratE src seed (fun _ => IsR.one) x)))
  · intro s _ y
    exact (ratY y).add (hr.mul ((qstate_y G hy s y).sub (rat_e src y)))

end Reduction
end PrivateSampling
end
end

/-! ## Minimum -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

lemma coord_le (p : Dist) (hp : ∀ i, 0 ≤ p i) (i : Letter) : p i ≤ wt p :=
  Finset.single_le_sum (f:=p) (fun j _ => hp j) (Finset.mem_univ i)

lemma seven_min {f : Letter → ℝ} {t : ℝ} (h : ∀ j, t ≤ f j) : 7*t ≤ ∑ j, f j := by
  simpa [Letter] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)

lemma flag_pos (v : Node) : 0 ≤ flag v := by unfold flag; split <;> norm_num

namespace Machine
variable (A : Machine)
lemma least (j : Letter) (p : Dist) (t : ℝ) (ht : t < 0) (hp : ∀ i, t ≤ p i)
    (i : Letter) : 7*t ≤ A.act j p i := by
  have hc := coord_le _ (A.positive j (fun _ => 1) (fun _ => zero_le_one)) i
  rw [A.preserve,show wt (fun _ => 1) = 7 by simp [wt]] at hc
  have hh := A.positive j (p - t • (fun _ => 1 : Dist))
    (by intro k; simpa using hp k) i
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
  linarith [mul_le_mul_of_nonpos_left hc ht.le]

variable {π : Dist} {r : ℝ} {u : Core}
set_option linter.concreteInstances false
variable [Speed]

lemma dist_rec (he : A.coreFlow π r u) (v : Node) (i : Letter) :
    (u v).1 i = τ * (flag v * (r * π i) +
        ∑ j : Letter, A.act v.2 (u (v.1-1,j)).1 i) := by
  conv_lhs => rw [he v]
  simp [tick,Prod.fst_sum,Finset.sum_apply,mul_add]

lemma clock_rec (he : A.coreFlow π r u) (v : Node) :
    (u v).2 = τ * (flag v * r + ∑ j : Letter, (u (v.1-1,j)).2/2) := by
  conv_lhs => rw [he v]
  simp [tick,Prod.snd_sum,div_eq_mul_inv,mul_comm,mul_add]

lemma dist_pos (hp : Prob π) (hr : 0 ≤ r) (he : A.coreFlow π r u)
    (v : Node) (i : Letter) : 0 ≤ (u v).1 i := by
  obtain ⟨⟨w,l⟩,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun p : Node × Letter => (u p.1).1 p.2) Finset.univ_nonempty
  apply le_trans _ (hm (v,i) (Finset.mem_univ _))
  change 0 ≤ (u w).1 l
  by_contra! hn
  have hb : 7*(7*(u w).1 l) ≤ ∑ j : Letter, A.act w.2 (u (w.1-1,j)).1 l :=
    seven_min fun j => A.least w.2 _ _ hn
      (fun a => hm ((w.1-1,j),a) (Finset.mem_univ _)) l
  have h := A.dist_rec he w l
  have hf := mul_nonneg (flag_pos w) (mul_nonneg hr (hp.1 l))
  have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hf hb) tau_pos.le
  linarith [mul_le_mul_of_nonpos_right tau_le hn.le]

lemma clock_pos (hr : 0 ≤ r) (he : A.coreFlow π r u) (v : Node) : 0 ≤ (u v).2 := by
  obtain ⟨w,_,hm⟩ := Finset.exists_min_image Finset.univ (fun p => (u p).2) Finset.univ_nonempty
  apply le_trans _ (hm v (Finset.mem_univ _))
  have hb : 7*((u w).2/2) ≤ ∑ j : Letter, (u (w.1-1,j)).2/2 :=
    seven_min fun j => div_le_div_of_nonneg_right (hm (w.1-1,j) (Finset.mem_univ _)) (by norm_num)
  have h := A.clock_rec he w
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_of_le (mul_nonneg (flag_pos w) hr) hb) tau_pos.le
  linarith [mul_le_mul_of_nonpos_right tau_le hn.le]

variable (π) (hp : Prob π)
lemma vanishes (h : Tot) (hz : (A.network π hp).residual h = 0) : h = 0 := by
  have hf : ∀ g, (A.network π hp).residual g = 0 → A.coreFlow π 0 (dec g) := by
    intro g hg
    exact A.flow_to_core hp g 0 (by simp [hg])
  have hp1 := hf h hz
  have hp2 := hf (-h) (by simp [hz])
  have hneg : ∀ v, dec (-h) v = -dec h v := by simp [dec]
  ext ⟨i,a⟩
  cases i with
  | none =>
    have hs := A.source hp h
    rw [hz,map_zero] at hs
    exact congrFun hs.symm a
  | some v =>
    have he : dec h v = 0 := by
      apply Prod.ext
      · funext j
        have hl := A.dist_pos hp le_rfl hp2 v j
        rw [hneg,Prod.fst_neg,Pi.neg_apply] at hl
        exact le_antisymm (neg_nonneg.mp hl) (A.dist_pos hp le_rfl hp1 v j)
      · have hl := A.clock_pos le_rfl hp2 v
        rw [hneg,Prod.snd_neg] at hl
        exact le_antisymm (neg_nonneg.mp hl) (A.clock_pos le_rfl hp1 v)
    have hb : block (some v) h = 0 := encoding.symm.injective (by rw [map_zero]; exact he)
    exact congrFun hb a

theorem injective : Function.Injective (A.network π hp).residual := by
  intro x y h
  exact sub_eq_zero.mp (A.vanishes π hp (x-y) (by rw [map_sub,h,sub_self]))

def solve : Tot ≃ₗ[ℝ] Tot :=
  (LinearEquiv.ofBijective (A.network π hp).residual
    ⟨A.injective π hp,LinearMap.surjective_of_injective (A.injective π hp)⟩).symm

@[simp] lemma solve_left (x : Tot) : A.solve π hp ((A.network π hp).residual x) = x :=
  (A.solve π hp).apply_symm_apply _

@[simp] lemma solve_right (x : Tot) : (A.network π hp).residual (A.solve π hp x) = x :=
  (A.solve π hp).injective (A.solve_left π hp (A.solve π hp x))

end Machine
end PrivateSampling.Reduction
end
end

/-! ## LevelSums -/
section
/-! Instead of an infinite series, sum the probability and clock coordinates
at each of the three levels. These six scalar equations certify the margin. -/
noncomputable section
namespace PrivateSampling.Reduction

def level (p : Node → ℝ) (l : Level) : ℝ := ∑ j : Letter, p (l,j)
set_option linter.concreteInstances false
variable [Speed]

def recurrence (p : Node → ℝ) (q : ℝ) : Prop :=
  ∀ v : Node, p v = τ * flag v + q * level p (v.1-1)

lemma level_eq {p : Node → ℝ} {q : ℝ} (h : recurrence p q) (l : Level) :
    level p l = τ * (if l=0 then 1 else 0) + 7*q*level p (l-1) := by
  have hs : ∑ j : Letter, flag (l,j) = if l=0 then 1 else 0 := by
    by_cases hl : l=0 <;> simp [flag,first,hl]
  conv_lhs =>
    unfold level
    arg 2
    ext j
    rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hs]
  dsimp only
  rw [Finset.sum_const]
  simp only [Finset.card_univ,Letter,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

lemma level_three {p : Node → ℝ} {q : ℝ} (h : recurrence p q) :
    level p 0 = τ + 7*q*level p 2 ∧ level p 1 = 7*q*level p 0 ∧
      level p 2 = 7*q*level p 1 := by
  exact ⟨by simpa [show (-1:Level) = 2 by decide] using level_eq h 0,
    by simpa using level_eq h 1,
    by simpa using level_eq h 2⟩

lemma level_zero {u : Node → ℝ} {q : ℝ} (h : recurrence u q) :
    (1-(7*q)^3) * level u 0 = τ := by
  obtain ⟨a,b,c⟩ := level_three h
  rw [c,b] at a
  linarith only [a]

lemma first_bounds {w h : Node → ℝ} (hw : recurrence w τ) (hh : recurrence h (τ/2)) :
    τ ≤ level w 0 ∧ 15/16*level w 0 ≤ level h 0 ∧ level h 0 ≤ level w 0 := by
  have t := tau_pos
  have a : 0 ≤ (7*τ)^3 := by positivity
  have b : (7*τ)^3 ≤ 1/16 := by
    have e := pow_le_pow_left₀ (by positivity : 0 ≤ 7*τ)
      (show 7*τ ≤ 1/16 by linarith [tau_le]) 3
    linarith
  have c := level_zero hw
  have d := level_zero hh
  rw [show (7*(τ/2))^3 = (7*τ)^3/8 by ring] at d
  have u : 0 < level w 0 := pos_of_mul_pos_right (c.symm ▸ t)
    (show 0 ≤ 1-(7*τ)^3 by linarith)
  have v : 0 < level h 0 := pos_of_mul_pos_right (d.symm ▸ t)
    (show 0 ≤ 1-(7*τ)^3/8 by linarith)
  refine ⟨?_,?_,?_⟩
  · linarith [mul_nonneg a u.le]
  · linarith [mul_le_mul_of_nonneg_right b u.le,mul_nonneg a v.le]
  · apply le_of_mul_le_mul_left _ (show 0 < 1-(7*τ)^3/8 by linarith)
    linarith [mul_nonneg a u.le]

lemma advance_bounds {w h k r : ℝ} (h₀ : 0 ≤ r)
    (a : r ≤ w ∧ k*w ≤ h ∧ h ≤ w) :
    τ*r ≤ 7*τ*w ∧ k/2*(7*τ*w) ≤ 7*(τ/2)*h ∧ 7*(τ/2)*h ≤ 7*τ*w := by
  have u := tau_pos.le
  have v := mul_nonneg u (h₀.trans a.1)
  have l := mul_le_mul_of_nonneg_left a.1 u
  have m := mul_le_mul_of_nonneg_left a.2.1 u
  have n := mul_le_mul_of_nonneg_left a.2.2 u
  exact ⟨by linarith,by linarith,by linarith⟩

theorem margin {w h : Node → ℝ} (hw : recurrence w τ) (hh : recurrence h (τ/2))
    (v : Node) :
    τ^4 ≤ w v ∧ (15/128)*w v ≤ h v ∧ h v ≤ w v := by
  have ht := tau_pos
  have l₀ := first_bounds hw hh
  have l₁ := advance_bounds ht.le l₀
  rw [← (level_three hw).2.1,← (level_three hh).2.1] at l₁
  have l₂ := advance_bounds (by positivity) l₁
  rw [← (level_three hw).2.2,← (level_three hh).2.2] at l₂
  have p₂ := mul_le_of_le_one_left ht.le tau_one
  have p₃ := mul_le_of_le_one_left (mul_nonneg ht.le ht.le) tau_one
  have hs (l : Level) : τ^3 ≤ level w l ∧ 15/64*level w l ≤ level h l ∧
      level h l ≤ level w l := by
    fin_cases l <;> norm_num <;> refine ⟨?_,?_,?_⟩ <;>
      linarith only [ht,l₀.1,l₀.2.1,l₀.2.2,l₁.1,l₁.2.1,l₁.2.2,l₂.1,l₂.2.1,l₂.2.2,p₂,p₃]
  obtain ⟨a,b,c⟩ := hs (v.1-1)
  rw [hw v,hh v]
  have ha := mul_le_mul_of_nonneg_left a ht.le
  have hb := mul_le_mul_of_nonneg_left b ht.le
  have hc := mul_le_mul_of_nonneg_left c ht.le
  have hd := mul_nonneg ht.le (flag_pos v)
  exact ⟨by linarith,by linarith,by linarith [show 0 ≤ τ^4 by positivity]⟩

namespace Machine
variable (A : Machine) {π : Dist} {u : Core}

lemma recurrences (hp : Prob π) (he : A.coreFlow π 1 u) :
    recurrence (fun v => wt (u v).1) τ ∧ recurrence (fun v => (u v).2) (τ/2) := by
  constructor
  · intro v
    change wt (u v).1 = τ * flag v + τ * ∑ j : Letter, wt (u (v.1-1,j)).1
    conv_lhs =>
      unfold wt
      arg 2
      ext i
      rw [A.dist_rec he]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,Finset.sum_comm (f:=fun i j => A.act v.2 (u (v.1-1,j)).1 i)]
    change τ * (flag v * (1*wt π) + ∑ j : Letter, wt (A.act v.2 (u (v.1-1,j)).1)) = _
    simp [preserve,hp.2,mul_add]
  · intro v
    dsimp only
    rw [A.clock_rec he,← Finset.sum_div]
    unfold level
    ring

lemma margin_at (hp : Prob π) (he : A.coreFlow π 1 u) (v : Node) :
    τ^4 ≤ wt (u v).1 ∧ (15/128)*wt (u v).1 ≤ (u v).2 ∧ (u v).2 ≤ wt (u v).1 :=
  margin (A.recurrences hp he).1 (A.recurrences hp he).2 v

end Machine
end PrivateSampling.Reduction
end
end

/-! ## Positive -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

set_option linter.concreteInstances false
variable [Speed]

def floorMass := τ^5/448

theorem floor_pos : 0 < floorMass := by unfold floorMass; have := tau_pos; positivity

lemma encoded_margin (p : Dist) (h : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : τ^4 ≤ wt p) (hl : (15/256)*wt p ≤ h) (hu : h ≤ wt p) (a : Fin 8) :
    τ^4/448 ≤ encoding (p,h) a := by
  have hw' : 0 ≤ wt p := Finset.sum_nonneg fun i _ => hp i
  rcases enc_lower p h hp (by linarith) hu a with ht | ht <;> linarith [coord_le p hp 0]

namespace Machine
variable (A : Machine) (π : Dist) (hp : Prob π)

def solution : Tot := A.solve π hp (E src seed)

theorem residual_solution :
    (A.network π hp).residual (A.solution π hp) = E src seed :=
  by unfold solution; exact A.solve_right π hp (E src seed)

lemma src_solution : block src (A.solution π hp) = seed := by
  rw [← A.source hp,residual_solution,read_self]

lemma core_solution : A.coreFlow π 1 (dec (A.solution π hp)) :=
  A.flow_to_core hp _ seed (A.residual_solution π hp)

lemma solution_rat (hπ : ∀ i, IsR (π i)) (j : Idx size) : IsR (A.solution π hp j) := by
  refine rational_inverse _ (A.residual_rat π hp hπ) (A.injective π hp) _ ?_ j
  rw [residual_solution]
  intro i
  simp [E]
  split
  · exact IsR.one
  · exact IsR.zero

lemma block_bound (i : Vertex) (a : Fin (size i)) :
    τ^4/448 ≤ block i (A.solution π hp) a := by
  cases i with
  | none =>
    rw [A.src_solution π hp]
    change τ^4/448 ≤ 1
    exact tau_four
  | some v =>
    have he := A.core_solution π hp
    have hn := A.dist_pos hp zero_le_one he v
    obtain ⟨hw,hl,hu⟩ := A.margin_at hp he v
    have hpw : 0 ≤ wt (dec (A.solution π hp) v).1 := Finset.sum_nonneg fun i _ => hn i
    have hb := encoded_margin _ _ hn hw (by linarith : (15/256)*wt (dec
      (A.solution π hp) v).1 ≤ (dec (A.solution π hp) v).2) hu a
    simpa only [Prod.mk.eta,dec,LinearEquiv.apply_symm_apply] using hb

lemma edge_bound (i k : Vertex) (hk : k ∈ links i) (a : Fin (size k)) :
    τ^4/448 ≤ A.edge π i k (block i (A.solution π hp)) a := by
  cases k with
  | none => exact absurd hk (no_in i)
  | some v =>
    cases i with
    | none =>
      rw [A.src_solution π hp]
      change _ ≤ ((1:ℝ) • encoding (π,1)) a
      rw [one_smul]
      exact encoded_margin π 1 hp.1 (by rw [hp.2]; exact pow_le_one₀ tau_pos.le tau_one)
        (by rw [hp.2]; norm_num) hp.2.ge a
    | some w =>
      have he := A.core_solution π hp
      have hn := A.dist_pos hp zero_le_one he w
      obtain ⟨hw,hl,hu⟩ := A.margin_at hp he w
      have hpw : 0 ≤ wt (dec (A.solution π hp) w).1 := Finset.sum_nonneg fun i _ => hn i
      have hh : block (some w) (A.solution π hp) = encoding (dec (A.solution π hp) w) :=
        (encoding.apply_symm_apply _).symm
      change _ ≤ A.M v.2 (block (some w) (A.solution π hp)) a
      rw [hh,M_send]
      apply encoded_margin _ _ (A.positive _ _ hn)
      · rwa [preserve]
      · rw [preserve]; linarith
      · rw [preserve]; linarith

theorem payout_bound (z : (A.network π hp).Label) :
    floorMass ≤ (A.network π hp).payout z (A.solution π hp) := by
  have hf : floorMass = τ*(τ^4/448) := by unfold floorMass; ring
  rw [hf]
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · change _ ≤ (1-(A.network π hp).C i)*block i (A.solution π hp) a
    have hc : τ ≤ 1-(A.network π hp).C i := by linarith [A.small_C hp i,tau_le]
    exact mul_le_mul hc (A.block_bound π hp i a) (by have := tau_pos; positivity)
      (tau_pos.le.trans hc)
  · change _ ≤ (A.network π hp).c/2 * A.edge π i k.val (block i (A.solution π hp)) a
    rw [A.tau hp]
    exact mul_le_mul_of_nonneg_left (A.edge_bound π hp _ _ k.property a) tau_pos.le

end Machine
end PrivateSampling.Reduction
end
end

/-! ## Mixture -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph
abbrev pureStart (j : Letter) : Dist := Pi.single j 1
theorem pure_prob (j : Letter) : Prob (pureStart j) := by
  constructor
  · intro i
    simp [pureStart,Pi.single_apply]
    split <;> norm_num
  · simp [wt,pureStart,Pi.single_apply]

lemma pure_rat (j i : Letter) : IsR (pureStart j i) := by
  rw [pureStart,Pi.single_apply]
  exact IsR.ite IsR.one IsR.zero

lemma mix_start (π : Dist) : π = ∑ j, π j • pureStart j := by
  ext i
  simp [pureStart,Finset.sum_apply,Pi.single_apply]

lemma mix_pure_encoding (π : Dist) (hp : Prob π) :
    encoding (π,1) = ∑ j, π j • encoding (pureStart j,1) := by
  have hh : (π,(1:ℝ)) = ∑ j, π j • (pureStart j,(1:ℝ)) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst]; exact mix_start π
    · simp [Prod.snd_sum,show ∑ j, π j = 1 from hp.2]
  rw [hh,map_sum]
  simp only [map_smul]

namespace Machine
variable (A : Machine) (π : Dist) (hp : Prob π)
set_option linter.concreteInstances false
variable [Speed]

def basisSolution (j : Letter) := A.solution (pureStart j) (pure_prob j)

lemma residual_other (j : Letter) (v : Node) :
    block (some v) ((A.network π hp).residual (A.basisSolution j)) =
      τ • (flag v • (encoding (pureStart j,1) - encoding (π,1))) := by
  let g := A.network (pureStart j) (pure_prob j)
  have he : g.residual (A.basisSolution j) = E src seed :=
    by unfold g basisSolution; exact A.residual_solution _ _
  have hb := congrArg (block (some v)) he
  have hs : block src (A.basisSolution j) 0 = 1 := by
    unfold basisSolution; rw [A.src_solution]
  unfold g at hb
  rw [Graph.residual,LinearMap.sub_apply,LinearMap.id_apply,map_sub,A.incoming,hs,one_smul,
    read_away (by simp : some v ≠ src),sub_eq_zero] at hb
  rw [Graph.residual,LinearMap.sub_apply,LinearMap.id_apply,map_sub,hb,A.incoming,hs,one_smul,
    ← smul_sub,add_sub_add_right_eq_sub,← smul_sub]

omit [Speed] in
lemma byBlocks (p q : Tot) (h : ∀ i, block i p = block i q) : p = q := by
  ext ⟨i,a⟩
  exact congrFun (h i) a

theorem mix_solution : A.solution π hp = ∑ j, π j • A.basisSolution j := by
  apply A.injective π hp
  rw [A.residual_solution]
  apply byBlocks
  intro i
  cases i with
  | none =>
    rw [show (none : Vertex) = src from rfl,read_self,A.source hp,map_sum]
    have hs : ∀ j, block src (A.basisSolution j) = seed := by
      intro j; unfold basisSolution; exact A.src_solution _ _
    simp only [map_smul,hs,← Finset.sum_smul,show ∑ j, π j = 1 from hp.2,one_smul]
  | some v =>
    rw [read_away (by simp : some v ≠ src),map_sum,map_sum]
    simp only [map_smul,A.residual_other π hp]
    have hl : ∀ (α : ℝ) (b : Signed), α • τ • flag v • b = τ • flag v • α • b :=
      fun a b => by rw [smul_comm a τ,smul_comm a (flag v)]
    simp only [hl,← Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,
      ← mix_pure_encoding π hp,← Finset.sum_smul,show ∑ i, π i = 1 from hp.2,one_smul,sub_self]

end Machine
end PrivateSampling.Reduction
end
end

/-! ## GeometryCode -/
section
/-!
Explicit effective presentation of rational vectors, with no reliance on
the choice of a denumeration of ℚ. Every triple of naturals is valid.
-/
namespace PrivateSampling

abbrev RatCode := ℕ × ℕ × ℕ

def readQ (p : RatCode) : ℚ := ((p.1 : ℚ) - p.2.1) / ((p.2.2 : ℚ) + 1)

theorem readQ_surjective : Function.Surjective readQ := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hn : (q.num.toNat : ℤ) - (-q.num).toNat = q.num := by omega
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  have hn' : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by exact_mod_cast hn
  have hd' : ((q.den - 1 : ℕ) : ℚ) + 1 = q.den := by exact_mod_cast hd
  unfold readQ
  dsimp only
  rw [hn', hd', Rat.num_div_den]

def addQ (a b : RatCode) : RatCode :=
  (a.1 * (b.2.2 + 1) + b.1 * (a.2.2 + 1),
   a.2.1 * (b.2.2 + 1) + b.2.1 * (a.2.2 + 1),
   a.2.2 * b.2.2 + a.2.2 + b.2.2)

def mulQ (a b : RatCode) : RatCode :=
  (a.1 * b.1 + a.2.1 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.2.2 * b.2.2 + a.2.2 + b.2.2)

private lemma denom (x y : ℕ) : (x : ℚ)*y + x + y + 1 = (x+1:ℚ)*(y+1:ℚ) := by ring

lemma readQ_add (a b : RatCode) : readQ (addQ a b) = readQ a + readQ b := by
  simp [readQ,addQ,denom]
  field_simp
  ring

lemma readQ_mul (a b : RatCode) : readQ (mulQ a b) = readQ a * readQ b := by
  simp [readQ,mulQ,denom]
  field_simp
  ring

open Primrec

lemma addQ_prim : Primrec₂ addQ := by
  have ha := @Primrec.fst RatCode RatCode _ _
  have hb := @Primrec.snd RatCode RatCode _ _
  have ap := fst.comp ha
  have an := fst.comp (snd.comp ha)
  have ad := snd.comp (snd.comp ha)
  have bp := fst.comp hb
  have bn := fst.comp (snd.comp hb)
  have bd := snd.comp (snd.comp hb)
  have da := nat_add.comp ad (Primrec.const 1)
  have db := nat_add.comp bd (Primrec.const 1)
  exact (nat_add.comp (nat_mul.comp ap db) (nat_mul.comp bp da)).pair
    ((nat_add.comp (nat_mul.comp an db) (nat_mul.comp bn da)).pair
      (nat_add.comp (nat_add.comp (nat_mul.comp ad bd) ad) bd))

lemma mulQ_prim : Primrec₂ mulQ := by
  have ha := @Primrec.fst RatCode RatCode _ _
  have hb := @Primrec.snd RatCode RatCode _ _
  have ap := fst.comp ha
  have an := fst.comp (snd.comp ha)
  have ad := snd.comp (snd.comp ha)
  have bp := fst.comp hb
  have bn := fst.comp (snd.comp hb)
  have bd := snd.comp (snd.comp hb)
  exact (nat_add.comp (nat_mul.comp ap bp) (nat_mul.comp an bn)).pair
    ((nat_add.comp (nat_mul.comp ap bn) (nat_mul.comp an bp)).pair
      (nat_add.comp (nat_add.comp (nat_mul.comp ad bd) ad) bd))

variable {α : Type} [Primcodable α]

def HasCode (f : α → ℚ) : Prop :=
  ∃ g : α → RatCode, Primrec g ∧ ∀ x, readQ (g x) = f x

namespace HasCode

lemma const (q : ℚ) : HasCode (fun _ : α => q) := by
  obtain ⟨a, ha⟩ := readQ_surjective q
  exact ⟨_,Primrec.const a,fun _ => ha⟩

lemma read {f : α → RatCode} (hf : Primrec f) : HasCode fun x => readQ (f x) :=
  ⟨f,hf,fun _ => rfl⟩

lemma coord {n : ℕ} (i : Fin n) : HasCode fun p : Fin n → RatCode => readQ (p i) :=
  read (Primrec.fin_app.comp Primrec.id (Primrec.const i))

lemma add {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => f x + g x := by
  obtain ⟨u,hu,ru⟩ := hf
  obtain ⟨v,hv,rv⟩ := hg
  exact ⟨_,addQ_prim.comp hu hv,fun x => by rw [readQ_add,ru,rv]⟩

lemma mul {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => f x * g x := by
  obtain ⟨u,hu,ru⟩ := hf
  obtain ⟨v,hv,rv⟩ := hg
  exact ⟨_,mulQ_prim.comp hu hv,fun x => by rw [readQ_mul,ru,rv]⟩

lemma sum {I : Type} (s : Finset I) {f : I → α → ℚ} (hf : ∀ i, HasCode (f i)) :
    HasCode fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma nonneg {f : α → ℚ} (hf : HasCode f) : PrimrecPred fun x => 0 ≤ f x := by
  obtain ⟨u,hu,ru⟩ := hf
  refine (nat_le.comp (fst.comp (snd.comp hu)) (fst.comp hu)).of_eq fun x => ?_
  rw [← ru,readQ, le_div_iff₀ (by positivity),zero_mul,sub_nonneg]
  exact_mod_cast Iff.rfl

lemma eq_one {f : α → ℚ} (hf : HasCode f) : PrimrecPred fun x => f x = 1 := by
  obtain ⟨u,hu,ru⟩ := hf
  refine (Primrec.eq.comp (fst.comp hu) (nat_add.comp
    (nat_add.comp (snd.comp (snd.comp hu)) (Primrec.const 1))
    (fst.comp (snd.comp hu)))).of_eq fun x => ?_
  rw [← ru,readQ,div_eq_iff (by positivity),one_mul,sub_eq_iff_eq_add]
  exact_mod_cast Iff.rfl

end HasCode

end PrivateSampling
end

/-! ## GeometryComputable -/
section
/-!
Primitive recursive evaluation of a fixed rational affine table, and preservation of
non-enumerability under this reduction. The target predicate is unrestricted off the
promised set of affine tables with probability-vector parameter.
-/
namespace PrivateSampling

variable {α : Type} [Primcodable α] {n m : ℕ}

def simplex (π : Fin n → ℚ) := (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1

def readVec (p : Fin n → RatCode) : Fin n → ℚ := fun i => readQ (p i)

theorem readVec_surjective : Function.Surjective (readVec (n := n)) := by
  intro π
  choose p hp using fun i => readQ_surjective (π i)
  exact ⟨p,funext hp⟩

lemma prim_forall_finset {I : Type} (s : Finset I) {P : I → α → Prop}
    (h : ∀ i, PrimrecPred (P i)) : PrimrecPred fun x => ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((Primrec.nat_le.comp (Primrec.const 0) (Primrec.const 0))).of_eq fun x => by simp
  | @insert a s ha ih => exact ((h a).and ih).of_eq fun x => by simp

lemma simplex_prim : PrimrecPred fun p : Fin n → RatCode => simplex (readVec p) := by
  have h₁ : PrimrecPred fun p : Fin n → RatCode => ∀ i, 0 ≤ readVec p i :=
    (prim_forall_finset Finset.univ (P := fun i p => 0 ≤ readVec p i)
      (fun i => (HasCode.coord i).nonneg)).of_eq fun p => by simp
  have h₂ : HasCode fun p : Fin n → RatCode => ∑ i, readVec p i :=
    HasCode.sum Finset.univ (f := fun i p => readVec p i) HasCode.coord
  exact h₁.and h₂.eq_one

lemma prim_vec {f : α → Fin n → RatCode} (hf : ∀ i, Primrec fun x => f x i) : Primrec f :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := fun i x => f x i)).mpr hf).swap

lemma HasCode.vec {f : α → Fin n → ℚ} (hf : ∀ i, HasCode fun x => f x i) :
    ∃ F : α → Fin n → RatCode, Primrec F ∧ ∀ x, readVec (F x) = f x := by
  unfold HasCode at hf
  choose g hg rg using hf
  exact ⟨fun x i => g i x,prim_vec hg,fun x => funext fun i => rg i x⟩

variable {X Y Z : Type}

def readTable (e : Fin m ≃ X × Y × Z) (t : Fin m → RatCode) : X → Y → Z → ℚ :=
  fun x y z => readQ (t (e.symm (x,y,z)))

theorem readTable_surjective (e : Fin m ≃ X × Y × Z) : Function.Surjective (readTable e) := by
  intro T
  obtain ⟨p,hp⟩ := readVec_surjective (fun j => T (e j).1 (e j).2.1 (e j).2.2)
  refine ⟨p,?_⟩
  funext x y z
  simpa [readVec,readTable] using congrFun hp (e.symm (x,y,z))

def affineTable (T : Fin n → X → Y → Z → ℚ) (π : Fin n → ℚ) : X → Y → Z → ℚ :=
  fun x y z => ∑ i, π i * T i x y z

theorem affine_prim (e : Fin m ≃ X × Y × Z) (T : Fin n → X → Y → Z → ℚ) :
    ∃ F : (Fin n → RatCode) → Fin m → RatCode, Primrec F ∧
      ∀ p, readTable e (F p) = affineTable T (readVec p) := by
  let f (p : Fin n → RatCode) (j : Fin m) :=
    affineTable T (readVec p) (e j).1 (e j).2.1 (e j).2.2
  have hf (j : Fin m) : HasCode fun p => f p j :=
    HasCode.sum Finset.univ
      (f := fun i p => readVec p i * T i (e j).1 (e j).2.1 (e j).2.2)
      fun i => (HasCode.coord i).mul (HasCode.const _)
  obtain ⟨F,hF,rF⟩ := HasCode.vec (f := f) hf
  refine ⟨F,hF,fun p => ?_⟩
  funext x y z
  simpa [readVec,readTable,f] using congrFun (rF p) (e.symm (x,y,z))

theorem re_guard {P Q : α → Prop} (hp : ComputablePred P) (hq : REPred Q) :
    REPred fun a => P a ∧ Q a := by
  classical
  unfold REPred at *
  refine (Partrec.cond hp.decide hq Partrec.none).of_eq fun a =>
    Part.ext fun u => ?_
  cases u
  by_cases h : P a <;> simp [h]

theorem affine_not_re (e : Fin m ≃ X × Y × Z) (T : Fin n → X → Y → Z → ℚ)
    (E : (Fin n → ℚ) → Prop)
    (h : ¬ REPred fun p : Fin n → RatCode => simplex (readVec p) ∧ E (readVec p))
    (P : (X → Y → Z → ℚ) → Prop)
    (hr : ∀ π, simplex π → (E π ↔ P (affineTable T π))) :
    ¬ REPred fun t => P (readTable e t) := by
  obtain ⟨F,hF,rF⟩ := affine_prim e T
  intro hP
  have hcomp : REPred fun p => P (readTable e (F p)) := Partrec.comp hP hF.to_comp
  apply h
  refine (re_guard simplex_prim.computablePred hcomp).of_eq fun p => ?_
  rw [rF]
  exact and_congr_right fun hp => (hr _ hp).symm

theorem sandwich_not_re (e : Fin m ≃ X × Y × Z) (T : Fin n → X → Y → Z → ℚ)
    (E : (Fin n → ℚ) → Prop)
    (h : ¬ REPred fun p : Fin n → RatCode => simplex (readVec p) ∧ E (readVec p))
    (exactP middle approxP : (X → Y → Z → ℚ) → Prop)
    (yes : ∀ π, simplex π → E π → exactP (affineTable T π))
    (no : ∀ π, simplex π → approxP (affineTable T π) → E π)
    (lo : ∀ π, simplex π → exactP (affineTable T π) → middle (affineTable T π))
    (hi : ∀ π, simplex π → middle (affineTable T π) → approxP (affineTable T π)) :
    ¬ REPred fun t => middle (readTable e t) :=
  affine_not_re e T E h middle fun π hp =>
    ⟨fun he => lo π hp (yes π hp he),fun he => no π hp (hi π hp he)⟩

end PrivateSampling
end

/-! ## GeometrySearch -/
section
/-!
Search over words for a strict cutpoint violation. A fixed rational automaton acts
on explicit vector codes by primitive recursive functions. Post's theorem then
gives the required one-sided non-enumerability from noncomputability.
-/
namespace PrivateSampling

variable {α : Type} [Primcodable α] {n : ℕ}

def realVec (p : Fin n → RatCode) : Fin n → ℝ := fun i => (readVec p i : ℝ)

lemma linear_prim (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hr : ∀ x, (∀ i, IsR (x i)) → ∀ j, IsR (L x j)) :
    ∃ F : (Fin n → RatCode) → Fin n → RatCode,
      Primrec F ∧ ∀ p, realVec (F p) = L (realVec p) := by
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have he (i j : Fin n) : IsR (e i j) := by
    simp only [e, Pi.single_apply]
    exact IsR.ite IsR.one IsR.zero
  have hb := fun i => hr (e i) (he i)
  unfold IsR at hb
  choose B hB using hb
  let f (p : Fin n → RatCode) (j : Fin n) := ∑ i, readVec p i * B i j
  have hf (j : Fin n) : HasCode fun p => f p j :=
    HasCode.sum Finset.univ (f := fun i p => readVec p i * B i j)
      fun i => (HasCode.coord i).mul (HasCode.const _)
  obtain ⟨F,hF,rF⟩ := HasCode.vec (f := f) hf
  refine ⟨F,hF,fun p => ?_⟩
  have hs : realVec p = ∑ i, (readVec p i : ℝ) • e i := by
    ext j
    simp [realVec,Finset.sum_apply,e,Pi.single_apply]
  funext j
  rw [hs,map_sum, Finset.sum_apply]
  simp only [realVec,rF,f,Rat.cast_sum,Rat.cast_mul,hB,map_smul,Pi.smul_apply,smul_eq_mul]

lemma re_imp {P Q : α → Prop} (hp : ComputablePred P) (hq : REPred Q) :
    REPred fun a => P a → Q a := by
  classical
  unfold REPred at *
  refine (Partrec.cond hp.decide hq (Decidable.Partrec.const' (Part.some ()))).of_eq
    fun a => Part.ext fun u => ?_
  cases u
  by_cases h : P a <;> simp [h]

lemma exists_re {β : Type} [Primcodable β] (b : β)
    {P : α → β → Prop} (h : PrimrecPred fun x : α × β => P x.1 x.2) :
    REPred fun a => ∃ t, P a t := by
  classical
  let d (n : ℕ) := (Encodable.decode (α := β) n).getD b
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const b)
  have ht : ComputablePred fun x : α × ℕ => P x.1 (d x.2) :=
    (h.comp (Primrec.fst.pair (hd.comp Primrec.snd))).computablePred
  have hs : Partrec (fun x : α => Nat.rfind fun n => Part.some (decide (P x (d n)))) :=
    Partrec.rfind ht.decide.partrec
  refine hs.dom_re.of_eq fun a => ?_
  refine Nat.rfind_dom.trans ?_
  simp
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨d n,hn⟩
  · rintro ⟨v,hv⟩
    exact ⟨Encodable.encode v,by simpa [d] using hv⟩

namespace Reduction.Machine
variable (A : Machine)

theorem raw_prim :
    ∃ F : ((Fin 7 → RatCode) × List (Fin 6)) → Fin 7 → RatCode,
      Primrec F ∧ ∀ p w, realVec (F (p,w)) = A.raw w (realVec p) := by
  choose f hf rf using fun j => linear_prim (A.P j) (A.rat j)
  have hf' : Primrec₂ f := Primrec.fin_curry₁.mpr hf
  let C := (Fin 7 → RatCode) × List (Fin 6)
  let F (x : C) := x.2.foldr f x.1
  have hF : Primrec F :=
    Primrec.list_foldr (h := fun (_ : C) (y : Fin 6 × (Fin 7 → RatCode)) => f y.1 y.2)
      Primrec.snd Primrec.fst (Primrec.to₂ (Primrec.comp hf' Primrec.snd))
  refine ⟨F,hF,fun p w => ?_⟩
  unfold F
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.foldr_cons,raw,rf,ih]

theorem unsafe_re : REPred fun p : Fin 7 → RatCode => ¬ A.Safe (realVec p) := by
  obtain ⟨F,hF,rF⟩ := A.raw_prim
  have hq : HasCode fun x => readQ (F x 0) :=
    HasCode.read (Primrec.fin_app.comp hF (Primrec.const 0))
  have hp := ((HasCode.const (1/7)).add ((HasCode.const (-1)).mul hq)).nonneg
  have hw : PrimrecPred fun x : (Fin 7 → RatCode) × List (Fin 6) =>
      ¬ A.raw x.2 (realVec x.1) 0 ≤ 1/7 := by
    refine hp.not.of_eq fun x => ?_
    rw [← rF,realVec,readVec]
    simp only [neg_one_mul,← sub_eq_add_neg,sub_nonneg]
    have hq' : (1/7 : ℝ) = ((1/7 : ℚ) : ℝ) := by norm_num
    rw [hq',Rat.cast_le]
  exact (exists_re [] (P := fun p w => ¬ A.raw w (realVec p) 0 ≤ 1/7) hw).of_eq
    fun p => by rw [Safe,not_forall]

theorem strict_re :
    REPred fun p : Fin 7 → RatCode => simplex (readVec p) ∧ ¬ A.Safe (realVec p) :=
  re_guard simplex_prim.computablePred A.unsafe_re

theorem safe_not_re
    (h : ¬ ComputablePred fun p : Fin 7 → RatCode => simplex (readVec p) ∧ ¬ A.Safe (realVec p)) :
    ¬ REPred fun p : Fin 7 → RatCode => simplex (readVec p) ∧ A.Safe (realVec p) := by
  intro hsafe
  apply h
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨A.strict_re,?_⟩
  refine (re_imp simplex_prim.computablePred hsafe).of_eq fun p => ?_
  by_cases hp : simplex (readVec p) <;> simp [hp]

end Reduction.Machine
end PrivateSampling
end

/-! ## Alphabets -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph
abbrev Table (R : Type) := Idx size → Vertex → Out → R
def asReal (T : Table ℚ) : Table ℝ := fun x y z => (T x y z : ℝ)
def start (π : Fin 7 → ℚ) : Dist := fun i => π i
lemma prob_start {π : Fin 7 → ℚ} (hp : simplex π) : Prob (start π) := by
  constructor
  · intro i
    unfold start; exact_mod_cast hp.1 i
  · simp [wt,start,← Rat.cast_sum,hp.2]

lemma vertex_card : Fintype.card Vertex = 22 := by simp [Vertex,Node,Level,Letter]
lemma input_card : Fintype.card (Idx size) = 169 := by
  rw [Fintype.card_sigma,Fintype.sum_option]
  simp [size,Node,Level,Letter]

def linkCount (i : Vertex) := ∑ k : {k // k ∈ links i}, Fintype.card (Fin (size k.val))
lemma link_count (i : Vertex) : linkCount i = (links i).card * 8 := by
  have h : ∀ k : {k // k ∈ links i}, Fintype.card (Fin (size k.val)) = 8 := by
    rintro ⟨(_|v),hk⟩
    · exact absurd hk (no_in i)
    · simp [size]
  simp [linkCount,h]

lemma output_card : Fintype.card Out = 1353 := by
  rw [Fintype.card_sum,input_card,Fintype.card_sigma]
  have he : ∀ i : Vertex,
      Fintype.card (Σ k : {k // k ∈ links i}, Fin (size k.val)) = linkCount i :=
    fun _ => Fintype.card_sigma
  simp only [he,link_count,Fintype.sum_option,links_card]
  simp [links,Node,Level,Letter]

theorem sizes : Fintype.card (Idx size) = 169 ∧ Fintype.card Vertex = 22 ∧
    Fintype.card Out = 1353 := ⟨input_card,vertex_card,output_card⟩

set_option linter.concreteInstances false
variable [Speed]

def Regular (T : Table ℝ) :=
  (∀ x y, (∑ z, T x y z) = 1) ∧ (∀ x y z, floorMass/4 ≤ T x y z) ∧
    ∀ z, ∃ (f : Idx size → ℝ) (g : Vertex → ℝ), ∀ x y, T x y z = f x * g y

namespace Machine
variable (A : Machine) (π : Dist) (hp : Prob π) (η : ℝ)
abbrev sampler := A.law π hp (A.solution π hp) η
def targets := embedPair (unifX,unifY) (S src seed) η ∘ (A.network π hp).target
def weights := fun z : Out => (A.network π hp).payout z (A.solution π hp)

lemma regular (M : Model (A.sampler π hp η) unifX unifY (A.weights π hp) (A.targets π hp η))
    (hm : ∀ x y z, A.weights π hp z / 4 ≤ A.sampler π hp η x y z) :
    Regular (A.sampler π hp η) := by
  refine ⟨fun x y => (M.hg x y).total,fun x y z => le_trans
    (div_le_div_of_nonneg_right (A.payout_bound π hp z) (by norm_num)) (hm x y z),?_⟩
  intro z
  refine ⟨fun x => A.weights π hp z * (A.targets π hp η z).1 x / unifX x,
    fun y => (A.targets π hp η z).2 y / unifY y,?_⟩
  intro x y
  rw [div_mul_div_comm]
  rfl

theorem decide_family (M : Model (A.sampler π hp η) unifX unifY
    (A.weights π hp) (A.targets π hp η)) (he : 0 < η) :
    (Perfect (A.sampler π hp η) ↔ A.Safe π) ∧
    (Statistical (A.sampler π hp η) ↔ A.Safe π) := by
  let G := A.network π hp
  let W := (A.solve π hp).toLinearMap
  have hi (x : Tot) : W (G.residual x) = x := by
    unfold W G
    simp only [LinearEquiv.coe_coe]
    exact A.solve_left π hp x
  have h := G.operational_iff (i:=src) (b:=seed) (η:=η) M he (A.small_C hp)
    (G.prediction W) (G.prediction_rec W hi) (fun _ => rfl)
  rw [← A.path_iff hp]
  exact h

end Machine
end PrivateSampling.Reduction
end
end

/-! ## Dichotomy -/
section
noncomputable section
namespace PrivateSampling.Reduction

/-- This is the external automata input (Rote, Theorem 1(b)). -/
def Hard (A : Machine) :=
  ¬ ComputablePred fun p : Fin 7 → RatCode => simplex (readVec p) ∧ ¬ A.Safe (realVec p)

abbrev Family := Fin 7 → Table ℚ
set_option linter.concreteInstances false
variable [Speed]

def Represents (A : Machine) (T : Family) :=
  ∀ π, simplex π →
    Regular (asReal (affineTable T π)) ∧
    (Perfect (asReal (affineTable T π)) ↔ A.Safe (start π)) ∧
    (Statistical (asReal (affineTable T π)) ↔ A.Safe (start π))

def Nonseparable (T : Family) :=
  ∀ (m : ℕ) (e : Fin m ≃ Idx size × Vertex × Out) (P : Table ℚ → Prop),
    (∀ π, simplex π → Perfect (asReal (affineTable T π)) → P (affineTable T π)) →
    (∀ π, simplex π → P (affineTable T π) → Statistical (asReal (affineTable T π))) →
    ¬ REPred fun p => P (readTable e p)

def HardMixture (T : Family) :=
  ¬ ComputablePred fun p : Fin 7 → RatCode =>
    simplex (readVec p) ∧ Perfect (asReal (affineTable T (readVec p)))

theorem obstruction (A : Machine) (ha : Hard A) (T : Family) (h : Represents A T) :
    Nonseparable T ∧ HardMixture T := by
  have hsafe := A.safe_not_re ha
  constructor
  · intro m e P h₁ h₂
    exact sandwich_not_re e T (fun π => A.Safe (start π)) hsafe
      (fun S => Perfect (asReal S)) P (fun S => Statistical (asReal S))
      (fun π hp => (h π hp).2.1.mpr) (fun π hp => (h π hp).2.2.mp) h₁ h₂
  · intro hcomp
    apply hsafe
    refine hcomp.to_re.of_eq fun p => and_congr_right ?_
    intro hp
    exact (h _ hp).2.1

lemma regular_pure (A : Machine) (T : Family) (h : Represents A T) (j : Fin 7) :
    Regular (asReal (T j)) := by
  let q : Fin 7 → ℚ := Pi.single j 1
  have hq : simplex q := by
    constructor
    · intro i
      simp [q,Pi.single_apply]; split <;> norm_num
    · simp [q,Pi.single_apply]
  have he : affineTable T q = T j := by
    ext x y z
    simp [affineTable,q,Pi.single_apply]
  rw [← he]
  exact (h q hq).1

theorem basis_tables (A : Machine) (η : ℝ) (he : IsR η) :
    ∃ T : Family, ∀ j, asReal (T j) = A.sampler (pureStart j) (pure_prob j) η := by
  have hr (j : Letter) (x : Idx size) (y : Vertex) (z : Out) :
      IsR (A.sampler (pureStart j) (pure_prob j) η x y z) :=
    A.law_rational _ _ _ _ he (pure_rat j) (A.solution_rat _ _ (pure_rat j)) x y z
  unfold IsR at hr
  choose T hT using hr
  exact ⟨T,fun j => funext fun x => funext fun y => funext fun z => hT j x y z⟩

end PrivateSampling.Reduction
end
end

/-! ## Reduction -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

set_option linter.concreteInstances false
variable [Speed]

namespace Machine
variable (A : Machine)

theorem pay_pos (π : Dist) (hp : Prob π) (z : Out) : 0 < A.weights π hp z :=
  lt_of_lt_of_le floor_pos (A.payout_bound π hp z)

theorem model {η : ℝ} (hη : A.Scaled η) (π : Dist) (hp : Prob π) :
    Model (A.sampler π hp η) unifX unifY (A.weights π hp) (A.targets π hp η) :=
  A.scaled_model hη π hp (A.solution π hp) (A.residual_solution π hp) (A.pay_pos π hp)

theorem sampler_mix {η : ℝ} {T : Family}
    (ht : ∀ j, asReal (T j) = A.sampler (pureStart j) (pure_prob j) η)
    (p : Fin 7 → ℚ) (hp : simplex p) :
    asReal (affineTable T p) = A.sampler (start p) (prob_start hp) η := by
  let π := start p
  have hw := prob_start hp
  ext x y z
  have hm := A.law_affine π hw (A.solution π hw) η π pureStart pure_prob A.basisSolution
    hw.2 (mix_start π) (A.mix_solution π hw) (A.src_solution π hw)
    (by intro j; unfold basisSolution; exact A.src_solution _ _) x y z
  change _ = A.law π hw (A.solution π hw) η x y z
  rw [hm]
  simp only [asReal,affineTable,Rat.cast_sum,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  change π j * asReal (T j) x y z = _
  rw [ht]
  rfl

theorem constructs {η : ℝ} (he : 0 < η) (hη : A.Scaled η) {T : Family}
    (ht : ∀ j, asReal (T j) = A.sampler (pureStart j) (pure_prob j) η) :
    Represents A T := by
  intro p hp
  rw [A.sampler_mix ht p hp]
  have M := A.model hη (start p) (prob_start hp)
  exact ⟨A.regular _ _ _ M (A.scaled_lower hη _ _ _ (A.pay_pos _ _)),
    A.decide_family _ _ _ M he⟩

/-- The whole construction for an arbitrary rational stochastic machine.
No assumption about computability or the cutpoint is needed for this equivalence. -/
theorem realization :
    ∃ T : Family, (∀ j, Regular (asReal (T j))) ∧ Represents A T := by
  obtain ⟨η,hr,he,hη⟩ := A.exists_scale
  obtain ⟨T,ht⟩ := basis_tables A η hr
  have h := A.constructs he hη ht
  exact ⟨T,regular_pure A T h,h⟩

/-- Non-enumerability is relative only to the named automata theorem. -/
theorem undecidable (ha : Hard A) :
    ∃ T : Family, (∀ j, Regular (asReal (T j))) ∧ Represents A T ∧
      Nonseparable T ∧ HardMixture T := by
  obtain ⟨T,ht,h⟩ := A.realization
  exact ⟨T,ht,h,obstruction A ha T h⟩

end Machine
end PrivateSampling.Reduction
end
end

/-! ## BridgeCheap -/
section
/-! A single secure protocol with rational local probabilities, at most
four bits in each message, a geometric tail and fewer than two expected
bits on each input pair. -/
noncomputable section
namespace PrivateSampling
variable {X Y Z : Type} [Fintype Z] [DecidableEq Z]

open PrivateSampling.Reduction
set_option linter.concreteInstances false
variable [Speed]

def CheapOn (K : Type) [Fintype K] [DecidableEq K] (F : X → Y → Z → ℝ) : Prop :=
  ∃ (P : Protocol X Y Z K) (d : List K → ℕ),
    P.Terminates ∧ P.Simulates F 0 ∧ P.Rational ∧ P.Codes d ∧ P.Tail ∧ P.Expected d (1+4*(24/5)*Speed.c)

def CheapPerfect (F : X → Y → Z → ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K), CheapOn K F

theorem CheapPerfect.perfect {F : X → Y → Z → ℝ} (h : CheapPerfect F) : Perfect F := by
  obtain ⟨K,_,_,P,_,ht,hs,_⟩ := h
  exact ⟨K,inferInstance,inferInstance,P,ht,hs⟩

namespace Reduction
open PrivateSampling.Graph

set_option maxHeartbeats 1200000 in
theorem cheap_graph (G : Graph Vertex size) {F : Idx size → Vertex → G.Label → ℝ}
    {mass : G.Label → ℝ} {η : ℝ} (he : IsR η)
    (M : Model F unifX unifY mass (embedPair (unifX,unifY) (Graph.S src seed) η ∘ G.target))
    (hx : ∀ z x, (embed unifX (E src seed) η (G.target z).1 x) ≤ 2 * unifX x)
    (hy : ∀ z y, (embed unifY (e src) η (G.target z).2 y) ≤ 2 * unifY y)
    (hout : G.out = links) (hconst : G.c = Speed.c) (hc : ∀ j, G.C j ≤ 3/8)
    (hq : ∀ i k b, (∀ a, IsR (b a)) → ∀ j, IsR (G.M i k b j))
    (hqX : ∀ z x, IsR ((G.target z).1 x)) (hqY : ∀ z y, IsR ((G.target z).2 y))
    (H : (j : Vertex) → G.Label → Reg size j →ₗ[ℝ] ℝ)
    (hr : G.Recursion H) (hs : ∀ z, H src z seed = mass z)
    (h : G.Legal src seed) : CheapOn G.Action F := by
  let W := G.walk.shift (unifX,unifY) (Graph.S src seed) η
  let s₀ : G.State := .sync src seed h
  have hW : W.Interior := G.interior M
  obtain ⟨z₀⟩ := M.hmass.toIsProb.nonempty
  have hstart : W.posn s₀ = (unifX,unifY) := embedPair_root _ _ _
  have hleaf : ∀ s z, W.mark s = some z →
      W.posn s = (embedPair (unifX,unifY) (Graph.S src seed) η ∘ G.target) z := by
    intro s z hh
    change G.mark s = some z at hh
    cases s <;> simp [mark] at hh
    subst z
    rfl
  have rank : W.Ranking G.potential := by
    have hh := G.ranking hc
    exact ⟨hh.leaf,hh.active,hh.drift⟩
  have pred : W.Prediction (G.forecast H) := by
    have hh := G.forecast_prediction H hr
    exact ⟨hh.leaf,hh.avg,hh.bounded⟩
  have hb : W.Budget (width G) (credit G) := by
    have hh := budget G hout hconst
    exact ⟨hh.leaf,hh.live,hh.drift,hh.range,hh.code⟩
  have hd : Walk.Dominated hW s₀ z₀ := by
    apply Walk.dominated_of_coords
    intro s z hv
    rw [hstart,hleaf _ _ hv]
    exact ⟨hx z,hy z⟩
  obtain ⟨ht,hsim⟩ := Walk.exact_walk hW s₀ z₀ M hstart hleaf rank pred hs
  refine ⟨Walk.protocol hW s₀ z₀,
    width G ∘ W.state s₀,ht,hsim,?_,Walk.binary_code hW s₀ z₀ hb,
    Walk.geometric hW s₀ z₀ rank rfl ht hd,?_⟩
  · exact qprotocol G he (hconst.symm ▸ Speed.rat) hq hqX hqY hW h z₀
  · have hcst : 1 + 4 * (credit G s₀ - 1) = 1+4*(24/5)*Speed.c := by simp [credit,s₀]; ring
    rw [←hcst]
    exact Walk.expected hW s₀ z₀ hb rfl hd

namespace Machine

theorem cheap_fixed (A : Machine) (π : Dist) (hp : Prob π) (hπ : ∀ i, IsR (π i))
    {η : ℝ} (he : IsR η) (hη : A.Scaled η) (hs : A.Safe π) :
    CheapOn (Idx size ⊕ Vertex ⊕ Bool) (A.sampler π hp η) := by
  let G := A.network π hp
  let W := (A.solve π hp).toLinearMap
  have hi (x : Tot) : W (G.residual x) = x := by
    unfold W G
    simp only [LinearEquiv.coe_coe]
    exact A.solve_left π hp x
  refine cheap_graph G he (A.model hη π hp) ?_ ?_ rfl rfl (A.small_C hp)
    (A.edge_rat π hπ) (A.target_rat_x π hp hπ) (A.target_rat_y π hp)
    (G.prediction W) (G.prediction_rec W hi) (fun _ => rfl) ((A.path_iff hp).mpr hs)
  · intro z x
    rw [A.rawPoint_eq π hp z]
    exact (hη.1 π hp z x).2
  · intro z y
    rw [A.target_tag π hp z]
    exact (hη.2 z y).2

theorem cheap (A : Machine) (π : Dist) (hp : Prob π) (hπ : ∀ i, IsR (π i))
    {η : ℝ} (he : IsR η) (hη : A.Scaled η) (hs : A.Safe π) :
    CheapPerfect (A.sampler π hp η) :=
  ⟨Idx size ⊕ Vertex ⊕ Bool,inferInstance,inferInstance,A.cheap_fixed π hp hπ he hη hs⟩

end Machine
end Reduction
end PrivateSampling
end
end

/-! ## OpBounded -/
section
/-! A deterministic depth bound allows countably many distinct messages.
Every input pair finishes by that depth with probability one. -/
noncomputable section
namespace PrivateSampling.Protocol
variable {X Y Z K : Type} [Fintype Z] [DecidableEq K]

def Bounded (P : Protocol X Y Z K) (n : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ F : Finset K, ∀ x y,
    1 - δ ≤ ∑ t ∈ P.cut F n [], P.reach t x y

theorem Bounded.terminates {P : Protocol X Y Z K} {n : ℕ} (h : P.Bounded n) :
    P.Terminates := by
  intro δ hd
  obtain ⟨F,hF⟩ := h δ hd
  exact ⟨F,n,hF⟩

end PrivateSampling.Protocol
end
end

/-! ## GeometryDepth -/
section
/-!
Quantitative Jensen inequalities for arbitrary countable message alphabets.
On each one-coordinate slice a separately convex majorant agrees with a given
nonnegative potential up to the fixed factor ρ. Shift down by 1 before omitting
branches. The extra unit of depth is the revelation of Alice's final output.
-/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z K : Type} [Fintype X] [Fintype Y]

def LocalTest (d : Pair X Y → ℝ) (ρ : ℝ) (S : Pair X Y → Prop) :=
  ∃ g : Pair X Y → ℝ, SepConv g ∧
    (∀ p, IsProb p.1 → IsProb p.2 → g p ≤ 1) ∧
    (∀ p, d p ≤ g p) ∧ (∀ p, S p → IsProb p.1 → IsProb p.2 → ρ * g p ≤ d p)

structure QuantJensen (d : Pair X Y → ℝ) (ρ : ℝ) : Prop where
  pos : 0 ≤ ρ
  small : ρ ≤ 1
  nn : ∀ p, 0 ≤ d p
  le : ∀ p, IsProb p.1 → IsProb p.2 → d p ≤ 1
  left : ∀ y, LocalTest d ρ (fun p => p.2 = y)
  right : ∀ x, LocalTest d ρ (fun p => p.1 = x)

namespace QuantJensen

variable {d : Pair X Y → ℝ} {ρ : ℝ} (H : QuantJensen d ρ)
    {u : X → ℝ} {v : Y → ℝ} {a : X → ℝ} {b : Y → ℝ}

def shift (d : Pair X Y → ℝ) (ρ : ℝ) (n : ℕ) (p : Pair X Y) : ℝ := ρ^n * d p - 1

include H

theorem shift_nonpos (n : ℕ) (p : Pair X Y) (ha : IsProb p.1) (hb : IsProb p.2) :
    shift d ρ n p ≤ 0 :=
  sub_nonpos.mpr ((mul_le_of_le_one_left (H.nn p)
    (pow_le_one₀ H.pos H.small)).trans (H.le _ ha hb))

private lemma local_step {S : Pair X Y → Prop} (hs : LocalTest d ρ S)
    (n : ℕ) (hu : IsProb u) (hv : IsProb v) :
    ∃ g : Pair X Y → ℝ, SepConv g ∧ (∀ x y, IsProb x → IsProb y → g (x,y) ≤ 0) ∧
      (∀ a b, (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
        val u v (shift d ρ (n+1)) a b ≤ val u v g a b) ∧
      (∀ a b, (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → S (post u a,post v b) →
        val u v g a b ≤ val u v (shift d ρ n) a b) := by
  obtain ⟨f,hf,hb,hm,hl⟩ := hs
  have hρ := H.pos
  refine ⟨_,(hf.constant_mul (pow_nonneg hρ (n+1))).sub_const 1,?_,?_,?_⟩
  · intro x y hx hy
    apply sub_nonpos.mpr
    exact (mul_le_mul_of_nonneg_left (hb (x,y) hx hy) (pow_nonneg hρ _)).trans
      (by rw [mul_one]; exact pow_le_one₀ hρ H.small)
  · intro a b ha hb'
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hρ _)) 1)
      (mul_nonneg (wt_nn ha) (wt_nn hb'))
  · intro a b ha hb' he
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nn ha) (wt_nn hb'))
    apply sub_le_sub_right
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hl _ he (post_prob hu ha) (post_prob hv hb')) (pow_nonneg hρ _)

variable [Fintype Z] (P : Protocol X Y Z K)

theorem branch (hu : IsProb u) (hv : IsProb v) (F : Finset K) (n : ℕ) (t : List K)
    (ht : P.stop t = false) :
    val u v (shift d ρ (n+1)) (P.ax u t) (P.byy v t) ≤
      ∑ k ∈ F, val u v (shift d ρ n) (P.ax u (k::t)) (P.byy v (k::t)) := by
  have hs : ∃ S : Pair X Y → Prop, LocalTest d ρ S ∧
      ∀ k : K, S (post u (P.ax u (k::t)),post v (P.byy v (k::t))) := by
    rcases P.step t ht with ⟨_,h⟩ | ⟨_,h⟩
    · refine ⟨_,H.left (post v (P.byy v t)),fun k => ?_⟩
      exact congrArg (post v) (show P.byy v (k::t) = P.byy v t by ext y; simp only [Protocol.byy,h])
    · refine ⟨_,H.right (post u (P.ax u t)),fun k => ?_⟩
      exact congrArg (post u) (show P.ax u (k::t) = P.ax u t by ext x; simp only [Protocol.ax,h])
  obtain ⟨S,hs,he⟩ := hs
  obtain ⟨g,hg,hb,h₁,h₂⟩ := H.local_step hs n hu hv
  exact (h₁ _ _ (P.ax_nn hu _) (P.byy_nn hv _)).trans
    ((P.step_val hu hv hg hb F t ht).trans (sum_le_sum fun k _ =>
      h₂ _ _ (P.ax_nn hu _) (P.byy_nn hv _) (he k)))

theorem report (hu : IsProb u) (hv : IsProb v) (n : ℕ) (t : List K) :
    val u v (shift d ρ (n+1)) (P.ax u t) (P.byy v t) ≤
      ∑ z, val u v (fun p => d p - 1) (P.reported u t z) (P.byy v t) := by
  obtain ⟨g,hg,hb,h₁,h₂⟩ := H.local_step (H.left (post v (P.byy v t))) n hu hv
  refine (h₁ _ _ (P.ax_nn hu _) (P.byy_nn hv _)).trans
    ((P.report_val hu hv hg hb t).trans (sum_le_sum fun z _ =>
      (h₂ _ _ (P.reported_nn hu _ _) (P.byy_nn hv _) rfl).trans ?_))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_of_le_one_left (H.nn _)
      (pow_le_one₀ H.pos H.small)) 1)
    (mul_nonneg (wt_nn (P.reported_nn hu _ _)) (wt_nn (P.byy_nn hv _)))

variable [DecidableEq K]

theorem cut (hu : IsProb u) (hv : IsProb v) (F : Finset K) (n : ℕ) (t : List K) :
    val u v (shift d ρ (n+1)) (P.ax u t) (P.byy v t) ≤
      ∑ s ∈ P.cut F n t, ∑ z, val u v (fun p => d p - 1)
        (P.reported u s z) (P.byy v s) := by
  induction n generalizing t with
  | zero =>
    cases h : P.stop t with
    | false =>
      simp only [Protocol.cut, h,Bool.false_eq_true,ite_false,sum_empty]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (wt_nn (P.ax_nn hu t)) (wt_nn (P.byy_nn hv t)))
        (H.shift_nonpos _ _ (post_prob hu (P.ax_nn hu t)) (post_prob hv (P.byy_nn hv t)))
    | true =>
      rw [P.cut_stop F _ h,sum_singleton]
      exact H.report P hu hv _ _
  | succ n ih =>
    cases h : P.stop t with
    | true =>
      rw [P.cut_stop F _ h,sum_singleton]
      exact H.report P hu hv _ _
    | false =>
      rw [P.cut_succ F n h]
      exact (H.branch P hu hv F (n+1) t h).trans (sum_le_sum fun k _ => ih _)

variable [DecidableEq Z] {G : X → Y → Z → ℝ} {mass : Z → ℝ} {target : Z → Pair X Y}

theorem lower (M : Model G u v mass target) {γ ε : ℝ}
    (hg : 0 < γ) (hlo : ∀ x y z, γ ≤ G x y z)
    (he : ∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → ∀ z, d p ≤ prodGap p (target z))
    {n : ℕ} (hn : P.Bounded n) (hp : P.Simulates G ε) :
    ρ^(n+1) * d (u,v) ≤ 6 * (1 + 2/γ) * ε := by
  have hu := M.hu.toIsProb
  have hv := M.hv.toIsProb
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨F,hF⟩ := hn δ hδ
  have hw := P.cut_mass_lower hu hv F n δ hF
  have hx := P.cut_error M hg hlo hp F n
  have hj := H.cut P hu hv F n []
  have ha : P.ax u [] = u := by ext x; simp [Protocol.ax,P.rootA]
  have hb : P.byy v [] = v := by ext y; simp [Protocol.byy,P.rootB]
  rw [ha,hb,← sum_attach,sum_comm] at hj
  have hh : ∀ p : Pair X Y, IsProb p.1 → IsProb p.2 → ∀ z,
      d p ≤ 0 + 1 * prodGap p (target z) := by simpa using he
  have hs : val u v (shift d ρ (n+1)) u v ≤ ∑ z, ∑ t : ↥(P.cut F n []),
      ((0-1)*P.leafMass u v t.val z + 1 * P.leafError u v target t.val z) :=
    hj.trans (sum_le_sum fun z _ => sum_le_sum fun t _ =>
      P.terminal_test hu hv hh t.val z)
  simp only [val,post_self hu,post_self hv,wt,hu.total,hv.total,one_mul,shift,
    sum_add_distrib,← mul_sum] at hs
  linarith only [hs,hw,hx]

end QuantJensen
end PrivateSampling
end
end

/-! ## GeometryDistance -/
section
/-!
A finite family of convex patches. The distance to the nearest patch satisfies
a quantitative Jensen inequality if distinct patches have separated projections
on both factors. Coincident patches can be indexed more than once.
-/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y Z : Type} [Fintype X] [Fintype Y]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sepconv_distance (L : Pair X Y →ₗ[ℝ] E)
    {T : Set E} (ht : IsCompact T) (hne : T.Nonempty) (hc : Convex ℝ T) :
    SepConv fun p => Metric.infDist (L p) T := by
  apply SepConv.mk_mix ((Metric.continuous_infDist_pt T).comp L.continuous_of_finiteDimensional)
  intro A B _ a b ha hb hab
  obtain ⟨u,hu,eu⟩ := ht.exists_infDist_eq_dist hne (L A)
  obtain ⟨v,hv,ev⟩ := ht.exists_infDist_eq_dist hne (L B)
  simp only [Function.comp_apply]
  rw [eu,ev]
  refine (Metric.infDist_le_dist_of_mem (hc hu hv ha hb hab)).trans ?_
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,map_add,map_smul,map_smul,
    add_sub_add_comm,← smul_sub,← smul_sub]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb])

end

variable [Fintype Z] [Nonempty Z]
def nearest (D : Z → Pair X Y → ℝ) (p : Pair X Y) :=
  univ.inf' univ_nonempty (fun z => D z p)

omit [Fintype X] [Fintype Y] in
lemma nearest_le (D : Z → Pair X Y → ℝ) (p : Pair X Y) (z : Z) : nearest D p ≤ D z p :=
  inf'_le _ (mem_univ z)

omit [Fintype X] [Fintype Y] in
lemma le_nearest (D : Z → Pair X Y → ℝ) (p : Pair X Y) {a : ℝ}
    (ha : ∀ z, a ≤ D z p) : a ≤ nearest D p :=
  le_inf' _ _ fun z _ => ha z

theorem QuantJensen.of_patches (D : Z → Pair X Y → ℝ) {ρ : ℝ} (hp : 0 ≤ ρ) (hs : ρ ≤ 1)
    (hc : ∀ z, SepConv (D z)) (hn : ∀ z p, 0 ≤ D z p)
    (hb : ∀ z p, IsProb p.1 → IsProb p.2 → D z p ≤ 1)
    (hd : ∀ z w, D z = D w ∨ ∀ p q, ParallelPair p q → 2*ρ ≤ D z p + D w q) :
    QuantJensen (nearest D) ρ := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  have fib (S : Pair X Y → Prop) (h : ∀ p q, S p → S q → ParallelPair p q) :
      LocalTest (nearest D) ρ S := by
    by_cases he : ∃ z p, S p ∧ D z p < ρ
    · obtain ⟨z,p,hp',hz⟩ := he
      refine ⟨D z,hc z,hb z,fun q => nearest_le D q z,?_⟩
      intro q hq hx hy
      apply le_nearest
      intro w
      rcases hd z w with e|e
      · rw [e]
        exact mul_le_of_le_one_left (hn _ _) hs
      · have hh := e p q (h p q hp' hq)
        exact (mul_le_of_le_one_right hp (hb z q hx hy)).trans (by linarith)
    · refine ⟨D z₀,hc z₀,hb z₀,fun q => nearest_le D q z₀,?_⟩
      intro q hq hx hy
      refine (mul_le_of_le_one_right hp (hb z₀ q hx hy)).trans (le_nearest D q ?_)
      exact fun w => le_of_not_gt fun h' => he ⟨w,q,hq,h'⟩
  exact ⟨hp,hs,fun p => le_nearest D p (fun z => hn z p),
    fun p hx hy => (nearest_le D p z₀).trans (hb z₀ p hx hy),
    fun y => fib _ (fun _ _ h₁ h₂ => Or.inr (h₁.trans h₂.symm)),
    fun x => fib _ (fun _ _ h₁ h₂ => Or.inl (h₁.trans h₂.symm))⟩

end PrivateSampling
end
end

/-! ## GeometryProjection -/
section
/-!
Project the first posterior onto its block masses. With the sup norm the
projection varies by at most the joint ℓ¹ discrepancy and has diameter at
most one on probability vectors.
-/
noncomputable section
namespace PrivateSampling
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma prodGap_left {p q : Pair X Y} (hp : IsProb p.2) (hq : IsProb q.2) :
    ∑ x, |p.1 x - q.1 x| ≤ prodGap p q := by
  rw [prodGap,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  have hh := abs_sum_le_sum_abs (fun j => p.1 i * p.2 j - q.1 i * q.2 j) univ
  simpa only [sum_sub_distrib,← mul_sum,hp.total,hq.total,mul_one] using hh

lemma prodGap_right {p q : Pair X Y} (hp : IsProb p.1) (hq : IsProb q.1) :
    ∑ y, |p.2 y - q.2 y| ≤ prodGap p q := by
  rw [prodGap,Fintype.sum_prod_type,sum_comm (f := fun i j => |p.1 i * p.2 j - q.1 i * q.2 j|)]
  refine sum_le_sum fun j _ => ?_
  have hh := abs_sum_le_sum_abs (fun i => p.1 i * p.2 j - q.1 i * q.2 j) univ
  simpa only [sum_sub_distrib,← sum_mul,hp.total,hq.total,one_mul] using hh

lemma IsProb.dist_le {p q : X → ℝ} (hp : IsProb p) (hq : IsProb q) : dist p q ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).mpr fun i => ?_
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hp.nn i,hp.le_one i,hq.nn i,hq.le_one i]

namespace Graph

variable {I : Type} {m : I → ℕ}

def reduce : Pair (Idx m) I →ₗ[ℝ] Pair I I :=
  ((LinearMap.pi (fun i => mass i)).comp (LinearMap.fst _ _ _)).prod (LinearMap.snd _ _ _)

@[simp] lemma reduce_x (p : Pair (Idx m) I) (i : I) : (reduce p).1 i = mass i p.1 := rfl
@[simp] lemma reduce_y (p : Pair (Idx m) I) : (reduce p).2 = p.2 := rfl

variable [Fintype I]

lemma mass_prob {x : RawX m} (h : IsProb x) : IsProb (fun i => mass i x) := by
  constructor
  · intro i
    rw [mass_apply]
    exact sum_nonneg fun a _ => h.nn ⟨i,a⟩
  · simp_rw [mass_apply]
    have hs := h.total
    rw [Fintype.sum_sigma] at hs
    exact hs

lemma dist_reduce_bound {p q : Pair (Idx m) I} (hp : IsProb p.1) (hr : IsProb p.2)
    (hq : IsProb q.1) (hs : IsProb q.2) : dist (reduce p) (reduce q) ≤ 1 := by
  rw [Prod.dist_eq]
  exact max_le ((mass_prob hp).dist_le (mass_prob hq)) (hr.dist_le hs)

lemma dist_reduce_gap {p q : Pair (Idx m) I} (hp : IsProb p.1) (hr : IsProb p.2)
    (hq : IsProb q.1) (hs : IsProb q.2) : dist (reduce p) (reduce q) ≤ prodGap p q := by
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (prodGap_nn _ _)).mpr fun i => ?_)
    ((dist_pi_le_iff (prodGap_nn _ _)).mpr fun i => ?_)
  · rw [Real.dist_eq,reduce_x,reduce_x,mass_apply,mass_apply,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (prodGap_left hr hs))
    rw [Fintype.sum_sigma]
    exact single_le_sum (f:=fun j => ∑ a : Fin (m j), |p.1 ⟨j,a⟩ - q.1 ⟨j,a⟩|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  · rw [Real.dist_eq,reduce_y,reduce_y]
    exact (single_le_sum (f:=fun j => |p.2 j - q.2 j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (prodGap_right hp hq)

lemma dist_embed_reduce (o r p q : Pair (Idx m) I) {η : ℝ} (he : 0 < η) :
    η * dist (reduce (embedPair r o η⁻¹ p)) (reduce (embedPair r o η⁻¹ q)) =
    dist (reduce p) (reduce q) := by
  have hd : embedPair r o η⁻¹ p - embedPair r o η⁻¹ q = η⁻¹ • (p-q) := by
    ext j <;> simp [embedPair,embed] <;> ring
  rw [dist_eq_norm,dist_eq_norm,← map_sub,hd,map_smul,
    norm_smul_of_nonneg (inv_nonneg.mpr he.le),map_sub,mul_inv_cancel_left₀ he.ne']

end Graph
end PrivateSampling
end
end

/-! ## GeometryPatches -/
section
/-!
Group terminals of type A by their vertex and type B by their destination.
After projection every group lies in a convex set with explicit coordinate bounds.
-/
noncomputable section
namespace PrivateSampling.Graph

variable {I : Type} [DecidableEq I] {m : I → ℕ}

/-- Coordinate conditions for a projected patch. -/
def shape (c : ℝ) : I ⊕ I → Set (Pair I I)
  | .inl i => {p | 1+c ≤ p.1 i ∧ (∀ j, j ≠ i → p.1 j ≤ 0) ∧ p.2 = e i}
  | .inr i => {p | p.1 i = 1 ∧ (∀ j, j ≠ i → p.1 j ≤ 0) ∧ p.2 i = -1 ∧
      ∀ j, j ≠ i → 0 ≤ p.2 j}

lemma shape_convex (c : ℝ) (r : I ⊕ I) : Convex ℝ (shape c r) := by
  intro p hp q hq a b ha hb hab
  have hn (i : I) (h : p.1 i ≤ 0) (h' : q.1 i ≤ 0) : (a • p + b • q).1 i ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h) (mul_nonpos_of_nonneg_of_nonpos hb h')
  cases r with
  | inl i =>
    rcases hp with ⟨hx,hy,he⟩
    rcases hq with ⟨hx',hy',he'⟩
    refine ⟨?_,fun j h => hn j (hy j h) (hy' j h),?_⟩
    · change 1+c ≤ a * p.1 i + b * q.1 i
      exact (show 1+c = a*(1+c)+b*(1+c) by rw [← add_mul,hab,one_mul]).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hx' hb))
    · change a • p.2 + b • q.2 = e i
      rw [he,he',← add_smul,hab,one_smul]
  | inr i =>
    rcases hp with ⟨hx,hy,he,hz⟩
    rcases hq with ⟨hx',hy',he',hz'⟩
    refine ⟨?_,fun j h => hn j (hy j h) (hy' j h),?_,?_⟩
    · change a*p.1 i+b*q.1 i=1
      rw [hx,hx',mul_one,mul_one,hab]
    · change a*p.2 i+b*q.2 i= -1
      rw [he,he',← add_mul,hab,one_mul]
    · exact fun j h => add_nonneg (mul_nonneg ha (hz j h)) (mul_nonneg hb (hz' j h))

variable [Fintype I] (G : Graph I m)

def role : G.Label → I ⊕ I
  | .inl ⟨i,_⟩ => .inl i
  | .inr ⟨_,k,_⟩ => .inr k.val

def cluster (r : I ⊕ I) := (reduce ∘ G.target) '' {z | G.role z = r}

def patch (z : G.Label) : Set (Pair I I) := convexHull ℝ (G.cluster (G.role z))

theorem proj_mem (z : G.Label) : reduce (G.target z) ∈ G.patch z :=
  subset_convexHull ℝ _ ⟨z,rfl,rfl⟩

theorem patch_ne (z : G.Label) : (G.patch z).Nonempty := ⟨_,G.proj_mem z⟩

theorem patch_compact (z : G.Label) : IsCompact (G.patch z) :=
  ((Set.toFinite _).image _).isCompact_convexHull ℝ

theorem patch_convex (z : G.Label) : Convex ℝ (G.patch z) := convex_convexHull _ _

theorem c_le_C (hn : ∀ i, (G.out i).Nonempty) (i : I) : G.c ≤ G.C i :=
  le_mul_of_one_le_right G.pos.le (by exact_mod_cast (Finset.one_le_card.mpr (hn i)))

theorem c_le_one (hn : ∀ i, (G.out i).Nonempty) (i : I) : G.c ≤ 1 :=
  (G.c_le_C hn i).trans (G.small i).le

theorem proj_shape (hn : ∀ i, (G.out i).Nonempty) (z : G.Label) :
    reduce (G.target z) ∈ shape G.c (G.role z) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · refine ⟨?_,?_,rfl⟩
    · change 1+G.c ≤ mass i (G.X i (f a))
      simp only [mass_apply,G.block_X_self,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
        basis_sum,mul_one]
      rw [← one_div,le_div_iff₀ (G.one_sub_C_pos i)]
      have h := G.c_le_C hn i
      nlinarith [G.pos]
    · intro j hj
      change mass j (G.X i (f a)) ≤ 0
      rw [mass_apply]
      by_cases he : j ∈ G.out i
      · simp only [G.block_X_next he,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
          ← Finset.mul_sum,Finset.sum_neg_distrib,G.preserve he,basis_sum,mul_one]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (G.one_sub_C_pos i).le)
          (neg_nonpos.mpr G.pos.le)
      · simp [G.block_X_off hj he]
  · refine ⟨?_,?_,Y_target (G.ne_edge k.property),?_⟩
    · change mass k.val (E k.val (f a)) = 1
      simp
    · intro j hj
      exact (mass_other hj (f a)).le
    · intro j hj
      change 0 ≤ Y i k.val j
      by_cases h : j = i
      · rw [h,Y_self (G.ne_edge k.property)]
        norm_num
      · rw [Y_other h hj]

theorem patch_shape (hn : ∀ i, (G.out i).Nonempty) (z : G.Label) :
    G.patch z ⊆ shape G.c (G.role z) := by
  refine convexHull_min ?_ (shape_convex _ _)
  rintro _ ⟨w,hw,rfl⟩
  change G.role w = G.role z at hw
  rw [← hw]
  exact G.proj_shape hn w

end PrivateSampling.Graph
end
end

/-! ## GeometrySeparated -/
section
/-! Both projections of distinct patch types are separated. -/
noncomputable section
namespace PrivateSampling.Graph
variable {I : Type} [Fintype I]

lemma le_dist_at {x y : I → ℝ} (i : I) {a : ℝ} (h : a ≤ x i - y i) : a ≤ dist x y :=
  h.trans ((le_abs_self _).trans ((Real.dist_eq _ _).ge.trans (dist_le_pi_dist x y i)))

lemma dist_left {p q : Pair I I} : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]
  exact le_max_left _ _

lemma dist_right {p q : Pair I I} : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]
  exact le_max_right _ _

lemma dist_side {p q x y : Pair I I}
    (h : ParallelPair p q) {a : ℝ} (h₁ : a ≤ dist x.1 y.1) (h₂ : a ≤ dist x.2 y.2) :
    a ≤ dist p x + dist q y := by
  rcases h with h|h
  · refine h₁.trans ((dist_triangle x.1 p.1 y.1).trans ?_)
    rw [dist_comm x.1,h]
    exact add_le_add (h.symm ▸ (dist_left (p:=p) (q:=x))) dist_left
  · refine h₂.trans ((dist_triangle x.2 p.2 y.2).trans ?_)
    rw [dist_comm x.2,h]
    exact add_le_add (h.symm ▸ (dist_right (p:=p) (q:=x))) dist_right

variable [DecidableEq I] {p q : Pair I I} {c : ℝ}

private lemma sep_ab {i k : I} (hc : c ≤ 1)
    (hp : p ∈ shape c (.inl i)) (hq : q ∈ shape c (.inr k)) :
    c ≤ dist p.1 q.1 ∧ c ≤ dist p.2 q.2 := by
  rcases hp with ⟨ha,_,he⟩
  rcases hq with ⟨hb,hb',hy,_⟩
  constructor
  · apply le_dist_at i
    by_cases h : i = k
    · subst k
      linarith
    · linarith [hb' i h]
  · apply le_dist_at k
    rw [he,hy,e_apply]
    split <;> linarith

lemma shape_gap {r s : I ⊕ I} (hc : c ≤ 1) (hne : r ≠ s)
    (hp : p ∈ shape c r) (hq : q ∈ shape c s) :
    c ≤ dist p.1 q.1 ∧ c ≤ dist p.2 q.2 := by
  rcases r with i|i <;> rcases s with k|k
  · have h : i ≠ k := fun e => hne (congrArg Sum.inl e)
    rcases hp with ⟨ha,_,he⟩
    rcases hq with ⟨_,hb,he'⟩
    exact ⟨le_dist_at i (by linarith [hb i h]),le_dist_at i (by simpa [he,he',h] using hc)⟩
  · exact sep_ab hc hp hq
  · rw [dist_comm p.1,dist_comm p.2]
    exact sep_ab hc hq hp
  · have h : i ≠ k := fun e => hne (congrArg Sum.inr e)
    rcases hp with ⟨ha,_,_,he⟩
    rcases hq with ⟨_,hb,he',_⟩
    exact ⟨le_dist_at i (by linarith [hb i h]),le_dist_at k (by linarith [he k h.symm])⟩

lemma shape_root {m : I → ℕ} (i : I) (b : Reg m i) (hb : ∑ a, b a = 1)
    {r : I ⊕ I} (hc : c ≤ 1) (hq : q ∈ shape c r) :
    c ≤ dist (reduce (S i b)) q := by
  rcases r with j|j
  · rw [dist_comm]
    refine (le_dist_at j ?_).trans dist_left
    change c ≤ q.1 j - mass j (E i b)
    have hh : 1+c ≤ q.1 j := hq.1
    by_cases he : j = i
    · subst j
      rw [mass_self,hb]
      linarith
    · rw [mass_other he]
      linarith
  · refine (le_dist_at j ?_).trans dist_right
    change c ≤ e i j - q.2 j
    have hh : q.2 j = -1 := hq.2.2.1
    rw [hh,e_apply]
    split <;> linarith

end PrivateSampling.Graph
end
end

/-! ## GeometryLower -/
section
/-!
The distance test yields an explicit uniform lower bound for the error of
any bounded-depth protocol. The bound applies to every positive model, without
an assumption of statistical feasibility or any path constraint.
-/
noncomputable section
namespace PrivateSampling.Graph

variable {I K : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
    {o r : Pair (Idx m) I} {η ρ : ℝ}

def score (o r : Pair (Idx m) I) (η : ℝ) (z : G.Label) (p : Pair (Idx m) I) :=
  η * Metric.infDist (reduce (embedPair r o η⁻¹ p)) (G.patch z)

set_option maxHeartbeats 800000 in
lemma score_sep (he : 0 < η) (z : G.Label) : SepConv (G.score o r η z) :=
  by
    have h := sepconv_distance (reduce (m:=m)) (G.patch_compact z) (G.patch_ne z)
      (G.patch_convex z)
    have h' := (h.embedPair_comp r o η⁻¹).constant_mul he.le
    unfold score
    simpa only [Function.comp_apply] using h'

lemma score_bound (he : 0 < η) (z : G.Label) (p : Pair (Idx m) I) :
    G.score o r η z p ≤ dist (reduce p) (reduce (embedPair o r η (G.target z))) := by
  rw [← dist_embed_reduce o r p _ he, embedPair_inverse _ _ _ he.ne']
  exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (G.proj_mem z)) he.le

lemma score_separated (hn : ∀ i, (G.out i).Nonempty)
    (he : 0 < η) (hs : 2*ρ ≤ G.c * η) (z w : G.Label) :
    G.score o r η z = G.score o r η w ∨
    ∀ p q, ParallelPair p q → 2*ρ ≤ G.score o r η z p + G.score o r η w q := by
  by_cases h : G.role z = G.role w
  · left
    funext x
    simp only [score,patch,h]
  right
  intro p q hp
  let A := reduce (embedPair r o η⁻¹ p)
  let B := reduce (embedPair r o η⁻¹ q)
  have hAB : ParallelPair A B := by
    rcases hp with hp | hp
    · left
      ext i
      simp only [A,B,reduce_x,embedPair,hp]
    · right
      simp only [A,B,reduce_y,embedPair,hp]
  obtain ⟨x,hx,hx'⟩ := (G.patch_compact z).exists_infDist_eq_dist (G.patch_ne z) A
  obtain ⟨y,hy,hy'⟩ := (G.patch_compact w).exists_infDist_eq_dist (G.patch_ne w) B
  obtain ⟨hu,hv⟩ := shape_gap (G.c_le_one hn ((G.role z).elim id id))
    h (G.patch_shape hn z hx) (G.patch_shape hn w hy)
  change _ ≤ η * Metric.infDist A _ + η * Metric.infDist B _
  rw [hx',hy',← mul_add]
  exact hs.trans ((mul_comm G.c η).le.trans
    (mul_le_mul_of_nonneg_left (dist_side hAB hu hv) he.le))

lemma score_root (hn : ∀ i, (G.out i).Nonempty)
    {i : I} {b : Reg m i} (hb : ∑ a, b a = 1) (he : 0 < η) (z : G.Label) :
    G.c * η ≤ G.score o (S i b) η z o := by
  rw [score,embedPair_root,mul_comm G.c]
  obtain ⟨x,hx,hx'⟩ := (G.patch_compact z).exists_infDist_eq_dist
    (G.patch_ne z) (reduce (S i b))
  rw [hx']
  exact mul_le_mul_of_nonneg_left
    (shape_root i b hb (G.c_le_one hn i) (G.patch_shape hn z hx)) he.le

variable {F : Idx m → I → G.Label → ℝ} {u : RawX m} {v : I → ℝ}
    {w : G.Label → ℝ} {i : I} {b : Reg m i} {γ ε : ℝ}
    [DecidableEq K] [DecidableEq G.Label]

theorem depth_bound (hn : ∀ i, (G.out i).Nonempty) (hb : ∑ a, b a = 1)
    (M : Model F u v w (embedPair (u,v) (S i b) η ∘ G.target))
    (he : 0 < η) (hg : 0 < γ) (hlo : ∀ x y z, γ ≤ F x y z)
    (hr : 0 ≤ ρ) (hs : ρ ≤ 1) (hc : 2*ρ ≤ G.c * η)
    (P : Protocol (Idx m) I G.Label K) {n : ℕ} (ht : P.Bounded n) (hp : P.Simulates F ε) :
    G.c * η / (6*(1+2/γ)) * ρ^(n+1) ≤ ε := by
  let D := G.score (u,v) (S i b) η
  let _ : Nonempty G.Label := M.hmass.toIsProb.nonempty
  have H : QuantJensen (nearest D) ρ := by
    apply QuantJensen.of_patches _ hr hs (G.score_sep he)
      (fun _ _ => mul_nonneg he.le Metric.infDist_nonneg) _ (G.score_separated hn he hc)
    intro z p hx hy
    exact (G.score_bound he z p).trans
      (dist_reduce_bound hx hy (M.hp z).toIsProb (M.hq z).toIsProb)
  have hh := H.lower P M hg hlo (fun p hx hy z =>
    (nearest_le D p z).trans ((G.score_bound he z p).trans
      (dist_reduce_gap hx hy (M.hp z).toIsProb (M.hq z).toIsProb))) ht hp
  have hroot : G.c * η ≤ nearest D (u,v) :=
    le_nearest D _ (G.score_root hn hb he)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (G.c * η),mul_comm ε]
  exact (mul_le_mul_of_nonneg_left hroot (pow_nonneg hr _)).trans hh

theorem depth_lower (hn : ∀ i, (G.out i).Nonempty) (hb : ∑ a, b a = 1)
    (M : Model F u v w (embedPair (u,v) (S i b) η ∘ G.target))
    (he : 0 < η) (hg : 0 < γ) (hlo : ∀ x y z, γ ≤ F x y z)
    (P : Protocol (Idx m) I G.Label K) {n : ℕ} (ht : P.Bounded n) (hp : P.Simulates F ε) :
    G.c * η / (6*(1+2/γ)) * ((2+8/(G.c*η))⁻¹)^(n+1) ≤ ε := by
  have hc := mul_pos G.pos he
  have hd : 0 < 2+8/(G.c*η) := by positivity
  refine G.depth_bound hn hb M he hg hlo (inv_nonneg.mpr hd.le) ?_ ?_ P ht hp
  · rw [inv_le_one₀ hd]
    linarith [div_pos (show (0:ℝ)<8 by norm_num) hc]
  · rw [← div_eq_mul_inv,div_le_iff₀ hd,mul_add,mul_div_cancel₀ _ hc.ne']
    linarith

theorem no_bounded_perfect (hn : ∀ i, (G.out i).Nonempty) (hb : ∑ a, b a = 1)
    (M : Model F u v w (embedPair (u,v) (S i b) η ∘ G.target))
    (he : 0 < η) (P : Protocol (Idx m) I G.Label K) {n : ℕ} (ht : P.Bounded n) :
    ¬ P.Simulates F 0 := by
  intro hp
  obtain ⟨γ,hg,hlo⟩ := M.floor
  have hh := G.depth_lower hn hb M he hg hlo P ht hp
  have hc := G.pos
  exact (not_lt_of_ge hh) (by positivity)

end PrivateSampling.Graph
end
end

/-! ## Duration -/
section
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

set_option linter.concreteInstances false
variable [Speed]

def DepthBound (F : Table ℝ) (η : ℝ) :=
  ∀ {K : Type} [DecidableEq K] (P : Protocol (Idx size) Vertex Out K) (n : ℕ)
    (ε : ℝ), P.Bounded n → P.Simulates F ε →
    (Speed.c:ℝ) * η / (6*(1+2/(floorMass/4))) * ((2+8/((Speed.c:ℝ)*η))⁻¹)^(n+1) ≤ ε

theorem DepthBound.infinite {F : Table ℝ} {η : ℝ} (h : DepthBound F η) (he : 0 < η)
    {K : Type} [DecidableEq K] (P : Protocol (Idx size) Vertex Out K) (n : ℕ)
    (ht : P.Bounded n) : ¬ P.Simulates F 0 := by
  intro hp
  have hx := floor_pos
  have hc := Speed.pos
  exact not_lt_of_ge (h P n 0 ht hp) (by positivity)

namespace Machine
variable (A : Machine)

lemma out_nonempty (π : Dist) (hp : Prob π) (i : Vertex) :
    ((A.network π hp).out i).Nonempty := by
  cases i with
  | none => exact ⟨some first,(link_src _).mpr rfl⟩
  | some v => exact ⟨_,A.core_step hp v 0⟩

theorem duration {η : ℝ} (he : 0 < η) (hη : A.Scaled η)
    (π : Dist) (hp : Prob π) : DepthBound (A.sampler π hp η) η := by
  intro K _ P n ε ht hs
  have hlo := (A.regular π hp η (A.model hη π hp)
    (A.scaled_lower hη _ _ _ (A.pay_pos π hp))).2.1
  exact (A.network π hp).depth_lower (i:=src) (b:=seed) (η:=η) (A.out_nonempty π hp)
    (by simp [seed,size]) (A.model hη π hp) he
    (div_pos floor_pos (by norm_num : (0:ℝ) < 4)) hlo P ht hs

theorem hard_depth (ha : Hard A) :
    ∃ (T : Family) (η : ℝ), 0 < η ∧ Represents A T ∧ Nonseparable T ∧ HardMixture T ∧
      ∀ p, simplex p → DepthBound (asReal (affineTable T p)) η := by
  obtain ⟨η,hr,he,hη⟩ := A.exists_scale
  obtain ⟨T,ht⟩ := basis_tables A η hr
  have h := A.constructs he hη ht
  have hn := obstruction A ha T h
  refine ⟨T,η,he,h,hn.1,hn.2,?_⟩
  intro p hp
  rw [A.sampler_mix ht p hp]
  exact A.duration he hη _ _

end Machine
end PrivateSampling.Reduction
end
end

/-! ## Recovery -/
section
/-! The eight outputs along the source edge suffice to recover π by a
fixed *linear* map on tables. The seven generators are linearly independent. -/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph

def initialOut (a : Fin 8) : Out :=
  .inr ⟨src,⟨some first,(link_src _).mpr rfl⟩,a⟩

def averages : Table ℝ →ₗ[ℝ] Signed where
  toFun T a := ∑ x, ∑ y, unifX x * unifY y * T x y (initialOut a)
  map_add' T U := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t T := by
    ext
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring

set_option linter.concreteInstances false
variable [Speed]

def recover : Table ℝ →ₗ[ℝ] Dist :=
  LinearMap.fst ℝ Dist ℝ ∘ₗ encoding.symm.toLinearMap ∘ₗ (τ⁻¹ • averages)

namespace Machine
variable (A : Machine) {η : ℝ} (hη : A.Scaled η)

include hη in
theorem read_mass (π : Dist) (hp : Prob π) :
    averages (A.sampler π hp η) = τ • encoding (π,1) := by
  have M := A.model hη π hp
  ext a
  change ∑ x, ∑ y, unifX x * unifY y * A.sampler π hp η x y (initialOut a) = _
  simp only [M.bayes,← Finset.mul_sum,(M.hq _).total,mul_one,(M.hp _).total]
  unfold weights
  rw [A.pay_eq]
  change (Speed.c:ℝ)/2 * A.edge π src (some first) (block src (A.solution π hp)) a = _
  rw [A.src_solution]
  change (Speed.c:ℝ)/2 * ((1:ℝ) • encoding (π,1)) a = τ * encoding (π,1) a
  rw [one_smul]
  norm_num [τ]

include hη in
theorem recover_start (π : Dist) (hp : Prob π) : recover (A.sampler π hp η) = π := by
  simp [recover,A.read_mass hη, inv_smul_smul₀ tau_pos.ne']

include hη in
theorem independence {T : Family}
    (ht : ∀ j, asReal (T j) = A.sampler (pureStart j) (pure_prob j) η) :
    LinearIndependent ℝ (fun j => asReal (T j)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  have h := congrArg recover hw
  simp only [map_sum,map_smul,map_zero,ht,A.recover_start hη,← mix_start] at h
  exact congrFun h j

end Machine
end PrivateSampling.Reduction
end
end

/-! ## GapCodes -/
section
/-! Primitive recursion on arbitrary finite lists and signed rational codes.
All equality tests on numerical data are comparisons of rational values. -/
namespace PrivateSampling.Gap

open Primrec

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

theorem pite {p : α → Prop} [DecidablePred p] {f g : α → β} (h : PrimrecPred p)
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => if p a then f a else g a) := by
  exact (Primrec.cond h.decide hf hg).of_eq fun a => by by_cases ha : p a <;> simp [ha]

theorem pimp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a := by
  exact (hp.not.or hq).of_eq (fun _ => or_iff_not_imp_left.trans (by simp))

theorem pall {I : Type} [Fintype I] {p : α → I → Prop}
    (h : ∀ i, PrimrecPred (fun a => p a i)) :
    PrimrecPred (fun a => ∀ i, p a i) :=
  (prim_forall_finset Finset.univ (P:=fun i a => p a i) h).of_eq (fun _ => by simp)

theorem all_list {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun a : α × β => p a.1 a.2)) :
    PrimrecPred (fun a => ∀ b ∈ f a, p a b) := by
  classical
  let q (a : α) (b : β) := decide (p a b)
  have hq : Primrec₂ q := Primrec.to₂ hp.decide
  exact (Primrec.eq.comp (Primrec.list_all hf hq) (Primrec.const true)).of_eq
    (fun a => by simp [q])

theorem pmem {f : α → List β} {g : α → β} (hg : Primrec g) (hf : Primrec f) :
    PrimrecPred (fun a => g a ∈ f a) := by
  have hh := all_list (p:=fun a b => ¬g a = b) hf
    (Primrec.eq.comp (hg.comp Primrec.fst) Primrec.snd).not
  exact hh.not.of_eq fun a => by simp

theorem pcount [DecidableEq β] {f : α → List β} {g : α → β} (hg : Primrec g) (hf : Primrec f) :
    Primrec (fun a => (f a).count (g a)) := by
  let h (a : α) (p : β × ℕ) := if p.1 = g a then p.2+1 else p.2
  have hh : Primrec₂ h := by
    change Primrec (fun p : α × β × ℕ => h p.1 p.2)
    exact pite (Primrec.eq.comp (fst.comp snd) (hg.comp fst))
      (nat_add.comp (snd.comp snd) (Primrec.const 1)) (snd.comp snd)
  refine (list_foldr hf (Primrec.const 0) hh).of_eq fun a => ?_
  induction f a with
  | nil => simp
  | cons b l ih =>
    by_cases hb : b = g a
    · simp [h,hb,ih]
    · simp [h,hb,ih]

theorem pnodup {f : α → List β} (hf : Primrec f) : PrimrecPred (fun a => (f a).Nodup) := by
  classical
  exact (all_list (p:=fun a b => (f a).count b = 1) hf
    (Primrec.eq.comp (pcount snd (hf.comp fst)) (Primrec.const 1))).of_eq
      (fun _ => List.nodup_iff_count_eq_one.symm)

def Coded (f : α → ℝ) : Prop := ∃ g : α → RatCode, Primrec g ∧ ∀ x, (readQ (g x) : ℝ) = f x

namespace Coded
variable {f g : α → ℝ}

theorem of_eq (h : Coded f) (he : ∀ x, f x = g x) : Coded g := funext he ▸ h

theorem comp {u : β → α} (h : Coded f) (hu : Primrec u) : Coded (fun b => f (u b)) := by
  obtain ⟨r,hr,hf⟩ := h
  exact ⟨_,hr.comp hu,fun _ => hf _⟩

theorem fromQ {p : α → ℚ} (h : HasCode p) : Coded (fun x => (p x : ℝ)) := by
  obtain ⟨r,hr,hf⟩ := h
  exact ⟨r,hr,fun x => by rw [hf]⟩

theorem zero : Coded (fun _ : α => (0:ℝ)) := by
  simpa using fromQ (HasCode.const (α:=α) 0)
theorem one : Coded (fun _ : α => (1:ℝ)) := by
  simpa using fromQ (HasCode.const (α:=α) 1)
theorem two : Coded (fun _ : α => (2:ℝ)) := by
  simpa using fromQ (HasCode.const (α:=α) 2)

theorem add (h : Coded f) (hg : Coded g) : Coded (fun x => f x + g x) := by
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨s,hs,ht⟩ := hg
  exact ⟨_,addQ_prim.comp hr hs,fun x => by rw [readQ_add,Rat.cast_add,hf,ht]⟩

theorem mul (h : Coded f) (hg : Coded g) : Coded (fun x => f x * g x) := by
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨s,hs,ht⟩ := hg
  exact ⟨_,mulQ_prim.comp hr hs,fun x => by rw [readQ_mul,Rat.cast_mul,hf,ht]⟩

theorem neg (h : Coded f) : Coded (fun x => -f x) := by
  simpa using (fromQ (HasCode.const (-1))).mul h

theorem sub (h : Coded f) (hg : Coded g) : Coded (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

theorem nonneg (h : Coded f) : PrimrecPred (fun a => 0 ≤ f a) := by
  obtain ⟨r,hr,hf⟩ := h
  exact (HasCode.read hr).nonneg.of_eq (fun a => by rw [← hf];simp)

theorem le (h : Coded f) (hg : Coded g) : PrimrecPred (fun a => f a ≤ g a) :=
  (hg.sub h).nonneg.of_eq (fun _ => sub_nonneg)

theorem eq (h : Coded f) (hg : Coded g) : PrimrecPred (fun a => f a = g a) :=
  ((h.le hg).and (hg.le h)).of_eq (fun _ => le_antisymm_iff.symm)

theorem ite {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p) (h : Coded f) (hg : Coded g) :
    Coded (fun a => if p a then f a else g a) := by
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨s,hs,ht⟩ := hg
  exact ⟨_,pite hp hr hs,fun x => by by_cases hx : p x <;> simp [hx,hf,ht]⟩

theorem abs (h : Coded f) : Coded (fun x => |f x|) := by
  exact (ite h.nonneg h h.neg).of_eq fun x => by
    by_cases hx : 0 ≤ f x
    · simp [hx,abs_of_nonneg hx]
    · simp [hx,abs_of_neg (not_le.mp hx)]

theorem sum {I : Type} [Fintype I] {u : α → I → ℝ}
    (h : ∀ i, Coded (fun a => u a i)) : Coded (fun a => ∑ i, u a i) := by
  suffices ∀ s : Finset I, Coded (fun a => ∑ i ∈ s, u a i) from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi];exact (h i).add ih

theorem list {s : α → List β} {u : α → β → ℝ} (hs : Primrec s)
    (h : Coded (fun p : α × β => u p.1 p.2)) :
    Coded (fun a => ((s a).map (u a)).sum) := by
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨z,hz⟩ := readQ_surjective 0
  let b := fun a : α => fun p : β × RatCode => addQ (r (a,p.1)) p.2
  have hb : Primrec₂ b :=
    Primrec.to₂ (addQ_prim.comp (hr.comp (fst.pair (fst.comp snd))) (snd.comp snd))
  refine ⟨_,list_foldr hs (Primrec.const z) hb,?_⟩
  intro a
  change (readQ ((s a).foldr (fun x q => b a (x,q)) z):ℝ) = ((s a).map (u a)).sum
  induction s a with
  | nil => simp [hz]
  | cons x v ih =>
    simp only [List.foldr_cons,List.map_cons,List.sum_cons,b,readQ_add,Rat.cast_add]
    rw [hf]
    exact congrArg (u a x + ·) ih

end Coded
end PrivateSampling.Gap
end

/-! ## OpFinite -/
section
/-! Finite rational protocol and simulator data for a prescribed error. -/
noncomputable section
namespace PrivateSampling
variable {X Y Z : Type} [Fintype Z] [DecidableEq Z]

def FiniteWitness (K : Type) [Fintype K] [DecidableEq K] (G : X → Y → Z → ℝ) (ε : ℝ) : Prop :=
  ∃ (P : Protocol X Y Z K) (n : ℕ)
    (U : X → Z → List K → ℝ) (V : Y → Z → List K → ℝ),
    P.Rational ∧ (∀ t : List K, n ≤ t.length → P.stop t = true) ∧
    (∀ x z, P.Law (U x z)) ∧ (∀ y z, P.Law (V y z)) ∧
    (∀ x z t, IsR (U x z t)) ∧ (∀ y z t, IsR (V y z t)) ∧
    (∀ x y, P.Error G ε x y (U x)) ∧ (∀ x y, P.Error G ε x y (V y))

end PrivateSampling
end
end

/-! ## GapCut -/
section
/-! Prefix-closed finite trees, their terminal sets and full mass. -/
namespace PrivateSampling.Gap
open Finset
noncomputable section

variable {X Y Z K : Type} [Fintype Z] [Fintype K] [DecidableEq K]

def Tree (L : List (List K)) (s : List K → Bool) : Prop :=
  L.Nodup ∧ [] ∈ L ∧ ∀ t ∈ L,
    (t = [] ∨ t.tail ∈ L ∧ s t.tail = false) ∧ (s t = false → ∀ k, k::t ∈ L)

def nodes (s : List K → Bool) : ℕ → Finset (List K)
  | 0 => {[]}
  | n+1 => insert [] ((nodes s n).biUnion fun t =>
    if s t then ∅ else univ.image (fun k => k::t))

variable {s : List K → Bool} {t : List K} {k : K} {n : ℕ} {L : List (List K)}

@[simp] theorem nil_mem (s : List K → Bool) (n : ℕ) : [] ∈ nodes s n := by
  cases n <;> simp [nodes]

@[simp] theorem cons_mem : k::t ∈ nodes s (n+1) ↔ t ∈ nodes s n ∧ s t = false := by
  rw [nodes,mem_insert,or_iff_right (by simp),mem_biUnion]
  constructor
  · rintro ⟨a,ha,h⟩
    cases he : s a with
    | true => simp [he] at h
    | false =>
      rw [he] at h
      obtain ⟨b,_,hb⟩ := mem_image.mp h
      cases hb
      exact ⟨ha,he⟩
  · rintro ⟨ht,hf⟩
    exact ⟨t,ht,by simp [hf]⟩

theorem nodes_le (h : t ∈ nodes s n) : t.length ≤ n := by
  induction n generalizing t with
  | zero => simp [nodes] at h; simp [h]
  | succ n ih =>
    cases t with
    | nil => simp
    | cons k t => simpa using ih (cons_mem.mp h).1

theorem nodes_mono (h : t ∈ nodes s n) : t ∈ nodes s (n+1) := by
  induction n generalizing t with
  | zero => simp [nodes] at h; simp [h]
  | succ n ih =>
    cases t with
    | nil => simp
    | cons k t =>
      obtain ⟨h1,h2⟩ := cons_mem.mp h
      exact cons_mem.mpr ⟨ih h1,h2⟩

theorem nodes_lt (h : t ∈ nodes s (n+1)) (ht : t.length ≤ n) : t ∈ nodes s n := by
  induction n generalizing t with
  | zero => simp at ht; simp [ht]
  | succ n ih =>
    cases t with
    | nil => simp
    | cons k t =>
      obtain ⟨h1,h2⟩ := cons_mem.mp h
      exact cons_mem.mpr ⟨ih h1 (by simpa using ht),h2⟩

theorem tree_of_depth (h : ∀ t : List K, n ≤ t.length → s t = true) :
    Tree (nodes s n).toList s := by
  refine ⟨Finset.nodup_toList _,by simp,?_⟩
  simp only [Finset.mem_toList]
  intro t ht
  constructor
  · cases t with
    | nil => exact Or.inl rfl
    | cons k t =>
      cases n with
      | zero => simp [nodes] at ht
      | succ n =>
        obtain ⟨h1,h2⟩ := cons_mem.mp ht
        exact Or.inr ⟨nodes_mono h1,h2⟩
  · intro hf k
    have hl : t.length < n := lt_of_not_ge fun hn => by simp [h t hn] at hf
    exact nodes_lt (cons_mem.mpr ⟨ht,hf⟩) hl

omit [Fintype K] [DecidableEq K] in
theorem Tree.change (h : Tree L s) {r : List K → Bool} (he : ∀ t ∈ L, r t = s t) :
    Tree L r := by
  refine ⟨h.1,h.2.1,?_⟩
  intro t ht
  rw [he _ ht]
  obtain ⟨hp,hc⟩ := h.2.2 t ht
  refine ⟨?_,hc⟩
  rcases hp with h'|⟨h',h''⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h',by rw [he _ h',h'']⟩

variable {P : Protocol X Y Z K}

omit [Fintype K] in
theorem leaves (h : Tree L P.stop) (F : Finset K) (m : ℕ) {a : List K} (ha : a ∈ L) :
    P.cut F m a ⊆ L.toFinset.filter (fun t => P.stop t = true) := by
  intro u hu
  apply mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr ?_,(P.cut_mem hu).1⟩
  induction m generalizing a with
  | zero =>
    cases he : P.stop a <;> simp [Protocol.cut, he] at hu
    rwa [hu]
  | succ m ih =>
    cases he : P.stop a with
    | true => rw [P.cut_stop F _ he,mem_singleton] at hu; rwa [hu]
    | false =>
      rw [Protocol.cut,he] at hu
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hu
      exact ih ((h.2.2 a ha).2 he k) hk

theorem lift_cut (h : Tree L P.stop) (ht : t ∈ L) (m : ℕ) :
    P.cut univ m t ⊆ P.cut univ (m+t.length) [] := by
  induction t generalizing m with
  | nil => simp
  | cons k t ih =>
    have hp := (h.2.2 _ ht).1.resolve_left (by simp)
    have hs : P.stop t = false := hp.2
    rw [List.length_cons, show m+(t.length+1) = (m+1)+t.length by omega]
    apply Finset.Subset.trans _ (ih hp.1 (m+1))
    rw [Protocol.cut,hs]
    exact fun u hu => mem_biUnion.mpr ⟨k,mem_univ _,hu⟩

theorem all_leaves (h : Tree L P.stop) :
    ∃ n : ℕ, P.cut univ n [] = L.toFinset.filter (fun t => P.stop t = true) := by
  refine ⟨L.toFinset.sup List.length, Finset.Subset.antisymm (leaves h _ _ h.2.1) ?_⟩
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  have hh := lift_cut h (List.mem_toFinset.mp h1) 0
  rw [P.cut_stop _ _ h2,zero_add] at hh
  exact P.cut_mono (Subset.refl _) (Finset.le_sup (f:=List.length) h1) [] (hh (mem_singleton_self _))

theorem full_mass (P : Protocol X Y Z K) (x : X) (y : Y) (m : ℕ) (a : List K)
    (hm : ∀ t : List K, m+a.length ≤ t.length → P.stop t = true) :
    ∑ t ∈ P.cut univ m a, P.reach t x y = P.reach a x y := by
  induction m generalizing a with
  | zero => rw [P.cut_stop _ _ (hm a (by simp)),sum_singleton]
  | succ m ih =>
    cases h : P.stop a with
    | true => rw [P.cut_stop _ _ h,sum_singleton]
    | false =>
      rw [P.cut_succ _ m h]
      have hall (k : K) : ∑ t ∈ P.cut univ m (k::a), P.reach t x y = P.reach (k::a) x y :=
        ih _ (fun t ht => hm t (by simp at ht; omega))
      simp_rw [hall]
      unfold Protocol.reach
      rcases P.step a h with ⟨hA,hB⟩|⟨hB,hA⟩
      · simp only [hB,← sum_mul,(hasSum_fintype _).unique (hA x)]
      · simp only [hA,← mul_sum,(hasSum_fintype _).unique (hB y)]

end
end PrivateSampling.Gap
end

/-! ## GapTest -/
section
/-! Finite data checked at every represented transcript. The two simulator
columns permit distinct transcript laws conditioned on each party's input. -/
namespace PrivateSampling.Gap
open Finset
noncomputable section

structure Frame (X Y Z : Type) where
  stop : Bool
  a : X → ℝ
  b : Y → ℝ
  oa : X → Z → ℝ
  ob : Y → Z → ℝ
  U : X → Z → ℝ
  V : Y → Z → ℝ

variable {X Y Z K : Type} [Fintype K] [Fintype Z] [DecidableEq Z]
abbrev Data (X Y Z K : Type) := List K → Frame X Y Z

def Frame.ok (e : Frame X Y Z) :=
  (∀ x, 0 ≤ e.a x) ∧ (∀ y, 0 ≤ e.b y) ∧
  (∀ x, IsProb (e.oa x)) ∧ (∀ y, IsProb (e.ob y)) ∧
  (∀ x z, 0 ≤ e.U x z) ∧ (∀ y z, 0 ≤ e.V y z)

def Step (e : Frame X Y Z) (g : K → Frame X Y Z) :=
  ((∀ x, ∑ k, (g k).a x = e.a x) ∧ ∀ k y, (g k).b y = e.b y) ∨
  ((∀ y, ∑ k, (g k).b y = e.b y) ∧ ∀ k x, (g k).a x = e.a x)

def delta (G : X → Y → Z → ℝ) (x : X) (y : Y) (e : Frame X Y Z) (u : Z → ℝ) :=
  ∑ z, ∑ j, |e.a x * e.b y * e.oa x z * e.ob y j - (if z=j then G x y z * u z else 0)|

def atoms (L : List (List K)) (D : Data X Y Z K) (f : Frame X Y Z → ℝ) :=
  (L.map (fun t => if (D t).stop then f (D t) else 0)).sum

def Terminal (L : List (List K)) (D : Data X Y Z K) (G : X → Y → Z → ℝ) (ε : ℝ) :=
  (∀ x y, atoms L D (fun e => e.a x * e.b y) = 1) ∧
  (∀ x z, atoms L D (fun e => e.U x z) = 1) ∧
  (∀ y z, atoms L D (fun e => e.V y z) = 1) ∧
  (∀ x y, atoms L D (fun e => delta G x y e (e.U x)) ≤ 2*ε) ∧
  (∀ x y, atoms L D (fun e => delta G x y e (e.V y)) ≤ 2*ε)

def Test (L : List (List K)) (D : Data X Y Z K) (G : X → Y → Z → ℝ) (ε : ℝ) :=
  Tree L (fun t => (D t).stop) ∧
  (∀ x, (D []).a x = 1) ∧ (∀ y, (D []).b y = 1) ∧
  (∀ t ∈ L, (D t).ok ∧ ((D t).stop = false → Step (D t) (fun k => D (k::t)))) ∧
  Terminal L D G ε

variable {L : List (List K)} {D E : Data X Y Z K} {G : X → Y → Z → ℝ} {ε : ℝ}

omit [Fintype K] [Fintype Z] [DecidableEq Z] in
theorem atoms_eq (he : ∀ t ∈ L, E t = D t) : atoms L E = atoms L D := by
  funext f
  unfold atoms
  apply congrArg List.sum
  exact List.map_congr_left fun t ht => by rw [he t ht]

theorem Test.change (h : Test L D G ε) (he : ∀ t ∈ L, E t = D t) : Test L E G ε := by
  obtain ⟨tr,ha,hb,hc,hd⟩ := h
  refine ⟨tr.change (fun t ht => congrArg Frame.stop (he t ht)),?_,?_,?_,?_⟩
  · rw [he _ tr.2.1]
    exact ha
  · rw [he _ tr.2.1]
    exact hb
  · intro t ht
    rw [he _ ht]
    refine ⟨(hc t ht).1,?_⟩
    intro hs
    have he' : (fun k => E (k::t)) = (fun k => D (k::t)) :=
      funext (fun k => he _ ((tr.2.2 _ ht).2 hs k))
    rw [he']
    exact (hc t ht).2 hs
  · unfold Terminal
    rw [atoms_eq he]
    exact hd

def view (P : Protocol X Y Z K) (U : X → Z → List K → ℝ) (V : Y → Z → List K → ℝ) :
    Data X Y Z K := fun t =>
  ⟨P.stop t,P.a t,P.b t,P.oa t,P.ob t,fun x z => U x z t,fun y z => V y z t⟩

variable [DecidableEq K] {P : Protocol X Y Z K}
  {U : X → Z → List K → ℝ} {V : Y → Z → List K → ℝ}

omit [Fintype K] [DecidableEq Z] in
theorem atoms_cut (h : Tree L P.stop) (f : Frame X Y Z → ℝ) :
    atoms L (view P U V) f =
      ∑ t ∈ L.toFinset.filter (fun t => P.stop t = true), f (view P U V t) := by
  rw [Finset.sum_filter,List.sum_toFinset _ h.1]
  rfl

omit [DecidableEq Z] in
theorem law_of_total (h : Tree L P.stop) {q : List K → ℝ} (hq : ∀ t, 0 ≤ q t)
    (h1 : ∑ t ∈ L.toFinset.filter (fun t => P.stop t = true), q t = 1) :
    P.Law q := by
  obtain ⟨n,he⟩ := all_leaves h
  refine ⟨hq,fun F m => ?_,fun δ hd => ⟨univ,n,?_⟩⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (leaves h F m h.2.1)
      (fun t _ _ => hq t)).trans_eq h1
  · rw [he,h1]
    linarith

omit [DecidableEq Z] in
theorem law_total (h : Tree L P.stop) {q : List K → ℝ} (hq : P.Law q) :
    ∑ t ∈ L.toFinset.filter (fun t => P.stop t = true), q t = 1 := by
  obtain ⟨n,he⟩ := all_leaves h
  apply le_antisymm
  · rw [← he]
    exact hq.2.1 _ _
  · apply le_of_forall_pos_sub_le
    intro δ hd
    obtain ⟨F,m,hm⟩ := hq.2.2 δ hd
    exact hm.trans (sum_le_sum_of_subset_of_nonneg (leaves h F m h.2.1)
      (fun t _ _ => hq.1 t))

theorem Terminal.simulates (h : Tree L P.stop) (hU : ∀ x z t, 0 ≤ U x z t)
    (hV : ∀ y z t, 0 ≤ V y z t) (hc : Terminal L (view P U V) G ε) :
    P.Terminates ∧ P.Simulates G ε := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  simp_rw [atoms_cut h] at h1 h2 h3 h4 h5
  obtain ⟨n,he⟩ := all_leaves h
  refine ⟨?_,U,V,fun x z => law_of_total h (hU x z) (h2 x z),
    fun y z => law_of_total h (hV y z) (h3 y z),?_,?_⟩
  · intro δ hd
    refine ⟨univ,n,fun x y => ?_⟩
    rw [he]
    exact (sub_le_self _ hd.le).trans_eq (h1 x y).symm
  · intro x y F m
    exact (sum_le_sum_of_subset_of_nonneg (leaves h F m h.2.1)
      (fun t _ _ => by positivity)).trans (h4 x y)
  · intro x y F m
    exact (sum_le_sum_of_subset_of_nonneg (leaves h F m h.2.1)
      (fun t _ _ => by positivity)).trans (h5 x y)

end
end PrivateSampling.Gap
end

/-! ## GapSound -/
section
/-! Equivalence between finite transcript tests and witnesses, in the
two directions needed for semidecision. -/
namespace PrivateSampling.Gap
open Finset
noncomputable section

variable {X Y Z K : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
    {G : X → Y → Z → ℝ} {ε : ℝ} {L : List (List K)} {D : Data X Y Z K}

def closed (L : List (List K)) (D : Data X Y Z K) (t : List K) : Frame X Y Z :=
  if t ∈ L then D t else {D [] with stop := true}

theorem Test.sound (h : Test L D G ε) : Achieves G ε := by
  let E := closed L D
  have he : ∀ t ∈ L, E t = D t := fun t ht => by simp [E,closed,ht]
  have he' := h.change he
  obtain ⟨ht,hx,hy,hj,hf⟩ := he'
  have hok (t) : (E t).ok := by
    by_cases hm : t ∈ L
    · exact (hj t hm).1
    · have ho := (hj [] ht.2.1).1
      rw [he _ ht.2.1] at ho
      simp only [E,closed,hm,ite_false]
      exact ho
  have hs (t) (hh : (E t).stop = false) : Step (E t) (fun k => E (k::t)) := by
    by_cases hm : t ∈ L
    · exact (hj t hm).2 hh
    · simp [E,closed,hm] at hh
  let P : Protocol X Y Z K :=
    { stop := fun t => (E t).stop
      a := fun t => (E t).a
      b := fun t => (E t).b
      oa := fun t => (E t).oa
      ob := fun t => (E t).ob
      rootA := hx
      rootB := hy
      nnA := fun t => (hok t).1
      nnB := fun t => (hok t).2.1
      outA := fun t => (hok t).2.2.1
      outB := fun t => (hok t).2.2.2.1
      step := by
        intro t hh
        rcases hs t hh with ⟨ha,hb⟩|⟨hb,ha⟩
        · exact Or.inl ⟨fun x => by rw [← ha]; exact hasSum_fintype _,fun k => funext (hb k)⟩
        · exact Or.inr ⟨fun y => by rw [← hb]; exact hasSum_fintype _,fun k => funext (ha k)⟩ }
  let U := fun x z t => (E t).U x z
  let V := fun y z t => (E t).V y z
  refine ⟨K,inferInstance,inferInstance,P,?_⟩
  exact Terminal.simulates (P:=P) (U:=U) (V:=V) ht
    (fun x z t => (hok t).2.2.2.2.1 x z) (fun y z t => (hok t).2.2.2.2.2 y z) hf

def Frame.rational (e : Frame X Y Z) : Prop :=
  (∀ x, IsR (e.a x)) ∧ (∀ y, IsR (e.b y)) ∧
  (∀ x z, IsR (e.oa x z)) ∧ (∀ y z, IsR (e.ob y z)) ∧
  (∀ x z, IsR (e.U x z)) ∧ (∀ y z, IsR (e.V y z))

theorem complete (h : FiniteWitness K G ε) :
    ∃ (L : List (List K)) (D : Data X Y Z K), (∀ t, (D t).rational) ∧ Test L D G ε := by
  obtain ⟨P,n,U,V,hr,hstop,hU,hV,hrU,hrV,hA,hB⟩ := h
  let L := (nodes P.stop n).toList
  have ht : Tree L P.stop := tree_of_depth hstop
  refine ⟨L,view P U V,fun t =>
    ⟨hr.la t,hr.lb t,hr.oa t,hr.ob t,fun x z => hrU x z t,fun y z => hrV y z t⟩,
    ht,P.rootA,P.rootB,?_,?_⟩
  · intro t _
    refine ⟨⟨P.nnA t,P.nnB t,P.outA t,P.outB t,fun x z => (hU x z).1 t,
      fun y z => (hV y z).1 t⟩,?_⟩
    intro h'
    rcases P.step t h' with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact Or.inl ⟨fun x => (hasSum_fintype _).unique (ha x),fun k => congrFun (hb k)⟩
    · exact Or.inr ⟨fun y => (hasSum_fintype _).unique (hb y),fun k => congrFun (ha k)⟩
  · unfold Terminal
    simp_rw [atoms_cut ht]
    obtain ⟨m,he⟩ := all_leaves ht
    refine ⟨?_,fun x z => law_total ht (hU x z),fun y z => law_total ht (hV y z),?_,?_⟩
    · intro x y
      change ∑ t ∈ L.toFinset.filter (fun t => P.stop t = true), P.reach t x y = 1
      apply le_antisymm
      · rw [← he]
        exact P.root_bound _ _ _ _
      · have hh : ∑ t ∈ P.cut univ n [], P.reach t x y = 1 := by
          rw [full_mass P x y n [] (by simpa using hstop)]
          simp [Protocol.reach,P.rootA,P.rootB]
        exact hh.ge.trans (sum_le_sum_of_subset_of_nonneg (leaves ht _ _ ht.2.1)
          (fun t _ _ => P.reach_nn t x y))
    · intro x y
      rw [← he]
      exact hA x y univ m
    · intro x y
      rw [← he]
      exact hB x y univ m

end
end PrivateSampling.Gap
end

/-! ## GapPack -/
section
/-! A frame is coded by a Boolean and a fixed vector of signed fractions.
A finite table uses a list of transcript and frame-code pairs. -/
namespace PrivateSampling.Gap
open Primrec
noncomputable section

abbrev Key (X Y Z : Type) := X ⊕ Y ⊕ X × Z ⊕ Y × Z ⊕ X × Z ⊕ Y × Z

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Cell (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] :=
  Bool × (Fin (Fintype.card (Key X Y Z)) → RatCode)

def value (e : Frame X Y Z) : Key X Y Z → ℝ :=
  Sum.elim e.a (Sum.elim e.b (Sum.elim (Function.uncurry e.oa)
    (Sum.elim (Function.uncurry e.ob) (Sum.elim (Function.uncurry e.U) (Function.uncurry e.V)))))

def fetch (c : Cell X Y Z) (k : Key X Y Z) : ℝ :=
  readQ (c.2 (Fintype.equivFin _ k))

def unpack (c : Cell X Y Z) : Frame X Y Z :=
  ⟨c.1,fun x => fetch c (.inl x),fun y => fetch c (.inr (.inl y)),
    fun x z => fetch c (.inr (.inr (.inl (x,z)))),
    fun y z => fetch c (.inr (.inr (.inr (.inl (y,z))))),
    fun x z => fetch c (.inr (.inr (.inr (.inr (.inl (x,z)))))),
    fun y z => fetch c (.inr (.inr (.inr (.inr (.inr (y,z))))))⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem value_rat {e : Frame X Y Z} (h : e.rational) (k : Key X Y Z) : IsR (value e k) := by
  obtain ⟨a,b,c,d,u,v⟩ := h
  rcases k with x|y|⟨x,z⟩|⟨y,z⟩|⟨x,z⟩|⟨y,z⟩
  · exact a x
  · exact b y
  · exact c x z
  · exact d y z
  · exact u x z
  · exact v y z

theorem represent {e : Frame X Y Z} (h : e.rational) :
    ∃ c : Cell X Y Z, unpack c = e := by
  have hr (k : Key X Y Z) : ∃ r, (readQ r : ℝ) = value e k := by
    obtain ⟨q,hq⟩ := value_rat h k
    obtain ⟨r,hr⟩ := readQ_surjective q
    exact ⟨r, by rw [hr,hq]⟩
  choose r he using hr
  let c : Cell X Y Z := (e.stop,fun i => r ((Fintype.equivFin _).symm i))
  have hf : fetch c = value e := by
    funext k
    simp [fetch,c,he]
  exact ⟨c,by unfold unpack;rw [hf];rfl⟩

variable [DecidableEq K]

abbrev Book (X Y Z K : Type) [Fintype X] [Fintype Y] [Fintype Z] :=
  List (List K × Cell X Y Z)

def keys (B : Book X Y Z K) := B.map Prod.fst

def lookup (B : Book X Y Z K) (t : List K) : Cell X Y Z :=
  B.foldr (fun a c => if a.1 = t then a.2 else c) (false,fun _ => (0,0,0))

def decode (B : Book X Y Z K) : Data X Y Z K := fun t => unpack (lookup B t)

theorem find_written (c : List K → Cell X Y Z) (L : List (List K)) (t : List K) (h : t ∈ L) :
    lookup (L.map (fun s => (s,c s))) t = c t := by
  unfold lookup
  induction L with
  | nil => simp at h
  | cons s l ih =>
    by_cases he : s=t
    · simp [he]
    · have ht := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      simp [he,ih ht]

variable {G : X → Y → Z → ℝ} {ε : ℝ} [Fintype K] [DecidableEq Z]

theorem finite_book (h : FiniteWitness K G ε) :
    ∃ B : Book X Y Z K, Test (keys B) (decode B) G ε := by
  obtain ⟨L,D,hr,ht⟩ := complete h
  choose c hc using fun t => represent (hr t)
  let B := L.map (fun t => (t,c t))
  have he : keys B = L := by simp [keys,B,Function.comp_def]
  refine ⟨B,?_⟩
  rw [he]
  exact ht.change (fun t hmem => by rw [decode,show lookup B t = c t from
    find_written c L t hmem,hc])

section Prim
variable {α : Type} [Primcodable α] [Primcodable K]
    {B : α → Book X Y Z K} {t : α → List K}

omit [DecidableEq Z] [DecidableEq K] [Fintype K] in
theorem keys_prim (hb : Primrec B) : Primrec (fun a => keys (B a)) :=
  list_map (g:=fun (_ : α) (p : List K × Cell X Y Z) => p.1) hb (Primrec.to₂ (fst.comp snd))

omit [DecidableEq Z] [Fintype K] in
theorem lookup_prim (hb : Primrec B) (ht : Primrec t) :
    Primrec (fun a => lookup (B a) (t a)) := by
  let h (a : α) (p : (List K × Cell X Y Z) × Cell X Y Z) :=
    if p.1.1 = t a then p.1.2 else p.2
  have hh : Primrec₂ h := by
    change Primrec (fun p : α × (List K × Cell X Y Z) × Cell X Y Z => h p.1 p.2)
    exact pite (Primrec.eq.comp (fst.comp (fst.comp snd)) (ht.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp snd)
  exact list_foldr hb (Primrec.const _) hh

omit [DecidableEq Z] [Fintype K] in
theorem fetch_prim (hb : Primrec B) (ht : Primrec t) (k : Key X Y Z) :
    Coded (fun a => fetch (lookup (B a) (t a)) k) :=
  Coded.fromQ (HasCode.read (Primrec.fin_app.comp (snd.comp (lookup_prim hb ht))
    (Primrec.const (Fintype.equivFin _ k))))

end Prim
end
end PrivateSampling.Gap
end

/-! ## GapPrim -/
section
/-! Primitive recursive local checks, including both possible senders. -/
namespace PrivateSampling.Gap
open Primrec
noncomputable section

variable {X Y Z K α : Type} [Primcodable α]

structure CFrame (f : α → Frame X Y Z) : Prop where
  st : Primrec (fun a => (f a).stop)
  a : ∀ x, Coded (fun a => (f a).a x)
  b : ∀ y, Coded (fun a => (f a).b y)
  oa : ∀ x z, Coded (fun a => (f a).oa x z)
  ob : ∀ y z, Coded (fun a => (f a).ob y z)
  u : ∀ x z, Coded (fun a => (f a).U x z)
  v : ∀ y z, Coded (fun a => (f a).V y z)

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
    {f : α → Frame X Y Z} {g : α → K → Frame X Y Z}

theorem CFrame.ok (h : CFrame f) : PrimrecPred fun a => (f a).ok := by
  have prob {r : α → Z → ℝ} (h : ∀ i, Coded (fun a => r a i)) :
      PrimrecPred (fun a => IsProb (r a)) := by
    have hh := pall (p:=fun a i => 0 ≤ r a i) (fun i => (h i).nonneg)
    have hsum := (Coded.sum (u:=r) h).eq Coded.one
    exact (hh.and hsum).of_eq (fun _ => ⟨fun h' => ⟨h'.1,h'.2⟩,fun h' => ⟨h'.nn,h'.total⟩⟩)
  unfold Frame.ok
  refine PrimrecPred.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
  · apply pall; intro x; exact (h.a x).nonneg
  · apply pall; intro y; exact (h.b y).nonneg
  · apply pall; intro x; exact prob (h.oa x)
  · apply pall; intro y; exact prob (h.ob y)
  · apply pall; intro x; apply pall; intro z; exact (h.u x z).nonneg
  · apply pall; intro y; apply pall; intro z; exact (h.v y z).nonneg

omit [Fintype Z] in
theorem CFrame.step (h : CFrame f) (k : ∀ i, CFrame (fun a => g a i)) :
    PrimrecPred (fun a => Step (f a) (g a)) := by
  unfold Step
  refine PrimrecPred.or (.and ?_ ?_) (.and ?_ ?_)
  · apply pall
    intro x
    exact (Coded.sum (u:=fun a i => (g a i).a x) (fun i => (k i).a x)).eq (h.a x)
  · apply pall;intro i;apply pall;intro y;exact ((k i).b y).eq (h.b y)
  · apply pall
    intro y
    exact (Coded.sum (u:=fun a i => (g a i).b y) (fun i => (k i).b y)).eq (h.b y)
  · apply pall;intro i;apply pall;intro x;exact ((k i).a x).eq (h.a x)

omit [Fintype X] [Fintype Y] in
theorem CFrame.delta [DecidableEq Z] {G : α → X → Y → Z → ℝ} {u : α → Z → ℝ}
    (h : CFrame f) (x : X) (y : Y) (hg : ∀ z, Coded (fun a => G a x y z))
    (hu : ∀ z, Coded (fun a => u a z)) :
    Coded (fun a => Gap.delta (G a) x y (f a) (u a)) := by
  unfold Gap.delta
  apply Coded.sum
  intro z
  apply Coded.sum
  intro j
  apply Coded.abs
  apply Coded.sub
  · exact (((h.a x).mul (h.b y)).mul (h.oa x z)).mul (h.ob y j)
  · by_cases he : z=j
    · simp only [he,ite_true];exact (hg j).mul (hu j)
    · simp only [he,ite_false];exact Coded.zero

variable [DecidableEq K] [Primcodable K] {B : α → Book X Y Z K} {t : α → List K}

omit [Fintype K] in
theorem decode_code (h : Primrec B) (ht : Primrec t) :
    CFrame (fun a => decode (B a) (t a)) :=
  ⟨fst.comp (lookup_prim h ht),
    fun x => fetch_prim h ht (.inl x),fun y => fetch_prim h ht (.inr (.inl y)),
    fun x z => fetch_prim h ht (.inr (.inr (.inl (x,z)))),
    fun y z => fetch_prim h ht (.inr (.inr (.inr (.inl (y,z))))),
    fun x z => fetch_prim h ht (.inr (.inr (.inr (.inr (.inl (x,z)))))),
    fun y z => fetch_prim h ht (.inr (.inr (.inr (.inr (.inr (y,z))))))⟩

theorem tree_prim (h : Primrec B) :
    PrimrecPred (fun a => Tree (keys (B a)) (fun t => (decode (B a) t).stop)) := by
  have hl := keys_prim h
  unfold Tree
  refine (pnodup hl).and ((pmem (Primrec.const []) hl).and ?_)
  apply all_list hl
  have hf := h.comp (@fst α (List K) _ _)
  have ht := @snd α (List K) _ _
  have hlt := list_tail.comp ht
  have hL := keys_prim hf
  refine PrimrecPred.and (.or ?_ (.and ?_ ?_)) (pimp ?_ ?_)
  · exact Primrec.eq.comp ht (Primrec.const [])
  · exact pmem hlt hL
  · exact Primrec.eq.comp (decode_code hf hlt).st (Primrec.const false)
  · exact Primrec.eq.comp (decode_code hf ht).st (Primrec.const false)
  · apply pall
    intro k
    exact pmem (list_cons.comp (Primrec.const k) ht) hL


omit [DecidableEq K] [Primcodable K] in
theorem local_step (h : CFrame f) (k : ∀ i, CFrame (fun a => g a i)) :
    PrimrecPred (fun a => (f a).ok ∧ ((f a).stop = false → Step (f a) (g a))) :=
  h.ok.and (pimp (Primrec.eq.comp h.st (Primrec.const false)) (CFrame.step (g:=g) h k))

omit [DecidableEq K] in
theorem local_checks {L : α → List (List K)} {R : α → Data X Y Z K}
    (hl : Primrec L) (h : CFrame (fun p : α × List K => R p.1 p.2))
    (h' : ∀ k, CFrame (fun p : α × List K => R p.1 (k::p.2))) :
    PrimrecPred (fun a => ∀ t ∈ L a, (R a t).ok ∧
      ((R a t).stop = false → Step (R a t) (fun k => R a (k::t)))) := by
  apply all_list hl
  exact local_step (α:= α × List K) (f:=fun x => R x.1 x.2) (g:=fun x k => R x.1 (k::x.2)) h h'

theorem step_prim (h : Primrec B) :
    PrimrecPred (fun a => ∀ t ∈ keys (B a), (decode (B a) t).ok ∧
      ((decode (B a) t).stop = false →
        Step (decode (B a) t) (fun k => decode (B a) (k::t)))) := by
  have hb := h.comp (@fst α (List K) _ _)
  have ht := @snd α (List K) _ _
  exact local_checks (R:=fun a => decode (B a)) (keys_prim h)
    (decode_code hb ht) (fun k => decode_code hb (list_cons.comp (Primrec.const k) ht))

end
end PrivateSampling.Gap
end

/-! ## GapVerify -/
section
/-! A primitive recursive verifier for both transcript-simulator distances.
Existential search over all finite books is recursively enumerable. -/
namespace PrivateSampling.Gap
open Primrec
noncomputable section
variable {X Y Z K α : Type} [Primcodable α] [Primcodable K]
    {L : α → List (List K)} {D : α → Data X Y Z K}
    {G : α → X → Y → Z → ℝ} {ε : α → ℝ}

theorem atom_code (hl : Primrec L) (h : CFrame (fun p : α × List K => D p.1 p.2))
    (f : α → Frame X Y Z → ℝ)
    (hf : Coded (fun p : α × List K => f p.1 (D p.1 p.2))) :
    Coded (fun a => atoms (L a) (D a) (f a)) := by
  exact Coded.list (u:=fun a t => if (D a t).stop then f a (D a t) else 0)
    hl (Coded.ite (Primrec.eq.comp h.st (Primrec.const true)) hf Coded.zero)

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

set_option maxHeartbeats 550000 in
theorem terminal_prim (hl : Primrec L) (h : CFrame (fun p : α × List K => D p.1 p.2))
    (hg : ∀ x y z, Coded (fun a => G a x y z)) (he : Coded ε) :
    PrimrecPred (fun a => Terminal (L a) (D a) (G a) (ε a)) := by
  have he' := Coded.two.mul he
  have hg' (x y z) := (hg x y z).comp (u:=Prod.fst) (@fst α (List K) _ _)
  unfold Terminal
  refine PrimrecPred.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))
  · apply pall
    intro x
    apply pall
    intro y
    exact (atom_code hl h (fun _ e => e.a x * e.b y) ((h.a x).mul (h.b y))).eq Coded.one
  · apply pall;intro x;apply pall;intro z
    exact (atom_code hl h (fun _ e => e.U x z) (h.u x z)).eq Coded.one
  · apply pall;intro y;apply pall;intro z
    exact (atom_code hl h (fun _ e => e.V y z) (h.v y z)).eq Coded.one
  · apply pall;intro x;apply pall;intro y
    exact (atom_code hl h (fun a e => delta (G a) x y e (e.U x))
      (h.delta (α:=α × List K) (G:=fun p => G p.1) (u:=fun p => (D p.1 p.2).U x) x y (hg' x y) (h.u x))).le he'
  · apply pall;intro x;apply pall;intro y
    exact (atom_code hl h (fun a e => delta (G a) x y e (e.V y))
      (h.delta (α:=α × List K) (G:=fun p => G p.1) (u:=fun p => (D p.1 p.2).V y) x y (hg' x y) (h.v y))).le he'

variable [DecidableEq K] [Fintype K] {B : α → Book X Y Z K}

omit [DecidableEq K] in
theorem test_prim (hl : Primrec L)
    (h : CFrame (fun a => D a []))
    (h' : CFrame (fun p : α × List K => D p.1 p.2))
    (ht : PrimrecPred (fun a => Tree (L a) (fun t => (D a t).stop)))
    (hs : PrimrecPred (fun a => ∀ t ∈ L a, (D a t).ok ∧
      ((D a t).stop = false → Step (D a t) (fun k => D a (k::t)))))
    (hg : ∀ x y z, Coded (fun a => G a x y z)) (he : Coded ε) :
    PrimrecPred (fun a => Test (L a) (D a) (G a) (ε a)) := by
  unfold Test
  refine ht.and (.and ?_ (.and ?_ (hs.and (terminal_prim hl h' hg he))))
  · apply pall;intro x;exact (h.a x).eq Coded.one
  · apply pall;intro y;exact (h.b y).eq Coded.one

theorem verifier (hb : Primrec B) (hg : ∀ x y z, Coded (fun a => G a x y z)) (he : Coded ε) :
    PrimrecPred (fun a => Test (keys (B a)) (decode (B a)) (G a) (ε a)) := by
  exact test_prim (D:=fun a => decode (B a)) (keys_prim hb)
    (decode_code hb (Primrec.const [])) (decode_code (hb.comp fst) snd)
    (tree_prim hb) (step_prim hb) hg he

def Found (K : Type) [DecidableEq K] [Fintype K] (G : X → Y → Z → ℝ) (ε : ℝ) :=
  ∃ B : Book X Y Z K, Test (keys B) (decode B) G ε

omit [Primcodable K] in
theorem Found.achieves {S : X → Y → Z → ℝ} {r : ℝ} (h : Found K S r) : Achieves S r := by
  obtain ⟨_,ht⟩ := h
  exact ht.sound

omit [Primcodable K] in
theorem found_re (K : Type) [DecidableEq K] [Fintype K]
    (hg : ∀ x y z, Coded (fun a => G a x y z)) (he : Coded ε) :
    REPred (fun a => Found K (G a) (ε a)) := by
  let _ : Primcodable K := Primcodable.ofEquiv _ (Fintype.equivFin K)
  apply exists_re (β:=Book X Y Z K) [] (P:=fun a B => Test (keys B) (decode B) (G a) (ε a))
  exact verifier (α:=α × Book X Y Z K) (ε:=fun p => ε p.1) (B:=fun p => p.2) (G:=fun p => G p.1)
    Primrec.snd (fun x y z => (hg x y z).comp (u:=Prod.fst) fst) (he.comp (u:=Prod.fst) fst)

end
end PrivateSampling.Gap
end

/-! ## OpCut -/
section
/-! Exact finite sums for a protocol whose decision tree is cut at a fixed depth. -/
noncomputable section
namespace PrivateSampling.Protocol
open Finset

variable {X Y Z K : Type} [Fintype Z] (P : Protocol X Y Z K)

def clip (n : ℕ) : Protocol X Y Z K :=
  { P with
    stop := fun t => if n ≤ t.length then true else P.stop t
    step := fun t h => P.step t (by split at h <;> simp_all) }

theorem clip_stop (n : ℕ) (t : List K) (ht : n ≤ t.length) :
    (P.clip n).stop t = true := by simp [clip,ht]

theorem clip_rat (n : ℕ) (h : P.Rational) : (P.clip n).Rational :=
  ⟨h.la,h.lb,h.oa,h.ob⟩

variable [DecidableEq K] [Fintype K]

theorem sum_full {n : ℕ} (h : ∀ t : List K, n ≤ t.length → P.stop t = true)
    (x : X) (y : Y) (m : ℕ) (t : List K) (ht : n ≤ t.length + m) :
    ∑ v ∈ P.cut univ m t, P.reach v x y = P.reach t x y := by
  induction m generalizing t with
  | zero => rw [P.cut_stop _ _ (h t ht),sum_singleton]
  | succ m ih =>
    cases hh : P.stop t with
    | true => rw [P.cut_stop _ _ hh,sum_singleton]
    | false =>
      rw [P.cut_succ _ _ hh]
      have he (k : K) := ih (k::t) (by simp; omega)
      simp only [he]
      unfold reach
      rcases P.step t hh with ⟨ha,hb⟩|⟨hb,ha⟩
      · rw [show P.a t x = ∑ k, P.a (k::t) x from
          (ha x).unique (hasSum_fintype _)]
        simp only [hb,←sum_mul]
      · rw [show P.b t y = ∑ k, P.b (k::t) y from
          (hb y).unique (hasSum_fintype _)]
        simp only [ha,←mul_sum]

theorem sum_root {n : ℕ} (h : ∀ t : List K, n ≤ t.length → P.stop t = true)
    (x : X) (y : Y) : ∑ v ∈ P.cut univ n [], P.reach v x y = 1 := by
  rw [P.sum_full h _ _ _ _ (by simp),reach,P.rootA,P.rootB,one_mul]

theorem bounded_of_stop {n : ℕ} (h : ∀ t : List K, n ≤ t.length → P.stop t = true) :
    P.Bounded n := by
  intro δ hδ
  exact ⟨univ,fun x y => by rw [P.sum_root h x y]; linarith⟩

theorem subset_full {n : ℕ} (h : ∀ t : List K, n ≤ t.length → P.stop t = true)
    (F : Finset K) (d m : ℕ) (t : List K) (ht : n ≤ t.length + m) :
    P.cut F d t ⊆ P.cut univ m t := by
  induction m generalizing t d with
  | zero => rw [P.cut_stop _ _ (h t ht),P.cut_stop _ _ (h t ht)]
  | succ m ih =>
    cases hh : P.stop t
    · cases d with
      | zero => simp [cut,hh]
      | succ d =>
        simp only [cut,hh,Bool.false_eq_true,ite_false]
        intro v hv
        obtain ⟨k,_,hk⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨k,mem_univ _,ih _ (k::t) (by simp; omega) hk⟩
    · rw [P.cut_stop _ _ hh,P.cut_stop _ _ hh]

theorem subset_root {n : ℕ} (h : ∀ t : List K, n ≤ t.length → P.stop t = true)
    (F : Finset K) (d : ℕ) : P.cut F d [] ⊆ P.cut univ n [] :=
  P.subset_full h F d n [] (by simp)

theorem law_full {n : ℕ} (h : ∀ t : List K, n ≤ t.length → P.stop t = true)
    {f : List K → ℝ} : P.Law f ↔ (∀ t, 0 ≤ f t) ∧ ∑ t ∈ P.cut univ n [], f t = 1 := by
  constructor
  · rintro ⟨hn,hcap,hl⟩
    refine ⟨hn,le_antisymm (hcap _ _) ?_⟩
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨F,m,hm⟩ := hl δ hδ
    exact sub_le_iff_le_add.mp (hm.trans
      (sum_le_sum_of_subset_of_nonneg (P.subset_root h F m) fun t _ _ => hn t))
  · rintro ⟨hn,he⟩
    refine ⟨hn,fun F d => ?_,fun δ hδ => ⟨univ,n,?_⟩⟩
    · exact (sum_le_sum_of_subset_of_nonneg (P.subset_root h F d) fun t _ _ => hn t).trans_eq he
    · linarith only [he,hδ]

theorem clip_subset (n : ℕ) : P.cut univ n [] ⊆ (P.clip n).cut univ n [] := by
  have go (m : ℕ) (t : List K) (ht : n = t.length + m) :
      P.cut univ m t ⊆ (P.clip n).cut univ m t := by
    induction m generalizing t with
    | zero =>
      cases hh : P.stop t
      · simp [cut,hh]
      · rw [P.cut_stop _ _ hh,(P.clip n).cut_stop _ _ (P.clip_stop n t (by omega))]
    | succ m ih =>
      have he : (P.clip n).stop t = P.stop t := by simp [clip, show ¬n ≤ t.length by omega]
      cases hh : P.stop t
      · simp only [cut,he,hh,Bool.false_eq_true,ite_false]
        intro v hv
        obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨k,hk,ih (k::t) (by simp; omega) hv⟩
      · rw [P.cut_stop _ _ hh,(P.clip n).cut_stop _ _ (he.trans hh)]
  exact go n [] (by simp)

end PrivateSampling.Protocol
end
end

/-! ## OpPad -/
section
/-! Retain each simulator's law on the old terminal paths. Assign all
remaining probability to a single terminal path of the truncated tree. -/
noncomputable section
namespace PrivateSampling.Protocol
open Finset

variable {X Y Z K : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K] [Fintype K]
  (P : Protocol X Y Z K) {G : X → Y → Z → ℝ}

omit [DecidableEq Z] [DecidableEq K] [Fintype K] in
theorem joint_nn (x : X) (y : Y) (t : List K) (z j : Z) :
    0 ≤ P.joint x y t z j :=
  mul_nonneg (mul_nonneg (P.reach_nn _ _ _) ((P.outA _ _).nn _)) ((P.outB _ _).nn _)

omit [DecidableEq Z] [DecidableEq K] [Fintype K] in
theorem joint_total (x : X) (y : Y) (t : List K) :
    ∑ z, ∑ j, P.joint x y t z j = P.reach t x y := by
  simp only [P.report_eq,report,← mul_sum,(P.outA _ _).total,mul_one]

omit [Fintype K] in
theorem error_zero {x : X} {y : Y} {U : Z → List K → ℝ} (h : P.Error G 0 x y U)
    (F : Finset K) (n : ℕ) (t : List K) (ht : t ∈ P.cut F n []) (z j : Z) :
    P.joint x y t z j = (if z = j then G x y z * U z t else 0) := by
  let D (t : List K) (z j : Z) :=
    |P.joint x y t z j - (if z = j then G x y z * U z t else 0)|
  have hn (u : List K) (i l : Z) : 0 ≤ D u i l := abs_nonneg _
  have hq : D t z j ≤ 2 * 0 := calc
    _ ≤ ∑ l, D t z l := single_le_sum (fun l _ => hn t z l) (mem_univ _)
    _ ≤ ∑ i, ∑ l, D t i l :=
      single_le_sum (fun i _ => sum_nonneg fun l _ => hn t i l) (mem_univ _)
    _ ≤ ∑ u ∈ P.cut F n [], ∑ i, ∑ l, D u i l :=
      single_le_sum (fun u _ => sum_nonneg fun i _ => sum_nonneg fun l _ => hn u i l) ht
    _ ≤ _ := h F n
  rw [mul_zero] at hq
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hq (hn t z j)))

def pad (n : ℕ) (τ : List K) (f : List K → ℝ) (t : List K) : ℝ :=
  (if t ∈ P.cut univ n [] then f t else 0) +
  if t = τ then 1 - ∑ u ∈ P.cut univ n [], f u else 0

omit [DecidableEq Z] in
theorem pad_keep {f : List K → ℝ} (hf : P.Law f) (n : ℕ) (τ : List K)
    (t : List K) (ht : t ∈ P.cut univ n []) : f t ≤ P.pad n τ f t := by
  rw [pad,ite_eq_left ht]
  exact le_add_of_nonneg_right (ite_nonneg (sub_nonneg.mpr (hf.2.1 _ _)) le_rfl)

omit [DecidableEq Z] in
theorem pad_law {f : List K → ℝ} (hf : P.Law f) {n : ℕ} {τ : List K}
    (hτ : τ ∈ (P.clip n).cut univ n []) : (P.clip n).Law (P.pad n τ f) := by
  rw [(P.clip n).law_full (P.clip_stop n)]
  constructor
  · intro t
    exact add_nonneg (ite_nonneg (hf.1 _) le_rfl) (ite_nonneg (sub_nonneg.mpr (hf.2.1 _ _)) le_rfl)
  · have hs : ((P.clip n).cut univ n []).filter (· ∈ P.cut univ n []) = P.cut univ n [] := by
      ext t
      simp only [mem_filter]
      exact ⟨And.right,fun ht => ⟨P.clip_subset _ ht,ht⟩⟩
    simp only [pad,sum_add_distrib]
    rw [←sum_filter,hs,sum_ite_eq',ite_eq_left hτ]
    ring

theorem pad_rat {x : X} {y : Y} {U : Z → List K → ℝ} (h : P.Error G 0 x y U)
    (hp : ∀ z, 0 < G x y z) (hq : ∀ z, IsR (G x y z)) (hr : P.Rational)
    (n : ℕ) (τ : List K) (z : Z) (t : List K) : IsR (P.pad n τ (U z) t) := by
  have hu (v : List K) (hv : v ∈ P.cut univ n []) : IsR (U z v) := by
    have he := P.error_zero h _ _ v hv z z
    rw [ite_eq_left rfl] at he
    have hd : U z v = P.joint x y v z z / G x y z := by
      rw [he,mul_div_cancel_left₀ _ (hp z).ne']
    rw [hd]
    exact ((((hr.la _ _).mul (hr.lb _ _)).mul (hr.oa _ _ _)).mul (hr.ob _ _ _)).div (hq z)
  refine IsR.add ?_ (IsR.ite (IsR.one.sub (IsR.sum _ hu)) IsR.zero)
  split
  · exact hu t (by assumption)
  · exact IsR.zero

end PrivateSampling.Protocol
end
end

/-! ## Standard -/
section
/- The smaller graph and finite-code witnesses use the fixed value c=1/56. -/
namespace PrivateSampling.Reduction
attribute [instance] standard
@[simp] theorem standard_c : Speed.c = 1/56 := rfl
end PrivateSampling.Reduction
end

/-! ## OpTruncate -/
section
/-! Cutting off a secure protocol at depth n costs at most the chance of
continuing. The bounded simulators can be chosen rational. -/
noncomputable section
namespace PrivateSampling
open Finset Filter Topology

variable {X Y Z K : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K] [Fintype K]
  {G : X → Y → Z → ℝ}

namespace Protocol
variable (P : Protocol X Y Z K)

theorem pad_error {x : X} {y : Y} {U : Z → List K → ℝ} (h : P.Error G 0 x y U)
    (hu : ∀ z, P.Law (U z)) (hg : IsProb (G x y)) {n : ℕ} {τ : List K}
    (hτ : τ ∈ (P.clip n).cut univ n []) {ε : ℝ}
    (ht : 1 - ∑ t ∈ P.cut univ n [], P.reach t x y ≤ ε) :
    (P.clip n).Error G ε x y (fun z => P.pad n τ (U z)) := by
  let Q := P.clip n
  let D := Q.cut univ n []
  let D₀ := P.cut univ n []
  let I (t : List K) (z j : Z) := if z = j then G x y z * P.pad n τ (U z) t else 0
  let J (t : List K) := ∑ z, G x y z * P.pad n τ (U z) t
  have hi (t : List K) (z j : Z) : 0 ≤ I t z j :=
    ite_nonneg (mul_nonneg (hg.nn _) ((P.pad_law (hu z) hτ).1 t)) le_rfl
  have hi' (t : List K) : ∑ z, ∑ j, I t z j = J t := by
    simp only [I,J,sum_ite_eq,mem_univ,ite_true]
  have hj : ∑ t ∈ D, J t = 1 := by
    unfold J
    rw [sum_comm]
    have hv (z : Z) : ∑ t ∈ D, P.pad n τ (U z) t = 1 :=
      (((P.clip n).law_full (P.clip_stop n)).mp (P.pad_law (hu z) hτ)).2
    simp only [←mul_sum,hv,mul_one,hg.total]
  have hd (t : List K) :
      ∑ z, ∑ j, |Q.joint x y t z j - I t z j| ≤
        Q.reach t x y + J t - 2 * (if t ∈ D₀ then Q.reach t x y else 0) := by
    by_cases hm : t ∈ D₀
    · have hle (z j : Z) : Q.joint x y t z j ≤ I t z j := by
        change P.joint x y t z j ≤ _
        rw [P.error_zero h _ _ t hm z j]
        unfold I
        split
        · exact mul_le_mul_of_nonneg_left (P.pad_keep (hu z) n τ t hm) (hg.nn _)
        · exact le_rfl
      have he (z j : Z) : |Q.joint x y t z j - I t z j| = I t z j - Q.joint x y t z j :=
        (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr (hle z j)))
      simp only [he,sum_sub_distrib,Q.joint_total,hi',ite_eq_left hm]
      linarith
    · rw [ite_eq_right hm,mul_zero,sub_zero,← Q.joint_total,← hi',←sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [←sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Q.joint_nn _ _ _ _ _),
        abs_of_nonneg (hi _ _ _)])
  intro F d
  change ∑ t ∈ Q.cut F d [], ∑ z, ∑ j, |Q.joint x y t z j - I t z j| ≤ _
  refine (sum_le_sum_of_subset_of_nonneg (Q.subset_root (P.clip_stop n) F d)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans
    ((sum_le_sum fun t _ => hd t).trans ?_)
  have hs : D.filter (· ∈ D₀) = D₀ := by
    ext t
    simp only [mem_filter]
    exact ⟨And.right,fun hm => ⟨P.clip_subset _ hm,hm⟩⟩
  have hsum : ∑ t ∈ D, Q.reach t x y = 1 := Q.sum_root (P.clip_stop n) _ _
  change ∑ t ∈ D, (Q.reach t x y + J t - 2 * (if t ∈ D₀ then Q.reach t x y else 0)) ≤ _
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,←sum_filter,hs,hsum,hj]
  change 1 - ∑ t ∈ D₀, Q.reach t x y ≤ ε at ht
  linarith only [ht]

theorem truncate [Nonempty X] [Nonempty Y] (hr : P.Rational) (ht : P.Tail)
    (hs : P.Simulates G 0) (hp : ∀ x y z, 0 < G x y z)
    (hq : ∀ x y z, IsR (G x y z)) (hg : ∀ x y, IsProb (G x y))
    (ε : ℝ) (he : 0 < ε) : FiniteWitness K G ε := by
  have hl : Tendsto (fun n : ℕ => 4 * (3/4:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hd : ((P.clip n).cut univ n []).Nonempty := by
    by_contra! hh
    have hsum := (P.clip n).sum_root (P.clip_stop n) x₀ y₀
    simp [hh] at hsum
  obtain ⟨τ,hτ⟩ := hd
  obtain ⟨U,V,hu,hv,hA,hB⟩ := hs
  exact ⟨P.clip n,n,fun x z => P.pad n τ (U x z),fun y z => P.pad n τ (V y z),
    P.clip_rat n hr,P.clip_stop n,fun x z => P.pad_law (hu x z) hτ,
    fun y z => P.pad_law (hv y z) hτ,
    fun x => P.pad_rat (hA x y₀) (hp x y₀) (hq x y₀) hr n τ,
    fun y => P.pad_rat (hB x₀ y) (hp x₀ y) (hq x₀ y) hr n τ,
    fun x y => P.pad_error (hA x y) (hu x) (hg x y) hτ ((ht x y n).trans hn.le),
    fun x y => P.pad_error (hB x y) (hv y) (hg x y) hτ ((ht x y n).trans hn.le)⟩

end Protocol

theorem CheapOn.truncate [Nonempty X] [Nonempty Y] (hc : CheapOn K G)
    (hp : ∀ x y z, 0 < G x y z) (hq : ∀ x y z, IsR (G x y z))
    (hg : ∀ x y, IsProb (G x y)) (ε : ℝ) (he : 0 < ε) : FiniteWitness K G ε := by
  obtain ⟨P,_,_,hs,hr,_,ht,_⟩ := hc
  exact P.truncate hr ht hs hp hq hg ε he

end PrivateSampling
end
end

/-! ## GapMachine -/
section
/-! A single fixed alphabet suffices for every positive input in the
affine family, including the rational simulators. -/
noncomputable section
namespace PrivateSampling.Reduction
open PrivateSampling.Graph
set_option linter.concreteInstances false
variable [Speed]

abbrev GapAlphabet := Idx size ⊕ Vertex ⊕ Bool

def Approximants (A : Machine) (T : Family) :=
  ∀ π, simplex π → A.Safe (start π) → ∀ ε : ℝ, 0 < ε →
    FiniteWitness GapAlphabet (asReal (affineTable T π)) ε

theorem Machine.approximants (A : Machine) {T : Family} {η : ℝ} (hr : IsR η)
    (hη : A.Scaled η) (ht : ∀ j, asReal (T j) = A.sampler (pureStart j) (pure_prob j) η) :
    Approximants A T := by
  have : Nonempty (Idx size) := Fintype.card_pos_iff.mp (by rw [input_card]; decide)
  intro π hp hs ε he
  have hq : ∀ x y z, IsR (asReal (affineTable T π) x y z) := fun _ _ _ => ⟨_,rfl⟩
  rw [A.sampler_mix ht π hp] at hq ⊢
  have M := A.model hη (start π) (prob_start hp)
  have hc := A.cheap_fixed _ (prob_start hp) (fun i => ⟨π i,rfl⟩) hr hη hs
  obtain ⟨P,_,_,hsim,hrat,_,htail,_⟩ := hc
  exact P.truncate hrat htail hsim (fun x y => (M.hg x y).pos) hq
    (fun x y => (M.hg x y).toIsProb) ε he

end PrivateSampling.Reduction
end
end

/-! ## GapInfimum -/
section
/-! A nonzero infimum on a negative instance is witnessed by the failure
of some positive tolerance. The argument only needs this when a candidate
certificate supplies a nonempty set of attainable errors. -/
namespace PrivateSampling.Gap
noncomputable section
variable {X Y Z : Type} [Fintype Z] [DecidableEq Z] {G : X → Y → Z → ℝ} {ε r : ℝ}

def distance (G : X → Y → Z → ℝ) : ℝ := sInf {e : ℝ | 0 ≤ e ∧ Achieves G e}

theorem increase (h : Achieves G ε) (hr : ε ≤ r) : Achieves G r := by
  obtain ⟨K,hk,hd,P,ht,U,V,hU,hV,hA,hB⟩ := h
  refine ⟨K,hk,hd,P,ht,U,V,hU,hV,?_,?_⟩
  · exact fun x y F n => (hA x y F n).trans (by linarith)
  · exact fun x y F n => (hB x y F n).trans (by linarith)

theorem bracket (h : Achieves G ε) (he : 0 ≤ ε) (hn : ¬Statistical G) :
    0 < distance G ∧ distance G ≤ ε := by
  unfold Statistical at hn
  push Not at hn
  obtain ⟨δ,hδ,hn⟩ := hn
  have hb : ∀ a ∈ {a : ℝ | 0 ≤ a ∧ Achieves G a}, δ ≤ a := by
    intro a ha
    exact le_of_not_gt (fun hh => hn (increase ha.2 hh.le))
  exact ⟨hδ.trans_le (le_csInf ⟨ε,he,h⟩ hb),csInf_le ⟨δ,hb⟩ ⟨he,h⟩⟩

end
end PrivateSampling.Gap
end

/-! ## Gap -/
section
/-! No total computable positive lower bound on nonzero simulation error.
The proof is relative only to the same automata premise as the main reduction.
Allowed lower bounds may depend on the presentation of the rational input. -/
namespace PrivateSampling
namespace Gap
noncomputable section

variable {X Y Z α : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    [Primcodable α] {G : α → X → Y → Z → ℝ} {r : α → RatCode}

private theorem re_pair {β : Type} [Primcodable β] {p : α → β → Prop} {g : α → β}
    (h : REPred (fun t : α × β => p t.1 t.2)) (hg : Computable g) :
    REPred (fun a => p a (g a)) :=
  Partrec.comp h (Computable.id.pair hg)

theorem search_re (K : Type) [Fintype K] [DecidableEq K]
    (hg : ∀ x y z, Coded (fun a => G a x y z)) (hr : Computable r) :
    REPred (fun a => Found K (G a) ((readQ (r a):ℝ) / 4)) := by
  have hc := Coded.fromQ (HasCode.read (@Primrec.snd α RatCode _ _))
  have he : Coded (fun p : α × RatCode => (readQ p.2:ℝ) / 4) := by
    exact (hc.mul (Coded.fromQ (HasCode.const (1/4)))).of_eq (fun _ => by push_cast;ring)
  have h := found_re K (G:=fun p : α × RatCode => G p.1)
    (fun x y z => (hg x y z).comp (u:=Prod.fst) Primrec.fst) he
  exact re_pair (p:=fun a b => Found K (G a) ((readQ b:ℝ) / 4)) h hr

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem affine_code {n : ℕ} (T : Fin n → X → Y → Z → ℚ) (x : X) (y : Y) (z : Z) :
    Coded (fun p : Fin n → RatCode => (affineTable T (readVec p) x y z : ℝ)) :=
  Coded.fromQ (HasCode.sum Finset.univ (f:=fun i p => readVec p i * T i x y z)
    (fun i => (HasCode.coord i).mul (HasCode.const _)))

/-- A factor of two in the implication leaves room to compare a stronger
view distance with the protocol transcript distance. -/
def Margin (G : X → Y → Z → ℝ) (r : ℝ) :=
  0 < r ∧ ∀ ε : ℝ, 0 < ε → Achieves G ε → Statistical G ∨ r ≤ 2*ε

omit [Fintype X] [Fintype Y] in
theorem distance_margin {S : X → Y → Z → ℝ} {b : ℝ} (hb : 0 < b)
    (h : 0 < distance S → b ≤ 2*distance S) : Margin S b := by
  refine ⟨hb,?_⟩
  intro ε he ha
  by_cases hn : Statistical S
  · exact Or.inl hn
  obtain ⟨hp,hu⟩ := bracket ha he.le hn
  exact Or.inr ((h hp).trans (by linarith))

end
end Gap

namespace Reduction
open PrivateSampling.Graph Gap
noncomputable section

abbrev Parameters := Fin 7 → RatCode

def NoGap (T : Family) : Prop :=
  ∀ (m : ℕ) (e : Fin m ≃ Idx size × Vertex × Out) (r : (Fin m → RatCode) → RatCode),
    Computable r → ¬∀ p : Fin m → RatCode, ∀ π, simplex π →
      readTable e p = affineTable T π →
      0 < (readQ (r p) : ℝ) ∧
        (0 < distance (asReal (readTable e p)) →
         (readQ (r p) : ℝ) ≤ distance (asReal (readTable e p)))

set_option linter.concreteInstances false
variable [Speed]

theorem Machine.no_margin (A : Machine) (ha : Hard A) {T : Family}
    (ht : Represents A T) (hap : Approximants A T) (r : Parameters → RatCode)
    (hr : Computable r) :
    ¬∀ p, simplex (readVec p) →
      Margin (asReal (affineTable T (readVec p))) (readQ (r p)) := by
  intro h
  let S (p : Parameters) := asReal (affineTable T (readVec p))
  have hh := search_re GapAlphabet (G:=S) (affine_code T) hr
  apply A.safe_not_re ha
  apply (re_guard simplex_prim.computablePred hh).of_eq
  intro p
  apply and_congr_right
  intro hp
  obtain ⟨hpos,hm⟩ := h p hp
  have he : (0:ℝ) < (readQ (r p) : ℝ) / 4 := by positivity
  constructor
  · intro hf
    rcases hm _ he hf.achieves with he'|he'
    · exact (ht _ hp).2.2.mp he'
    · linarith
  · intro hs
    exact finite_book (hap (readVec p) hp hs _ he)

theorem Machine.no_gap_of_approximants (A : Machine) (ha : Hard A) {T : Family}
    (ht : Represents A T) (hap : Approximants A T) : NoGap T := by
  intro m e r hr h
  obtain ⟨g,hg,hg'⟩ := affine_prim e T
  apply A.no_margin ha ht hap (fun p => r (g p)) (hr.comp hg.to_comp)
  intro p hp
  have h' := h (g p) (readVec p) hp (hg' p)
  rw [hg'] at h'
  exact distance_margin h'.1 (fun hh => (h'.2 hh).trans (by linarith))

theorem Machine.no_gap (A : Machine) (ha : Hard A) :
    ∃ T : Family, (∀ j, Regular (asReal (T j))) ∧ Represents A T ∧
      Nonseparable T ∧ HardMixture T ∧ NoGap T := by
  obtain ⟨η,hr,he,hη⟩ := A.exists_scale
  obtain ⟨T,hT⟩ := basis_tables A η hr
  have h := A.constructs he hη hT
  have hs := obstruction A ha T h
  exact ⟨T,regular_pure A T h,h,hs.1,hs.2,
    A.no_gap_of_approximants ha h (A.approximants hr hη hT)⟩

end
end Reduction
end PrivateSampling
end

/-! ## Headline -/
section
/-! A single family has the hardness, full support, independence and
cost guarantees simultaneously. The speed is chosen before the seven tables. -/
noncomputable section
namespace PrivateSampling.Reduction
set_option linter.concreteInstances false

abbrev Alphabet := Idx size ⊕ Vertex ⊕ Bool

def Coded (F : Table ℝ) (B : ℝ) : Prop :=
  ∃ (P : Protocol (Idx size) Vertex Out Alphabet) (d : List Alphabet → ℕ),
    P.Terminates ∧ P.Simulates F 0 ∧ P.Rational ∧ P.Codes d ∧ P.Tail ∧ P.Expected d B

def Result [Speed] (A : Machine) (B : ℝ) : Prop :=
  ∃ (T : Family) (η : ℝ), 0 < η ∧ LinearIndependent ℝ (fun j => asReal (T j)) ∧
    (∀ j, Regular (asReal (T j))) ∧ Represents A T ∧ Nonseparable T ∧ HardMixture T ∧ NoGap T ∧
    ∀ p, simplex p → DepthBound (asReal (affineTable T p)) η ∧
      (Perfect (asReal (affineTable T p)) → Coded (asReal (affineTable T p)) B)

namespace Machine
variable (A : Machine)
theorem simultaneous [Speed] (ha : Hard A) (B : ℝ) (hb : 1+4*(24/5)*Speed.c ≤ B) :
    Result A B := by
  obtain ⟨η,hr,he,hη⟩ := A.exists_scale
  obtain ⟨T,ht⟩ := basis_tables A η hr
  have h := A.constructs he hη ht
  have hn := obstruction A ha T h
  refine ⟨T,η,he,A.independence hη ht, regular_pure A T h,h,hn.1,hn.2,
    A.no_gap_of_approximants ha h (A.approximants hr hη ht),?_⟩
  intro p hp
  refine ⟨?_,?_⟩
  · rw [A.sampler_mix ht p hp]
    exact A.duration he hη _ _
  · intro hex
    have hs := (h p hp).2.1.mp hex
    rw [A.sampler_mix ht p hp]
    obtain ⟨P,d,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
      A.cheap_fixed (start p) (prob_start hp) (fun i => IsR.rat _) hr hη hs
    exact ⟨P,d,h₁,h₂,h₃,h₄,h₅,fun x y F n => (h₆ x y F n).trans hb⟩

theorem headline (ha : Hard A) : @Result standard A (47/35) :=
  @simultaneous A standard ha (47/35) (by change (1:ℝ)+4*(24/5)*(1/56) ≤ 47/35; norm_num)

theorem any_slack (ha : Hard A) (α : ℝ) (hα : 0 < α) :
    ∃ s : Speed, @Result s A (1+α) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (show (0:ℝ) < min (1/56) (α/20) from lt_min (by norm_num) (by positivity))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hq'
  let s : Speed := ⟨q,hq,hu.le,IsR.rat q⟩
  exact ⟨s,@simultaneous A s ha (1+α) (by change 1+4*(24/5)*(q:ℝ) ≤ _; linarith)⟩

end Machine
end PrivateSampling.Reduction
end
end

/-! ## OpSeries -/
section
/-! The cut semantics are equivalent to summing the countable distribution
over all actual terminal paths. -/
noncomputable section
namespace PrivateSampling.Protocol
open Finset Filter
open scoped Topology

variable {X Y Z K : Type} [Fintype Z] [DecidableEq K] (P : Protocol X Y Z K)

def valid (t : List K) : Prop := ∃ F n, t ∈ P.cut F n []

def onLeaves (f : List K → ℝ) (t : List K) : ℝ := by
  classical
  exact if P.valid t then f t else 0

theorem common (D : Finset (List K)) (hd : ∀ t ∈ D, P.valid t) :
    ∃ F n, D ⊆ P.cut F n [] := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,0,empty_subset _⟩
  | @insert t D _ ih =>
    obtain ⟨F,n,ht⟩ := hd t (mem_insert_self _ _)
    obtain ⟨H,m,hm⟩ := ih (fun v hv => hd v (mem_insert_of_mem hv))
    exact ⟨F ∪ H,max n m,insert_subset
      (P.cut_mono subset_union_left (le_max_left _ _) [] ht)
      (hm.trans (P.cut_mono subset_union_right (le_max_right _ _) []))⟩

theorem covered {f : List K → ℝ} (hf : ∀ t, 0 ≤ f t) (D : Finset (List K)) :
    ∃ F n, ∑ t ∈ D, P.onLeaves f t ≤ ∑ t ∈ P.cut F n [], f t := by
  classical
  obtain ⟨F,n,hs⟩ := P.common (D.filter P.valid) fun _ h => (mem_filter.mp h).2
  refine ⟨F,n,?_⟩
  simp only [onLeaves,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => hf t)

theorem cut_onLeaves (f : List K → ℝ) (F : Finset K) (n : ℕ) :
    ∑ t ∈ P.cut F n [], P.onLeaves f t = ∑ t ∈ P.cut F n [], f t :=
  sum_congr rfl fun _ ht => ite_eq_left (show P.valid _ from ⟨F,n,ht⟩)

theorem law_iff {f : List K → ℝ} (hf : ∀ t, 0 ≤ f t) :
    P.Law f ↔ HasSum (P.onLeaves f) 1 := by
  have hn : ∀ t, 0 ≤ P.onLeaves f t := by
    intro t
    unfold onLeaves
    split
    · exact hf _
    · exact le_rfl
  constructor
  · rintro ⟨_,hc,hl⟩
    apply hasSum_of_isLUB_of_nonneg _ hn
    constructor
    · rintro _ ⟨D,rfl⟩
      obtain ⟨F,n,hd⟩ := P.covered hf D
      exact hd.trans (hc F n)
    · intro b hb
      apply le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨F,n,h⟩ := hl δ hδ
      apply sub_le_iff_le_add.mp
      rw [← P.cut_onLeaves] at h
      exact h.trans (hb ⟨_,rfl⟩)
  · intro h
    refine ⟨hf,?_,?_⟩
    · intro F n
      rw [← P.cut_onLeaves]
      exact sum_le_hasSum _ (fun t _ => hn t) h
    · intro δ hδ
      have ht : Tendsto (fun D : Finset (List K) => ∑ t ∈ D, P.onLeaves f t)
          atTop (𝓝 1) := h
      obtain ⟨D,hD⟩ := (ht.eventually (le_mem_nhds (show 1-δ < (1:ℝ) by linarith))).exists
      obtain ⟨F,n,he⟩ := P.covered hf D
      exact ⟨F,n,hD.trans he⟩

theorem common_near {I : Type} [Fintype I] (f : I → List K → ℝ)
    (hl : ∀ i, P.Law (f i)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ F n, ∀ i, 1 - δ ≤ ∑ t ∈ P.cut F n [], f i t := by
  choose F n hh using fun i => (hl i).2.2 δ hδ
  refine ⟨univ.biUnion F,univ.sup n,fun i => (hh i).trans ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (P.cut_mono (subset_biUnion_of_mem F (mem_univ i)) (le_sup (mem_univ i)) [])
    (fun t _ _ => (hl i).1 t)

theorem terminates_iff [Fintype X] [Fintype Y] :
    P.Terminates ↔ ∀ x y, P.Law (fun t => P.reach t x y) := by
  constructor
  · intro h x y
    refine ⟨fun t => P.reach_nn t x y,fun F n => P.root_bound F n x y,?_⟩
    intro δ hδ
    obtain ⟨F,n,hf⟩ := h δ hδ
    exact ⟨F,n,hf x y⟩
  · intro h δ hδ
    obtain ⟨F,n,hf⟩ := P.common_near
      (fun i : X × Y => fun t => P.reach t i.1 i.2) (fun i => h _ _) δ hδ
    exact ⟨F,n,fun x y => hf (x,y)⟩

end PrivateSampling.Protocol
end
end

/-! ## OpTape -/
section
/-!
The local rules are measurable partitions of the available private tape.
The sets follow the messages of the realized transcript and encode reuse
of arbitrary earlier coins. Only the root probability measure is sampled.
Ambient measures also permit the unit interval with ordinary Lebesgue length.
-/
noncomputable section
namespace PrivateSampling
open MeasureTheory Set
open scoped ENNReal Function

variable {X Y Z K D Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

structure Pieces (A : Set Ω) (f : D → Set Ω) : Prop where
  measurable : ∀ d, MeasurableSet (f d)
  disjoint : Pairwise (Disjoint on f)
  cover : ⋃ d, f d = A

namespace Pieces
variable {A : Set Ω} {f : D → Set Ω} (p : Pieces A f)

theorem sub (p : Pieces A f) (d : D) : f d ⊆ A :=
  p.cover ▸ (subset_iUnion f d)

theorem unique (p : Pieces A f) {ω : Ω} (h : ω ∈ A) : ∃! d, ω ∈ f d := by
  rw [←p.cover] at h
  obtain ⟨d,hd⟩ := mem_iUnion.mp h
  exact ⟨d,hd,fun j hj => by
    by_contra he
    exact Set.disjoint_left.mp (p.disjoint he) hj hd⟩

theorem hasSum [Countable D] (p : Pieces A f) (μ : Measure Ω) (hμ : μ A ≠ ∞) :
    HasSum (fun d => μ.real (f d)) (μ.real A) := by
  have he : μ A = ∑' d, μ (f d) := p.cover ▸ measure_iUnion p.disjoint p.measurable
  have ht : ∑' d, μ (f d) ≠ ∞ := he ▸ hμ
  simpa only [Measure.real,he,ENNReal.tsum_toReal_eq
    (fun d => measure_ne_top_of_subset (p.sub d) hμ)] using ENNReal.hasSum_toReal ht

end Pieces

structure Tape (Ω X Z K : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  base : Set Ω
  root : μ base = 1
  seen : List K → X → Set Ω
  start : ∀ x, seen [] x = base
  measurable : ∀ t x, MeasurableSet (seen t x)
  finite : ∀ t x, μ (seen t x) ≠ ∞
  finish : List K → X → Z → Set Ω
  output : ∀ t x, Pieces (seen t x) (finish t x)

namespace Tape
variable (T : Tape Ω X Z K)

def law : ProbabilityMeasure Ω :=
  ⟨T.μ.restrict T.base,⟨(Measure.restrict_apply_univ _).trans T.root⟩⟩

def mass (t : List K) (x : X) : ℝ := T.μ.real (T.seen t x)

theorem init (x : X) : T.mass [] x = 1 := by simp [mass,Measure.real,T.start,T.root]

def split (t : List K) : Prop :=
  ∀ x, Pieces (T.seen t x) (fun k => T.seen (k::t) x)

def fixed (t : List K) : Prop := ∀ k, T.seen (k::t) = T.seen t

theorem split_sum [Countable K] {t : List K} (h : T.split t) (x : X) :
    HasSum (fun k => T.mass (k::t) x) (T.mass t x) :=
  (h x).hasSum _ (T.finite t x)

theorem fixed_eq {t : List K} (h : T.fixed t) (k : K) :
    T.mass (k::t) = T.mass t := by ext x; simp only [mass,h k]

theorem leaf_finite (t : List K) (x : X) (z : Z) : T.μ (T.finish t x z) ≠ ∞ :=
  measure_ne_top_of_subset ((T.output t x).sub z) (T.finite t x)

variable [DecidableEq Z] (z₀ : Z)

def decision (t : List K) (x : X) (z : Z) : ℝ :=
  if T.mass t x = 0 then (if z = z₀ then 1 else 0)
  else T.μ.real (T.finish t x z) / T.mass t x

theorem weighted_decision (t : List K) (x : X) (z : Z) :
    T.mass t x * T.decision z₀ t x z = T.μ.real (T.finish t x z) := by
  by_cases h : T.mass t x = 0
  · rw [h,zero_mul]
    exact (measureReal_mono_null ((T.output t x).sub z) h (T.finite t x)).symm
  · rw [decision,ite_eq_right h,mul_div_cancel₀ _ h]

theorem decision_law [Fintype Z] (t : List K) (x : X) : IsProb (T.decision z₀ t x) := by
  constructor
  · intro z
    exact ite_nonneg (ite_nonneg zero_le_one le_rfl)
      (div_nonneg measureReal_nonneg measureReal_nonneg)
  · by_cases h : T.mass t x = 0
    · simp [decision,h]
    · apply mul_left_cancel₀ h
      rw [Finset.mul_sum,mul_one]
      simp only [T.weighted_decision]
      exact (hasSum_fintype _).unique ((T.output t x).hasSum T.μ (T.finite t x))

end Tape

structure TapeProtocol (X Y Z K Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ] where
  A : Tape Ω X Z K
  B : Tape Ξ Y Z K
  stop : List K → Bool
  action : ∀ t, stop t = false →
    (A.split t ∧ B.fixed t) ∨ (B.split t ∧ A.fixed t)

namespace TapeProtocol
variable [Fintype Z] [DecidableEq Z] [Countable K]
  (T : TapeProtocol X Y Z K Ω Ξ) (z₀ : Z)

def behavior : Protocol X Y Z K where
  stop := T.stop
  a := T.A.mass
  b := T.B.mass
  rootA := T.A.init
  rootB := T.B.init
  nnA _ _ := measureReal_nonneg
  nnB _ _ := measureReal_nonneg
  step t h := by
    rcases T.action t h with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact Or.inl ⟨T.A.split_sum ha,T.B.fixed_eq hb⟩
    · exact Or.inr ⟨T.B.split_sum hb,T.A.fixed_eq ha⟩
  oa := T.A.decision z₀
  ob := T.B.decision z₀
  outA := T.A.decision_law z₀
  outB := T.B.decision_law z₀

theorem joint (x : X) (y : Y) (t : List K) (z j : Z) :
    (T.behavior z₀).joint x y t z j =
      T.A.μ.real (T.A.finish t x z) * T.B.μ.real (T.B.finish t y j) := by
  rw [← T.A.weighted_decision z₀,← T.B.weighted_decision z₀]
  simp only [Protocol.joint,Protocol.reach,behavior]
  ring

end TapeProtocol
end PrivateSampling
end
end

/-! ## OpRecords -/
section
/-! Product tapes at the root. The private record at a complete transcript
has a conditional law depending only on the local input and output. -/
noncomputable section
namespace PrivateSampling
open MeasureTheory Set
open scoped ENNReal

variable {X Y Z K Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

namespace Tape
variable (T : Tape Ω X Z K)

def conditional (t : List K) (x : X) (z : Z) : ProbabilityMeasure Ω := by
  classical
  let C := T.finish t x z
  by_cases h : T.μ C = 0
  · exact T.law
  · refine ⟨(T.μ C)⁻¹ • T.μ.restrict C,⟨?_⟩⟩
    rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (T.leaf_finite t x z)

theorem recover (t : List K) (x : X) (z : Z) {E : Set Ω} (he : MeasurableSet E) :
    T.μ.real (T.finish t x z) * (T.conditional t x z).toMeasure.real E =
      T.μ.real (E ∩ T.finish t x z) := by
  by_cases h : T.μ (T.finish t x z) = 0
  · have hh := measure_mono_null (inter_subset_right (s:=E)) h
    simp [Measure.real,h,hh]
  · have hn := (measureReal_ne_zero_iff (T.leaf_finite t x z)).mpr h
    have hc : (T.conditional t x z).toMeasure =
        (T.μ (T.finish t x z))⁻¹ • T.μ.restrict (T.finish t x z) := by
      simp [conditional,h]
    rw [hc,measureReal_ennreal_smul_apply,measureReal_restrict_apply he,
      ENNReal.toReal_inv,←mul_assoc]
    change T.μ.real (T.finish t x z) * (T.μ.real (T.finish t x z))⁻¹ * _ = _
    rw [mul_inv_cancel₀ hn,one_mul]

theorem law_eq {E : Set Ω} (he : MeasurableSet E) (hs : E ⊆ T.base) :
    T.law.toMeasure.real E = T.μ.real E := by
  change (T.μ.restrict _).real _ = _
  rw [measureReal_restrict_apply he,inter_eq_self_of_subset_left hs]

end Tape

namespace TapeProtocol
variable [Fintype Z] [DecidableEq Z] [Countable K] [DecidableEq K]
  (T : TapeProtocol X Y Z K Ω Ξ) (z₀ : Z)

theorem on_path (x : X) (y : Y) (F : Finset K) (n : ℕ) (t : List K)
    (ht : t ∈ (T.behavior z₀).cut F n []) :
    T.A.seen t x ⊆ T.A.base ∧ T.B.seen t y ⊆ T.B.base := by
  have go (m : ℕ) (s : List K) (hs : t ∈ (T.behavior z₀).cut F m s) :
      T.A.seen t x ⊆ T.A.seen s x ∧ T.B.seen t y ⊆ T.B.seen s y := by
    induction m generalizing s with
    | zero =>
      cases hh : (T.behavior z₀).stop s <;> simp [Protocol.cut,hh] at hs
      subst s
      exact ⟨Subset.refl _,Subset.refl _⟩
    | succ m ih =>
      cases hh : (T.behavior z₀).stop s with
      | true =>
        rw [(T.behavior z₀).cut_stop _ _ hh,Finset.mem_singleton] at hs
        subst s
        exact ⟨Subset.refl _,Subset.refl _⟩
      | false =>
        simp only [Protocol.cut,hh,Bool.false_eq_true,ite_false,Finset.mem_biUnion] at hs
        obtain ⟨k,_,hk⟩ := hs
        obtain ⟨hu,hv⟩ := ih (k::s) hk
        rcases T.action s hh with ⟨ha,hb⟩|⟨hb,ha⟩
        · rw [hb k] at hv
          exact ⟨hu.trans ((ha x).sub k),hv⟩
        · rw [ha k] at hu
          exact ⟨hu,hv.trans ((hb y).sub k)⟩
  simpa only [T.A.start,T.B.start] using go n [] ht

/-- A rectangle of possible tapes on a terminal path, with arbitrary extra
conditions on each party's private tape. -/
theorem record_product (x : X) (y : Y) (F : Finset K) (n : ℕ) (t : List K)
    (ht : t ∈ (T.behavior z₀).cut F n []) (z j : Z)
    {E : Set Ω} {H : Set Ξ} (he : MeasurableSet E) (hh : MeasurableSet H) :
    (T.A.law.toMeasure.prod T.B.law.toMeasure).real
        ((E ∩ T.A.finish t x z) ×ˢ (H ∩ T.B.finish t y j)) =
      (T.behavior z₀).joint x y t z j *
        (T.A.conditional t x z).toMeasure.real E *
        (T.B.conditional t y j).toMeasure.real H := by
  have hp := T.on_path z₀ x y F n t ht
  rw [measureReal_prod_prod,
    T.A.law_eq (he.inter ((T.A.output t x).measurable z))
      (inter_subset_right.trans (((T.A.output t x).sub z).trans hp.1)),
    T.B.law_eq (hh.inter ((T.B.output t y).measurable j))
      (inter_subset_right.trans (((T.B.output t y).sub j).trans hp.2)),
    T.joint,←T.A.recover _ _ _ he,←T.B.recover _ _ _ hh]
  ring

end TapeProtocol
end PrivateSampling
end
end

/-! ## OpAlmostSure -/
section
/-! Identify the sum of terminal masses with the product probability of
termination on any fixed input pair. -/
noncomputable section
namespace PrivateSampling.TapeProtocol
open MeasureTheory Set
open scoped ENNReal Function

variable {X Y Z K Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [Fintype Z] [DecidableEq Z] [Countable K] [DecidableEq K]
  (T : TapeProtocol X Y Z K Ω Ξ) (z₀ : Z) (x : X) (y : Y)

def tapes : Measure (Ω × Ξ) := T.A.law.toMeasure.prod T.B.law.toMeasure

instance : IsProbabilityMeasure T.tapes := by
  unfold tapes
  infer_instance

def cylinder (t : List K) := T.A.seen t x ×ˢ T.B.seen t y

omit [Fintype Z] [DecidableEq Z] [Countable K] [DecidableEq K] in
theorem cylinder_child (s : List K) (hs : T.stop s = false) (k : K) :
    T.cylinder x y (k::s) ⊆ T.cylinder x y s := by
  rcases T.action s hs with ⟨ha,hb⟩|⟨hb,ha⟩
  · unfold cylinder
    rw [hb k]
    exact prod_mono ((ha x).sub k) (Subset.refl _)
  · unfold cylinder
    rw [ha k]
    exact prod_mono (Subset.refl _) ((hb y).sub k)

theorem cylinder_subset (F : Finset K) (n : ℕ) (s t : List K)
    (ht : t ∈ (T.behavior z₀).cut F n s) :
    T.cylinder x y t ⊆ T.cylinder x y s := by
  induction n generalizing s with
  | zero =>
    cases hh : (T.behavior z₀).stop s <;> simp [Protocol.cut,hh] at ht
    subst t
    exact Subset.refl _
  | succ n ih =>
    cases hh : (T.behavior z₀).stop s with
    | true =>
      rw [(T.behavior z₀).cut_stop _ _ hh,Finset.mem_singleton] at ht
      subst t
      exact Subset.refl _
    | false =>
      simp only [Protocol.cut,hh,Bool.false_eq_true,ite_false,Finset.mem_biUnion] at ht
      obtain ⟨k,_,hk⟩ := ht
      exact (ih _ hk).trans (T.cylinder_child x y s hh k)

theorem cylinder_unique (F : Finset K) (n : ℕ) (s t v : List K)
    (ht : t ∈ (T.behavior z₀).cut F n s) (hv : v ∈ (T.behavior z₀).cut F n s)
    (ω : Ω × Ξ) (ha : ω ∈ T.cylinder x y t) (hb : ω ∈ T.cylinder x y v) : t = v := by
  induction n generalizing s with
  | zero =>
    cases hh : (T.behavior z₀).stop s <;> simp [Protocol.cut,hh] at ht hv
    exact ht.trans hv.symm
  | succ n ih =>
    cases hh : (T.behavior z₀).stop s with
    | true =>
      rw [(T.behavior z₀).cut_stop _ _ hh,Finset.mem_singleton] at ht hv
      exact ht.trans hv.symm
    | false =>
      simp only [Protocol.cut,hh,Bool.false_eq_true,ite_false,Finset.mem_biUnion] at ht hv
      obtain ⟨i,_,hi⟩ := ht
      obtain ⟨j,_,hj⟩ := hv
      have ht' := T.cylinder_subset z₀ x y F n _ _ hi ha
      have hv' := T.cylinder_subset z₀ x y F n _ _ hj hb
      have he : i = j := by
        by_contra hne
        rcases T.action s hh with ⟨hp,_⟩|⟨hp,_⟩
        · exact Set.disjoint_left.mp ((hp x).disjoint hne) ht'.1 hv'.1
        · exact Set.disjoint_left.mp ((hp y).disjoint hne) ht'.2 hv'.2
      subst j
      exact ih _ hi hj

def terminal (t : List K) : Set (Ω × Ξ) := by
  classical
  exact if (T.behavior z₀).valid t then T.cylinder x y t else ∅

def terminated : Set (Ω × Ξ) := ⋃ t, T.terminal z₀ x y t

theorem terminal_pieces :
    Pieces (T.terminated z₀ x y) (T.terminal z₀ x y) := by
  constructor
  · intro t
    unfold terminal
    split
    · exact (T.A.measurable _ _).prod (T.B.measurable _ _)
    · exact MeasurableSet.empty
  · intro t v hne
    apply disjoint_left.mpr
    intro ω ht hv
    unfold terminal at ht hv
    split at ht
    · rename_i hs
      split at hv
      · rename_i hu
        obtain ⟨F,n,hc⟩ := (T.behavior z₀).common {t,v} (by
          simp only [Finset.mem_insert,Finset.mem_singleton]
          rintro _ (rfl|rfl) <;> assumption)
        exact hne (T.cylinder_unique z₀ x y F n [] t v
          (hc (by simp)) (hc (by simp)) ω ht hv)
      · exact hv
    · exact ht
  · rfl

theorem leaf_mass (t : List K) :
    T.tapes.real (T.terminal z₀ x y t) =
      (T.behavior z₀).onLeaves (fun u => (T.behavior z₀).reach u x y) t := by
  classical
  by_cases h : (T.behavior z₀).valid t
  · simp only [terminal,Protocol.onLeaves,ite_eq_left h,tapes,cylinder,measureReal_prod_prod]
    obtain ⟨F,n,ht⟩ := h
    obtain ⟨ha,hb⟩ := T.on_path z₀ x y F n t ht
    rw [T.A.law_eq (T.A.measurable t x) ha,T.B.law_eq (T.B.measurable t y) hb]
    rfl
  · simp [terminal,Protocol.onLeaves,h]

theorem probability_one :
    (T.behavior z₀).Law (fun t => (T.behavior z₀).reach t x y) ↔
    T.tapes.real (T.terminated z₀ x y) = 1 := by
  have hh := (T.terminal_pieces z₀ x y).hasSum T.tapes (by finiteness)
  simp only [T.leaf_mass] at hh
  rw [(T.behavior z₀).law_iff (fun t => (T.behavior z₀).reach_nn t x y)]
  exact ⟨fun h => hh.unique h,fun h => h ▸ hh⟩

theorem almost_sure_iff [Fintype X] [Fintype Y] :
    (T.behavior z₀).Terminates ↔ ∀ i j, T.tapes.real (T.terminated z₀ i j) = 1 := by
  simp only [Protocol.terminates_iff,T.probability_one]

end PrivateSampling.TapeProtocol
end
end

/-! ## OpIntervals -/
section
/-! A single uniform private coordinate suffices even for countably many
messages and unbounded depth. Each successive message refines the current
half-open interval, with the next boundary at the cumulative probability. -/
noncomputable section
namespace PrivateSampling
open Set Filter MeasureTheory
open scoped Topology

def cell (x w : ℝ) := Ico x (x + w)

theorem cell_volume (x w : ℝ) (hw : 0 ≤ w) : volume.real (cell x w) = w := by
  rw [cell,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hw]

theorem partition_intervals {K : Type} [Countable K] (x : ℝ) (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) {W : ℝ} (h : HasSum w W) :
    ∃ f : K → ℝ, Pieces (cell x W) (fun k => cell (f k) (w k)) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat K
  let F (n : ℕ) := ((finite_Iio n).preimage he.injOn).toFinset
  have hm (i : K) (n : ℕ) : i ∈ F n ↔ e i < n := by
    simp [F]
  let R (n : ℕ) := x + ∑ i ∈ F n, w i
  have mono : Monotone R := by
    intro m n hmn
    exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (show F m ⊆ F n from fun i hi => (hm i n).mpr (((hm i m).mp hi).trans_le hmn))
      (fun i _ _ => hw i)) x
  have hzero : R 0 = x := by
    have hf : F 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i => by simp [hm])
    simp [R,hf]
  have hstep (i : K) : R (e i + 1) = R (e i) + w i := by
    have hf : F (e i + 1) = insert i (F (e i)) := by
      ext j
      rw [hm,Finset.mem_insert,hm,Nat.lt_succ_iff,le_iff_eq_or_lt,he.eq_iff]
    have hi : i ∉ F (e i) := by simp [hm]
    simp only [R,hf,Finset.sum_insert hi]
    ring
  have hb (n : ℕ) : R n ≤ x + W :=
    add_le_add_right (sum_le_hasSum (F n) (fun i _ => hw i) h) _
  have jump (m : ℕ) (hinc : R m < R (m+1)) : ∃ i, e i = m := by
    by_contra! hskip
    have hf : F (m+1) = F m := by
      ext i
      rw [hm,hm,Nat.lt_succ_iff,le_iff_eq_or_lt,or_iff_right (hskip i)]
    simp [R,hf] at hinc
  refine ⟨fun i => R (e i),fun _ => measurableSet_Ico,?_,?_⟩
  · intro i j hij
    apply Set.Ico_disjoint_Ico.mpr
    rcases lt_or_gt_of_ne (he.ne hij) with lt|gt
    · exact (min_le_left _ _).trans ((hstep i).symm.le.trans
        ((mono (Nat.succ_le_of_lt lt)).trans (le_max_right _ _)))
    · exact (min_le_right _ _).trans ((hstep j).symm.le.trans
        ((mono (Nat.succ_le_of_lt gt)).trans (le_max_left _ _)))
  · ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨hzero.symm.le.trans ((mono (Nat.zero_le _)).trans hi.1),
        hi.2.trans_le ((hstep i).symm.le.trans (hb _))⟩
    · rintro ⟨hxy,hy⟩
      have hev : Tendsto (fun D : Finset K => ∑ i ∈ D, w i) atTop (𝓝 W) := h
      obtain ⟨D,hD⟩ := (hev.eventually (lt_mem_nhds (show y-x < W by linarith))).exists
      have hfin : D ⊆ F (D.sup e + 1) := fun i hi =>
        (hm i _).mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
      have hex : ∃ n, y < R n := by
        refine ⟨D.sup e + 1,?_⟩
        exact sub_lt_iff_lt_add'.mp (hD.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hfin
          (fun i _ _ => hw i)))
      have hs := Nat.find_spec hex
      cases heq : Nat.find hex with
      | zero =>
        rw [heq,hzero] at hs
        exact absurd hs (not_lt.mpr hxy)
      | succ m =>
        have hr : R m ≤ y := le_of_not_gt (Nat.find_min hex (m:=m) (by omega))
        rw [heq] at hs
        obtain ⟨i,hi⟩ := jump m (hr.trans_lt hs)
        refine ⟨i,?_,?_⟩
        · simpa only [hi] using hr
        · rw [←hstep,hi]
          exact hs

end PrivateSampling
end
end

/-! ## OpPrivate -/
section
/-!
A simulator first samples the public transcript, then supplies a private
record. The full error tests every measurable subset of tape space in
every output/transcript cell. Discarding the record costs no accuracy.
For the reverse implication the elementary bound by the whole ℓ¹ norm
suffices, since exactness and vanishing error are the two properties used.
-/
noncomputable section
namespace PrivateSampling
open MeasureTheory Finset

variable {X Y Z K Ω Ξ : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K]
  [MeasurableSpace Ω] [MeasurableSpace Ξ] {G : X → Y → Z → ℝ}

namespace Protocol
variable (P : Protocol X Y Z K)

def ViewError (G : X → Y → Z → ℝ) (ε : ℝ) (x : X) (y : Y)
    (U : Z → List K → ℝ) (R : List K → Z → Z → ProbabilityMeasure Ω)
    (L : List K → Z → ProbabilityMeasure Ω) : Prop :=
  ∀ F n (E : List K → Z → Z → Set Ω), (∀ t z j, MeasurableSet (E t z j)) →
    |∑ t ∈ P.cut F n [], ∑ z, ∑ j,
      (P.joint x y t z j * (R t z j).toMeasure.real (E t z j) -
       (if z = j then G x y z * U z t else 0) * (L t z).toMeasure.real (E t z j))| ≤ ε

variable {P} {x : X} {y : Y} {ε : ℝ} {U : Z → List K → ℝ}
  {R : List K → Z → Z → ProbabilityMeasure Ω}
  {L : List K → Z → ProbabilityMeasure Ω}

theorem ViewError.project (h : P.ViewError G ε x y U R L) : P.Error G ε x y U := by
  intro F n
  let D (t : List K) (z j : Z) := P.joint x y t z j - (if z = j then G x y z * U z t else 0)
  let A (t : List K) (z j : Z) := if 0 ≤ D t z j then Set.univ else (∅ : Set Ω)
  let B (t : List K) (z j : Z) := if 0 ≤ D t z j then (∅ : Set Ω) else Set.univ
  have ha := (abs_le.mp (h F n A (by
    intro t z j; unfold A; split <;> simp))).2
  have hb := (abs_le.mp (h F n B (by
    intro t z j; unfold B; split <;> simp))).1
  rw [show 2 * ε = ε - -ε by ring]
  refine le_trans ?_ (sub_le_sub ha hb)
  rw [←sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [←sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [←sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hd : 0 ≤ D t z j
  · simp only [A,B,ite_eq_left hd,probReal_univ,measureReal_empty,mul_one,mul_zero,
      sub_zero]
    exact le_of_eq (abs_of_nonneg hd)
  · simp only [A,B,ite_eq_right hd,probReal_univ,measureReal_empty,mul_one,mul_zero,
      sub_zero,zero_sub]
    exact le_of_eq (abs_of_nonpos (le_of_not_ge hd))

theorem Error.extend (h : P.Error G ε x y U) (L : List K → Z → ProbabilityMeasure Ω)
    (R : List K → Z → Z → ProbabilityMeasure Ω) (hs : ∀ t z, R t z z = L t z) :
    P.ViewError G (2 * ε) x y U R L := by
  intro F n E _
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h F n))
  refine sum_le_sum fun t _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  have he : (if z = j then G x y z * U z t else 0) * (L t z).toMeasure.real (E t z j) =
      (if z = j then G x y z * U z t else 0) * (R t z j).toMeasure.real (E t z j) := by
    by_cases ha : z = j
    · subst j; rw [hs]
    · simp [ha]
  rw [he,←sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one

end Protocol

namespace TapeProtocol
variable [Countable K] (T : TapeProtocol X Y Z K Ω Ξ) (z₀ : Z)

def Secure (G : X → Y → Z → ℝ) (ε : ℝ) : Prop :=
  ∃ (U : X → Z → List K → ℝ) (V : Y → Z → List K → ℝ)
    (L : X → List K → Z → ProbabilityMeasure Ω) (R : Y → List K → Z → ProbabilityMeasure Ξ),
    (∀ x z, (T.behavior z₀).Law (U x z)) ∧ (∀ y z, (T.behavior z₀).Law (V y z)) ∧
    (∀ x y, (T.behavior z₀).ViewError G ε x y (U x)
      (fun t z _ => T.A.conditional t x z) (L x)) ∧
    (∀ x y, (T.behavior z₀).ViewError G ε x y (V y)
      (fun t _ j => T.B.conditional t y j) (R y))

theorem project {ε : ℝ} (h : T.Secure z₀ G ε) : (T.behavior z₀).Simulates G ε := by
  obtain ⟨U,V,_,_,hu,hv,hA,hB⟩ := h
  exact ⟨U,V,hu,hv,fun x y => (hA x y).project,fun x y => (hB x y).project⟩

theorem extend {ε : ℝ} (h : (T.behavior z₀).Simulates G ε) : T.Secure z₀ G (2 * ε) := by
  obtain ⟨U,V,hu,hv,hA,hB⟩ := h
  exact ⟨U,V,fun x t => T.A.conditional t x,fun y t => T.B.conditional t y,hu,hv,
    fun x y => (hA x y).extend _ _ (fun _ _ => rfl),
    fun x y => (hB x y).extend _ _ (fun _ _ => rfl)⟩

theorem secure_zero : T.Secure z₀ G 0 ↔ (T.behavior z₀).Simulates G 0 :=
  ⟨T.project z₀,fun h => by simpa using T.extend z₀ h⟩

end TapeProtocol

def TapeAchieves (G : X → Y → Z → ℝ) (ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Countable K) (_ : DecidableEq K) (Ω Ξ : Type)
    (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ) (T : TapeProtocol X Y Z K Ω Ξ) (z₀ : Z),
      (T.behavior z₀).Terminates ∧ T.Secure z₀ G ε

def TapePerfect (G : X → Y → Z → ℝ) := TapeAchieves G 0
def TapeStatistical (G : X → Y → Z → ℝ) := ∀ ε : ℝ, 0 < ε → TapeAchieves G ε

theorem TapeAchieves.project {ε : ℝ} (h : TapeAchieves G ε) : Achieves G ε := by
  obtain ⟨K,hk,hd,_,_,_,_,T,z₀,ht,hs⟩ := h
  exact ⟨K,hk,hd,T.behavior z₀,ht,T.project z₀ hs⟩

theorem TapeStatistical.project (h : TapeStatistical G) : Statistical G :=
  fun ε hε => (h ε hε).project

end PrivateSampling
end
end

/-! ## OpUniform -/
section
/-! Realize the likelihood formulation, including local random outputs,
using two independent private uniforms. No restriction on transcript depth. -/
noncomputable section
namespace PrivateSampling
open MeasureTheory Set

variable {X Y Z K : Type} [Countable K] [Fintype Z]

theorem uniform_tape (a : List K → X → ℝ) (o : List K → X → Z → ℝ)
    (ha : ∀ x, a [] x = 1) (hn : ∀ t x, 0 ≤ a t x)
    (ho : ∀ t x, IsProb (o t x)) (send : List K → Prop) :
    ∃ T : Tape ℝ X Z K, T.mass = a ∧
      (∀ t x z, T.μ.real (T.finish t x z) = a t x * o t x z) ∧
      (∀ t, send t → (∀ x, HasSum (fun k => a (k::t) x) (a t x)) → T.split t) ∧
      ∀ t, ¬ send t → (∀ k, a (k::t) = a t) → T.fixed t := by
  classical
  let L : List K → X → ℝ := fun t x =>
    List.rec (motive:=fun _ : List K => ℝ) 0
      (fun k v r => if hs : send v ∧ HasSum (fun j => a (j::v) x) (a v x) then
        (partition_intervals r _ (fun j => hn (j::v) x) hs.2).choose k else r) t
  let A (t : List K) (x : X) := cell (L t x) (a t x)
  have hout (t : List K) (x : X) :
      HasSum (fun z => a t x * o t x z) (a t x) := by
    simpa only [← Finset.mul_sum,(ho t x).total,mul_one] using
      hasSum_fintype (fun z => a t x * o t x z)
  have hfin (t : List K) (x : X) :=
    partition_intervals (L t x) _ (fun z => mul_nonneg (hn t x) ((ho t x).nn z)) (hout t x)
  let T : Tape ℝ X Z K := {
    μ := volume
    base := cell 0 1
    root := by simp [cell,Real.volume_Ico]
    seen := A
    start := fun x => by simp [A,L,ha]
    measurable := fun _ _ => measurableSet_Ico
    finite := fun _ _ => by rw [show A _ _ = Ico _ _ from rfl,Real.volume_Ico]; finiteness
    finish := fun t x z => cell ((hfin t x).choose z) (a t x * o t x z)
    output := fun t x => (hfin t x).choose_spec }
  refine ⟨T,funext fun t => funext fun x => cell_volume _ _ (hn t x),
    fun t x z => cell_volume _ _ (mul_nonneg (hn t x) ((ho t x).nn z)),?_,?_⟩
  · intro t ht hsum x
    have hf := partition_intervals (L t x) _ (fun j => hn (j::t) x) (hsum x)
    have hl (k : K) : L (k::t) x = hf.choose k := by
      change (if hs : send t ∧ HasSum (fun j => a (j::t) x) (a t x) then
        (partition_intervals (L t x) _ (fun j => hn (j::t) x) hs.2).choose k else L t x) = _
      rw [dite_eq_left ⟨ht,hsum x⟩]
    change Pieces (A t x) (fun k => cell (L (k::t) x) (a (k::t) x))
    simp only [hl]
    exact hf.choose_spec
  · intro t ht hb k
    funext x
    have hl : L (k::t) x = L t x := by
      change (if hs : send t ∧ HasSum (fun j => a (j::t) x) (a t x) then
        (partition_intervals (L t x) _ (fun j => hn (j::t) x) hs.2).choose k else L t x) = _
      exact dite_eq_right (fun h => ht h.1)
    change A (k::t) x = A t x
    simp only [A,hl,hb k]

namespace Protocol
variable [DecidableEq Z] (P : Protocol X Y Z K) (z₀ : Z)

theorem uniform :
    ∃ T : TapeProtocol X Y Z K ℝ ℝ, (T.behavior z₀).stop = P.stop ∧
      (T.behavior z₀).reach = P.reach ∧ (T.behavior z₀).joint = P.joint := by
  let left (t : List K) :=
    (∀ x, HasSum (fun k => P.a (k::t) x) (P.a t x)) ∧ ∀ k, P.b (k::t) = P.b t
  obtain ⟨A,ha,hoa,hsa,hfa⟩ := uniform_tape P.a P.oa P.rootA P.nnA P.outA left
  obtain ⟨B,hb,hob,hsb,hfb⟩ := uniform_tape P.b P.ob P.rootB P.nnB P.outB (fun t => ¬ left t)
  let T : TapeProtocol X Y Z K ℝ ℝ := {
    A := A
    B := B
    stop := P.stop
    action := by
      intro t h
      by_cases hl : left t
      · exact Or.inl ⟨hsa t hl hl.1,hfb t (not_not.mpr hl) hl.2⟩
      · have hr := (P.step t h).resolve_left hl
        exact Or.inr ⟨hsb t hl hr.1,hfa t hl hr.2⟩ }
  refine ⟨T,rfl,?_,?_⟩
  · funext t x y
    simp only [T,TapeProtocol.behavior,reach,ha,hb]
  · funext x y t z j
    rw [T.joint]
    simp only [T,hoa,hob,joint,reach]
    ring

end Protocol
end PrivateSampling
end
end

/-! ## OpTapeTransfer -/
section
/-! Equivalence of perfect and asymptotic security for countable local
protocols and deterministic strategies on independent private tapes. -/
noncomputable section
namespace PrivateSampling

variable {X Y Z K : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K]
    {G : X → Y → Z → ℝ}

namespace Protocol

omit [DecidableEq Z] in
theorem cut_eq {P Q : Protocol X Y Z K} (h : P.stop = Q.stop) : P.cut = Q.cut := by
  funext F n t
  induction n generalizing t with
  | zero => simp only [cut,h]
  | succ n ih => simp only [cut,h,ih]

theorem to_tape [Countable K] (P : Protocol X Y Z K) (z₀ : Z) {ε : ℝ}
    (ht : P.Terminates) (hs : P.Simulates G ε) :
    ∃ T : TapeProtocol X Y Z K ℝ ℝ, (T.behavior z₀).stop = P.stop ∧
      (T.behavior z₀).reach = P.reach ∧ (T.behavior z₀).joint = P.joint ∧
      (T.behavior z₀).Terminates ∧ T.Secure z₀ G (2 * ε) := by
  obtain ⟨T,ha,hb,hc⟩ := P.uniform z₀
  have hd := cut_eq ha
  refine ⟨T,ha,hb,hc,?_,T.extend z₀ ?_⟩
  · simpa only [Terminates,hd,hb] using ht
  · simpa only [Simulates,Law,Error,hd,hc] using hs

end Protocol

variable [Nonempty Z]

theorem Achieves.tapes {ε : ℝ} (h : Achieves G ε) : TapeAchieves G (2 * ε) := by
  obtain ⟨K,hk,hd,P,ht,hs⟩ := h
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨T,_,_,_,ha,hb⟩ := P.to_tape z₀ ht hs
  exact ⟨K,hk,hd,ℝ,ℝ,inferInstance,inferInstance,T,z₀,ha,hb⟩

theorem tape_perfect_iff : TapePerfect G ↔ Perfect G :=
  ⟨fun h => TapeAchieves.project h,fun h => by simpa [TapePerfect] using Achieves.tapes h⟩

theorem tape_statistical_iff : TapeStatistical G ↔ Statistical G := by
  refine ⟨TapeStatistical.project,fun h ε hε => ?_⟩
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
    (h (ε/2) (half_pos hε)).tapes

end PrivateSampling
end
end

/-! ## OpTotalVariation -/
section
/-! Sharp transfer for the full private record. A normalized signed
difference has mass zero, so testing an event costs at most half its ℓ¹ norm. -/
noncomputable section
namespace PrivateSampling
open Finset Filter MeasureTheory
open scoped Topology

variable {X Y Z K Ω Ξ : Type} [Fintype Z] [DecidableEq K]

namespace Protocol
variable (P : Protocol X Y Z K)

theorem event_bound (D : List K → Z → Z → ℝ) (r : List K → Z → Z → ℝ)
    (hr : ∀ t z j, 0 ≤ r t z j ∧ r t z j ≤ 1) {ε : ℝ}
    (hs : HasSum (P.onLeaves (fun t => ∑ z, ∑ j, D t z j)) 0)
    (he : ∀ F n, ∑ t ∈ P.cut F n [], ∑ z, ∑ j, |D t z j| ≤ 2 * ε)
    (F : Finset K) (n : ℕ) :
    |∑ t ∈ P.cut F n [], ∑ z, ∑ j, D t z j * r t z j| ≤ ε := by
  classical
  let S := P.cut F n []
  let f (t : List K) := ∑ z, ∑ j, D t z j * r t z j
  let d (t : List K) := ∑ z, ∑ j, D t z j
  let M (t : List K) := ∑ z, ∑ j, |D t z j|
  have hl : Tendsto (fun A : Finset (List K) => ∑ t ∈ A, P.onLeaves d t)
      atTop (𝓝 0) := hs
  have hp (t : List K) : |2 * (if t ∈ S then f t else 0) - P.onLeaves d t| ≤
      P.onLeaves M t := by
    by_cases hv : P.valid t
    · simp only [onLeaves,ite_eq_left hv]
      by_cases hm : t ∈ S
      · simp only [ite_eq_left hm,f,d,M,mul_sum]
        rw [←sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        rw [←sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [show 2 * (D t z j * r t z j) - D t z j = D t z j * (2*r t z j - 1) by ring,
          abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
          ⟨by linarith only [(hr t z j).1],by linarith only [(hr t z j).2]⟩)
      · rw [ite_eq_right hm,mul_zero,zero_sub,abs_neg]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _)
    · have hm : t ∉ S := fun h => hv ⟨F,n,h⟩
      simp [hm,onLeaves,hv]
  have hlim := (tendsto_const_nhds (x:=2 * ∑ t ∈ S, f t)).sub hl
  have hh : |2 * (∑ t ∈ S, f t) - 0| ≤ 2 * ε := by
    apply le_of_tendsto hlim.abs
    filter_upwards [eventually_ge_atTop S] with A ha
    have hh : (∑ t ∈ A, if t ∈ S then f t else 0) = ∑ t ∈ S, f t := by
      rw [sum_ite_mem,inter_eq_right.mpr ha]
    rw [←hh,mul_sum,←sum_sub_distrib]
    obtain ⟨F',n',hc⟩ := P.covered (f:=M)
      (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) A
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => hp t).trans
      (hc.trans (he F' n')))
  rw [sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num : (0:ℝ) < 2)

variable [DecidableEq Z] {G : X → Y → Z → ℝ}
  {x : X} {y : Y} {U : Z → List K → ℝ}

theorem difference_zero (ht : P.Terminates) (hu : ∀ z, P.Law (U z)) (hg : IsProb (G x y)) :
    HasSum (P.onLeaves (fun t => ∑ z, ∑ j, (P.joint x y t z j -
      (if z = j then G x y z * U z t else 0)))) 0 := by
  have hreal := (P.law_iff (fun t => P.reach_nn t x y)).mp
    ⟨fun t => P.reach_nn t x y,fun F n => P.root_bound F n x y,by
      intro δ hδ
      obtain ⟨F,n,h⟩ := ht δ hδ
      exact ⟨F,n,h x y⟩⟩
  have hideal : HasSum (fun t => ∑ z, G x y z * P.onLeaves (U z) t) 1 := by
    have hz (z : Z) : HasSum (fun t => G x y z * P.onLeaves (U z) t) (G x y z) := by
      simpa only [mul_one] using (((P.law_iff (hu z).1).mp (hu z)).mul_left (G x y z))
    simpa only [hg.total] using hasSum_sum (s:=univ) (fun z _ => hz z)
  have h := hreal.sub hideal
  rw [sub_self] at h
  convert h using 1
  funext t
  by_cases hv : P.valid t
  · simp only [onLeaves,ite_eq_left hv,sum_sub_distrib,P.report_eq,report,←mul_sum,
      (P.outA _ _).total,mul_one,sum_ite_eq,mem_univ,ite_true]
  · simp [onLeaves,hv]

variable [MeasurableSpace Ω] {P} {ε : ℝ}

theorem Error.extend_sharp (h : P.Error G ε x y U)
    (ht : P.Terminates) (hu : ∀ z, P.Law (U z)) (hg : IsProb (G x y))
    (L : List K → Z → ProbabilityMeasure Ω) (R : List K → Z → Z → ProbabilityMeasure Ω)
    (hs : ∀ t z, R t z z = L t z) : P.ViewError G ε x y U R L := by
  intro F n E _
  have he (t : List K) (z j : Z) :
      (if z = j then G x y z * U z t else 0) * (L t z).toMeasure.real (E t z j) =
      (if z = j then G x y z * U z t else 0) * (R t z j).toMeasure.real (E t z j) := by
    by_cases ha : z = j
    · subst j; rw [hs]
    · simp [ha]
  simp only [he,←sub_mul]
  exact P.event_bound _ (fun t z j => (R t z j).toMeasure.real (E t z j))
    (fun _ _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (P.difference_zero ht hu hg) h F n

end Protocol

variable [DecidableEq Z] [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable K]
  {G : X → Y → Z → ℝ}

theorem TapeProtocol.secure_iff (T : TapeProtocol X Y Z K Ω Ξ) (z₀ : Z)
    (ht : (T.behavior z₀).Terminates) (hg : ∀ x y, IsProb (G x y)) (ε : ℝ) :
    T.Secure z₀ G ε ↔ (T.behavior z₀).Simulates G ε := by
  refine ⟨T.project z₀,?_⟩
  rintro ⟨U,V,hu,hv,hA,hB⟩
  exact ⟨U,V,fun x t => T.A.conditional t x,fun y t => T.B.conditional t y,hu,hv,
    fun x y => (hA x y).extend_sharp ht (hu x) (hg x y) _ _ (fun _ _ => rfl),
    fun x y => (hB x y).extend_sharp ht (hv y) (hg x y) _ _ (fun _ _ => rfl)⟩

end PrivateSampling
end
end

/-! ## OperationalTape -/
section
/-! Quantitative equivalence for the actual product-tape model. -/
noncomputable section
namespace PrivateSampling

variable {X Y Z K : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K]
  {G : X → Y → Z → ℝ} {ε : ℝ}

namespace Protocol

theorem to_tape_sharp [Countable K] (P : Protocol X Y Z K) (z₀ : Z)
    (ht : P.Terminates) (hs : P.Simulates G ε) (hg : ∀ x y, IsProb (G x y)) :
    ∃ T : TapeProtocol X Y Z K ℝ ℝ, (T.behavior z₀).stop = P.stop ∧
      (T.behavior z₀).reach = P.reach ∧ (T.behavior z₀).joint = P.joint ∧
      (T.behavior z₀).Terminates ∧ T.Secure z₀ G ε := by
  obtain ⟨T,ha,hb,hc⟩ := P.uniform z₀
  have hd := cut_eq ha
  have hT : (T.behavior z₀).Terminates := by simpa only [Terminates,hd,hb] using ht
  refine ⟨T,ha,hb,hc,hT,(T.secure_iff z₀ hT hg ε).mpr ?_⟩
  simpa only [Simulates,Law,Error,hd,hc] using hs

theorem bounded_tape [Countable K] (P : Protocol X Y Z K) (z₀ : Z)
    {n : ℕ} (ht : P.Bounded n) (hs : P.Simulates G ε) (hg : ∀ x y, IsProb (G x y)) :
    ∃ T : TapeProtocol X Y Z K ℝ ℝ, (T.behavior z₀).Bounded n ∧ T.Secure z₀ G ε := by
  obtain ⟨T,ha,hb,_,_,hs'⟩ := P.to_tape_sharp z₀ ht.terminates hs hg
  exact ⟨T,by simpa only [Bounded,cut_eq ha,hb] using ht,hs'⟩

theorem coded_tape [Fintype K] [Fintype X] [Fintype Y] (P : Protocol X Y Z K) (z₀ : Z)
    (ht : P.Terminates) (hs : P.Simulates G ε) (hg : ∀ x y, IsProb (G x y))
    {d : List K → ℕ} {b : ℝ} (hd : P.Codes d) (hr : P.Tail) (hb : P.Expected d b) :
    ∃ T : TapeProtocol X Y Z K ℝ ℝ,
      (∀ x y, T.tapes.real (T.terminated z₀ x y) = 1) ∧ T.Secure z₀ G ε ∧
      (T.behavior z₀).Codes d ∧ (T.behavior z₀).Tail ∧ (T.behavior z₀).Expected d b := by
  obtain ⟨T,hstop,hreach,_,ht',hs'⟩ := P.to_tape_sharp z₀ ht hs hg
  refine ⟨T,(T.almost_sure_iff z₀).mp ht',hs',?_,?_,?_⟩
  · simpa only [Codes,hstop,hreach] using hd
  · simpa only [Tail,cut_eq hstop,hreach] using hr
  · simpa only [Expected,cut_eq hstop,hreach] using hb

end Protocol

theorem tape_achieves_iff [Nonempty Z] (hg : ∀ x y, IsProb (G x y)) :
    TapeAchieves G ε ↔ Achieves G ε := by
  refine ⟨TapeAchieves.project,?_⟩
  rintro ⟨K,hk,hd,P,ht,hs⟩
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨T,_,_,_,ht',hs'⟩ := P.to_tape_sharp z₀ ht hs hg
  exact ⟨K,hk,hd,ℝ,ℝ,inferInstance,inferInstance,T,z₀,ht',hs'⟩

end PrivateSampling
end
end

/-! ## GapDistance -/
section
/-! A protocol with no messages gives an attainable error on every valid
target. Thus the infimum over attainable tolerances detects statistical
feasibility including the case of an unattained infimum. -/
namespace PrivateSampling.Gap
open Finset
noncomputable section

variable {X Y Z : Type} [Fintype Z] [DecidableEq Z] {G : X → Y → Z → ℝ}

def silent (z₀ : Z) : Protocol X Y Z Unit where
  stop _ := true
  a _ _ := 1
  b _ _ := 1
  rootA _ := rfl
  rootB _ := rfl
  nnA _ _ := zero_le_one
  nnB _ _ := zero_le_one
  step := by simp
  oa _ _ z := if z₀ = z then 1 else 0
  ob _ _ z := if z₀ = z then 1 else 0
  outA _ _ := ⟨fun z => by split <;> simp, by simp⟩
  outB _ _ := ⟨fun z => by split <;> simp, by simp⟩

theorem attainable [Nonempty Z] (hg : ∀ x y, IsProb (G x y)) : Achieves G 1 := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let P : Protocol X Y Z Unit := silent z₀
  let U := fun (_ : Z) (_ : List Unit) => (1:ℝ)
  have hcut (F : Finset Unit) (n : ℕ) : P.cut F n [] = {[]} := P.cut_stop _ _ rfl
  have ht : P.Terminates := by
    intro δ hd
    refine ⟨∅,0,fun x y => ?_⟩
    rw [hcut,sum_singleton,Protocol.reach,P.rootA,P.rootB,one_mul]
    linarith
  have hu (z : Z) : P.Law (U z) := by
    refine ⟨fun _ => zero_le_one,fun F n => ?_,fun δ hd => ⟨∅,0,?_⟩⟩
    · rw [hcut,sum_singleton]
    · rw [hcut,sum_singleton];exact sub_le_self _ hd.le
  have he (x : X) (y : Y) : P.Error G 1 x y U := by
    intro F n
    rw [hcut,sum_singleton]
    calc
      _ ≤ ∑ z, ∑ j, (P.joint x y [] z j + (if z=j then G x y z else 0)) := by
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro j _
        have hj : 0 ≤ P.joint x y [] z j :=
          mul_nonneg (mul_nonneg (P.reach_nn _ _ _) ((P.outA [] x).nn z)) ((P.outB [] y).nn j)
        have hz : (0:ℝ) ≤ if z=j then G x y z else 0 := by
          split
          · exact (hg x y).nn z
          · exact le_rfl
        simpa only [U,mul_one,abs_of_nonneg hj,abs_of_nonneg hz] using
          abs_sub (P.joint x y [] z j) (if z=j then G x y z else 0)
      _ = 2*1 := by
        simp only [sum_add_distrib,P.report_eq,sum_ite_eq,mem_univ,ite_true,
          Protocol.report,← Finset.mul_sum,(P.outA [] x).total,(hg x y).total,
          Protocol.reach,P.rootA,P.rootB]
        norm_num
  exact ⟨Unit,inferInstance,inferInstance,P,ht,fun _ => U,fun _ => U,fun _ => hu,fun _ => hu,he,he⟩

theorem distance_positive_iff [Nonempty Z] (hg : ∀ x y, IsProb (G x y)) :
    ¬Statistical G ↔ 0 < distance G := by
  refine ⟨fun hn => (bracket (attainable hg) zero_le_one hn).1,?_⟩
  intro hp hs
  have hh := hs (distance G/2) (half_pos hp)
  have h : distance G ≤ distance G/2 :=
    csInf_le (s:={e : ℝ | 0 ≤ e ∧ Achieves G e}) ⟨0,fun _ h => h.1⟩
      ⟨(half_pos hp).le,hh⟩
  linarith

theorem distance_zero_iff [Nonempty Z] (hg : ∀ x y, IsProb (G x y)) :
    Statistical G ↔ distance G = 0 := by
  have hn : 0 ≤ distance G := le_csInf
    (s:={e : ℝ | 0 ≤ e ∧ Achieves G e}) ⟨1,zero_le_one,attainable hg⟩ (fun _ h => h.1)
  exact (not_not.symm.trans ((not_congr (distance_positive_iff hg)).trans
    (not_lt.trans ⟨fun h => le_antisymm h hn,fun h => h.le⟩)))

end
end PrivateSampling.Gap
end

/-! ## GapTape -/
section
/-! The infimum in the gap obstruction can be taken over private-tape
protocols and the full simulated views at every admissible error. -/
namespace PrivateSampling.Gap
noncomputable section

variable {X Y Z : Type} [Fintype Z] [DecidableEq Z]

def tapeDistance (G : X → Y → Z → ℝ) :=
  sInf {ε : ℝ | 0 ≤ ε ∧ TapeAchieves G ε}

theorem tape_distance_eq [Nonempty Z] {G : X → Y → Z → ℝ} (hg : ∀ x y, IsProb (G x y)) :
    tapeDistance G = distance G := by
  unfold tapeDistance distance
  apply congrArg sInf
  ext ε
  exact and_congr_right (fun _ => tape_achieves_iff hg)

theorem tape_attainable [Nonempty Z] {G : X → Y → Z → ℝ}
    (hg : ∀ x y, IsProb (G x y)) :
    {ε : ℝ | 0 ≤ ε ∧ TapeAchieves G ε}.Nonempty :=
  ⟨1,zero_le_one,(tape_achieves_iff hg).mpr (attainable hg)⟩

theorem tape_distance_positive [Nonempty Z] {G : X → Y → Z → ℝ}
    (hg : ∀ x y, IsProb (G x y)) : ¬Statistical G ↔ 0 < tapeDistance G := by
  rw [tape_distance_eq hg]
  exact distance_positive_iff hg

theorem tape_gap_iff [Nonempty Z] {G : X → Y → Z → ℝ}
    (hg : ∀ x y, IsProb (G x y)) : ¬TapeStatistical G ↔ 0 < tapeDistance G :=
  (not_congr tape_statistical_iff).trans (tape_distance_positive hg)

theorem tape_zero_iff [Nonempty Z] {G : X → Y → Z → ℝ}
    (hg : ∀ x y, IsProb (G x y)) : TapeStatistical G ↔ tapeDistance G = 0 := by
  rw [tape_statistical_iff,tape_distance_eq hg]
  exact distance_zero_iff hg

end
end PrivateSampling.Gap

namespace PrivateSampling.Reduction
open PrivateSampling.Graph Gap
noncomputable section

def NoTapeGap (T : Family) : Prop :=
  ∀ (m : ℕ) (e : Fin m ≃ Idx size × Vertex × Out) (r : (Fin m → RatCode) → RatCode),
    Computable r → ¬∀ p : Fin m → RatCode, ∀ π, simplex π →
      readTable e p = affineTable T π →
      0 < (readQ (r p) : ℝ) ∧
        (0 < tapeDistance (asReal (readTable e p)) →
         (readQ (r p) : ℝ) ≤ tapeDistance (asReal (readTable e p)))

set_option linter.concreteInstances false
variable [Speed]

theorem NoGap.tapes {A : Machine} {T : Family} (h : NoGap T) (ht : Represents A T) :
    NoTapeGap T := by
  intro m e r hr hp
  apply h m e r hr
  intro p π hπ he
  have hG : ∀ x y, IsProb (asReal (readTable e p) x y) := by
    rw [he]
    obtain ⟨hs,hl,_⟩ := (ht _ hπ).1
    exact fun x y => ⟨fun z => le_trans (by linarith [floor_pos]) (hl x y z),hs x y⟩
  have := hp p π hπ he
  have hne : Nonempty Out := Fintype.card_pos_iff.mp (by rw [output_card]; decide)
  rwa [tape_distance_eq hG] at this

theorem Machine.no_tape_gap (A : Machine) (ha : Hard A) :
    ∃ T : Family, (∀ j, Regular (asReal (T j))) ∧ Represents A T ∧
      Nonseparable T ∧ HardMixture T ∧ NoGap T ∧ NoTapeGap T := by
  obtain ⟨T,hr,h,hs,hm,hg⟩ := A.no_gap ha
  exact ⟨T,hr,h,hs,hm,hg,hg.tapes h⟩

end
end PrivateSampling.Reduction
end

/-! ## Rates -/
section
/-! A finite-depth guarantee at every cutoff, with binary message
widths, product private tapes, and total variation of the full views. -/
noncomputable section
namespace PrivateSampling.Protocol
open Finset

variable {X Y Z K : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K]
  [Fintype K] [Nonempty X] [Nonempty Y] {G : X → Y → Z → ℝ}
  (P : Protocol X Y Z K)

theorem clip_secure (hs : P.Simulates G 0) (ht : P.Tail)
    (hg : ∀ x y, IsProb (G x y)) (n : ℕ) :
    (P.clip n).Simulates G (4 * (3/4:ℝ)^n) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hd : ((P.clip n).cut univ n []).Nonempty := by
    by_contra! hh
    have hsum := (P.clip n).sum_root (P.clip_stop n) x y
    simp [hh] at hsum
  obtain ⟨τ,hτ⟩ := hd
  obtain ⟨U,V,hu,hv,hA,hB⟩ := hs
  exact ⟨fun x z => P.pad n τ (U x z),fun y z => P.pad n τ (V y z),
    fun x z => P.pad_law (hu x z) hτ,fun y z => P.pad_law (hv y z) hτ,
    fun x y => P.pad_error (hA x y) (hu x) (hg x y) hτ (ht x y n),
    fun x y => P.pad_error (hB x y) (hv y) (hg x y) hτ (ht x y n)⟩

omit [DecidableEq Z] [Fintype K] [Nonempty X] [Nonempty Y] [DecidableEq K] in
theorem clip_codes {d : List K → ℕ} (hc : P.Codes d) (n : ℕ) :
    (P.clip n).Codes d := by
  intro t h
  have : P.stop t = false := by
    simp only [clip] at h
    split at h <;> simp_all
  exact hc t this

theorem clip_tape (z₀ : Z) {d : List K → ℕ} (hc : P.Codes d)
    (hs : P.Simulates G 0) (ht : P.Tail) (hg : ∀ x y, IsProb (G x y)) (n : ℕ) :
    ∃ T : TapeProtocol X Y Z K ℝ ℝ,
      (T.behavior z₀).Bounded n ∧ T.Secure z₀ G (4 * (3/4:ℝ)^n) ∧
      (T.behavior z₀).Codes d ∧ ∀ t ∈ (T.behavior z₀).cut univ n [], bitCount d t ≤ 4*n := by
  have hb := (P.clip n).bounded_of_stop (P.clip_stop n)
  obtain ⟨T,ha,hr,_,_,hs'⟩ :=
    (P.clip n).to_tape_sharp z₀ hb.terminates (P.clip_secure hs ht hg n) hg
  have hd : (T.behavior z₀).Codes d := by
    simpa only [Codes,ha,hr] using P.clip_codes hc n
  refine ⟨T,?_,hs',hd,fun t h => ?_⟩
  · simpa only [Bounded,cut_eq ha,hr] using hb
  · simpa [bitCount] using (T.behavior z₀).bitCount_bound hd univ n [] t h

end PrivateSampling.Protocol
end
end

/-! ## Publication -/
section
/-! The statement in the full private-tape model, with the same family
for the oracle obstruction, the distance, and both duration estimates. -/
noncomputable section
namespace PrivateSampling.Reduction
open Gap
set_option linter.concreteInstances false

abbrev RealTapes := TapeProtocol (Idx size) Vertex Out Alphabet ℝ ℝ

def TapeCost (F : Table ℝ) (B : ℝ) : Prop :=
  Coded F B ∧ ∀ z : Out, ∃ d : List Alphabet → ℕ,
    (∃ T : RealTapes, (∀ x y, T.tapes.real (T.terminated z x y) = 1) ∧
      T.Secure z F 0 ∧ (T.behavior z).Codes d ∧ (T.behavior z).Tail ∧
      (T.behavior z).Expected d B) ∧
    ∀ n : ℕ, ∃ T : RealTapes, (T.behavior z).Bounded n ∧
      T.Secure z F (4 * (3/4:ℝ)^n) ∧ (T.behavior z).Codes d ∧
      ∀ t ∈ (T.behavior z).cut Finset.univ n [], bitCount d t ≤ 4*n

theorem Coded.full {F : Table ℝ} {B : ℝ} (h : Coded F B) (hg : ∀ x y, IsProb (F x y)) :
    TapeCost F B := by
  have : Nonempty (Idx size) := Fintype.card_pos_iff.mp (by rw [input_card]; decide)
  refine ⟨h,fun z => ?_⟩
  obtain ⟨P,d,ht,hs,_,hd,hb,hc⟩ := h
  exact ⟨d,P.coded_tape z ht hs hg hd hb hc,P.clip_tape z hd hs hb hg⟩

def TapeDepth [Speed] (F : Table ℝ) (η : ℝ) :=
  ∀ {K Ω Ξ : Type} [Countable K] [DecidableEq K] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : TapeProtocol (Idx size) Vertex Out K Ω Ξ) (z : Out) (n : ℕ)
    (ε : ℝ), (P.behavior z).Bounded n → P.Secure z F ε →
    (Speed.c:ℝ) * η / (6*(1+2/(floorMass/4))) * ((2+8/((Speed.c:ℝ)*η))⁻¹)^(n+1) ≤ ε

def FullResult [Speed] (A : Machine) (B : ℝ) : Prop :=
  Fintype.card (Idx size) = 169 ∧ Fintype.card Vertex = 22 ∧ Fintype.card Out = 1353 ∧
  ∃ (T : Family) (η : ℝ), 0 < η ∧ LinearIndependent ℝ (fun j => asReal (T j)) ∧
    (∀ j, Regular (asReal (T j))) ∧ Nonseparable T ∧ HardMixture T ∧ NoTapeGap T ∧
    ∀ p, simplex p →
      let F := asReal (affineTable T p)
      Regular F ∧ (TapePerfect F ↔ A.Safe (start p)) ∧
      (tapeDistance F = 0 ↔ A.Safe (start p)) ∧
      (0 < tapeDistance F ↔ ¬A.Safe (start p)) ∧
      TapeDepth F η ∧ (TapePerfect F → TapeCost F B)

theorem Result.full [Speed] {A : Machine} {B : ℝ} (h : Result A B) : FullResult A B := by
  have : Nonempty Out := Fintype.card_pos_iff.mp (by rw [output_card]; decide)
  obtain ⟨T,η,he,hl,hr,hT,hn,hm,hg,hb⟩ := h
  refine ⟨input_card,vertex_card,output_card,T,η,he,hl,hr,hn,hm,hg.tapes hT,fun p hp => ?_⟩
  obtain ⟨hR,hP,hS⟩ := hT p hp
  obtain ⟨hd,hc⟩ := hb p hp
  have hw : ∀ x y, IsProb (asReal (affineTable T p) x y) :=
    fun x y => ⟨fun z => (show (0:ℝ) ≤ floorMass/4 by linarith [floor_pos]).trans
      (hR.2.1 x y z),hR.1 x y⟩
  refine ⟨hR,tape_perfect_iff.trans hP,?_,?_,?_,fun h' =>
    (hc (tape_perfect_iff.mp h')).full hw⟩
  · rw [tape_distance_eq hw,← distance_zero_iff hw,hS]
  · rw [tape_distance_eq hw,← distance_positive_iff hw,hS]
  · intro K Ω Ξ _ _ _ _ P z n ε hb' hs
    exact hd (P.behavior z) n ε hb' (P.project z hs)

theorem Machine.paper (A : Machine) (ha : Hard A) :
    @FullResult standard A (47/35) := (A.headline ha).full

theorem Machine.paper_with_slack (A : Machine) (ha : Hard A) (α : ℝ) (hα : 0 < α) :
    ∃ s : Speed, @FullResult s A (1+α) := by
  obtain ⟨s,hs⟩ := A.any_slack ha α hα
  exact ⟨s,@Result.full s _ _ hs⟩

end PrivateSampling.Reduction
end
end

/-! ## Geometry -/
section
/-!
Equivalence of all finite path constraints and the full collection of
continuous separately convex tests. No fixed length or fanout bound is used.
-/
noncomputable section
namespace PrivateSampling.Graph

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
variable {i k : I} {g : Pair (Idx m) I → ℝ}

private lemma simplex_jensen (hg : SepConv g) (y : I → ℝ) (b : Reg m i)
    (hn : ∀ a, 0 ≤ b a) (hs : ∑ a, b a = 1) {D : ℝ}
    (hd : ∀ a, g (E i (f a),y) ≤ D) : g (E i b,y) ≤ D := by
  have hj := (hg.left y).map_sum_le (p := fun a => E i (f a)) (fun a _ => hn a)
    hs (fun _ _ => Set.mem_univ _)
  have he : ∑ a, b a • E i (f a) = E i b := by
    simp_rw [← map_smul]
    rw [← map_sum,expand_basis]
  rw [he] at hj
  refine hj.trans ?_
  calc
    _ ≤ ∑ a, b a * D := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hd a) (hn a)
    _ = D := by rw [← Finset.sum_mul,hs,one_mul]

private lemma edge_average (hg : SepConv g) (ht : ∀ z ∈ G.terminals, g z ≤ 0)
    (hk : k ∈ G.out i) (b : Reg m k) (hb : G.Legal k b) {D : ℝ}
    (hd : g (S k b) ≤ D) : g (E k b,e i) ≤ (1/2:ℝ) * D := by
  have h1 := simplex_jensen hg (Y i k) b hb.simplex.1 hb.simplex.2
    (D := 0) (fun a => ht (B i k a) (G.B_mem i k hk a))
  have h2 := (hg.right (E k b)).2 (Set.mem_univ (Y i k)) (Set.mem_univ (e k))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he : (1/2:ℝ) • Y i k + (1/2:ℝ) • e k = e i := funext (splitY i k)
  rw [he] at h2
  change g (E k b,e k) ≤ D at hd
  simp only [smul_eq_mul] at h2
  linarith only [h1,h2,hd]

private lemma half_bound (hg : SepConv g) (ht : ∀ z ∈ G.terminals, g z ≤ 0)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i (b : Reg m i), G.Legal i b → g (S i b) ≤ D)
    (i : I) (b : Reg m i) (h : G.Legal i b) : g (S i b) ≤ (1/2:ℝ) * D := by
  let w : Fin (m i) ⊕ G.Succ i → ℝ := Sum.elim (fun a => (1-G.C i)*b a) (fun _ => G.c)
  let p : Fin (m i) ⊕ G.Succ i → RawX m :=
    Sum.elim (fun a => G.X i (f a)) (fun k => E k.val (G.M i k.val b))
  have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ w j := by
    cases j with
    | inl a => exact mul_nonneg (G.one_sub_C_pos _).le (h.simplex.1 _)
    | inr k => exact G.pos.le
  have hs : ∑ j, w j = 1 := by
    rw [Fintype.sum_sum_type]
    exact G.first_total _ b h.simplex.2
  have he : ∑ j, w j • p j = E i b := by
    rw [Fintype.sum_sum_type]
    exact G.splitX_vec i b
  have hj := (hg.left (e i)).map_sum_le (p:=p) hn hs (fun _ _ => Set.mem_univ _)
  rw [he,Fintype.sum_sum_type] at hj
  refine hj.trans ?_
  have ha : ∑ a : Fin (m i), w (.inl a) • g (p (.inl a),e i) ≤ 0 :=
    Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos
      (hn (.inl a) (Finset.mem_univ _)) (ht (G.A i a) (G.A_mem i a))
  have hb : ∑ k : G.Succ i, w (.inr k) • g (p (.inr k),e i) ≤ (1/2:ℝ) * D := by
    calc
      _ ≤ ∑ _k : G.Succ i, G.c * ((1/2:ℝ)*D) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (G.edge_average hg ht k.property _ (h.next k.property)
            (hd _ _ (h.next k.property))) G.pos.le
      _ ≤ _ := by
        rw [← Finset.sum_mul,G.mass_out]
        exact mul_le_of_le_one_left (by positivity) (G.small i).le
  exact (add_le_add ha hb).trans_eq (zero_add _)

theorem sufficient {b : Reg m i} (h : G.Legal i b) : Hull G.terminals (E i b) (e i) := by
  intro g hg ht
  obtain ⟨B,hB⟩ := (Set.finite_range (fun j : Idx m => g (S j.1 (f j.2)))).bddAbove
  let D := max B 1
  have hD : 0 < D := lt_max_of_lt_right one_pos
  have hub : ∀ n : ℕ, ∀ j (v : Reg m j), G.Legal j v →
      g (S j v) ≤ ((1/2:ℝ)^n)*D := by
    intro n
    induction n with
    | zero =>
      intro j v hv
      simp only [pow_zero,one_mul]
      exact simplex_jensen hg _ v hv.simplex.1 hv.simplex.2 fun a =>
        (hB ⟨⟨j,a⟩,rfl⟩).trans (le_max_left _ _)
    | succ n ih =>
      intro j v hv
      rw [pow_succ',mul_assoc]
      exact G.half_bound hg ht (by positivity) ih _ _ hv
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hp hD) (show (1/2:ℝ) < 1 by norm_num)
  exact ((lt_div_iff₀ hD).mp hn).not_ge (hub n _ _ h)

theorem hull_iff (i : I) (b : Reg m i) :
    Hull G.terminals (E i b) (e i) ↔ G.Legal i b := ⟨G.necessary,G.sufficient⟩

end PrivateSampling.Graph
end
end

/-! ## GeometryFixed -/
section
/-!
The fixed 21-vertex graph. The support of its functional hull is independent
of the starting distribution. There is no extra source coordinate.
-/
noncomputable section
namespace PrivateSampling.Reduction.Fixed
open PrivateSampling.Graph

abbrev dim : Node → ℕ := fun _ => 8
abbrev StateX := RawX dim

def arrows (v : Node) : Finset Node := Finset.univ.image (fun j => (v.1+1,j))

@[simp] lemma arrow (v w : Node) : w ∈ arrows v ↔ w.1 = v.1 + 1 := by
  simp [arrows,Prod.ext_iff,eq_comm]

@[simp] lemma degree (v : Node) : (arrows v).card = 7 := by
  unfold arrows
  rw [Finset.card_image_of_injective _ (by intro i j h; simpa using h)]
  simp [Letter]

abbrev Out := Idx dim ⊕ (Σ i : Node, Σ k : {k // k ∈ arrows i}, Fin (dim k.val))
abbrev SmallTable (R : Type) := Idx dim → Node → Out → R

lemma card_x : Fintype.card (Idx dim) = 168 := by
  rw [Fintype.card_sigma]
  simp [dim,Node,Level,Letter]

lemma card_y : Fintype.card Node = 21 := by simp [Node,Level,Letter]

lemma card_z : Fintype.card Out = 1344 := by
  rw [Fintype.card_sum,card_x,Fintype.card_sigma]
  simp [dim]

theorem sizes : Fintype.card (Idx dim) = 168 ∧ Fintype.card Node = 21 ∧
    Fintype.card Out = 1344 := ⟨card_x,card_y,card_z⟩

variable (A : Machine)

def graph : Graph Node dim where
  out := arrows
  M := fun _ k => A.M k.2
  c := 1/56
  pos := by norm_num
  small i := by rw [degree]; norm_num
  loopless i := by simp
  norev := by
    rintro ⟨i,u⟩ ⟨k,v⟩
    simp only [arrow]
    revert k; revert i; decide
  siblings := by
    rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩
    simp only [arrow]
    revert k; revert j; revert i; decide
  preserve := fun _ => A.M_sum _

lemma small_C (v : Node) : (graph A).C v ≤ 3/8 := by
  change (1:ℝ)/56 * (arrows v).card ≤ 3/8
  rw [degree]
  norm_num

abbrev reg (π : Dist) : Signed := encoding (π,1)
def root (π : Dist) : Pair (Idx dim) Node := S first (reg π)

lemma reg_sum {π : Dist} (hp : Prob π) : ∑ i, reg π i = 1 := (enc_sum _).trans hp.2

lemma reachable (π : Dist) (s : List Letter) :
    ∃ v, (graph A).Reach first (reg π) v (A.read s π) := by
  induction s with
  | nil =>
    have hh : A.read [] π = reg π := by simp [Machine.read,Machine.run,reg]
    exact ⟨first,hh.symm ▸ Reach.start⟩
  | cons j s ih =>
    obtain ⟨v,hv⟩ := ih
    rw [A.read_cons]
    exact ⟨(v.1+1,j),Reach.step hv (show (v.1+1,j) ∈ arrows v from (arrow _ _).mpr rfl)⟩

lemma words {π : Dist} {i : Node} {b : Reg dim i} (h : (graph A).Reach first (reg π) i b) :
    ∃ s, b = A.read s π := by
  induction h with
  | start => exact ⟨[],by simp [reg,Machine.read,Machine.run]⟩
  | @step j u k _ _ ih =>
    obtain ⟨s,rfl⟩ := ih
    exact ⟨k.2::s,(A.read_cons _ _ _).symm⟩

theorem legal_iff {π : Dist} (hp : Prob π) :
    (graph A).Legal first (reg π) ↔ A.Safe π := by
  rw [A.clock π hp]
  constructor
  · intro h s
    obtain ⟨v,hv⟩ := reachable A π s
    exact (h hv).1
  · intro h i b hb
    obtain ⟨s,rfl⟩ := words A hb
    exact ⟨h s,(enc_sum _).trans (A.run_prob s π hp).2⟩

theorem fixed_hull_iff {π : Dist} (hp : Prob π) :
    Hull (graph A).terminals (root π).1 (root π).2 ↔ A.Safe π :=
  ((graph A).hull_iff first (reg π)).trans (legal_iff A hp)

theorem fixed_hull_not_re (ha : Hard A) :
    ¬ REPred fun p : Fin 7 → RatCode => simplex (readVec p) ∧
      Hull (graph A).terminals (root (realVec p)).1 (root (realVec p)).2 := by
  intro h
  refine A.safe_not_re ha (h.of_eq fun p => and_congr_right fun hp => ?_)
  exact fixed_hull_iff A (prob_start hp)

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryCoreFlow -/
section
/-! Delete the source block and rescale the flow by its entrance probability. -/
noncomputable section
set_option maxRecDepth 4000
namespace PrivateSampling.Reduction.Fixed
open PrivateSampling.Graph

def trim : Tot →ₗ[ℝ] StateX where
  toFun h p := h ⟨some p.1,p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend : StateX →ₗ[ℝ] Tot where
  toFun h p := match p with
    | ⟨none,_⟩ => 0
    | ⟨some v,a⟩ => h ⟨v,a⟩
  map_add' _ _ := by ext ⟨i,j⟩; cases i <;> simp
  map_smul' _ _ := by ext ⟨i,j⟩; cases i <;> simp

@[simp] lemma trim_extend (h : StateX) : trim (extend h) = h := rfl
@[simp] lemma extend_src (h : StateX) : block src (extend h) = 0 := rfl
@[simp] lemma trim_src (b : Reg size src) : trim (E src b) = 0 := by
  ext ⟨v,a⟩
  exact congrFun (read_away (show some v ≠ src by simp) b) a

@[simp] lemma trim_at (h : Tot) (v : Node) : block v (trim h) = block (some v) h := rfl

lemma block_root (π : Dist) (v : Node) : block v (root π).1 = flag v • reg π := by
  change block v (E (m:=dim) first (reg π)) = _
  by_cases h : v = first
  · subst v; simp [flag]
  · rw [block_other h,flag,ite_eq_right h,zero_smul]

variable (A : Machine)

lemma half_c : (graph A).c / 2 = τ := by norm_num [graph,τ]

lemma incoming (h : StateX) (v : Node) :
    block v ((graph A).transition h) =
      τ • ∑ j : Letter, A.M v.2 (block (v.1-1,j) h) := by
  rw [transition_block,half_c,Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single (v.1-1)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [ite_eq_left (show v ∈ (graph A).out (v.1-1,j) from
      (arrow _ _).mpr (sub_add_cancel _ _).symm)]
    rfl
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right (show v ∉ (graph A).out (l,j) from
      fun hh => hl (eq_sub_iff_add_eq.mpr ((arrow _ _).mp hh).symm))]
  · simp

lemma trim_residual {π : Dist} (hp : Prob π) (h : Tot) :
    (graph A).residual (trim h) =
      trim ((A.network π hp).residual h) + τ • (block src h 0 • (root π).1) := by
  apply blocks_ext
  intro v
  rw [map_add,trim_at,map_smul,map_smul,block_root]
  simp only [Graph.residual,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
    incoming,A.incoming hp,trim_at,reg]
  rw [smul_comm (flag v) (block src h 0),smul_add]
  abel

def inverse : StateX →ₗ[ℝ] StateX :=
  trim.comp ((A.solve (pureStart 0) (pure_prob 0)).toLinearMap.comp extend)

lemma right_inverse (h : StateX) : (graph A).residual (inverse A h) = h := by
  let x := A.solve (pureStart 0) (pure_prob 0) (extend h)
  have hh : (A.network (pureStart 0) (pure_prob 0)).residual x = extend h :=
    A.solve_right _ _ _
  have hx := A.source (pure_prob 0) x
  rw [hh,extend_src] at hx
  simp only [inverse,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [trim_residual A (pure_prob 0),hh,trim_extend,← hx]
  simp

lemma left_inverse (h : StateX) : inverse A ((graph A).residual h) = h := by
  have hs : Function.Surjective (graph A).residual := fun x => ⟨_,right_inverse A x⟩
  exact LinearMap.injective_iff_surjective.mpr hs (right_inverse A _)

def visits (π : Dist) : StateX := inverse A (root π).1

lemma visits_residual (π : Dist) : (graph A).residual (visits A π) = (root π).1 :=
  right_inverse A _

lemma trim_solution {π : Dist} (hp : Prob π) :
    trim (A.solution π hp) = τ • visits A π := by
  have h := trim_residual A hp (A.solution π hp)
  rw [A.residual_solution,trim_src,A.src_solution,zero_add,
    show seed 0 = 1 by rfl,one_smul] at h
  apply_fun inverse A at h
  rw [left_inverse,map_smul] at h
  exact h

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryCoreMass -/
section
/-! Uniform positivity and rationality inherited by the source-free network. -/
noncomputable section
namespace PrivateSampling.Reduction.Fixed
open PrivateSampling.Graph

lemma rat_E (v : Node) (b : Signed) (hb : ∀ a, IsR (b a)) (x : Idx dim) :
    IsR (E (m:=dim) v b x) := by
  simp only [E,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · exact hb _
  · exact IsR.zero

lemma rat_tag (v y : Node) : IsR (e v y) := by
  rw [e_apply]
  exact IsR.ite IsR.one IsR.zero

lemma rat_basis {v : Node} (a b : Fin (dim v)) : IsR (f (m:=dim) (i:=v) a b) := by
  rw [f_apply]
  exact IsR.ite IsR.one IsR.zero

lemma rat_root (j : Letter) (x : Idx dim) : IsR ((root (pureStart j)).1 x) :=
  rat_E first _ (enc_rat _ _ (pure_rat j) IsR.one) x

variable (A : Machine)

lemma rat_c : IsR (graph A).c := IsR.one.div (IsR.ofNat 56)
lemma rat_C (v : Node) : IsR ((graph A).C v) := (rat_c A).mul (IsR.nat _)

lemma rat_edge (v w : Node) (b : Signed) (hb : ∀ a, IsR (b a)) (a : Fin 8) :
    IsR ((graph A).M v w b a) :=
  A.edge_rat _ (pure_rat 0) (some v) (some w) b hb a

lemma rat_target_x (z : Out) (x : Idx dim) : IsR (((graph A).target z).1 x) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · change IsR ((graph A).X i (f a) x)
    rw [X_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    refine (IsR.one.sub (rat_C A i)).inv.mul
      ((rat_E i _ (rat_basis (v:=i) a) x).sub ((rat_c A).mul (IsR.sum _ ?_)))
    intro k _
    exact rat_E k _ (rat_edge A i k _ (rat_basis (v:=i) a)) x
  · exact rat_E k.val _ (rat_basis (v:=k.val) a) x

lemma rat_target_y (z : Out) (y : Node) : IsR (((graph A).target z).2 y) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · exact rat_tag i _
  · exact ((IsR.ofNat 2).mul (rat_tag i y)).sub (rat_tag k.val y)

lemma visits_rat (j : Letter) (x : Idx dim) : IsR (visits A (pureStart j) x) := by
  have ht := trim_solution A (pure_prob j)
  have hi := congrFun ht x
  rw [Pi.smul_apply,smul_eq_mul] at hi
  rw [← (div_eq_iff tau_pos.ne').mpr (hi.trans (mul_comm _ _))]
  exact (A.solution_rat _ (pure_prob j) (pure_rat j) ⟨some x.1,x.2⟩).div
    tau_rat

def weight (π : Dist) (z : Out) := (graph A).payout z (visits A π)

lemma weight_rat (j : Letter) (z : Out) : IsR (weight A (pureStart j) z) := by
  rcases z with ⟨i,a⟩|⟨i,k,a⟩
  · exact (IsR.one.sub (rat_C A i)).mul (visits_rat A j ⟨i,a⟩)
  · exact ((rat_c A).div (IsR.ofNat 2)).mul (rat_edge A i k.val _
      (fun l => visits_rat A j ⟨i,l⟩) a)

lemma weight_bound {π : Dist} (hp : Prob π) (z : Out) :
    floorMass ≤ weight A π z := by
  have h : floorMass ≤ (graph A).payout z (trim (A.solution π hp)) := by
    have hf : floorMass = τ*(τ^4/448) := by unfold floorMass; ring
    rw [hf]
    rcases z with ⟨i,a⟩|⟨i,k,a⟩
    · change _ ≤ (1-(graph A).C i)*block (some i) (A.solution π hp) a
      have hc : τ ≤ 1-(graph A).C i := by linarith [small_C A i,tau_le]
      exact mul_le_mul hc (A.block_bound π hp (some i) a) (by have := tau_pos; positivity) (tau_pos.le.trans hc)
    · change _ ≤ (graph A).c/2 *
        A.edge π (some i) (some k.val) (block (some i) (A.solution π hp)) a
      rw [half_c]
      have hk := (link_core i k.val).mpr ((arrow _ _).mp k.property)
      exact mul_le_mul_of_nonneg_left (A.edge_bound π hp _ _ hk a) tau_pos.le
  rw [trim_solution A hp,map_smul,smul_eq_mul] at h
  change floorMass ≤ τ * weight A π z at h
  have hw : 0 < weight A π z := pos_of_mul_pos_right (floor_pos.trans_le h) tau_pos.le
  exact h.trans (mul_le_of_le_one_left hw.le (by norm_num [τ]))

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryCoreScale -/
section
/-! A uniform posterior embedding for the source-free graph. -/
noncomputable section
namespace PrivateSampling.Reduction.Fixed
open PrivateSampling.Graph Finset

def u : StateX := fun _ => (Fintype.card (Idx dim) : ℝ)⁻¹
def v : Node → ℝ := fun _ => (Fintype.card Node : ℝ)⁻¹
lemma hu : IsPosProb u := uniform_prob _ ⟨first,0⟩
lemma hv : IsPosProb v := uniform_prob _ first
lemma ru (i : Idx dim) : IsR (u i) := (IsR.nat _).inv
lemma rv (j : Node) : IsR (v j) := (IsR.nat _).inv

variable (A : Machine)

def px (π : Dist) (η : ℝ) (z : Out) := embed u (root π).1 η ((graph A).target z).1
def py (η : ℝ) (z : Out) := embed v (e first) η ((graph A).target z).2
def pair (π : Dist) (η : ℝ) := embedPair (u,v) (root π) η ∘ (graph A).target

def law (π : Dist) (η : ℝ) : SmallTable ℝ := kernel u v (weight A π) (pair A π η)

lemma law_eval (π : Dist) (η : ℝ) (x : Idx dim) (y : Node) (z : Out) :
    law A π η x y z = weight A π z * px A π η z x * py A η z y / (u x * v y) := rfl

lemma px_rat {η : ℝ} (hr : IsR η) (j : Letter) (z : Out) (x : Idx dim) :
    IsR (px A (pureStart j) η z x) :=
  (ru _).add (hr.mul ((rat_target_x A z _).sub (rat_root j _)))

lemma py_rat {η : ℝ} (hr : IsR η) (z : Out) (y : Node) :
    IsR (py A η z y) :=
  (rv _).add (hr.mul ((rat_target_y A z _).sub (rat_tag first _)))

lemma root_mix {π : Dist} (hp : Prob π) :
    (root π).1 = ∑ j, π j • (root (pureStart j)).1 := by
  change E (m:=dim) first (encoding (π,1)) = _
  rw [mix_pure_encoding π hp,map_sum]
  simp only [map_smul,root,S,reg]

lemma weight_mix {π : Dist} (hp : Prob π) (z : Out) :
    weight A π z = ∑ j, π j * weight A (pureStart j) z := by
  unfold weight visits
  rw [root_mix hp,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]

lemma px_mix {π : Dist} (hp : Prob π) (η : ℝ) (z : Out) (x : Idx dim) :
    px A π η z x = ∑ j, π j * px A (pureStart j) η z x := by
  have h := congrFun (root_mix hp) x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  let t : Dist := fun j => (root (pureStart j)).1 x
  unfold px embed
  rw [h]
  calc
    _ = (u x + η * ((graph A).target z).1 x) + (-η) * (∑ j, π j * t j) := by
      unfold t
      ring
    _ = _ := by
      rw [mix_scalar π hp.2]
      exact sum_congr rfl fun j _ => by unfold t; ring

def Scaled (η : ℝ) : Prop :=
  (∀ π, Prob π → ∀ z x, u x / 2 ≤ px A π η z x ∧ px A π η z x ≤ 2 * u x) ∧
  ∀ z y, v y / 2 ≤ py A η z y ∧ py A η z y ≤ 2 * v y

theorem scale : ∃ η : ℝ, IsR η ∧ 0 < η ∧ Scaled A η := by
  let gap : (Letter × Out × Idx dim) ⊕ (Out × Node) → ℝ :=
    Sum.elim (fun p => ((graph A).target p.2.1).1 p.2.2 - (root (pureStart p.1)).1 p.2.2)
      (fun p => ((graph A).target p.1).2 p.2 - e first p.2)
  let μ := min (u ⟨first,0⟩ / 2) (v first / 2)
  have hμ : 0 < μ := lt_min (half_pos (hu.pos _)) (half_pos (hv.pos _))
  obtain ⟨η,hr,he,hB⟩ := finite_scale gap μ hμ
  refine ⟨η,hr,he,?_,?_⟩
  · intro π hp z x
    have h (j : Letter) : u x / 2 ≤ px A (pureStart j) η z x ∧
        px A (pureStart j) η z x ≤ 2 * u x :=
      embed_bounds (hu.pos x) he.le le_rfl
        ((hB (.inl (j,z,x))).trans (min_le_left _ _))
    rw [px_mix A hp]
    constructor
    · calc
        _ = ∑ j, π j * (u x/2) := mix_constant π hp.2 _
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hp.1 j)
    · calc
        _ ≤ ∑ j, π j * (2*u x) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hp.1 j)
        _ = _ := (mix_constant π hp.2 _).symm
  · intro z y
    exact embed_bounds (hv.pos y) he.le le_rfl
      ((hB (.inr (z,y))).trans (min_le_right _ _))

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryCoreModel -/
section
/-! The posterior model and its exact and statistical characterizations. -/
noncomputable section
namespace PrivateSampling.Reduction.Fixed
open PrivateSampling.Graph

def Regular (T : SmallTable ℝ) :=
  (∀ x y, (∑ z, T x y z) = 1) ∧ (∀ x y z, floorMass/4 ≤ T x y z) ∧
    ∀ z, ∃ (f : Idx dim → ℝ) (g : Node → ℝ), ∀ x y, T x y z = f x * g y

variable (A : Machine) {π : Dist} (hp : Prob π) {η : ℝ} (hη : Scaled A η)

include hp in
lemma weight_pos (z : Out) : 0 < weight A π z := floor_pos.trans_le (weight_bound A hp z)

include hp hη in
lemma model : Model (law A π η) u v (weight A π) (pair A π η) := by
  have hs := reg_sum hp
  have hR := visits_residual A π
  have hm : IsPosProb (weight A π) :=
    ⟨⟨fun z => (weight_pos A hp z).le,
       (graph A).normalize_mass _ first (reg π) hR hs⟩,weight_pos A hp⟩
  apply Model.of_raw u v _ (root π) _ η hu hv hm (graph A).sum_target_x (graph A).sum_target_y
    ((sum_E (m:=dim) first (reg π)).trans hs) (by simp [root,S])
    ((graph A).normalize_tensor _ first (reg π) hR)
  · intro z x
    exact (half_pos (hu.pos x)).trans_le (hη.1 π hp z x).1
  · intro z y
    exact (half_pos (hv.pos y)).trans_le (hη.2 z y).1

include hp hη in
theorem regular : Regular (law A π η) := by
  refine ⟨fun x y => ((model A hp hη).hg x y).total,?_,?_⟩
  · intro x y z
    have hw := weight_pos A hp z
    rw [law_eval,le_div_iff₀ (mul_pos (hu.pos _) (hv.pos _))]
    calc
      _ = floorMass * (u x/2) * (v y/2) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (weight_bound A hp z) (hη.1 π hp z x).1 (half_pos (hu.pos x)).le hw.le)
        (hη.2 z y).1 (half_pos (hv.pos y)).le
        (mul_nonneg hw.le ((half_pos (hu.pos x)).le.trans (hη.1 π hp z x).1))
  · intro z
    refine ⟨fun x => weight A π z * px A π η z x / u x,
      fun y => py A η z y / v y,?_⟩
    intro x y
    rw [div_mul_div_comm,law_eval]

include hp hη in
theorem decide (he : 0 < η) :
    (Perfect (law A π η) ↔ A.Safe π) ∧ (Statistical (law A π η) ↔ A.Safe π) := by
  have hh := (graph A).operational_iff (i:=first) (b:=reg π) (η:=η)
    (model A hp hη) he (small_C A) ((graph A).prediction (inverse A))
    ((graph A).prediction_rec _ (left_inverse A)) (fun _ => rfl)
  rw [legal_iff A hp] at hh
  exact hh

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryQuadratic -/
section
/-!
Homogeneous quadratic entries with rational coefficients, and primitive
recursive evaluation of the family on arbitrary signed rational codes.
-/
noncomputable section
namespace PrivateSampling.Reduction.Fixed

abbrev Coeff := Letter → Letter → SmallTable ℚ

def evaluate (T : Coeff) (p : Letter → ℚ) : SmallTable ℚ :=
  fun x y z => ∑ i, ∑ j, (p i * p j) * T i j x y z

def castTable (T : SmallTable ℚ) : SmallTable ℝ := fun x y z => (T x y z : ℝ)

def Represents (A : Machine) (T : Coeff) :=
  ∀ p, simplex p →
    Regular (castTable (evaluate T p)) ∧
    (Perfect (castTable (evaluate T p)) ↔ A.Safe (start p)) ∧
    (Statistical (castTable (evaluate T p)) ↔ A.Safe (start p))

def Nonseparable (T : Coeff) :=
  ∀ (m : ℕ) (e : Fin m ≃ Idx dim × Node × Out) (P : SmallTable ℚ → Prop),
    (∀ p, simplex p → Perfect (castTable (evaluate T p)) → P (evaluate T p)) →
    (∀ p, simplex p → P (evaluate T p) → Statistical (castTable (evaluate T p))) →
    ¬ REPred fun t => P (readTable e t)

def HardMixture (T : Coeff) :=
  ¬ ComputablePred fun p : Letter → RatCode =>
    simplex (readVec p) ∧ Perfect (castTable (evaluate T (readVec p)))

variable (A : Machine)

lemma coefficients {η : ℝ} (hr : IsR η) :
    ∃ T : Coeff, ∀ i j x y z, (T i j x y z : ℝ) =
      weight A (pureStart i) z * px A (pureStart j) η z x * py A η z y / (u x * v y) := by
  have h (i j : Letter) (x : Idx dim) (y : Node) (z : Out) :
      IsR (weight A (pureStart i) z * px A (pureStart j) η z x * py A η z y / (u x * v y)) :=
    (((weight_rat A i z).mul (px_rat A hr j z x)).mul (py_rat A hr z y)).div
      ((ru x).mul (rv y))
  unfold IsR at h
  choose T ht using h
  exact ⟨T,ht⟩

lemma law_quadratic {η : ℝ} {T : Coeff}
    (ht : ∀ i j x y z, (T i j x y z : ℝ) =
      weight A (pureStart i) z * px A (pureStart j) η z x * py A η z y / (u x * v y))
    (p : Letter → ℚ) (hp : simplex p) :
    castTable (evaluate T p) = law A (start p) η := by
  ext x y z
  rw [law_eval,weight_mix A (prob_start hp),px_mix A (prob_start hp)]
  simp only [castTable,evaluate,Rat.cast_sum,Rat.cast_mul,ht,Finset.sum_mul,
    Finset.mul_sum,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold start
  ring

theorem realization : ∃ T : Coeff, Represents A T := by
  obtain ⟨η,hr,he,hη⟩ := scale A
  obtain ⟨T,hT⟩ := coefficients A hr
  refine ⟨T,fun p hp => ?_⟩
  rw [law_quadratic A hT p hp]
  exact ⟨regular A (prob_start hp) hη,decide A (prob_start hp) hη he⟩

lemma eval_code (T : Coeff) (x : Idx dim) (y : Node) (z : Out) :
    HasCode fun p : Letter → RatCode => evaluate T (readVec p) x y z := by
  refine HasCode.sum Finset.univ
    (f := fun i p => ∑ j, (readVec p i * readVec p j) * T i j x y z) fun i => ?_
  exact HasCode.sum Finset.univ
    (f := fun j p => (readVec p i * readVec p j) * T i j x y z)
    fun j => ((HasCode.coord i).mul (HasCode.coord j)).mul (HasCode.const _)

theorem quadratic_prim {m : ℕ} (e : Fin m ≃ Idx dim × Node × Out) (T : Coeff) :
    ∃ F : (Letter → RatCode) → Fin m → RatCode, Primrec F ∧
      ∀ p, readTable e (F p) = evaluate T (readVec p) := by
  let f (p : Letter → RatCode) (j : Fin m) :=
    evaluate T (readVec p) (e j).1 (e j).2.1 (e j).2.2
  have hf (j : Fin m) : HasCode fun p => f p j := eval_code T _ _ _
  obtain ⟨F,hF,rF⟩ := HasCode.vec (f := f) hf
  refine ⟨F,hF,fun p => ?_⟩
  funext x y z
  simpa [readVec,readTable,f] using congrFun (rF p) (e.symm (x,y,z))

theorem obstruction (ha : Hard A) (T : Coeff) (h : Represents A T) :
    Nonseparable T ∧ HardMixture T := by
  have hsafe := A.safe_not_re ha
  constructor
  · intro m e P h₁ h₂ hP
    obtain ⟨F,hF,rF⟩ := quadratic_prim e T
    have hcomp : REPred fun p => P (readTable e (F p)) := Partrec.comp hP hF.to_comp
    apply hsafe
    refine (re_guard simplex_prim.computablePred hcomp).of_eq fun p => and_congr_right ?_
    intro hp
    rw [rF]
    exact ⟨fun hh => (h _ hp).2.2.mp (h₂ _ hp hh),
      fun hh => h₁ _ hp ((h _ hp).2.1.mpr hh)⟩
  · intro hcomp
    apply hsafe
    exact hcomp.to_re.of_eq fun p => and_congr_right fun hp => (h _ hp).2.1

theorem undecidable (ha : Hard A) :
    ∃ T : Coeff, Represents A T ∧ Nonseparable T ∧ HardMixture T := by
  obtain ⟨T,ht⟩ := realization A
  exact ⟨T,ht,obstruction A ha T ht⟩

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryMembership -/
section
/-!
One finite rational support, arbitrary rational queries. Membership in the
functional hull is not recursively enumerable under the automaton premise.
The support is fixed even as the query ranges over the simplex of starts.
-/
noncomputable section
namespace PrivateSampling.Reduction.Fixed

def rationalPoint (p : Pair (Idx dim) Node) :=
  (∀ x, IsR (p.1 x)) ∧ ∀ y, IsR (p.2 y)

def query {m : ℕ} (e : Fin m ≃ Idx dim ⊕ Node) (t : Fin m → RatCode) :
    Pair (Idx dim) Node :=
  (fun i => realVec t (e.symm (.inl i)), fun j => realVec t (e.symm (.inr j)))

lemma query_surjective {m : ℕ} (e : Fin m ≃ Idx dim ⊕ Node) (p : Pair (Idx dim) Node)
    (hp : rationalPoint p) : ∃ t, query e t = p := by
  unfold rationalPoint IsR at hp
  choose f hf using hp.1
  choose g hg using hp.2
  obtain ⟨t,ht⟩ := readVec_surjective (fun j => Sum.elim f g (e j))
  exact ⟨t,Prod.ext (funext fun i => by simp [query,realVec,ht,hf])
    (funext fun j => by simp [query,realVec,ht,hg])⟩

lemma root_prim {m : ℕ} (e : Fin m ≃ Idx dim ⊕ Node) :
    ∃ F : (Letter → RatCode) → Fin m → RatCode, Primrec F ∧
      ∀ p, simplex (readVec p) → query e (F p) = root (realVec p) := by
  have hx (i : Letter) (x : Idx dim) : ∃ q : ℚ, (q : ℝ) = (root (pureStart i)).1 x :=
    rat_root i x
  have hy (y : Node) : ∃ q : ℚ, (q : ℝ) = Graph.e first y := rat_tag first y
  choose a ha using hx
  choose b hb using hy
  let f (p : Letter → RatCode) (j : Fin m) : ℚ :=
    Sum.elim (fun x => ∑ i, readVec p i * a i x) b (e j)
  have hf (j : Fin m) : HasCode fun p => f p j := by
    unfold f
    cases e j with
    | inl x =>
      exact HasCode.sum Finset.univ (f := fun i p => readVec p i * a i x)
        fun i => (HasCode.coord i).mul (HasCode.const _)
    | inr y => exact HasCode.const _
  obtain ⟨F,hF,rF⟩ := HasCode.vec (f := f) hf
  refine ⟨F,hF,fun p hp => ?_⟩
  have hw : Prob (realVec p) := prob_start hp
  apply Prod.ext
  · funext i
    rw [root_mix hw]
    simp only [query,realVec,rF,f,Equiv.apply_symm_apply,Sum.elim_inl,
      Rat.cast_sum,Rat.cast_mul,ha,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · funext j
    simp only [query,realVec,rF,f,Equiv.apply_symm_apply,Sum.elim_inr,hb]
    rfl

def NonREHull (T : Set (Pair (Idx dim) Node)) :=
  ∀ (m : ℕ) (e : Fin m ≃ Idx dim ⊕ Node),
    ¬ REPred fun t => Hull T (query e t).1 (query e t).2

theorem fixed_rational_hull (A : Machine) (ha : Hard A) :
    ∃ T : Set (Pair (Idx dim) Node), T.Finite ∧
      (∀ p ∈ T, rationalPoint p) ∧ NonREHull T := by
  refine ⟨(graph A).terminals,(graph A).terminals_finite,?_,?_⟩
  · rw [(graph A).terminal_range]
    rintro _ ⟨z,rfl⟩
    exact ⟨rat_target_x A z,rat_target_y A z⟩
  · intro m e h
    obtain ⟨F,hF,rF⟩ := root_prim e
    have hcomp : REPred fun p => Hull (graph A).terminals
        (query e (F p)).1 (query e (F p)).2 := Partrec.comp h hF.to_comp
    apply fixed_hull_not_re A ha
    refine (re_guard simplex_prim.computablePred hcomp).of_eq fun p => and_congr_right ?_
    intro hp
    rw [rF p hp]

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryLaminateTools -/
section
/-!
Matrix-space tests from the disjoint-row hull construction in the companion
rank-one hull proof. The cut keeps its quantitative half-value estimate.
-/
/- Hull -/
section
/-! Block embedding into a matrix space and functional rank-one convex hulls. -/
noncomputable section
namespace PrivateSampling.MatrixTest

abbrev Mat (I J : Type) := Matrix (Fin 2) (I ⊕ J) ℝ

variable {I J : Type}

def pt (x : I → ℝ) (y : J → ℝ) : Mat I J :=
  Matrix.of fun i => Sum.elim (fun a => if i = 0 then x a else 0)
    (fun b => if i = 1 then y b else 0)

/-- Every direction is an outer product, including the harmless zero direction. -/
def Linked (A B : Mat I J) : Prop :=
  ∃ (u : Fin 2 → ℝ) (v : I ⊕ J → ℝ), ∀ i j, A i j - B i j = u i * v j

def RC (f : Mat I J → ℝ) : Prop :=
  ∀ ⦃A B : Mat I J⦄, Linked A B → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
  f (a • A + b • B) ≤ a * f A + b * f B

def Hull (T : Set ((I → ℝ) × (J → ℝ))) (x : I → ℝ) (y : J → ℝ) : Prop :=
  ∀ f : Mat I J → ℝ, RC f → (∀ p ∈ T, f (pt p.1 p.2) ≤ 0) → f (pt x y) ≤ 0

variable {T : Set ((I → ℝ) × (J → ℝ))} {x : I → ℝ} {y : J → ℝ}

lemma RC.left {f : Mat I J → ℝ} (h : RC f) (y : J → ℝ) :
    ConvexOn ℝ Set.univ (fun x : I → ℝ => f (pt x y)) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  have hL : Linked (pt u y) (pt v y) := by
    refine ⟨![1,0], Sum.elim (u - v) 0, ?_⟩
    intro i j
    fin_cases i <;> cases j <;> simp [pt]
  have he : pt (a • u + b • v) y = a • pt u y + b • pt v y := by
    ext i j
    fin_cases i <;> cases j <;> simp [pt, ← add_mul, hab]
  dsimp only
  rw [he]
  exact h hL ha hb hab

lemma RC.right {f : Mat I J → ℝ} (h : RC f) (x : I → ℝ) :
    ConvexOn ℝ Set.univ (fun y : J → ℝ => f (pt x y)) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  have hL : Linked (pt x u) (pt x v) := by
    refine ⟨![0,1], Sum.elim 0 (u - v), ?_⟩
    intro i j
    fin_cases i <;> cases j <;> simp [pt]
  have he : pt x (a • u + b • v) = a • pt x u + b • pt x v := by
    ext i j
    fin_cases i <;> cases j <;> simp [pt, ← add_mul, hab]
  dsimp only
  rw [he]
  exact h hL ha hb hab

def xs (A : Mat I J) (t : Fin 2) : I → ℝ := fun i => A t (.inl i)
def ys (A : Mat I J) (t : Fin 2) : J → ℝ := fun j => A t (.inr j)

lemma xs_mix (A B : Mat I J) (a b : ℝ) (t : Fin 2) :
    xs (a • A + b • B) t = a • xs A t + b • xs B t := rfl
lemma ys_mix (A B : Mat I J) (a b : ℝ) (t : Fin 2) :
    ys (a • A + b • B) t = a • ys A t + b • ys B t := rfl

lemma Linked.factors {A B : Mat I J} (h : Linked A B) :
    ∃ (u : Fin 2 → ℝ) (v : I → ℝ) (w : J → ℝ),
      (∀ i, xs A i - xs B i = u i • v) ∧ (∀ i, ys A i - ys B i = u i • w) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u, fun i => v (.inl i), fun j => v (.inr j),
    fun i => funext fun k => h i (.inl k), fun i => funext fun k => h i (.inr k)⟩

private lemma max_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    max (a * u + b * v) 0 ≤ a * max u 0 + b * max v 0 :=
  max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

private def gate (u v p q : ℝ) := max u 0 * max v 0 + (p^2 + q^2) / 2

private lemma gate_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (u v p q u' v' p' q' : ℝ) (hr : (u-u')*(v-v') = (p-p')*(q-q')) :
    gate (a*u+b*u') (a*v+b*v') (a*p+b*p') (a*q+b*q') ≤
    a * gate u v p q + b * gate u' v' p' q' := by
  have aux : -((max u 0 - max u' 0) * (max v 0 - max v' 0)) ≤
      ((p-p')^2+(q-q')^2)/2 := by
    calc
      _ ≤ |(max u 0 - max u' 0) * (max v 0 - max v' 0)| := neg_le_abs _
      _ ≤ |(u-u')*(v-v')| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (abs_max_sub_max_le_abs ..) (abs_max_sub_max_le_abs ..)
          (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := by
        rw [hr, abs_le]
        constructor <;> nlinarith [sq_nonneg (p-p'+(q-q')), sq_nonneg (p-p'-(q-q'))]
  have hh := mul_le_mul (max_mix ha hb u u') (max_mix ha hb v v') (le_max_right _ _)
    ((le_max_right _ _).trans (max_mix ha hb u u'))
  unfold gate
  refine (add_le_add_left hh _).trans ?_
  have h0 := mul_le_mul_of_nonneg_left aux (mul_nonneg ha hb)
  rw [show a = 1-b by linarith] at h0 ⊢
  linarith only [h0]

private def predictor (l : (I → ℝ) →ₗ[ℝ] ℝ) (r : (J → ℝ) →ₗ[ℝ] ℝ)
    (a b : ℝ) (A : Mat I J) :=
  gate (l (xs A 0) - a) (r (ys A 1) - b) (l (xs A 1)) (r (ys A 0))

private lemma predictor_rc (l : (I → ℝ) →ₗ[ℝ] ℝ) (r : (J → ℝ) →ₗ[ℝ] ℝ)
    (a b : ℝ) : RC (predictor l r a b) := by
  intro A B h c d hc hd hcd
  obtain ⟨u,v,w,hx,hy⟩ := h.factors
  have hsub (x y z : ℝ) : c*x+d*y-z = c*(x-z)+d*(y-z) := by
    linear_combination z * hcd
  simp only [predictor, xs_mix, ys_mix, map_add, map_smul, smul_eq_mul, hsub]
  apply gate_mix hc hd hcd
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← map_sub, ← map_sub,
      ← map_sub, ← map_sub, hx, hy, hx, hy, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

private lemma predictor_pt (l : (I → ℝ) →ₗ[ℝ] ℝ) (r : (J → ℝ) →ₗ[ℝ] ℝ)
    (a b : ℝ) (x : I → ℝ) (y : J → ℝ) :
    predictor l r a b (pt x y) = max (l x - a) 0 * max (r y - b) 0 := by
  have h1 : xs (pt x y) 1 = 0 := by funext i; simp [xs, pt]
  have h2 : ys (pt x y) 0 = 0 := by funext i; simp [ys, pt]
  simp [predictor, gate, h1, h2, show xs (pt x y) 0 = x from rfl,
    show ys (pt x y) 1 = y from rfl]

lemma Hull.prod (h : Hull T x y) (l : (I → ℝ) →ₗ[ℝ] ℝ)
    (r : (J → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ)
    (ht : ∀ p ∈ T, a < l p.1 → r p.2 ≤ b) (hx : a < l x) : r y ≤ b := by
  have hm := h _ (predictor_rc l r a b) (by
    intro p hpt
    rw [predictor_pt]
    rcases le_or_gt (l p.1) a with h1|h1
    · rw [max_eq_right (sub_nonpos.mpr h1), zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr (ht p hpt h1)), mul_zero])
  rw [predictor_pt] at hm
  by_contra! hr
  exact (not_le.mpr (mul_pos (lt_max_of_lt_left (sub_pos.mpr hx))
    (lt_max_of_lt_left (sub_pos.mpr hr)))) hm

lemma Hull.prod' (h : Hull T x y) (l : (I → ℝ) →ₗ[ℝ] ℝ)
    (r : (J → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ)
    (ht : ∀ p ∈ T, b < r p.2 → l p.1 ≤ a) (hy : b < r y) : l x ≤ a := by
  by_contra! hx
  apply (not_le.mpr hy)
  exact h.prod l r a b (fun p hp hq => le_of_not_gt fun hw => (not_le.mpr hq) (ht p hp hw)) hx

open scoped Matrix.Norms.Elementwise
open Set Filter Topology

private lemma sep_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E → E → ℝ)
    (h₁ : ∀ y, ConvexOn ℝ univ (fun x => g x y))
    (h₂ : ∀ x, ConvexOn ℝ univ (g x)) : Continuous (fun z : E × E => g z.1 z.2) := by
  have cl (y : E) : Continuous (fun x => g x y) :=
    continuousOn_univ.mp ((h₁ y).continuousOn isOpen_univ)
  have cr (x : E) : Continuous (g x) :=
    continuousOn_univ.mp ((h₂ x).continuousOn isOpen_univ)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  have up (c : ℝ) (hc : g x y < c) : ∀ᶠ z : E × E in 𝓝 (x,y), g z.1 z.2 < c := by
    have hn : {v | g x v < c} ∈ 𝓝 y := (isOpen_lt (cr x) continuous_const).mem_nhds hc
    obtain ⟨p,hp,hs⟩ := exists_mem_interior_convexHull_affineBasis hn
    have hall : ∀ᶠ z : E × E in 𝓝 (x,y), ∀ v ∈ range p, g z.1 v < c := by
      apply (eventually_all_finite (finite_range p)).2
      intro v hv
      exact (isOpen_lt ((cl v).comp continuous_fst) continuous_const).mem_nhds
        (show g x v < c from hs (subset_convexHull ℝ (range p) hv))
    have hsec : ∀ᶠ z : E × E in 𝓝 (x,y), z.2 ∈ convexHull ℝ (range p) :=
      (continuous_snd.tendsto (x,y)).eventually (mem_interior_iff_mem_nhds.mp hp)
    filter_upwards [hall,hsec] with z hz hz'
    have hs' : range p ⊆ {v | v ∈ (univ : Set E) ∧ g z.1 v < c} :=
      fun w hw => ⟨mem_univ _, hz w hw⟩
    exact (convexHull_min hs' ((h₂ z.1).convex_lt c) hz').2
  apply tendsto_order.mpr
  refine ⟨?_,up⟩
  intro a ha
  change a < g x y at ha
  let c := (g x y - a)/4
  have hc : 0 < c := by unfold c; linarith
  have hu := up (g x y + c) (by linarith)
  have hr : Tendsto (fun z : E × E => (z.1,(2:ℝ) • y - z.2)) (𝓝 (x,y)) (𝓝 (x,y)) := by
    have hh : Continuous (fun z : E × E => (z.1,(2:ℝ) • y - z.2)) := by fun_prop
    simpa [two_smul] using hh.tendsto (x,y)
  have hl : ∀ᶠ z : E × E in 𝓝 (x,y), g x y - c < g z.1 y :=
    (isOpen_lt continuous_const ((cl y).comp continuous_fst)).mem_nhds
      (show g x y - c < g x y by linarith)
  filter_upwards [hr.eventually hu,hl] with z hz hz'
  change g z.1 ((2:ℝ) • y - z.2) < g x y + c at hz
  have hi := (h₂ z.1).2 (mem_univ z.2) (mem_univ ((2:ℝ) • y - z.2))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • z.2 + (1/2:ℝ) • ((2:ℝ) • y - z.2) = y by module,
    smul_eq_mul, smul_eq_mul] at hi
  change a < g z.1 z.2
  unfold c at hz hz'
  linarith

variable [Fintype I] [Fintype J]

private def rows (x y : I ⊕ J → ℝ) : Mat I J := Matrix.of ![x,y]

lemma RC.continuous {f : Mat I J → ℝ} (h : RC f) : Continuous f := by
  have h' : Continuous (fun z : (I ⊕ J → ℝ) × (I ⊕ J → ℝ) => f (rows z.1 z.2)) := by
    apply sep_cont (fun x y => f (rows x y))
    · intro y
      refine ⟨convex_univ, ?_⟩
      intro u _ v _ a b ha hb hab
      have hL : Linked (rows u y) (rows v y) := by
        refine ⟨![1,0], u-v, ?_⟩
        intro i j
        fin_cases i <;> simp [rows]
      have he : rows (a • u + b • v) y = a • rows u y + b • rows v y := by
        ext i j
        fin_cases i <;> simp [rows, ← add_mul, hab]
      dsimp only
      rw [he]
      exact h hL ha hb hab
    · intro x
      refine ⟨convex_univ, ?_⟩
      intro u _ v _ a b ha hb hab
      have hL : Linked (rows x u) (rows x v) := by
        refine ⟨![0,1], u-v, ?_⟩
        intro i j
        fin_cases i <;> simp [rows]
      have he : rows x (a • u + b • v) = a • rows x u + b • rows x v := by
        ext i j
        fin_cases i <;> simp [rows, ← add_mul, hab]
      dsimp only
      rw [he]
      exact h hL ha hb hab
  have hr (i : Fin 2) : Continuous (fun A : Mat I J => A i) := by
    exact continuous_pi fun j => continuous_id.matrix_elem i j
  have he (A : Mat I J) : rows (A 0) (A 1) = A := by ext i j; fin_cases i <;> rfl
  simpa only [Function.comp_def, he] using h'.comp ((hr 0).prodMk (hr 1))

omit [Fintype I] [Fintype J] in
private lemma rc_max {f g : Mat I J → ℝ} (hf : RC f) (hg : RC g) :
    RC (fun A => max (f A) (g A)) := by
  intro A B h a b ha hb hab
  exact max_le ((hf h ha hb hab).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    ((hg h ha hb hab).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

def LineAffine (g : Mat I J → ℝ) : Prop :=
  ∀ ⦃A B : Mat I J⦄, Linked A B → ∀ ⦃a b : ℝ⦄, a+b=1 →
    g (a • A + b • B) = a * g A + b * g B

omit [Fintype I] [Fintype J] in
lemma Linked.symm {A B : Mat I J} (h : Linked A B) : Linked B A := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨-u,v,fun i j => by rw [Pi.neg_apply, neg_mul, ← h, neg_sub]⟩

private def splice (D f g : Mat I J → ℝ) (A : Mat I J) :=
  if 0 < D A then max (f A) (g A) else f A

omit [Fintype I] [Fintype J] in
private lemma splice_cross {D f g : Mat I J → ℝ} (hD : LineAffine D)
    (hf : RC f) (hg : LineAffine g) (bd : ∀ z, D z = 0 → g z ≤ f z)
    {A B : Mat I J} (h : Linked A B) {a b : ℝ} (hb : 0 ≤ b)
    (hA : 0 < D A) (hB : D B ≤ 0) (hm : 0 < a * D A + b * D B) :
    a * g A + b * g B ≤ a * splice D f g A + b * splice D f g B := by
  let t := D A - D B
  have ht : 0 < t := by unfold t; linarith
  have ht' : -D B / t + D A / t = 1 := by rw [← add_div, div_eq_iff ht.ne']; unfold t; ring
  have hp := bd ((-D B / t) • A + (D A / t) • B)
    (by rw [hD h ht']; field_simp; ring)
  rw [hg h ht'] at hp
  have hj := hp.trans (hf h (div_nonneg (neg_nonneg.mpr hB) ht.le)
    (div_nonneg hA.le ht.le) ht')
  field_simp at hj
  have h1 : -D B * g A + D A * g B ≤ -D B * max (f A) (g A) + D A * f B := by
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (neg_nonneg.mpr hB)) (D A * f B))
    linarith only [hj]
  simp only [splice, hA, not_lt.mpr hB, ↓reduceIte]
  apply le_of_mul_le_mul_left _ hA
  linarith only [mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left (le_max_right (f A) (g A)) hm.le]

omit [Fintype I] [Fintype J] in
private lemma splice_rc {D f g : Mat I J → ℝ} (hD : LineAffine D)
    (hf : RC f) (hg : LineAffine g) (bd : ∀ z, D z = 0 → g z ≤ f z) :
    RC (splice D f g) := by
  intro A B h a b ha hb hab
  have hdom (z) : f z ≤ splice D f g z := by
    unfold splice
    split
    · exact le_max_left _ _
    · rfl
  have hf' := (hf h ha hb hab).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hdom A) ha) (mul_le_mul_of_nonneg_left (hdom B) hb))
  unfold splice at *
  rw [hD h hab]
  split
  case isFalse => exact hf'
  case isTrue hm =>
    refine max_le hf' ?_
    rw [hg h hab]
    rcases lt_or_ge 0 (D A) with hA|hA <;> rcases lt_or_ge 0 (D B) with hB|hB
    · simp only [hA, hB, ↓reduceIte]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    · exact splice_cross hD hf hg bd h hb hA hB hm
    · simpa only [splice, add_comm] using
        (splice_cross hD hf hg bd h.symm ha hB hA (a := b) (by rwa [add_comm]))
    · exact False.elim ((not_le.mpr hm) (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha hA) (mul_nonpos_of_nonneg_of_nonpos hb hB)))

private def Valid (T : Set ((I → ℝ) × (J → ℝ))) (f : Mat I J → ℝ) :=
  RC f ∧ ∀ p ∈ T, f (pt p.1 p.2) ≤ 0

private def body (T : Set ((I → ℝ) × (J → ℝ))) : Set (Mat I J) :=
  {A | ∀ f, Valid T f → f A ≤ 0}

private lemma body_closed (T : Set ((I → ℝ) × (J → ℝ))) : IsClosed (body T) := by
  have he : body T = ⋂ f : {f // Valid T f}, {A | f.val A ≤ 0} := by
    ext A
    simp only [body, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [he]
  exact isClosed_iInter fun f => isClosed_le f.property.1.continuous continuous_const

private lemma norm_rc : RC (fun A : Mat I J => ‖A‖) := by
  intro A B _ a b ha hb _
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])

omit [Fintype I] [Fintype J] in
lemma rc_sub_const {g : Mat I J → ℝ} (hg : RC g) (c : ℝ) :
    RC (fun A => g A - c) := by
  intro A B h a b ha hb hab
  have h' := hg h ha hb hab
  linear_combination h' + c * hab

private lemma body_compact (hf : T.Finite) : IsCompact (body T) := by
  obtain ⟨C,hC⟩ := (hf.image (fun p => ‖pt p.1 p.2‖)).bddAbove
  apply (isCompact_closedBall (0 : Mat I J) C).of_isClosed_subset (body_closed T)
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact sub_nonpos.mp (hA _ ⟨rc_sub_const norm_rc C, fun p hp =>
    sub_nonpos.mpr (hC (mem_image_of_mem _ hp))⟩)

omit [Fintype I] [Fintype J] in
private lemma valid_max {f g : Mat I J → ℝ} (hf : Valid T f) (hg : Valid T g) :
    Valid T (fun A => max (f A) (g A)) :=
  ⟨rc_max hf.1 hg.1, fun p hp => max_le (hf.2 p hp) (hg.2 p hp)⟩

omit [Fintype I] [Fintype J] in
private lemma valid_zero (T : Set ((I → ℝ) × (J → ℝ))) :
    Valid T (fun _ => 0) :=
  ⟨by intro A B h a b ha hb hab; simp, fun _ _ => le_rfl⟩

/-- A continuous function negative on the hull is dominated on any compact
part of its domain by one test valid at every terminal. -/
private lemma dominate {S : Set (Mat I J)} (hs : IsCompact S)
    {g : Mat I J → ℝ} (hg : Continuous g) (hn : ∀ A ∈ S, A ∈ body T → g A < 0) :
    ∃ f, Valid T f ∧ ∀ A ∈ S, g A ≤ f A := by
  refine hs.induction_on (p := fun V => ∃ f, Valid T f ∧ ∀ A ∈ V, g A ≤ f A)
    ⟨_, valid_zero T, by simp⟩ ?_ ?_ ?_
  · rintro V W hsub ⟨f,hf,h⟩
    exact ⟨f,hf,fun A hA => h A (hsub hA)⟩
  · rintro V W ⟨f,hf,hf'⟩ ⟨k,hk,hk'⟩
    refine ⟨_,valid_max hf hk,fun A hA => ?_⟩
    rcases hA with h|h
    · exact le_max_of_le_left (hf' A h)
    · exact le_max_of_le_right (hk' A h)
  · intro A hA
    have hex : ∃ f, Valid T f ∧ g A < f A := by
      by_cases h : A ∈ body T
      · exact ⟨_,valid_zero T, hn A hA h⟩
      change ¬∀ f, Valid T f → f A ≤ 0 at h
      push Not at h
      obtain ⟨f,hf,hpos⟩ := h
      obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, 0 ≤ c ∧ g A < c * f A := by
        refine ⟨max (g A / f A + 1) 0, le_max_right _ _, (div_lt_iff₀ hpos).mp ?_⟩
        exact lt_max_of_lt_left (by linarith)
      refine ⟨fun B => c * f B, ⟨?_,fun p hp => mul_nonpos_of_nonneg_of_nonpos hc (hf.2 p hp)⟩, hc'⟩
      intro B C h a b ha hb hab
      exact (mul_le_mul_of_nonneg_left (hf.1 h ha hb hab) hc).trans_eq (by ring)
    obtain ⟨f,hf,hlt⟩ := hex
    exact ⟨{z | g z < f z}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt hg hf.1.continuous).mem_nhds hlt),
      f, hf, fun z hz => (show g z < f z from hz).le⟩

private lemma boundary (hf : T.Finite) {D g : Mat I J → ℝ}
    (hD : LineAffine D) (hg : LineAffine g)
    (ht : ∀ p ∈ T, 0 < D (pt p.1 p.2) → g (pt p.1 p.2) ≤ 0)
    {A : Mat I J} (ha : A ∈ body T) (hd : 0 < D A) (hpos : 0 < g A) :
    ∃ B ∈ body T, D B = 0 ∧ 0 ≤ g B := by
  have rd : RC D := fun _ _ h _ _ _ _ hab => (hD h hab).le
  have rg : RC g := fun _ _ h _ _ _ _ hab => (hg h hab).le
  by_contra! he
  obtain ⟨C,hC⟩ := (hf.image (fun p => g (pt p.1 p.2) + ‖pt p.1 p.2‖)).bddAbove
  have hbar : Valid T (fun z => g z + ‖z‖ - C) := by
    refine ⟨rc_sub_const ?_ C,fun p hp => sub_nonpos.mpr (hC (mem_image_of_mem _ hp))⟩
    intro X Y h a b h1 h2 hab
    exact (add_le_add (rg h h1 h2 hab) (norm_rc h h1 h2 hab)).trans_eq (by ring)
  obtain ⟨f,hf',hdom⟩ := dominate
    ((isCompact_closedBall (0 : Mat I J) C).inter_right (isClosed_eq rd.continuous continuous_const))
    rg.continuous (T := T) (fun z hz h => he z h hz.2)
  let F := fun z => max (f z) (g z + ‖z‖ - C)
  have vF : Valid T F := valid_max hf' hbar
  have bd : ∀ z, D z = 0 → g z ≤ F z := by
    intro z hz
    by_cases hb : z ∈ Metric.closedBall 0 C
    · exact le_max_of_le_left (hdom z ⟨hb,hz⟩)
    · rw [Metric.mem_closedBall,dist_zero_right] at hb
      exact le_max_of_le_right (by linarith)
  have vv : Valid T (splice D F g) := by
    refine ⟨splice_rc hD vF.1 hg bd, ?_⟩
    intro p hp
    unfold splice
    split
    · exact max_le (vF.2 p hp) (ht p hp ‹_›)
    · exact vF.2 p hp
  have hh := ha _ vv
  simp only [splice,hd,↓reduceIte] at hh
  exact (not_le.mpr hpos) ((le_max_right _ _).trans hh)

private def minor (L : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ) (A : Mat I J) :=
  L (xs A 0) (ys A 1) - L (xs A 1) (ys A 0)

omit [Fintype I] [Fintype J] in
private lemma minor_pt (L : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) (y : J → ℝ) :
    minor L (pt x y) = L x y := by
  have h1 : xs (pt x y) 1 = 0 := by funext i; simp [xs, pt]
  simp [minor, h1, show xs (pt x y) 0 = x from rfl, show ys (pt x y) 1 = y from rfl]

omit [Fintype I] [Fintype J] in
private lemma minor_affine (L : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ) :
    LineAffine (minor L) := by
  intro A B h a b hab
  obtain ⟨u,v,w,hx,hy⟩ := h.factors
  have he : L (xs A 0 - xs B 0) (ys A 1 - ys B 1) =
      L (xs A 1 - xs B 1) (ys A 0 - ys B 0) := by
    rw [hx,hy,hx,hy]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [map_sub,LinearMap.sub_apply] at he
  rw [show a = 1 - b by linarith]
  simp only [minor, xs_mix,ys_mix,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul]
  linear_combination (b^2-b)*he

omit [Fintype I] [Fintype J] in
private lemma unembed {A : Mat I J} (ha : A ∈ body T) :
    pt (xs A 0) (ys A 1) = A := by
  have hz (i : Fin 2) (j : I ⊕ J) (h : ∀ p ∈ T, pt p.1 p.2 i j = 0) : A i j = 0 := by
    have hv : Valid T (fun C => |C i j|) := by
      refine ⟨?_,by intro p hp; simp [h p hp]⟩
      intro X Y h a b ha hb hab
      change |a * X i j + b * Y i j| ≤ _
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact abs_nonpos_iff.mp (ha _ hv)
  ext i j
  fin_cases i <;> cases j with
  | inl j => first | rfl | exact (hz _ _ (by intros; simp [pt])).symm
  | inr j => first | rfl | exact (hz _ _ (by intros; simp [pt])).symm

omit [Fintype I] [Fintype J] in
private lemma projected {A : Mat I J} (ha : A ∈ body T) :
    Hull T (xs A 0) (ys A 1) := by
  intro f hf ht
  rw [unembed ha]
  exact ha _ ⟨hf,ht⟩

omit [Fintype I] [Fintype J] in
private lemma affine_sub {f : Mat I J → ℝ} (h : LineAffine f) (c : ℝ) :
    LineAffine (fun A => f A - c) := by
  intro A B hAB a b hab
  dsimp only
  rw [h hAB hab]
  linear_combination c * hab

lemma Hull.cut (h : Hull T x y) (hf : T.Finite) (j : J)
    (L : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ)
    (ht : ∀ p ∈ T, 0 < p.2 j → L p.1 p.2 ≤ 0)
    (hy : 0 < y j) (hp : 0 < L x y) :
    ∃ u v, Hull T u v ∧ v j = 0 ∧ L x y / 2 ≤ L u v ∧
      ∀ (l : (I → ℝ) →ₗ[ℝ] ℝ) (a : ℝ), (∀ p ∈ T, 0 < p.2 j → l p.1 ≤ a) → l u ≤ a := by
  let m := minor L
  let c := L x y / 2
  let d := fun A : Mat I J => ys A 1 j
  let S : Set (Mat I J) := {A | A ∈ body T ∧ 0 < d A ∧ c ≤ m A}
  have hm : LineAffine m := minor_affine L
  have hd : LineAffine d := by intro A B _ a b _; rfl
  have cm : Continuous m := RC.continuous (fun _ _ h _ _ _ _ hab => (hm h hab).le)
  have cd : Continuous d := RC.continuous (fun _ _ h _ _ _ _ hab => (hd h hab).le)
  have hc : 0 < c := half_pos hp
  have ha : pt x y ∈ body T := fun f h' => h f h'.1 h'.2
  have hs : pt x y ∈ S := ⟨ha,hy,by unfold m c; rw [minor_pt]; linarith⟩
  have hb : closure S ⊆ body T := closure_minimal (fun _ h' => h'.1) (body_closed T)
  have hk := (body_compact hf).of_isClosed_subset isClosed_closure hb
  obtain ⟨A,hA,hmin⟩ := hk.exists_isMinOn ⟨pt x y,subset_closure hs⟩ cd.continuousOn
  have hd' : 0 ≤ d A := closure_minimal (t := {B | 0 ≤ d B})
    (fun _ (h' : _ ∈ S) => h'.2.1.le) (isClosed_le continuous_const cd) hA
  have hm' : c ≤ m A := closure_minimal (t := {B | c ≤ m B})
    (fun _ (h' : _ ∈ S) => h'.2.2) (isClosed_le continuous_const cm) hA
  have hzero : d A = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hd'
    let δ := d A / 2
    have hδ : 0 < δ := half_pos hpos
    have hδ' : δ < d A := half_lt_self hpos
    have ht' : ∀ p ∈ T, 0 < d (pt p.1 p.2) - δ → m (pt p.1 p.2) - c ≤ 0 := by
      intro p htp hdp
      change 0 < p.2 j - δ at hdp
      unfold m
      rw [minor_pt]
      exact sub_nonpos.mpr ((ht p htp (by linarith)).trans hc.le)
    obtain ⟨B,hB,hBd,hBm⟩ := boundary hf (affine_sub hd δ) (affine_sub hm c) ht' ha
      (sub_pos.mpr (hδ'.trans_le (hmin (subset_closure hs))))
      (by unfold m c; rw [minor_pt]; linarith)
    have he : d B = δ := sub_eq_zero.mp hBd
    have hsB : B ∈ S := ⟨hB,he.symm ▸ hδ,sub_nonneg.mp hBm⟩
    exact (not_le.mpr hδ') ((hmin (subset_closure hsB)).trans_eq he)
  refine ⟨xs A 0,ys A 1,projected (hb hA),hzero,?_,?_⟩
  · have he := minor_pt L (xs A 0) (ys A 1)
    rw [unembed (hb hA)] at he
    exact hm'.trans_eq he
  · intro l a hl
    have ct : Continuous (fun B : Mat I J => l (xs B 0)) :=
      l.continuous_of_finiteDimensional.comp
        (show Continuous (fun B : Mat I J => xs B 0) from
          continuous_pi fun i => continuous_id.matrix_elem (0 : Fin 2) (Sum.inl i : I ⊕ J))
    refine closure_minimal (s := S) (t := {B | l (xs B 0) ≤ a}) ?_
      (isClosed_le ct continuous_const) hA
    intro B hB
    exact (projected hB.1).prod' l (LinearMap.proj j) a 0 hl hB.2.1




omit [Fintype I] [Fintype J] in
lemma pt_cont : Continuous (fun p : (I → ℝ) × (J → ℝ) => pt p.1 p.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> cases j <;> simp [pt] <;> fun_prop

lemma hull_closed (T : Set ((I → ℝ) × (J → ℝ))) :
    IsClosed {p : (I → ℝ) × (J → ℝ) | Hull T p.1 p.2} := by
  have e : {p : (I → ℝ) × (J → ℝ) | Hull T p.1 p.2} =
      (fun p => pt p.1 p.2) ⁻¹' body T := by
    ext p
    exact ⟨fun h f hf => h f hf.1 hf.2,fun h f hf ht => h f ⟨hf,ht⟩⟩
  rw [e]
  exact (body_closed T).preimage pt_cont

lemma hull_compact (hf : T.Finite) :
    IsCompact {p : (I → ℝ) × (J → ℝ) | Hull T p.1 p.2} := by
  let d (A : Mat I J) := (xs A 0,ys A 1)
  have h : Continuous d := by
    exact (continuous_pi fun i => continuous_id.matrix_elem (0 : Fin 2) (Sum.inl i : I ⊕ J)).prodMk
      (continuous_pi fun j => continuous_id.matrix_elem (1 : Fin 2) (Sum.inr j : I ⊕ J))
  have e : {p : (I → ℝ) × (J → ℝ) | Hull T p.1 p.2} = d '' body T := by
    ext p
    constructor
    · intro hp
      exact ⟨pt p.1 p.2,fun f hf => hp f hf.1 hf.2,rfl⟩
    · rintro ⟨A,hA,rfl⟩
      exact projected hA
  rw [e]
  exact (body_compact hf).image h

end PrivateSampling.MatrixTest
end
end

/- ExampleRank -/
section
/-! Comparison with the usual rank-one line definition, using Mathlib matrix rank. -/
noncomputable section
namespace PrivateSampling.MatrixTest

variable {I J : Type} [Fintype I] [Fintype J]

private theorem rank_pos_of_ne_zero {D : Mat I J} (hD : D ≠ 0) :
    0 < D.rank := by
  obtain ⟨i,j,hn⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! he
    exact hD (by ext i j; exact he i j)
  let r : Fin 1 → Fin 2 := fun _ => i
  let c : Fin 1 → I ⊕ J := fun _ => j
  have hdet : (D.submatrix r c).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact hn
  have hle := D.rank_submatrix_le r c
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle
  exact hle

private theorem rank_minor_zero {D : Mat I J} (h : D.rank ≤ 1)
    (i i' : Fin 2) (j j' : I ⊕ J) :
    D i j * D i' j' = D i j' * D i' j := by
  let r : Fin 2 → Fin 2 := ![i,i']
  let c : Fin 2 → I ⊕ J := ![j,j']
  have hdet : (D.submatrix r c).det = 0 := by
    by_contra hn
    have hle := (D.rank_submatrix_le r c).trans h
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hle
    exact (by decide : ¬ 2 ≤ (1:ℕ)) hle
  rw [Matrix.det_fin_two, sub_eq_zero] at hdet
  exact hdet

theorem linked_iff_rank_le_one {A B : Mat I J} :
    Linked A B ↔ (A-B).rank ≤ 1 := by
  constructor
  · rintro ⟨u,v,h⟩
    have he : A-B = Matrix.vecMulVec u v := by
      ext i j
      exact h i j
    rw [he]
    exact Matrix.rank_vecMulVec_le u v
  · intro h
    let D := A-B
    by_cases he : ∀ i j, D i j = 0
    · exact ⟨0,0,fun i j => by simpa [D] using he i j⟩
    push Not at he
    obtain ⟨i,j,hij⟩ := he
    refine ⟨fun k => D k j, fun l => D i l / D i j, ?_⟩
    intro k l
    change D k l = D k j * (D i l / D i j)
    rw [← mul_div_assoc, eq_div_iff hij]
    exact rank_minor_zero (D := D) h k i l j

theorem rc_iff {f : Mat I J → ℝ} :
    RC f ↔ ∀ base direction : Mat I J, direction.rank = 1 →
      ConvexOn ℝ Set.univ (fun t : ℝ => f (base + t • direction)) := by
  constructor
  · intro h base direction hd
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have hd' : Linked direction 0 :=
      linked_iff_rank_le_one.mpr (by rw [sub_zero,hd])
    obtain ⟨u,v,huv⟩ := hd'
    have hL : Linked (base + s • direction) (base + t • direction) := by
      refine ⟨(s-t) • u, v, ?_⟩
      intro i j
      have he := huv i j
      simp only [Matrix.zero_apply,sub_zero] at he
      simp only [Matrix.add_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,he]
      ring
    have havg : base + (a • s + b • t) • direction =
        a • (base + s • direction) + b • (base + t • direction) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,add_smul,
        smul_smul,smul_smul,smul_eq_mul,smul_eq_mul]
    dsimp only
    rw [havg]
    exact h hL ha hb hab
  · intro h A B hL a b ha hb hab
    by_cases he : A = B
    · subst A
      rw [← add_smul,hab,one_smul,← add_mul,hab,one_mul]
    have hr : (A-B).rank = 1 :=
      le_antisymm (linked_iff_rank_le_one.mp hL) (rank_pos_of_ne_zero (sub_ne_zero.mpr he))
    have hc := (h B (A-B) hr).2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) ha hb hab
    have havg : B + a • (A-B) = a • A + b • B := by
      calc
        _ = (a+b) • B + a • (A-B) := by rw [hab,one_smul]
        _ = _ := by module
    simpa only [smul_eq_mul,mul_one,mul_zero,add_zero,one_smul,zero_smul,
      add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,havg] using hc

end PrivateSampling.MatrixTest
end
end
end

/-! ## GeometryLaminateEdge -/
section
/-!
Rank-one necessity at *all* synchronized graph points. The shape restrictions
from separately convex geometry require only products of affine positive parts,
which have ambient rank-one convex extensions. The additional cutting test is
a sum of minors, made bilinear by the total-mass identity.
-/
noncomputable section
namespace PrivateSampling

lemma MatrixTest.Hull.leftFace {X Y : Type} [Fintype X] [Fintype Y]
    {T : Set (Pair X Y)} {x : X → ℝ} {y : Y → ℝ} (h : MatrixTest.Hull T x y)
    {j : Y} (hy : 0 < y j) : LeftFace T j x :=
  fun l a ht => h.prod' l (LinearMap.proj j) a 0 ht hy

namespace Graph
open Set
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
variable {x : RawX m} {y : I → ℝ} {i k : I}

lemma rank_hull_totals {x : RawX m} {y : I → ℝ} (h : MatrixTest.Hull G.terminals x y) :
    totalX x = 1 ∧ totalY y = 1 := by
  constructor
  · apply le_antisymm
    · exact h.prod' totalX 0 1 (-1) (fun p hp _ => (G.terminal_totals p hp).1.le) (by simp)
    · have hn := h.prod' (-totalX) 0 (-1) (-1)
        (fun p hp _ => by simp [(G.terminal_totals p hp).1]) (by simp)
      simpa using hn
  · apply le_antisymm
    · exact h.prod 0 totalY (-1) 1 (fun p hp _ => (G.terminal_totals p hp).2.le) (by simp)
    · have hn := h.prod 0 (-totalY) (-1) (-1)
        (fun p hp _ => by simp [(G.terminal_totals p hp).2]) (by simp)
      simpa using hn

lemma rank_hull_mass_nonneg (h : MatrixTest.Hull G.terminals x y) (hm : 0 < mass i x) (hki : k ≠ i) :
    0 ≤ y k := by
  let r : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  have ht : ∀ p ∈ G.terminals, 0 < mass i p.1 → 0 ≤ r p.2 := by
    intro p hp hx
    change 0 ≤ p.2 k
    rcases G.terminal_pos_mass p hp hx with he|⟨j,_,he⟩
    · simp [he,hki]
    · simp [he,Y,hki]
      split <;> norm_num
  have hn := h.prod (mass i) (-r) 0 0 (fun p hp hx => by simpa using ht p hp hx) hm
  simpa [r] using hn

lemma rank_hull_mass_zero (h : MatrixTest.Hull G.terminals x y) (hm : 0 < mass i x) (hki : k ≠ i)
    (hn : i ∉ G.out k) : y k = 0 := by
  let r : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  refine le_antisymm (h.prod (mass i) r 0 0 ?_ hm) (G.rank_hull_mass_nonneg h hm hki)
  intro p hp hx
  change p.2 k ≤ 0
  rcases G.terminal_pos_mass p hp hx with he|⟨j,hj,he⟩
  · simp [he,hki]
  · have hkj : k ≠ j := fun he => hn (he ▸ hj)
    simp [he,Y_other hkj hki]

lemma rank_tax_nonneg_coord (h : MatrixTest.Hull G.terminals x y) (hf : LeftFace G.terminals i x)
    (hk : k ∈ G.outside i) : 0 ≤ y k := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < mass j x := by
    by_contra! he
    have hsum := Finset.sum_nonpos (s := Finset.univ) (fun j _ => he j)
    rw [← totalX_apply, (G.rank_hull_totals h).1] at hsum
    exact one_pos.not_ge hsum
  apply G.rank_hull_mass_nonneg h hj
  intro he
  subst j
  obtain ⟨hne,hn⟩ := (G.outside_iff _ _).mp hk
  simp [mass_apply,G.face_off hf hne hn] at hj

lemma rank_tax_nonneg (h : MatrixTest.Hull G.terminals x y) (hf : LeftFace G.terminals i x) :
    0 ≤ G.tax i y := by
  rw [G.tax_apply]
  exact Finset.sum_nonneg fun _ hj => G.rank_tax_nonneg_coord h hf hj

lemma rank_tax_zero_coord (h : MatrixTest.Hull G.terminals x y) (hf : LeftFace G.terminals i x)
    (hz : G.tax i y = 0) (hk : k ∈ G.outside i) : y k = 0 := by
  have hl := Finset.single_le_sum (f := fun j => y j) (fun j hj => G.rank_tax_nonneg_coord h hf hj) hk
  rw [← G.tax_apply,hz] at hl
  exact le_antisymm hl (G.rank_tax_nonneg_coord h hf hk)

def rank_front (i : I) : Set (Pair (Idx m) I) :=
  {z | MatrixTest.Hull G.terminals z.1 z.2 ∧ z.2 i = 0 ∧ LeftFace G.terminals i z.1}

lemma rank_compact_front (i : I) : IsCompact (G.rank_front i) := by
  have cd : Continuous (fun z : Pair (Idx m) I => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (MatrixTest.hull_compact G.terminals_finite).inter_right
    ((isClosed_eq cd continuous_const).inter (leftFace_closed G.terminals i))

lemma rank_isolate (hk : k ∈ G.out i)
    (h : MatrixTest.Hull G.terminals x y) (hi : y i = 0) (hf : LeftFace G.terminals i x)
    (ht : G.tax i y = 0) (hy : y k ≠ 0) :
    x = E k (block k x) ∧ y = e k := by
  have hz : block i x = 0 := by
    apply block_zero (G.face_nonneg hf)
    exact le_of_not_gt fun hm => hy (G.rank_hull_mass_zero h hm (G.ne_edge hk) (G.norev hk))
  have hother (j : I) (hj : j ≠ k) : block j x = 0 := by
    by_cases hji : j = i
    · subst j
      exact hz
    by_cases hjs : j ∈ G.out i
    · exact block_zero (G.face_successor_nonneg hf hz hjs)
        (le_of_not_gt fun hm => hy (G.rank_hull_mass_zero h hm hj.symm (G.siblings hjs hk)))
    exact G.face_off hf hji hjs
  have he : x = E k (block k x) := by
    apply blocks_ext
    intro j
    by_cases hj : j = k
    · subst j
      rw [block_self]
    · rw [hother j hj,block_other hj]
  have hm : 0 < mass k x := by
    have hs := (G.rank_hull_totals h).1
    rw [he,totalX_E] at hs
    rw [mass_apply,hs]
    exact one_pos
  have hrest (j : I) (hj : j ≠ k) : y j = 0 := by
    by_cases hji : j = i
    · exact hji.symm ▸ hi
    by_cases hjs : j ∈ G.out i
    · exact G.rank_hull_mass_zero h hm hj (G.siblings hk hjs)
    exact G.rank_tax_zero_coord h hf ht ((G.outside_iff _ _).mpr ⟨hji,hjs⟩)
  have hyk := (G.rank_hull_totals h).2
  rw [totalY_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun j _ hj => hrest j hj)] at hyk
  refine ⟨he,funext fun j => ?_⟩
  by_cases hj : j = k
  · subst j
    simp [hyk]
  · simp [hrest j hj,hj]

def minor_test (i k : I) (l : Reg m k →ₗ[ℝ] ℝ) (t : ℝ) :
    RawX m →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  (l.comp (block k)).smulRight ((LinearMap.proj k : (I → ℝ) →ₗ[ℝ] ℝ) + (2:ℝ)⁻¹ • LinearMap.proj i) +
    ((l.comp (G.M i k)).comp (block i)).smulRight ((G.c/2) • (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ)) -
    (totalX (m:=m)).smulRight (t • G.tax i)

lemma minor_test_eval (i k : I) (l : Reg m k →ₗ[ℝ] ℝ) (t : ℝ)
    (x : RawX m) (y : I → ℝ) (hs : totalX x = 1) :
    G.minor_test i k l t x y = G.test i k l (x,y) - t * G.tax i y := by
  simp only [minor_test,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul,hs,test]
  ring

lemma rank_vanish_tax (h : MatrixTest.Hull G.terminals x y) (hy : 0 < y i)
    (hk : k ∈ G.out i) (l : Reg m k →ₗ[ℝ] ℝ) (hp : 0 < G.test i k l (x,y))
    (htax : G.tax i y = 0) :
    ∃ z ∈ G.rank_front i, G.tax i z.2 = 0 ∧ 0 < G.test i k l z := by
  let L := G.test i k l
  let R : Pair (Idx m) I → ℝ := fun z => G.tax i z.2
  have cr : Continuous R := (G.tax i).continuous_of_finiteDimensional.comp continuous_snd
  have hn : ∀ z ∈ G.rank_front i, 0 ≤ R z := fun _ hz => G.rank_tax_nonneg hz.1 hz.2.2
  have hall : ∀ t : ℝ, 0 ≤ t → ∃ z ∈ G.rank_front i, L (x,y)/2 + t * R z ≤ L z := by
    intro t _
    have hv : G.minor_test i k l t x y = L (x,y) := by
      rw [G.minor_test_eval _ _ _ _ _ _ (G.rank_hull_totals h).1,htax,mul_zero,sub_zero]
    have hz : ∀ p ∈ G.terminals, 0 < p.2 i → G.minor_test i k l t p.1 p.2 ≤ 0 := by
      intro p hp' hi
      have he : G.tax i p.2 = 0 := by
        rcases G.terminal_pos_y p hp' hi with ⟨a,rfl⟩|⟨k,hk,a,rfl⟩
        · exact G.tax_e _
        · exact G.tax_Y hk
      rw [G.minor_test_eval _ _ _ _ _ _ (G.terminal_totals p hp').1,he,
        G.test_terminal hk l p hp' hi,mul_zero,sub_zero]
    obtain ⟨u,v,hz₁,hz₂,hz₃,hz₄⟩ :=
      h.cut G.terminals_finite i (G.minor_test i k l t) hz hy (hv.symm ▸ hp)
    rw [hv,G.minor_test_eval _ _ _ _ _ _ (G.rank_hull_totals hz₁).1] at hz₃
    exact ⟨(u,v),⟨hz₁,hz₂,hz₄⟩,le_sub_iff_add_le.mp hz₃⟩
  obtain ⟨z,hz,he,hl'⟩ := remove_penalty (G.rank_compact_front i) L R
    (G.test_continuous i k l) cr hn _ hall
  exact ⟨z,hz,he,(half_pos hp).trans_le hl'⟩

lemma rank_witness {b : Reg m i} (h : MatrixTest.Hull G.terminals (E i b) (e i))
    (hk : k ∈ G.out i) (l : Reg m k →ₗ[ℝ] ℝ) (hp : 0 < l (G.M i k b)) :
    ∃ b' : Reg m k, MatrixTest.Hull G.terminals (E k b') (e k) ∧ 0 < l b' := by
  have ht : 0 < G.test i k l (E i b,e i) := by
    simp [test,block_other (G.ne_edge hk)]
    exact mul_pos G.pos hp
  obtain ⟨⟨x,y⟩,⟨hxy,hi,hface⟩,hr,hl⟩ :=
    G.rank_vanish_tax h (i:=i) (by simp) hk l ht (G.tax_e i)
  change y i = 0 at hi
  simp only [test,hi,zero_div,add_zero,mul_zero] at hl
  have hne : y k ≠ 0 := by
    intro he
    simp [he] at hl
  obtain ⟨he,hv⟩ := G.rank_isolate hk hxy hi hface hr hne
  refine ⟨block k x,?_,?_⟩
  · rw [← he,← hv]
    exact hxy
  · change y = e k at hv
    simpa [hv] using hl

lemma rank_hull_sum {b : Reg m i} (h : MatrixTest.Hull G.terminals (E i b) (e i)) : ∑ a, b a = 1 := by
  simpa using (G.rank_hull_totals h).1

lemma rank_slice_convex (i : I) :
    Convex ℝ {b : Reg m i | MatrixTest.Hull G.terminals (E i b) (e i)} := by
  intro b hb v hv a d ha hd had g hg ht
  rw [map_add,map_smul,map_smul]
  exact ((hg.left (e i)).2 (mem_univ _) (mem_univ _) ha hd had).trans
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hb g hg ht))
      (mul_nonpos_of_nonneg_of_nonpos hd (hv g hg ht)))

lemma rank_slice_closed (i : I) :
    IsClosed {b : Reg m i | MatrixTest.Hull G.terminals (E i b) (e i)} := by
  have he : Continuous (fun b : Reg m i => (E i b,e i)) :=
    (E (m:=m) i).continuous_of_finiteDimensional.prodMk continuous_const
  exact (MatrixTest.hull_closed G.terminals).preimage he

/-- One specific edge, without restricting any competing predecessors. -/
theorem rank_edge {b : Reg m i} (h : MatrixTest.Hull G.terminals (E i b) (e i)) (hk : k ∈ G.out i) :
    MatrixTest.Hull G.terminals (E k (G.M i k b)) (e k) := by
  by_contra hn
  obtain ⟨l,r,hl,hgt⟩ := geometric_hahn_banach_closed_point (G.rank_slice_convex k)
    (G.rank_slice_closed k) (x:=G.M i k b) hn
  let s : Reg m k →ₗ[ℝ] ℝ := ∑ a : Fin (m k), LinearMap.proj a
  have hs (v : Reg m k) : s v = ∑ a, v a := by simp [s,LinearMap.sum_apply]
  let L := l.toLinearMap - r • s
  have hpos : 0 < L (G.M i k b) := by
    simpa [L,smul_eq_mul,hs,G.preserve hk,G.rank_hull_sum h] using sub_pos.mpr hgt
  obtain ⟨v,hv,hL⟩ := G.rank_witness h hk L hpos
  have hh : r < l v := by simpa [L,smul_eq_mul,hs,G.rank_hull_sum hv] using hL
  exact (hl v hv).not_ge hh.le

theorem rank_necessary {b : Reg m i} (h : MatrixTest.Hull G.terminals (E i b) (e i)) : G.Legal i b := by
  intro j v p
  have hv : MatrixTest.Hull G.terminals (E j v) (e j) := by
    induction p with
    | start => exact h
    | step _ he ih => exact G.rank_edge ih he
  refine ⟨fun a => ?_,G.rank_hull_sum hv⟩
  simpa using G.face_nonneg (hv.leftFace (j:=j) (by simp)) a


/-- Equivalence for the synchronized slice in all the graph constructions. -/
theorem rank_hull_iff (i : I) (b : Reg m i) :
    MatrixTest.Hull G.terminals (E i b) (e i) ↔ Hull G.terminals (E i b) (e i) := by
  refine ⟨fun h => G.sufficient (G.rank_necessary h),?_⟩
  intro h g hg ht
  exact h (fun p => g (MatrixTest.pt p.1 p.2))
    ⟨hg.continuous.comp MatrixTest.pt_cont,hg.left,hg.right⟩ ht

end Graph
end PrivateSampling
end
end

/-! ## GeometryLaminatePositive -/
section
/-! Jensen's inequality with the prescribed masses. The difference between
the current test and its linear prediction contracts at every legal split. -/
noncomputable section
namespace PrivateSampling.Graph
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)
  (W : RawX m →ₗ[ℝ] RawX m) (g : Pair (Idx m) I → ℝ)

def price (i : I) : Reg m i →ₗ[ℝ] ℝ :=
  ∑ z, g (G.target z) • G.prediction W i z

lemma price_apply (i : I) (b : Reg m i) :
    G.price W g i b = ∑ z, G.prediction W i z b * g (G.target z) := by
  simp [price,LinearMap.sum_apply,mul_comm]

omit [Fintype I] [DecidableEq I] in
private lemma evaluate_aux {X Z : Type} [Fintype X] [Fintype Z]
    (p : X → ℝ) (l : X → Z) (w : Z → ℝ) [DecidableEq Z] :
    (∑ z, (∑ a, p a * (if l a = z then (1:ℝ) else 0)) * w z) =
    ∑ a, p a * w (l a) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma price_rec (hi : ∀ x, W (G.residual x) = x) (i : I) (b : Reg m i) :
    G.price W g i b = (∑ a, ((1-G.C i)*b a) * g (G.A i a)) +
      ∑ k : G.Succ i, G.c * ((1/2:ℝ) * (∑ a, G.M i k.val b a * g (B i k.val a)) +
        (1/2:ℝ) * G.price W g k.val (G.M i k.val b)) := by
  rw [G.price_apply]
  simp only [G.prediction_rec W hi i _ b,add_mul,Finset.sum_add_distrib]
  congr 1
  · exact evaluate_aux (fun a => (1-G.C i)*b a) (G.labelA i) (fun z => g (G.target z))
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc,← Finset.mul_sum]
    congr 1
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    rw [G.price_apply]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp

private lemma price_edge {i : I} (k : G.Succ i) (b : Reg m k.val) (h : G.Legal k.val b)
    (hg : SepConv g) {D : ℝ} (hd : g (S k.val b) - G.price W g k.val b ≤ D) :
    g (E k.val b,e i) ≤ (1/2:ℝ) * (∑ a, b a * g (B i k.val a)) +
      (1/2:ℝ) * G.price W g k.val b + (1/2:ℝ)*D := by
  have hj := (hg.left (Y i k.val)).map_sum_le (p := fun a => E k.val (f a))
    (fun a _ => h.simplex.1 a) h.simplex.2 (fun _ _ => Set.mem_univ _)
  have he : ∑ a, b a • E k.val (f a) = E k.val b := by
    simp_rw [← map_smul]
    rw [← map_sum,expand_basis]
  rw [he] at hj
  have h2 := (hg.right (E k.val b)).2 (Set.mem_univ (Y i k.val)) (Set.mem_univ (e k.val))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • Y i k.val + (1/2:ℝ) • e k.val = e i from funext (splitY i k.val)] at h2
  simp only [smul_eq_mul] at h2 hj
  unfold S at hd
  unfold B
  linarith only [hj,h2,hd]

private lemma price_step (hi : ∀ x, W (G.residual x) = x) (hg : SepConv g)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i (b : Reg m i), G.Legal i b → g (S i b) - G.price W g i b ≤ D)
    (i : I) (b : Reg m i) (h : G.Legal i b) :
    g (S i b) - G.price W g i b ≤ (1/2:ℝ)*D := by
  let w : Fin (m i) ⊕ G.Succ i → ℝ := Sum.elim (fun a => (1-G.C i)*b a) (fun _ => G.c)
  let p : Fin (m i) ⊕ G.Succ i → RawX m :=
    Sum.elim (fun a => G.X i (f a)) (fun k => E k.val (G.M i k.val b))
  have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ w j := by
    cases j with
    | inl a => exact mul_nonneg (G.one_sub_C_pos _).le (h.simplex.1 _)
    | inr k => exact G.pos.le
  have hs : ∑ j, w j = 1 := by
    rw [Fintype.sum_sum_type]
    exact G.first_total _ b h.simplex.2
  have he : ∑ j, w j • p j = E i b := by
    rw [Fintype.sum_sum_type]
    exact G.splitX_vec i b
  have hj := (hg.left (e i)).map_sum_le (p:=p) hn hs (fun _ _ => Set.mem_univ _)
  rw [he,Fintype.sum_sum_type] at hj

  rw [sub_le_iff_le_add',G.price_rec W g hi]
  refine hj.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  let Q := fun k : G.Succ i => (1/2:ℝ) *
      (∑ a, G.M i k.val b a * g (B i k.val a)) +
      (1/2:ℝ)*G.price W g k.val (G.M i k.val b)
  calc
    _ ≤ ∑ k : G.Succ i, G.c * (Q k + (1/2:ℝ)*D) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (G.price_edge W g k _ (h.next k.property) hg (hd _ _ (h.next k.property))) G.pos.le
    _ ≤ _ := by
      simp only [Q,mul_add,Finset.sum_add_distrib]
      apply add_le_add le_rfl
      rw [← Finset.sum_mul,G.mass_out]
      exact mul_le_of_le_one_left (by positivity) (G.small i).le

theorem legal_jensen (G : Graph I m) {i : I} {b : Reg m i} (h : G.Legal i b)
    (W : RawX m →ₗ[ℝ] RawX m) (hi : ∀ x, W (G.residual x) = x)
    (g : Pair (Idx m) I → ℝ) (hg : SepConv g) :
    g (S i b) ≤ ∑ z, G.prediction W i z b * g (G.target z) := by
  rw [← G.price_apply,← sub_nonpos]
  obtain ⟨B,hB⟩ := (Set.finite_range (fun j : Idx m =>
    g (S j.1 (f j.2)) - G.price W g j.1 (f j.2))).bddAbove
  let D := max B 1
  have hD : 0 < D := lt_max_of_lt_right one_pos
  have hub : ∀ n : ℕ, ∀ j (v : Reg m j), G.Legal j v →
      g (S j v) - G.price W g j v ≤ ((1/2:ℝ)^n)*D := by
    intro n
    induction n with
    | zero =>
      intro j v hv
      simp only [pow_zero,one_mul]
      have hj := (hg.left (e j)).map_sum_le (p := fun a => E j (f a))
        (fun a _ => hv.simplex.1 a) hv.simplex.2 (fun _ _ => Set.mem_univ _)
      have he : ∑ a, v a • E j (f a) = E j v := by
        simp_rw [← map_smul]
        rw [← map_sum,expand_basis]
      have hp : ∑ a, v a • G.price W g j (f a) = G.price W g j v := by
        simp_rw [← map_smul]
        rw [← map_sum,expand_basis]
      rw [he] at hj
      calc
        _ ≤ ∑ a, v a • (g (S j (f a)) - G.price W g j (f a)) := by
          simp only [smul_sub,Finset.sum_sub_distrib,hp]
          exact sub_le_sub hj le_rfl
        _ ≤ ∑ a, v a * D := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            ((hB ⟨⟨j,a⟩,rfl⟩).trans (le_max_left _ _)) (hv.simplex.1 a)
        _ = D := by rw [← Finset.sum_mul,hv.simplex.2,one_mul]
    | succ n ih =>
      intro j v hv
      rw [pow_succ',mul_assoc]
      exact G.price_step W g hi hg (by positivity) ih _ _ hv
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hp hD) (show (1/2:ℝ) < 1 by norm_num)
  exact ((lt_div_iff₀ hD).mp hn).not_ge (hub n _ _ h)

end PrivateSampling.Graph
end
end

/-! ## GeometryLaminateMeasure -/
section
/-!
Finite probability measures, with Jensen tested against every real-valued
function convex on all matrix lines of rank one. The weights are prescribed.
-/
noncomputable section
namespace PrivateSampling

namespace MatrixTest
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Jensen at the actual barycenter, with Mathlib's matrix rank. -/
def Laminate (T : Z → Mat X Y) (w : Z → ℝ) : Prop :=
  (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    ∀ g : Mat X Y → ℝ,
    (∀ B D : Mat X Y, D.rank = 1 → ConvexOn ℝ Set.univ (fun t : ℝ => g (B + t • D))) →
      g (∑ z, w z • T z) ≤ ∑ z, w z * g (T z)

end MatrixTest

namespace Graph
open MatrixTest

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)

def atoms (z : G.Label) := pt (G.target z).1 (G.target z).2

lemma barycenter {i : I} {b : Reg m i} {h : RawX m}
    (hf : G.residual h = E i b) (hb : ∑ a, b a = 1) :
    ∑ z, G.payout z h • G.atoms z = pt (E i b) (e i) := by
  have hx (x : Idx m) : ∑ z, G.payout z h * (G.target z).1 x = E i b x := by
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => G.normalize_tensor h i b hf x y)
    rw [Finset.sum_comm] at hs
    simpa only [← Finset.mul_sum,G.sum_target_y,show ∑ y, e i y = 1 by simp,mul_one] using hs
  have hy (y : I) : ∑ z, G.payout z h * (G.target z).2 y = e i y := by
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => G.normalize_tensor h i b hf x y)
    rw [Finset.sum_comm] at hs
    simpa only [← Finset.sum_mul,← Finset.mul_sum,G.sum_target_x,sum_E,hb,mul_one,one_mul]
      using hs
  ext j a
  fin_cases j <;> cases a <;> simp [Matrix.sum_apply,atoms,pt,hx,hy]

theorem prescribed_iff {i : I} {b : Reg m i} (W : RawX m →ₗ[ℝ] RawX m)
    (hi : ∀ x, W (G.residual x) = x) (hr : ∀ x, G.residual (W x) = x)
    (hb : ∑ a, b a = 1) (hw : ∀ z, 0 ≤ G.prediction W i z b) :
    Laminate G.atoms (fun z => G.prediction W i z b) ↔ G.Legal i b := by
  have hc : ∑ z, G.prediction W i z b • G.atoms z = pt (E i b) (e i) :=
    G.barycenter (hr _) hb
  constructor
  · intro h
    apply G.rank_necessary
    intro f hf ht
    have hj := h.2.2 f (rc_iff.mp hf)
    rw [hc] at hj
    exact hj.trans (Finset.sum_nonpos fun z _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw z) (ht _ (by rw [G.terminal_range]; exact ⟨z,rfl⟩)))
  · intro hl
    refine ⟨hw,G.normalize_mass _ i b (hr _) hb,fun f hf => ?_⟩
    rw [hc]
    have hg := rc_iff.mpr hf
    exact G.legal_jensen hl W hi (fun p => f (pt p.1 p.2))
      ⟨hg.continuous.comp pt_cont,hg.left,hg.right⟩

end Graph
end PrivateSampling
end
end

/-! ## GeometryLaminateFixed -/
section
/-!
The 21-vertex source-free family as a fixed list of rational matrices.
Only the rational probability weights vary. On the image all atoms are
present, including on negative instances.
-/
noncomputable section
set_option maxRecDepth 4000
namespace PrivateSampling.Reduction.Fixed
open MatrixTest

def matrices (A : Machine) : Out → Mat (Idx dim) Node := (graph A).atoms

lemma matrices_rat (A : Machine) (z : Out) (i : Fin 2) (j : Idx dim ⊕ Node) :
    IsR (matrices A z i j) := by
  fin_cases i <;> cases j with
  | inl x => first | exact rat_target_x A z x | exact IsR.zero
  | inr y => first | exact rat_target_y A z y | exact IsR.zero

lemma columns : Fintype.card (Idx dim ⊕ Node) = 189 := by
  rw [Fintype.card_sum,card_x,card_y]

lemma weight_prob (A : Machine) {π : Dist} (hp : Prob π) : IsPosProb (weight A π) :=
  ⟨⟨fun z => (weight_pos A hp z).le,
    (graph A).normalize_mass _ first (reg π) (visits_residual A π) (reg_sum hp)⟩,weight_pos A hp⟩

theorem laminate_iff (A : Machine) {π : Dist} (hp : Prob π) :
    Laminate (matrices A) (weight A π) ↔ A.Safe π :=
  ((graph A).prescribed_iff (i:=first) (b:=reg π) (inverse A)
    (left_inverse A) (right_inverse A) (reg_sum hp) (fun z => (weight_pos A hp z).le)).trans
    (legal_iff A hp)

/-- Rational point queries in a fixed rank-one convex hull, restricted to
the two disjoint blocks of the matrix embedding. No weights are supplied. -/
theorem matrix_hull_not_re (A : Machine) (ha : Hard A)
    {m : ℕ} (e : Fin m ≃ Idx dim ⊕ Node) :
    ¬ REPred fun t => MatrixTest.Hull (graph A).terminals
      (query e t).1 (query e t).2 := by
  intro h
  obtain ⟨F,hF,rF⟩ := root_prim e
  have hcomp : REPred fun p => MatrixTest.Hull (graph A).terminals
      (query e (F p)).1 (query e (F p)).2 := Partrec.comp h hF.to_comp
  apply fixed_hull_not_re A ha
  refine (re_guard simplex_prim.computablePred hcomp).of_eq fun p => and_congr_right ?_
  intro hp
  rw [rF p hp]
  exact (graph A).rank_hull_iff first (reg (realVec p))

def readWeights {m : ℕ} (e : Fin m ≃ Out) (t : Fin m → RatCode) : Out → ℝ :=
  fun z => realVec t (e.symm z)

lemma weights_prim (A : Machine) {m : ℕ} (e : Fin m ≃ Out) :
    ∃ F : (Letter → RatCode) → Fin m → RatCode, Primrec F ∧
      ∀ p, simplex (readVec p) → readWeights e (F p) = weight A (realVec p) := by
  have hr (i : Letter) (z : Out) : ∃ q : ℚ, (q : ℝ) = weight A (pureStart i) z :=
    weight_rat A i z
  choose a ha using hr
  let f (p : Letter → RatCode) (j : Fin m) : ℚ := ∑ i, readVec p i * a i (e j)
  have hf (j : Fin m) : HasCode fun p => f p j :=
    HasCode.sum Finset.univ (f := fun i p => readVec p i * a i (e j))
      fun i => (HasCode.coord i).mul (HasCode.const _)
  obtain ⟨F,hF,rF⟩ := HasCode.vec (f := f) hf
  refine ⟨F,hF,fun p hp => ?_⟩
  funext z
  have hw : Prob (realVec p) := prob_start hp
  rw [weight_mix A hw]
  simp only [readWeights,realVec,rF,f,Equiv.apply_symm_apply,Rat.cast_sum,Rat.cast_mul,ha]

/-- The candidate can be any predicate on codes. It only has to answer correctly
for probability weights with the indicated uniform strictly positive lower bound. -/
def NoLaminateRecognizer (T : Out → Mat (Idx dim) Node) :=
  ∀ (m : ℕ) (e : Fin m ≃ Out) (P : (Fin m → RatCode) → Prop),
    (∀ t, IsPosProb (readWeights e t) → (∀ z, floorMass ≤ readWeights e t z) →
      (P t ↔ Laminate T (readWeights e t))) → ¬ REPred P

theorem laminate_not_re (A : Machine) (ha : Hard A) : NoLaminateRecognizer (matrices A) := by
  intro m e P hP hp
  obtain ⟨F,hF,rF⟩ := weights_prim A e
  have hcomp : REPred fun p => P (F p) := Partrec.comp hp hF.to_comp
  apply A.safe_not_re ha
  refine (re_guard simplex_prim.computablePred hcomp).of_eq fun p => and_congr_right ?_
  intro h
  have hw : Prob (realVec p) := prob_start h
  have hm := hP (F p)
  rw [rF p h] at hm
  exact (hm (weight_prob A hw) (weight_bound A hw)).trans (laminate_iff A hw)

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryLaminateInjective -/
section
noncomputable section
namespace PrivateSampling.Graph
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (G : Graph I m)

omit [Fintype I] in
private lemma base_ne_pair (i j k : I) (h : k ≠ j) : e i ≠ Y j k := by
  intro he
  have hv := congrFun he k
  rw [Y_target h] at hv
  by_cases hi : k = i <;> norm_num [e,Pi.single_apply,hi] at hv

omit [Fintype I] in
private lemma pair_unique {i j k l : I} (hk : k ≠ i) (hl : l ≠ j)
    (h : Y i k = Y j l) : i = j ∧ k = l := by
  have hy := congrFun h i
  rw [Y_self hk] at hy
  have hij : i = j := by
    by_contra hne
    by_cases hh : i = l
    · subst l; rw [Y_target hl] at hy; norm_num at hy
    · rw [Y_other hne hh] at hy; norm_num at hy
  refine ⟨hij,?_⟩
  subst j
  by_contra hne
  have hv := congrFun h k
  rw [Y_target hk,Y_other hk hne] at hv
  norm_num at hv

lemma target_injective : Function.Injective G.target := by
  have hn (i : I) (k : G.Succ i) : k.val ≠ i :=
    fun h => G.ne_edge k.property h
  rintro (⟨i,a⟩|⟨i,k,a⟩) (⟨j,b⟩|⟨j,l,b⟩) h
  · have hy : e i = e j := congrArg Prod.snd h
    have hij : i = j := by
      by_contra hne
      have := congrFun hy i
      simp [e,hne] at this
    subst j
    have hx : G.X i (f a) = G.X i (f b) := congrArg Prod.fst h
    have hv := congrArg (block i) hx
    rw [G.block_X_self,G.block_X_self] at hv
    have he : a = b := by
      by_contra hne
      have hh := congrFun hv a
      simp [f,hne,(G.one_sub_C_pos i).ne'] at hh
    subst b
    rfl
  · exact False.elim (base_ne_pair i j _ (hn j l) (congrArg Prod.snd h))
  · exact False.elim (base_ne_pair j i _ (hn i k) (congrArg Prod.snd h.symm))
  · obtain ⟨hij,hkl⟩ := pair_unique (hn i k) (hn j l) (congrArg Prod.snd h)
    subst j
    have he : k = l := Subtype.ext hkl
    subst l
    have hx : E k.val (f a) = E k.val (f b) := congrArg Prod.fst h
    have hv := congrArg (block k.val) hx
    rw [block_self,block_self] at hv
    have he : a = b := by
      by_contra hne
      have hh := congrFun hv a
      simp [f,hne] at hh
    subst b
    rfl

end PrivateSampling.Graph
end
end

/-! ## GeometryLaminate -/
section
/-! The fixed-support laminate recognition theorem. -/
noncomputable section
namespace PrivateSampling.Reduction.Fixed
open MatrixTest

theorem matrices_injective (A : Machine) : Function.Injective (matrices A) := by
  intro z w hz
  apply (graph A).target_injective
  apply Prod.ext
  · exact congrArg (fun M : Mat (Idx dim) Node => xs M 0) hz
  · exact congrArg (fun M : Mat (Idx dim) Node => ys M 1) hz

theorem matrices_card (A : Machine) : Nat.card (Set.range (matrices A)) = 1344 := by
  rw [Nat.card_range_of_injective (matrices_injective A),Nat.card_eq_fintype_card,card_z]

theorem weights_rat (A : Machine) {π : Dist} (hp : Prob π) (hr : ∀ i, IsR (π i)) (z : Out) :
    IsR (weight A π z) := by
  rw [weight_mix A hp]
  exact IsR.sum_all fun i => (hr i).mul (weight_rat A i z)

/-- Under the fixed automaton premise, a single finite rational set of matrices
has no recognizer for laminates, even on probability measures whose mass on
every atom is bounded below by a uniform positive rational constant. -/
theorem undecidable_laminates (A : Machine) (ha : Hard A) :
    Fintype.card (Idx dim ⊕ Node) = 189 ∧ Fintype.card Out = 1344 ∧
    IsR floorMass ∧ 0 < floorMass ∧
    ∃ T : Out → Mat (Idx dim) Node, Function.Injective T ∧
      Nat.card (Set.range T) = 1344 ∧ (∀ z i j, IsR (T z i j)) ∧
      NoLaminateRecognizer T := by
  have hr : IsR floorMass := by
    unfold floorMass
    rw [show τ = 1/112 by unfold τ; rw [standard_c]; norm_num]
    exact ⟨((1:ℚ)/112)^5/448,by push_cast; rfl⟩
  exact ⟨columns,card_z,hr,floor_pos,matrices A,matrices_injective A,matrices_card A,
    matrices_rat A,laminate_not_re A ha⟩

end PrivateSampling.Reduction.Fixed
end
end

/-! ## GeometryLaminateMidpoint -/
section
/-!
Finite midpoint iterations can approach Jensen equality strictly at every
stage. This two-point example is independent of the undecidability argument.
-/
noncomputable section
namespace PrivateSampling.Midpoint
open MatrixTest Filter Topology

abbrev M := Mat (Fin 1) (Fin 1)

def point : ℝ →ₗ[ℝ] M where
  toFun t := pt (fun _ => t) 0
  map_add' u v := by
    ext i j
    fin_cases i <;> cases j <;> simp [pt]
  map_smul' a u := by
    ext i j
    fin_cases i <;> cases j <;> simp [pt]

def A := point (-2/3)
def B := point (1/3)

lemma barycenter : (1/3 : ℝ) • A + (2/3 : ℝ) • B = 0 := by
  rw [A,B,← map_smul,← map_smul,← map_add]
  norm_num

theorem jensen (g : M → ℝ) (hg : ∀ U D : M, D.rank = 1 →
    ConvexOn ℝ Set.univ (fun t : ℝ => g (U+t • D))) :
    g 0 ≤ (1/3) * g A + (2/3) * g B := by
  have hc := ((rc_iff.mpr hg).left 0).2 (Set.mem_univ (fun _ => (-2/3:ℝ)))
    (Set.mem_univ (fun _ => (1/3:ℝ))) (show (0:ℝ) ≤ 1/3 by norm_num)
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  have hz : (1/3 : ℝ) • (fun _ : Fin 1 => (-2/3:ℝ)) +
      (2/3 : ℝ) • (fun _ => (1/3:ℝ)) = 0 := by ext i; norm_num
  rw [hz] at hc
  have hzero : pt (0:Fin 1 → ℝ) (0:Fin 1 → ℝ) = 0 := point.map_zero
  dsimp only at hc
  rw [hzero] at hc
  exact hc

/-- The allowable finite set of directions can depend on the grid point.
Including zero keeps the preceding value as a candidate in the minimum. -/
def options (D : M → Finset M) (p : M) := insert 0 (D p)

lemma options_ne (D : M → Finset M) (p : M) : (options D p).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

def iter (D : M → Finset M) (f : M → ℝ) : ℕ → M → ℝ
  | 0,p => f p
  | n+1,p => (options D p).inf' (options_ne D p)
      fun d => (iter D f n (p+d) + iter D f n (p-d))/2

variable {D : M → Finset M} {f : M → ℝ}

lemma iter_nn (hf : ∀ p, 0 ≤ f p) (n : ℕ) (p : M) : 0 ≤ iter D f n p := by
  induction n generalizing p with
  | zero => exact hf p
  | succ n ih =>
    rw [iter]
    exact Finset.le_inf' _ _ fun d _ => div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

lemma next_le (n : ℕ) {p d : M} (h : d ∈ options D p) :
    iter D f (n+1) p ≤ (iter D f n (p+d) + iter D f n (p-d))/2 := by
  rw [iter]
  exact Finset.inf'_le _ h

lemma stays_zero (hf : ∀ p, 0 ≤ f p) {p : M} (hp : f p = 0) (n : ℕ) :
    iter D f n p = 0 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have h := next_le (f:=f) n (show 0 ∈ options D p from Finset.mem_insert_self _ _)
    exact le_antisymm (by simpa [ih] using h) (iter_nn hf _ _)

/-- A zero leaf cost forces the barycenter to be a dyadic mixture. -/
lemma dyadic (hf : ∀ p, 0 ≤ f p) (hz : ∀ p, f p = 0 ↔ p = A ∨ p = B)
    (n : ℕ) (p : M) (hp : iter D f n p = 0) :
    ∃ k : ℤ, (2 : ℝ)^n * (3 * p 0 (.inl 0)) = (2:ℝ)^n - 3 * k := by
  induction n generalizing p with
  | zero =>
    rcases (hz p).mp hp with rfl|rfl
    · refine ⟨1,?_⟩
      change (2:ℝ)^0 * (3 * (-2/3)) = _
      norm_num
    · refine ⟨0,?_⟩
      change (2:ℝ)^0 * (3 * (1/3)) = _
      norm_num
  | succ n ih =>
    rw [iter] at hp
    obtain ⟨d,_,hd⟩ := Finset.exists_mem_eq_inf' (options_ne D p)
      (fun d => (iter D f n (p+d) + iter D f n (p-d))/2)
    rw [hd] at hp
    have hx := iter_nn (D:=D) hf n (p+d)
    have hy := iter_nn (D:=D) hf n (p-d)
    obtain ⟨k,hk⟩ := ih (p+d) (by linarith)
    obtain ⟨l,hl⟩ := ih (p-d) (by linarith)
    refine ⟨k+l,?_⟩
    rw [Int.cast_add,pow_succ]
    simp only [Matrix.add_apply,Matrix.sub_apply] at hk hl
    linear_combination hk + hl

lemma never_zero (hf : ∀ p, 0 ≤ f p) (hz : ∀ p, f p = 0 ↔ p = A ∨ p = B)
    (n : ℕ) : 0 < iter D f n 0 := by
  apply lt_of_le_of_ne (iter_nn hf _ _)
  intro h
  obtain ⟨k,hk⟩ := dyadic hf hz n _ h.symm
  simp only [Matrix.zero_apply,mul_zero] at hk
  have he : (2:ℤ)^n = 3*k := by exact_mod_cast (sub_eq_zero.mp hk.symm)
  have he' := congrArg (fun t : ℤ => (t : ZMod 3)) he
  push_cast at he'
  rw [show (3:ZMod 3) = 0 by decide,zero_mul] at he'
  exact (pow_ne_zero n (by decide : (2:ZMod 3) ≠ 0)) he'

lemma contract (hf : ∀ p, 0 ≤ f p) (hz : ∀ p, f p = 0 ↔ p = A ∨ p = B)
    (h₀ : B ∈ D 0) (h₁ : B ∈ D (-B)) (n : ℕ) :
    iter D f (n+2) 0 ≤ iter D f n 0 / 4 := by
  have h := next_le (f:=f) (n+1) (show B ∈ options D 0 from Finset.mem_insert_of_mem h₀)
  have h' := next_le (f:=f) n (show B ∈ options D (-B) from Finset.mem_insert_of_mem h₁)
  have ha : -B - B = A := by
    rw [B,A,← map_neg,← map_sub]
    norm_num
  rw [zero_add,zero_sub,stays_zero hf ((hz _).mpr (Or.inr rfl))] at h
  rw [neg_add_cancel,ha,stays_zero hf ((hz _).mpr (Or.inl rfl))] at h'
  linarith only [h,h']

theorem strict_approach (hf : ∀ p, 0 ≤ f p) (hz : ∀ p, f p = 0 ↔ p = A ∨ p = B)
    (h₀ : B ∈ D 0) (h₁ : B ∈ D (-B)) :
    (∀ n, 0 < iter D f n 0) ∧ Tendsto (fun n => iter D f n 0) atTop (𝓝 0) := by
  have hb (n : ℕ) : iter D f n 0 ≤ (1/2:ℝ)^n * (f 0 + f (-B)) ∧
      iter D f n (-B) ≤ (1/2:ℝ)^n * (f 0 + f (-B)) := by
    induction n with
    | zero =>
      simp only [iter,pow_zero,one_mul]
      exact ⟨le_add_of_nonneg_right (hf _),le_add_of_nonneg_left (hf _)⟩
    | succ n ih =>
      have h := next_le (f:=f) n (show B ∈ options D 0 from Finset.mem_insert_of_mem h₀)
      have h' := next_le (f:=f) n (show B ∈ options D (-B) from Finset.mem_insert_of_mem h₁)
      have ha : -B - B = A := by rw [B,A,← map_neg,← map_sub]; norm_num
      rw [zero_add,zero_sub,stays_zero hf ((hz _).mpr (Or.inr rfl))] at h
      rw [neg_add_cancel,ha,stays_zero hf ((hz _).mpr (Or.inl rfl))] at h'
      rw [pow_succ]
      constructor <;> linarith only [h,h',ih.1,ih.2]
  refine ⟨never_zero hf hz, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ?_ (fun n => iter_nn hf n 0) (fun n => (hb n).1)⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)).mul_const (f 0 + f (-B))

end PrivateSampling.Midpoint
end
end

#print axioms PrivateSampling.Graph.hull_iff
#print axioms PrivateSampling.Graph.no_bounded_perfect
#print axioms PrivateSampling.Reduction.Fixed.sizes
#print axioms PrivateSampling.Reduction.Machine.safe_not_re
#print axioms PrivateSampling.Walk.exact_walk
#print axioms PrivateSampling.Reduction.enc_lower
#print axioms PrivateSampling.Reduction.Machine.clock
#print axioms PrivateSampling.Graph.prediction_rec
#print axioms PrivateSampling.Graph.normalize_tensor
#print axioms PrivateSampling.Graph.normalize_mass
#print axioms PrivateSampling.Reduction.Machine.path_iff
#print axioms PrivateSampling.Reduction.Machine.flow_to_core
#print axioms PrivateSampling.Reduction.Machine.residual_rat
#print axioms PrivateSampling.common_transcript
#print axioms PrivateSampling.posterior_bound
#print axioms PrivateSampling.discrepancy_bound
#print axioms PrivateSampling.simulation_bound
#print axioms PrivateSampling.Statistical.hull
#print axioms PrivateSampling.Graph.statistical_legal
#print axioms PrivateSampling.Graph.operational_iff
#print axioms PrivateSampling.Reduction.Machine.law_rational
#print axioms PrivateSampling.Reduction.Machine.law_affine
#print axioms PrivateSampling.Reduction.Machine.common_scale
#print axioms PrivateSampling.Reduction.budget
#print axioms PrivateSampling.Reduction.qprotocol
#print axioms PrivateSampling.Reduction.Machine.solve_right
#print axioms PrivateSampling.Reduction.Machine.margin_at
#print axioms PrivateSampling.Reduction.Machine.payout_bound
#print axioms PrivateSampling.Reduction.Machine.solution_rat
#print axioms PrivateSampling.Reduction.Machine.mix_solution
#print axioms PrivateSampling.Reduction.sizes
#print axioms PrivateSampling.Reduction.Machine.decide_family
#print axioms PrivateSampling.Reduction.obstruction
#print axioms PrivateSampling.Reduction.Machine.realization
#print axioms PrivateSampling.Reduction.Machine.undecidable
#print axioms PrivateSampling.Reduction.Machine.cheap
#print axioms PrivateSampling.Graph.depth_lower
#print axioms PrivateSampling.Reduction.Machine.hard_depth
#print axioms PrivateSampling.Reduction.DepthBound.infinite
#print axioms PrivateSampling.Reduction.Machine.independence
#print axioms PrivateSampling.Gap.Test.sound
#print axioms PrivateSampling.Gap.complete
#print axioms PrivateSampling.Gap.found_re
#print axioms PrivateSampling.CheapOn.truncate
#print axioms PrivateSampling.Reduction.Machine.approximants
#print axioms PrivateSampling.Reduction.Machine.no_margin
#print axioms PrivateSampling.Reduction.Machine.no_gap
#print axioms PrivateSampling.Reduction.Machine.headline
#print axioms PrivateSampling.Reduction.Machine.any_slack
#print axioms PrivateSampling.Protocol.law_iff
#print axioms PrivateSampling.TapeProtocol.record_product
#print axioms PrivateSampling.TapeProtocol.almost_sure_iff
#print axioms PrivateSampling.partition_intervals
#print axioms PrivateSampling.TapeStatistical.project
#print axioms PrivateSampling.Protocol.uniform
#print axioms PrivateSampling.tape_perfect_iff
#print axioms PrivateSampling.tape_statistical_iff
#print axioms PrivateSampling.TapeProtocol.secure_iff
#print axioms PrivateSampling.tape_achieves_iff
#print axioms PrivateSampling.Protocol.coded_tape
#print axioms PrivateSampling.Gap.attainable
#print axioms PrivateSampling.Gap.distance_positive_iff
#print axioms PrivateSampling.Gap.tape_distance_eq
#print axioms PrivateSampling.Gap.tape_attainable
#print axioms PrivateSampling.Gap.tape_distance_positive
#print axioms PrivateSampling.Gap.tape_gap_iff
#print axioms PrivateSampling.Gap.tape_zero_iff
#print axioms PrivateSampling.Reduction.Machine.no_tape_gap
#print axioms PrivateSampling.Protocol.clip_tape
#print axioms PrivateSampling.Reduction.Machine.paper
#print axioms PrivateSampling.Reduction.Machine.paper_with_slack
#print axioms PrivateSampling.Reduction.Fixed.fixed_hull_not_re
#print axioms PrivateSampling.Reduction.Fixed.realization
#print axioms PrivateSampling.Reduction.Fixed.undecidable
#print axioms PrivateSampling.Reduction.Fixed.fixed_rational_hull
#print axioms PrivateSampling.Graph.rank_hull_iff
#print axioms PrivateSampling.Graph.legal_jensen
#print axioms PrivateSampling.Graph.prescribed_iff
#print axioms PrivateSampling.Reduction.Fixed.laminate_iff
#print axioms PrivateSampling.Reduction.Fixed.laminate_not_re
#print axioms PrivateSampling.Graph.target_injective
#print axioms PrivateSampling.Reduction.Fixed.undecidable_laminates
#print axioms PrivateSampling.Midpoint.jensen
#print axioms PrivateSampling.Midpoint.strict_approach

#print axioms PrivateSampling.Reduction.Fixed.matrix_hull_not_re

noncomputable section
namespace PrivateSampling.Reduction.Fixed
open MatrixTest

abbrev Mat189 := Mat (Idx dim) Node
abbrev Entry := Fin 2 × (Idx dim ⊕ Node)

/-- The ordinary functional hull, tested on arbitrary ambient matrices. -/
def inFunctionalHull (T : Out → Mat189) (B : Mat189) : Prop :=
  ∀ f : Mat189 → ℝ, (∀ U D : Mat189, D.rank = 1 →
    ConvexOn ℝ Set.univ (fun t : ℝ => f (U + t • D))) →
      ∀ r : ℝ, (∀ z, f (T z) ≤ r) → f B ≤ r

lemma slice_iff (A : Machine) (x : Idx dim → ℝ) (y : Node → ℝ) :
    inFunctionalHull (matrices A) (pt x y) ↔ MatrixTest.Hull (graph A).terminals x y := by
  constructor
  · intro h f hf ht
    apply h f (rc_iff.mp hf) 0
    intro z
    exact ht _ (by rw [(graph A).terminal_range]; exact ⟨z,rfl⟩)
  · intro h f hf r ht
    have h' : RC (fun B => f B - r) := by
      intro U V link a b ha hb hab
      have H := rc_iff.mpr hf link ha hb hab
      dsimp only
      linarith [congrArg (fun t : ℝ => t*r) hab]
    apply sub_nonpos.mp
    refine h _ h' ?_
    rw [(graph A).terminal_range]
    rintro _ ⟨z,rfl⟩
    exact sub_nonpos.mpr (ht z)

def readMatrix {n : ℕ} (e : Fin n ≃ Entry) (v : Fin n → RatCode) : Mat189 :=
  Matrix.of fun i j => realVec v (e.symm (i,j))

lemma readMatrix_onto {n : ℕ} (e : Fin n ≃ Entry) (B : Mat189) (hr : ∀ i j, IsR (B i j)) :
    ∃ t, readMatrix e t = B := by
  unfold IsR at hr
  choose a ha using hr
  obtain ⟨t,ht⟩ := readVec_surjective (fun j => a (e j).1 (e j).2)
  refine ⟨t, ?_⟩
  ext i j
  simp [readMatrix,realVec,ht,ha]

lemma pad_prim {n m : ℕ} (e : Fin n ≃ Entry) (d : Fin m ≃ Idx dim ⊕ Node) :
    ∃ F : (Fin m → RatCode) → Fin n → RatCode, Primrec F ∧
      ∀ t, readMatrix e (F t) = pt (query d t).1 (query d t).2 := by
  let f (t : Fin m → RatCode) (k : Fin n) : ℚ :=
    Sum.elim (fun i => if (e k).1 = 0 then readVec t (d.symm (.inl i)) else 0)
      (fun j => if (e k).1 = 1 then readVec t (d.symm (.inr j)) else 0) (e k).2
  have hf (k : Fin n) : HasCode fun t => f t k := by
    unfold f
    cases (e k).2 <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
      split <;> first | exact HasCode.coord _ | exact HasCode.const _
  obtain ⟨F,hF,rF⟩ := HasCode.vec (f:=f) hf
  refine ⟨F,hF,fun t => ?_⟩
  ext i j
  fin_cases i <;> cases j <;> simp [readMatrix,realVec,rF,f,pt,query]

theorem ambient_not_re (A : Machine) (ha : Hard A) {n : ℕ} (e : Fin n ≃ Entry) :
    ¬ REPred fun v => inFunctionalHull (matrices A) (readMatrix e v) := by
  intro h
  let d := (Fintype.equivFin (Idx dim ⊕ Node)).symm
  obtain ⟨F,hF,hpad⟩ := pad_prim e d
  have hcomp : REPred fun t => inFunctionalHull (matrices A) (readMatrix e (F t)) :=
    Partrec.comp h hF.to_comp
  apply matrix_hull_not_re A ha d
  exact hcomp.of_eq fun t => by rw [hpad,slice_iff]

/-- All 378 entries of the rational query are free. The finite support is fixed. -/
theorem fixed_matrix_set (A : Machine) (ha : Hard A) :
    Fintype.card (Idx dim ⊕ Node) = 189 ∧ Fintype.card Entry = 378 ∧
    ∃ T : Out → Mat189, Function.Injective T ∧ Nat.card (Set.range T) = 1344 ∧
      (∀ z i j, IsR (T z i j)) ∧
      ∀ e : Fin 378 ≃ Entry, ¬ REPred fun t => inFunctionalHull T (readMatrix e t) := by
  refine ⟨columns,?_,matrices A, matrices_injective A,matrices_card A,matrices_rat A,
    fun e => ambient_not_re A ha e⟩
  rw [Fintype.card_prod,Fintype.card_fin,columns]

end PrivateSampling.Reduction.Fixed
end

#print axioms PrivateSampling.Reduction.Fixed.slice_iff
#print axioms PrivateSampling.Reduction.Fixed.readMatrix_onto
#print axioms PrivateSampling.Reduction.Fixed.pad_prim
#print axioms PrivateSampling.Reduction.Fixed.ambient_not_re
#print axioms PrivateSampling.Reduction.Fixed.fixed_matrix_set
