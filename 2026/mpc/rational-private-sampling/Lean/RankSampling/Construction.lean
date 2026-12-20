import RankSampling.Upper

/-! Four successive choices implement the target from a normalized factorization. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype L]
    [Fintype I] [Fintype J] {e : J ↪ L}
    {u : I → K} {v : J → K} {P : I → J → K} {a b r k : ℕ}

omit [DecidableEq J] in
theorem cells_tree (ha : Fintype.card I ≤ 2^a) (hb : Fintype.card J ≤ 2^b)
    (hu : Probability u) (hv : Probability v) (s : Bool) (e : J ↪ L) :
    Feasible e (a+b) (cells (outer u v) s) := by
  let f : I → Law K (Label I J L) := fun i =>
    average v (fun j => point (cell s i j))
  have hc : cells (outer u v) s = average u f := by
    funext g
    simp only [cells, outer, average, point, f, mul_sum, mul_assoc]
  rw [hc, Nat.add_comm a b]
  have hcol (i : I) : Feasible e b (f i) := by
    rw [← zero_add b]
    apply Tree.choose _ _ hv.1 hv.2 (fun j => .leaf 0 (cell s i j)) _ hb
    left
    refine ⟨Sum.elim (fun a => if i = a then 1 else 0)
            (fun a => if s = a then 1 else 0), ?_⟩
    intro x j
    cases x <;> rfl
  apply Tree.choose _ _ hu.1 hu.2 hcol _ ha
  right
  exact ⟨_, col_fixed v e s⟩

omit [DecidableEq J] [Fintype I] in
theorem dummy_tree {d : ℕ} (hd : Fintype.card L ≤ 2^d)
    (hv : Probability v) (s : Bool) (e : J ↪ L) :
    Feasible e d (dummies e v s : Law K (Label I J L)) := by
  rw [← zero_add d]
  have hw := wide_probability e hv
  apply Tree.choose _ _ hw.1 hw.2 (fun l => .leaf 0 (aux s l)) _ hd
  left
  refine ⟨Sum.elim (fun _ => 0) (fun b => if s = b then -1 else 0), ?_⟩
  intro x l
  cases x <;> rfl

omit [DecidableEq J] in
theorem component_tree (ha : Fintype.card I ≤ 2^a) (hb : Fintype.card J ≤ 2^b)
    (hd : Fintype.card L ≤ 2^(a+b)) (hu : Probability u) (hv : Probability v)
    (e : J ↪ L) : Feasible e (a+b+2) (component e u v) := by
  have hp (s : Bool) : Feasible e (a+b+1) (pairTree e u v s) :=
    Tree.step (p := 1/2) (by norm_num) (by norm_num)
      (cells_tree ha hb hu hv s e) (dummy_tree hd hv s e) (Or.inr (cells_dummy hu hv e s))
  exact Tree.step (p := 1/2) (by norm_num) (by norm_num) (hp true) (hp false)
    (Or.inl fun x => pair_same e u v x hv.2 hu.2 (wide_probability e hv).2)

variable {p : Fin r → K} {U : Fin r → I → K} {V : Fin r → J → K}

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing K] in
theorem mix_wide (hp : Probability p) (hu : ∀ t, Probability (U t))
    (hP : ∀ i j, P i j = ∑ t, p t * (U t i * V t j)) (e : J ↪ L) (l : L) :
    wide e (marginal P) l = ∑ t, p t * wide e (V t) l := by
  have hg (j : J) : marginal P j = ∑ t, p t * V t j := by
    simp only [marginal, hP]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← mul_sum, ← sum_mul, (hu t).2, one_mul]
  have hq : extend e (marginal P) l = ∑ t, p t * extend e (V t) l := by
    simp only [extend, hg, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [wide, hq, ← mul_div_assoc, mul_add, sum_add_distrib, mul_one, hp.2, ← sum_div]

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing K] [LinearOrder K] [DecidableEq L] [Fintype L] in
theorem mix_cells (hP : ∀ i j, P i j = ∑ t, p t * (U t i * V t j))
    (f : Label I J L → K) (s : Bool) :
    cells P s f = ∑ t, p t * cells (outer (U t) (V t)) s f := by
  simp only [cells, outer, hP, sum_mul, mul_sum, mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing K] in
theorem mixture_target (hp : Probability p) (hu : ∀ t, Probability (U t))
    (hP : ∀ i j, P i j = ∑ t, p t * (U t i * V t j)) (e : J ↪ L) :
    target e P = average p (fun t => component e (U t) (V t)) := by
  funext f
  have hw (s : Bool) : dummies e (marginal P) s f = ∑ t, p t * dummies e (V t) s f := by
    simp only [dummies, average, mix_wide hp hu hP, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [target, signed, component, pairTree, mix, mix_cells hP, hw]
  unfold average
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold mix; ring

omit [DecidableEq J] in
theorem construction (ha : Fintype.card I ≤ 2^a) (hb : Fintype.card J ≤ 2^b)
    (hd : Fintype.card L ≤ 2^(a+b)) (hm : Mixture P r) (hk : r ≤ 2^k)
    (e : J ↪ L) : Feasible e (2+(a+b)+k) (target e P) := by
  obtain ⟨p,U,V,hp,hu,hv,hP⟩ := hm
  rw [mixture_target hp hu hP, Nat.add_comm 2 (a+b)]
  exact Tree.choose p _ hp.1 hp.2 (fun t => component_tree ha hb hd (hu t) (hv t) e)
    (Or.inr ⟨fun _ => 0, fun j t => component_right e (U t) (V t) j⟩) (by simpa using hk)

end RankSampling
