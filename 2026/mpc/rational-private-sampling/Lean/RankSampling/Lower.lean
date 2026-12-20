import RankSampling.Stopping

/-! Account for the depth below each stopped prefix before combining ranks. -/
noncomputable section
open Finset
namespace RankSampling

variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
theorem LowRank.zero : LowRank (0 : I → J → K) 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, by simp, by simp, ?_⟩
  simp

theorem LowRank.weighted {P Q : I → J → K} {a b : ℕ} {p : K}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : LowRank P a) (h' : LowRank Q b) :
    LowRank (fun i j => p * P i j + (1-p) * Q i j) (a + b) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨u',v',hu',hv',he'⟩ := h'
  let r : Fin (a+b) → I → K := Fin.addCases (fun t i => p * u t i)
    (fun t i => (1-p) * u' t i)
  let s : Fin (a+b) → J → K := Fin.addCases v v'
  refine ⟨r,s,?_,?_,?_⟩
  · intro t i
    cases t using Fin.addCases with
    | left t => simpa [r] using mul_nonneg hp (hu t i)
    | right t => simpa [r] using mul_nonneg (sub_nonneg.mpr hp') (hu' t i)
  · intro t j
    cases t using Fin.addCases with
    | left t => simpa [s] using hv t j
    | right t => simpa [s] using hv' t j
  · intro i j
    rw [Fin.sum_univ_add]
    simp [r,s,he,he',Finset.mul_sum,mul_assoc]

variable [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype L]
    {e : J ↪ L} {n d : ℕ} {μ : Law K (Label I J L)}

private def Charged (μ : Law K (Label I J L)) (n d : ℕ) : Prop :=
  ∃ a b, LowRank (block μ true) a ∧ LowRank (block μ false) b ∧ (a+b) * 2^(d+1) ≤ 2^n

private theorem stop (hd : Fintype.card L = 2^d) (h : Feasible e n μ)
    (hb : Balanced μ) {s : Bool} (hs : Fixed e μ s) : Charged μ n d := by
  have hsize := remaining h hs hb
  rw [hd] at hsize
  have hd1 : d + 1 ≤ n := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ d by omega)
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hd1
  have hk := block_rank_one h hs hb
  cases s
  · refine ⟨0,1,?_,hk, by simpa using hh⟩
    rw [block_eq_zero h hs (by decide : true ≠ false)]
    exact LowRank.zero
  · refine ⟨1,0,hk,?_, by simpa using hh⟩
    rw [block_eq_zero h hs (by decide : false ≠ true)]
    exact LowRank.zero

omit [DecidableEq J] in
/-- A mixed node passes zero tag means to both children. If Alice
speaks they are themselves mixed. If Bob speaks his bit cannot
change any Alice coordinate. -/
private theorem pass {ν : Law K (Label I J L)} {p : K}
    (ha : Feasible e n μ) (hb : Feasible e n ν)
    (he : (∀ i, μ (left i) = ν (left i)) ∨ (∀ j, μ (right e j) = ν (right e j)))
    (hz : Balanced (mix p μ ν)) (hm : ∀ s, ¬ Fixed e (mix p μ ν) s) :
    Balanced μ ∧ Balanced ν := by
  rcases he with he | he
  · have eq (s : Bool) : μ (mark s) = ν (mark s) := he (.inr s)
    have hz' (s : Bool) : ν (mark s) = 0 := by
      have h := hz s
      unfold mix at h
      rw [eq s] at h
      linarith
    exact ⟨fun s => (eq s).trans (hz' s), hz'⟩
  · have hv : ∀ s, ¬ Fixed e ν s := by
      intro s hs
      apply hm s
      unfold Fixed mix
      rw [he none, show ν (right e none) = bit s from hs]
      ring
    exact ⟨balanced_of_mixed ha (fun s h => hv s ((he none).symm.trans h)),
      balanced_of_mixed hb hv⟩

/-- The prefix count in recursive form. The two ranks count one
term for every first fixed-sign prefix. An entire subtree of depth at
least d+1 must fit below each such prefix. -/
theorem stopping_bound (hd : Fintype.card L = 2^d) (h : Feasible e n μ)
    (hb : Balanced μ) : ∃ a b, LowRank (block μ true) a ∧ LowRank (block μ false) b ∧
        (a+b) * 2^(d+1) ≤ 2^n := by
  change Charged μ n d
  induction h with
  | leaf n z =>
    exact stop hd (e := e) (.leaf n z) hb (s := z.1) rfl
  | @step n p μ ν hp hq ha hc he hu hv =>
    by_cases hm : ∀ s, ¬ Fixed e (mix p μ ν) s
    · obtain ⟨hμ,hν⟩ := pass ha hc he hb hm
      obtain ⟨a,b,h1,h2,w⟩ := hu hμ
      obtain ⟨c,r,h3,h4,w'⟩ := hv hν
      refine ⟨a+c,b+r,?_,?_,?_⟩
      · simpa only [funext fun i => funext fun j => block_mix p μ ν true i j]
          using LowRank.weighted hp hq h1 h3
      · simpa only [funext fun i => funext fun j => block_mix p μ ν false i j]
          using LowRank.weighted hp hq h2 h4
      · rw [show a+c+(b+r) = a+b+(c+r) by omega, add_mul, pow_succ 2 n, mul_two]
        exact Nat.add_le_add w w'
    · push Not at hm
      obtain ⟨s,hs⟩ := hm
      exact stop hd (.step hp hq ha hc he) hb hs

end RankSampling
