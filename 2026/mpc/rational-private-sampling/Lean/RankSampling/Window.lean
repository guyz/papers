import RankSampling.Channel
import RankSampling.Exact

/-! The bit protocol formulation of the reduction, including the one-bit promise. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L] {P : I → J → K} {e : J ↪ L}
  {r B b k t : ℕ}

/-- A binary likelihood protocol of depth at most B for the indicated table. -/
abbrev Protocol (e : J ↪ L) (P : I → J → K) (B : ℕ) :=
  Flow (aliceTest e P) (bobTest e) B (target e P) (fun _ _ => 1)

/-- The two upper and lower bounds in the binary protocol model. -/
theorem protocol_exact (hd : Fintype.card L = 2^depth I J)
    (hP : ∑ i, ∑ j, P i j = 1) (hr : LowRank P r) (hmin : ∀ k, LowRank P k → r ≤ k) :
    Protocol e P B ↔ 2 + depth I J + Nat.clog 2 r ≤ B :=
  (channel_iff e P B).trans (exact_cost hd hP hr hmin)

omit [Fintype J] [Nonempty I] [Nonempty J] [DecidableEq J] [DecidableEq I] in
theorem LowRank.rows (hn : ∀ i j, 0 ≤ P i j) : LowRank P (Fintype.card I) := by
  let f := Fintype.equivFin I
  refine ⟨fun s i => if s = f i then 1 else 0, fun s j => P (f.symm s) j, ?_,
    fun s j => hn _ j, ?_⟩
  · intro s i
    dsimp
    split <;> simp
  · intro i j
    simp [ite_mul]

omit [Fintype J] [Nonempty I] [Nonempty J] [DecidableEq J] [DecidableEq I] in
theorem minimum (hn : ∀ i j, 0 ≤ P i j) :
    ∃ r, LowRank P r ∧ (∀ k, LowRank P k → r ≤ k) ∧ r ≤ Fintype.card I := by
  classical
  have hx : ∃ r, LowRank P r := ⟨_, LowRank.rows hn⟩
  exact ⟨Nat.find hx, Nat.find_spec hx, fun _ h => Nat.find_min' hx h,
    Nat.find_min' hx (LowRank.rows hn)⟩

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] [Fintype I] [Fintype J] [IsStrictOrderedRing K] in
theorem rank_positive (hne : ∃ i j, P i j ≠ 0) (hr : LowRank P r) : 0 < r := by
  obtain ⟨i,j,hij⟩ := hne
  by_contra! h
  have : r = 0 := by omega
  subst r
  obtain ⟨_,_,_,_,he⟩ := hr
  exact hij (by simpa using he i j)

variable {e' : (J ⊕ Fin t) ↪ L}

/-- This form also handles small padding blocks used to obtain a specific example. -/
theorem padded_exact (hd : Fintype.card L = 2^depth (I ⊕ Fin t) (J ⊕ Fin t))
    (hn : ∀ i j, 0 ≤ P i j) (ht : 0 < t) (hr : LowRank P r)
    (hpos : 0 < r) (hmin : ∀ k, LowRank P k → r ≤ k) :
    Protocol e' (padded P t) B ↔
      2 + depth (I ⊕ Fin t) (J ⊕ Fin t) + Nat.clog 2 (r+t) ≤ B := by
  have hr' : LowRank (padded P t) (r+t) :=
    (normalized_diag_iff (diag_pos hn ht)).mpr hr
  refine protocol_exact hd (padded_total hn ht) hr' ?_
  intro j hj
  by_contra! hj'
  have hle : j ≤ r-1+t := by omega
  have h' := (normalized_diag_iff (P := P) (k := r-1) (d := t) (diag_pos hn ht)).mp
    (hj.mono hle)
  have := hmin _ h'
  omega

/-- At the test budget, feasibility is exactly the original nonnegative rank test. -/
theorem protocol_reduction (hd : Fintype.card L = 2^depth (I ⊕ Fin t) (J ⊕ Fin t))
    (hn : ∀ i j, 0 ≤ P i j) (ht : 0 < t) (hb : 2^b = k+t) :
    Protocol e' (padded P t) (2 + depth (I ⊕ Fin t) (J ⊕ Fin t) + b) ↔ LowRank P k :=
  (channel_iff e' (padded P t) _).trans (padded_iff hd hn ht hb)

/-- With t = 2^b-k at least k and 2^b at least the row count, the optimum is
exactly the test budget or one more bit. The bounds concern every depth B. -/
theorem one_bit (hd : Fintype.card L = 2^depth (I ⊕ Fin t) (J ⊕ Fin t))
    (hn : ∀ i j, 0 ≤ P i j) (hne : ∃ i j, P i j ≠ 0)
    (ht : 0 < t) (hb : 2^b = k+t) (hk : k ≤ t) (hm : Fintype.card I ≤ 2^b) :
    let cost := 2 + depth (I ⊕ Fin t) (J ⊕ Fin t) + b
    Protocol e' (padded P t) B ↔ cost+1 ≤ B ∨ (cost ≤ B ∧ LowRank P k) := by
  dsimp only
  obtain ⟨r,hr,hmin,hr'⟩ := minimum hn
  have hpos := rank_positive hne hr
  have he : LowRank P k ↔ r ≤ k := ⟨hmin k, hr.mono⟩
  rw [padded_exact hd hn ht hr hpos hmin, he]
  have hupper : Nat.clog 2 (r+t) ≤ b+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    omega
  have hlower : b ≤ Nat.clog 2 (r+t) := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ] at le
    have := Nat.le_pow_clog (by decide : 1 < 2) (r+t)
    omega
  have htest := Nat.clog_le_iff_le_pow (by decide : 1 < 2) (x := r+t) (y := b)
  omega

/-- Apply this statement with the real and rational ranks of the 6 by 11 example.
The field-dependent rank facts are hypotheses. -/
theorem example_cost {M : Fin 6 → Fin 11 → K} {em : (Fin 11 ⊕ Fin 3) ↪ Fin 256}
    (hn : ∀ i j, 0 ≤ M i j) (hr : LowRank M r) (hmin : ∀ k, LowRank M k → r ≤ k)
    (hcase : r = 5 ∨ r = 6) :
    Protocol em (padded M 3) B ↔ (if r = 5 then 13 else 14) ≤ B := by
  have hdepth : depth (Fin 6 ⊕ Fin 3) (Fin 11 ⊕ Fin 3) = 8 := by
    simp only [depth, Fintype.card_sum, Fintype.card_fin]
    decide
  rw [padded_exact (by rw [hdepth, Fintype.card_fin]; decide) hn (by decide) hr (by omega) hmin,
      hdepth]
  rcases hcase with rfl|rfl
  · rw [show Nat.clog 2 (5 + 3) = 3 by decide]
    norm_num
  · rw [show Nat.clog 2 (6 + 3) = 4 by decide]
    norm_num

end RankSampling
