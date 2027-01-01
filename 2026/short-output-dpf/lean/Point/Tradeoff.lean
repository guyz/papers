import Point.Parameters

namespace Point
open Nat
variable {U : Type} [Fintype U] {w r : ℕ}

theorem tritBound (hw : 2 ≤ w) (size : Fintype.card U ≤ 2^w) :
    ∃ k, HasDPF U 3 k ∧ k ≤ 900000 * w * (1+clog 2 w) := by
  obtain ⟨s,hs,cap,ls,outer⟩ := outerChoice hw
  obtain ⟨z,fit,hz,inner⟩ := innerChoice (le_refl 6) hs
  obtain ⟨A,fi,c,ca,sep⟩ := codeAt U size hs cap (le_refl 6) fit
  refine ⟨_,trits c ca sep,?_⟩
  have len := lengthBound outer inner
  have pos : 0 < (2:ℕ)^(s+z+2) := by positivity
  calc
    _ ≤ 50000 * w * (18 * (1+clog 2 w)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem largeBound (hw : 2 ≤ w) (size : Fintype.card U ≤ 2^w) (hr : 13 ≤ r) :
    ∃ k, HasDPF U (2^r) k ∧ k*r ≤ 900000 * w * (r + (1+clog 2 w)) := by
  obtain ⟨s,hs,cap,ls,outer⟩ := outerChoice hw
  let d := min s ((r-1)/2)
  have hd : 6 ≤ d := by unfold d; omega
  have ds : d ≤ s := min_le_left _ _
  have dr : 1+2*d ≤ r := by unfold d; omega
  obtain ⟨z,fit,hz,inner⟩ := innerChoice hd ds
  obtain ⟨A,fi,c,ca,sep⟩ := codeAt U size hs cap hd fit
  refine ⟨_,(multi c ca (by omega) sep).widen (Nat.pow_le_pow_right (by decide) dr),?_⟩
  let m := 2^(s+z+2)
  have len : m*d ≤ 4608*w := lengthBound outer inner
  have pos : 0 < m := by unfold m; positivity
  have kbound : (m+1)*(s+z+2+2*d) ≤ 10*m*s := by
    calc
      _ ≤ 2*m*(5*s) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  apply (Nat.mul_le_mul_right r kbound).trans
  by_cases full : d = s
  · rw [full] at len
    rw [mul_assoc, ← mul_assoc]
    have bound : 10*m*s ≤ 900000*w := by rw [mul_assoc]; omega
    exact Nat.mul_le_mul bound (by omega)
  have rd : r ≤ 3*d := by unfold d at *; omega
  calc
    _ ≤ 10*m*s*(3*d) := Nat.mul_le_mul_left _ rd
    _ = 30*(m*d)*s := by ring
    _ ≤ 30*(4608*w)*(6*(r+(1+clog 2 w))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ len) (by omega)
    _ = 829440*w*(r+(1+clog 2 w)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right w (by decide))

/-- Unconditional finite bound for all N ≥ 2 with a dummy address
    and all reply budgets r ≥ 2. -/
theorem tradeoff (N r : ℕ) (hN : 2 ≤ N) (hr : 2 ≤ r) :
    let w := clog 2 (N+1)
    ∃ k, HasDPF (Option (Fin N)) (2^r) k ∧
         k*r ≤ 10800000*w*(r+1+clog 2 w) := by
  let w := clog 2 (N+1)
  have hw : 2 ≤ w := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr
    omega
  have size : Fintype.card (Option (Fin N)) ≤ 2^w := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  by_cases large : 13 ≤ r
  · obtain ⟨k,p,cost⟩ := largeBound hw size large
    refine ⟨k,p,cost.trans ?_⟩
    rw [← add_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right w (by decide))
  obtain ⟨k,p,cost⟩ := tritBound hw size
  have avail : 3 ≤ 2^r := le_trans (by decide : 3 ≤ (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) hr)
  refine ⟨k,p.widen avail,?_⟩
  calc
    _ ≤ 900000*w*(1+clog 2 w)*12 := Nat.mul_le_mul cost (by omega)
    _ = 10800000*w*(1+clog 2 w) := by ring
    _ ≤ 10800000*w*(r+1+clog 2 w) := Nat.mul_le_mul_left _ (by omega)

end Point
