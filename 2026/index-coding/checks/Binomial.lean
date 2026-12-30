module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.ModEq

@[expose] public section


/-! Binomial filters for the two characteristics of a modular intersection graph. -/
namespace IndexFilter
variable {p : ℕ} [Fact (Nat.Prime p)]

theorem periodic {a k n n' : ℕ} (hk : k < p^a) (h : n ≡ n' [MOD p^a]) :
    n.choose k ≡ n'.choose k [MOD p] := by
  induction a generalizing k n n' with
  | zero =>
    rw [pow_zero] at hk
    have : k = 0 := by omega
    simp [this, Nat.ModEq]
  | succ a ih =>
    rw [pow_succ'] at hk h
    have hmod : n%p = n'%p := h.of_dvd (dvd_mul_right p (p^a))
    have hdiv : n/p ≡ n'/p [MOD p^a] := by
      change (n/p)%(p^a) = (n'/p)%(p^a)
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
    have hsmall : k / p < p^a := (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
      (by rw [Nat.mul_comm]; exact hk)
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
      (Nat.ModEq.trans ?_ Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm)
    rw [hmod]
    exact (ih hsmall hdiv).mul_left _

/-- The favorable characteristic detects divisibility by the chosen prime power. -/
theorem favorable (a gap : ℕ) :
    (p^a-1+gap).choose (p^a-1) ≡ (if p^a ∣ gap then 1 else 0) [MOD p] := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos a
  have hk : p^a-1 < p^a := by omega
  split
  next hd =>
    have hh := periodic hk ((Nat.modEq_zero_iff_dvd.mpr hd).add_left (p^a-1))
    simpa only [Nat.add_zero, Nat.choose_self] using hh
  next hd =>
    have hr := Nat.mod_lt gap hp
    have ne : gap % p^a ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
    have hh : p^a-1+gap ≡ gap%p^a-1 [MOD p^a] := by
      calc
        _ ≡ p^a-1+gap%p^a [MOD p^a] := (Nat.mod_modEq _ _).symm.add_left _
        _ = p^a+(gap%p^a-1) := by omega
        _ ≡ gap%p^a-1 [MOD p^a] := by simp [Nat.ModEq]
    have hlt : gap%p^a-1 < p^a-1 := by omega
    have res := periodic hk hh
    rw [Nat.choose_eq_zero_of_lt hlt] at res
    exact res

/-- For a competing characteristic the diagonal is one and each positive admissible
multiple has coefficient zero. The hypothesis on c is the modular inverse condition. -/
theorem competing {a m c h : ℕ} (hm : m < p^a) (hc : c*h+1 ≡ 0 [MOD p^a])
    (i : ℕ) (hi : i ≤ m) :
    (m+c*(i*h)).choose m ≡ (if i=0 then 1 else 0) [MOD p] := by
  split
  next hi0 => simp [hi0, Nat.ModEq]
  next hi0 =>
    have shift : m+c*(i*h) ≡ m-i [MOD p^a] := by
      calc
        _ = (m-i)+(c*h+1)*i := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (c*h*i), ← Nat.add_assoc, Nat.sub_add_cancel hi,
            Nat.mul_comm i h, Nat.mul_assoc]
        _ ≡ (m-i)+0*i [MOD p^a] := (hc.mul_right i).add_left _
        _ = m-i := by simp
    have res := periodic hm shift
    rw [Nat.choose_eq_zero_of_lt (show m-i < m by omega)] at res
    exact res
end IndexFilter
#print axioms IndexFilter.favorable
#print axioms IndexFilter.competing
