module
public import Strong23.Growth

/-! Losing a factor of the number of players still leaves exponential
average and maximum share lengths per secret coordinate. -/
@[expose] public section
namespace Strong23
open Fintype

theorem perPlayerThreshold : ∃ N : ℕ, ∀ n ≥ N,
    n * 2^(n / (2 * rateDen)) ≤ 2^(n / rateDen) := by
  obtain ⟨N,hN⟩ := growth 1 1 1 (2 * rateDen) (Nat.mul_pos (by decide) rateDen_pos)
  refine ⟨N,fun n hn => ?_⟩
  have h : n + 1 < 2^(n / (2 * rateDen)) := by
    simpa using hN n hn n (by simp)
  have e : n / (2 * rateDen) + n / (2 * rateDen) ≤ n / rateDen := by
    rw [← two_mul, mul_comm 2 rateDen, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  calc n * 2^(n / (2 * rateDen)) ≤ 2^(n / (2 * rateDen)) * 2^(n / (2 * rateDen)) :=
          Nat.mul_le_mul_right _ ((Nat.le_succ _).trans h.le)
       _ = 2^(n / (2 * rateDen) + n / (2 * rateDen)) := (pow_add _ _ _).symm
       _ ≤ _ := Nat.pow_le_pow_right (by decide) e

/-- Both quotients are rounded down to integers. The same threshold works
for every output field and every positive packing length. -/
theorem averageAndMaximum :
    ∃ N : ℕ, ∀ (P : Type) [Fintype P] (A : Set P → Prop), Separates P A → N ≤ card P →
      ∀ (K S : Type) [Field K] [Fintype S] [Nonempty S] (I : P → Type)
        [∀ p, Fintype (I p)] (d : Distribution S K I), Private A d → Products A d →
        2^(card P / (2 * rateDen)) ≤ (∑ p, card (I p)) / (card P * card S) ∧
        ∃ p, 2^(card P / (2 * rateDen)) ≤ card (I p) / card S := by
  obtain ⟨N,hN⟩ := perPlayerThreshold
  refine ⟨N+1,?_⟩
  intro P _ A h hn K S _ _ _ I _ d priv prod
  have hp : 0 < card P := by omega
  have hs : 0 < card S := Fintype.card_pos
  have e := Nat.mul_le_mul_right (card S) (hN (card P) (by omega))
  constructor
  · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp hs)).mpr
    rw [← mul_assoc, mul_comm _ (card P)]
    exact e.trans (h.lower K S I d priv prod)
  · have : Nonempty P := Fintype.card_pos_iff.mp hp
    obtain ⟨p,_,hm⟩ := Finset.exists_max_image Finset.univ (fun p => card (I p))
      Finset.univ_nonempty
    refine ⟨p,(Nat.le_div_iff_mul_le hs).mpr ?_⟩
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc]
    exact e.trans (h.maximum priv prod (card (I p)) (fun r => hm r (Finset.mem_univ r)))

end Strong23
