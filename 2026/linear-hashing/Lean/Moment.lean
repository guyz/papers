import Contain

/-! Expansion of a weighted coset moment for weights
    independent of the sampled subspace. -/
namespace Bucket
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype V]

theorem extend_card [Fintype F] (S : Submodule F V) (u : V) :
    Nat.card (extend S u) ≤ Nat.card S * Fintype.card F := by
  let f : S × F → extend S u := fun z =>
    ⟨z.1.val + z.2 • u, Submodule.mem_sup.mpr
      ⟨z.1.val,z.1.property,z.2 • u,Submodule.mem_span_singleton.mpr ⟨z.2,rfl⟩,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨s,hs,v,hv,he⟩ := Submodule.mem_sup.mp y.property
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨(⟨s,hs⟩,c), Subtype.ext he⟩
  rw [← Nat.card_eq_fintype_card (α := F),← Nat.card_prod]
  exact Nat.card_le_card_of_surjective f hf

def load (N : ℝ) (p : V → ℝ) (a : V) (C : Submodule F V) : ℝ :=
  ∑ x, p x * (if x-a ∈ C then N else 0)

variable [Fintype (Submodule F V)]
variable {w : Submodule F V → ℝ} {N : ℝ} {p : V → ℝ} {m : ℝ}

def restricted (w : Submodule F V → ℝ) (N : ℝ) (p : V → ℝ)
    (a : V) (S : Submodule F V) (r : ℕ) : ℝ :=
  ∑ C, if S ≤ C then w C * (load N p a C)^r else 0

theorem expansion (w : Submodule F V → ℝ) (N : ℝ) (p : V → ℝ)
    (a : V) (S : Submodule F V) (r : ℕ) :
    restricted w N p a S (r+1) =
    ∑ x, p x * (N * restricted w N p a (extend S (x-a)) r) := by
  unfold restricted
  simp_rw [mul_sum]
  rw [sum_comm (f := fun x C => p x * (N * (if extend S (x-a) ≤ C then
      w C * load N p a C ^ r else 0)))]
  apply sum_congr rfl
  intro C _
  by_cases h : S ≤ C
  · rw [ite_eq_left h,pow_succ]
    conv_lhs => arg 2; arg 2; unfold load
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases h' : x-a ∈ C <;> simp [extend_le,h,h']; ring
  · simp [extend_le,h]

omit [Fintype (Submodule F V)] in
theorem load_bound (hn : 0 ≤ N) (hm : ∀ x, p x ≤ m) (a : V) (S : Submodule F V) :
    load N p a S ≤ N*m*(Nat.card S : ℝ) := by
  calc
    _ ≤ ∑ x : V, if x-a ∈ S then N*m else (0:ℝ) := by
      apply sum_le_sum
      intro x _
      split
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm x) hn
      · simp
    _ = ∑ x : V, if x ∈ S then N*m else (0:ℝ) :=
      Fintype.sum_equiv (Equiv.subRight a) _ _ (fun x => rfl)
    _ = _ := by
      simp only [← sum_filter,sum_const,nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm]


end
end Bucket
