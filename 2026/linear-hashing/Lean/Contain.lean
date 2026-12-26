import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A bound on extending the containment event for a uniform subspace. -/
namespace Bucket
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype V]

-- An automorphism fixing S can carry any exterior vector to any other.
theorem moveOutside (S : Submodule F V) {x y : V} (hx : x ∉ S) (hy : y ∉ S) :
    ∃ e : V ≃ₗ[F] V, e x = y ∧ ∀ v ∈ S, e v = v := by
  have aux (a : V) (h : a ∉ S) :
      ∃ f : V →ₗ[F] F, f a ≠ 0 ∧ ∀ v ∈ S, f v = 0 := by
    obtain ⟨f, ne, eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    refine ⟨f,ne,fun v hv => ?_⟩
    have hmem : f v ∈ S.map f := ⟨v,hv,rfl⟩
    simpa [eq] using hmem
  obtain ⟨f, fx, fs⟩ := aux x hx
  obtain ⟨g, gy, gs⟩ := aux y hy
  have ex : ∃ h : V →ₗ[F] F, h x ≠ 0 ∧ h y ≠ 0 ∧ ∀ v ∈ S, h v = 0 := by
    by_cases fy : f y = 0
    · by_cases gx : g x = 0
      · exact ⟨f+g,by simpa [gx] using fx,by simpa [fy] using gy,
          fun v hv => by simp [fs v hv,gs v hv]⟩
      · exact ⟨g,gx,gy,gs⟩
    · exact ⟨f,fx,fy,fs⟩
  obtain ⟨h, hn, hk, hs⟩ := ex
  let a : V →ₗ[F] F := (h x)⁻¹ • h
  have ax : a x = 1 := by simp [a,hn]
  have ay : a y ≠ 0 := by simp [a,hn,hk]
  let b : V →ₗ[F] V := LinearMap.id + a.smulRight (y-x)
  have hb (v : V) : b v = v + a v • (y-x) := rfl
  have hi : Function.Injective b := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have hv' := congrArg a hv
    rw [hb,map_add,map_smul,map_sub,ax,map_zero,smul_eq_mul] at hv'
    have hz : a v * a y = 0 := by linear_combination hv'
    have h0 := (mul_eq_zero.mp hz).resolve_right ay
    simpa [hb,h0] using hv
  refine ⟨LinearEquiv.ofInjectiveEndo b hi,?_,?_⟩
  · change b x = y
    simp [hb,ax]
  · intro v hv
    change b v = v
    simp [hb,a,hs v hv]

-- The distribution can be any probability law invariant under change of
-- basis and supported on kernels of index N.
variable [Fintype (Submodule F V)]
def contained (w : Submodule F V → ℝ) (S : Submodule F V) : ℝ :=
  ∑ C, if S ≤ C then w C else 0

def extend (S : Submodule F V) (x : V) := S ⊔ Submodule.span F {x}

omit [Fintype V] [Fintype (Submodule F V)] in
theorem extend_le {S C : Submodule F V} {x : V} :
    extend S x ≤ C ↔ S ≤ C ∧ x ∈ C := by
  simp [extend,sup_le_iff,Submodule.span_singleton_le_iff_mem]

structure Indexed (w : Submodule F V → ℝ) (N : ℝ) : Prop where
  pos : 1 ≤ N
  nonneg : ∀ C, 0 ≤ w C
  mass : ∑ C, w C = 1
  support : ∀ C, w C ≠ 0 → N * (Nat.card C : ℝ) = Fintype.card V
  inv : ∀ (e : V ≃ₗ[F] V) C, w (C.map (e : V →ₗ[F] V)) = w C

variable {w : Submodule F V → ℝ} {N : ℝ}

theorem outside_eq (hw : Indexed w N) (S : Submodule F V) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) :
    contained w (extend S x) = contained w (extend S y) := by
  obtain ⟨e,ex,es⟩ := moveOutside S hx hy
  apply Fintype.sum_equiv (Submodule.orderIsoMapComap e).toEquiv
  intro C
  have hs : S ≤ C.map (e : V →ₗ[F] V) ↔ S ≤ C := by
    have hm (v : V) (hv : v ∈ S) :
        v ∈ C.map (e : V →ₗ[F] V) ↔ v ∈ C := by
      rw [Submodule.mem_map_equiv, show e.symm v = v from e.symm_apply_eq.mpr (es v hv).symm]
    exact ⟨fun h v hv => (hm v hv).mp (h hv),fun h v hv => (hm v hv).mpr (h hv)⟩
  change (if extend S x ≤ C then w C else 0) =
    if extend S y ≤ C.map (e : V →ₗ[F] V) then w (C.map (e : V →ₗ[F] V)) else 0
  simp only [extend_le,hw.inv e C,hs,Submodule.mem_map_equiv,← ex,e.symm_apply_apply]

theorem contained_nonneg (hw : Indexed w N) (S : Submodule F V) : 0 ≤ contained w S := by
  unfold contained
  exact sum_nonneg fun C _ => by split <;> simp [hw.nonneg]

theorem included (hw : Indexed w N) (S : Submodule F V) (x : V) :
    contained w (extend S x) ≤ contained w S := by
  apply sum_le_sum
  intro C _
  simp only [extend_le]
  split_ifs with h h1 h2
  · exact le_rfl
  · exact False.elim (h1 h.1)
  · exact hw.nonneg C
  · exact le_rfl

theorem stepBound (hw : Indexed w N) (S : Submodule F V) {x : V} (hx : x ∉ S) :
    N * contained w (extend S x) ≤ contained w S := by
  have cmp (y : V) : contained w (extend S x) ≤ contained w (extend S y) := by
    by_cases hy : y ∈ S
    · have hh : extend S y = S := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem y S).mpr hy)
      rw [hh]
      exact included hw S x
    exact (outside_eq hw S hx hy).le
  have hav : (Fintype.card V : ℝ) * contained w (extend S x) ≤
      ∑ y : V, contained w (extend S y) := by
    simpa using sum_le_sum (s := (univ : Finset V)) (fun y _ => cmp y)
  have hs : N * (∑ y : V, contained w (extend S y)) =
      (Fintype.card V : ℝ) * contained w S := by
    unfold contained
    rw [sum_comm,mul_sum,mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases h : S ≤ C
    · have hC : ∑ y : V, (if extend S y ≤ C then w C else 0) =
          (Nat.card C : ℝ) * w C := by
        simp only [extend_le,h,true_and,← sum_filter,sum_const,nsmul_eq_mul]
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rw [hC,ite_eq_left h,← mul_assoc]
      by_cases hn : w C = 0
      · simp [hn]
      rw [hw.support C hn]
    · simp [extend_le,h]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V : ℝ) by positivity)
  rw [mul_left_comm,← hs]
  exact mul_le_mul_of_nonneg_left hav (by linarith [hw.pos])

end
end Bucket
