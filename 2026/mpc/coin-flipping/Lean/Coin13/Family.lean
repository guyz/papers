module
public import Coin13.Rate

@[expose] public section

namespace Coin13
open Filter Topology
noncomputable section

/-- Use parties 0,1,2 as the two initial members and the extra survivor. -/
def layout {n m : ℕ} (h : 2*m+3 ≤ n) : Blocks (Fin n) m where
  x := ⟨0, by omega⟩
  y := ⟨1, by omega⟩
  z := ⟨2, by omega⟩
  X := List.ofFn (fun i : Fin m => (⟨i.val + 3, by omega⟩ : Fin n))
  Y := List.ofFn (fun i : Fin m => (⟨i.val + m + 3, by omega⟩ : Fin n))
  lenX := List.length_ofFn
  lenY := List.length_ofFn
  ndX := List.nodup_ofFn.mpr (by intro i j h; simp only [Fin.mk.injEq] at h; omega)
  ndY := List.nodup_ofFn.mpr (by intro i j h; simp only [Fin.mk.injEq] at h; omega)
  xz := by simp
  yz := by simp
  xy := by simp
  xx := by simp only [List.mem_ofFn, Fin.mk.injEq]; omega
  yy := by simp only [List.mem_ofFn, Fin.mk.injEq]; omega
  zx := by simp only [List.mem_ofFn, Fin.mk.injEq]; omega
  zy := by simp only [List.mem_ofFn, Fin.mk.injEq]; omega
  yx := by simp only [List.mem_ofFn, Fin.mk.injEq]; omega
  xy' := by simp only [List.mem_ofFn, Fin.mk.injEq]; omega
  disj := by
    intro q hq hq'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨j, he⟩ := List.mem_ofFn.mp hq'
    simp only [Fin.mk.injEq] at he
    omega

namespace Prefactor

/-- Finite product tapes and an error guarantee on observable tests, on the
round sequence in the paper. The hypotheses allow a different alphabet per party. -/
def admits (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (S : System (Fin n) T), (S.r:ℝ) = rounds n ∧ S.delta ≤ 1/8 ∧ S.eps ≤ ε

theorem lower {n : ℕ} {ε : ℝ} (hn : 5 ≤ n) (h : admits n ε) :
    cStar * rounds n ^ (-(4:ℝ)/5) ≤ aStar ^ labels n + 8 * ε := by
  obtain ⟨T, inst, ne, S, hr, hd, he⟩ := h
  have h1 : (1:ℝ) ≤ S.r := by rw [hr]; exact one_le_pow₀ (by norm_num)
  have hh := S.explicitRate (by exact_mod_cast h1) hd (layout (fits hn))
  rw [hr] at hh
  linarith only [hh, he]

theorem exponential (F noise : ℕ → ℝ)
    (hn : ∀ᶠ n in atTop, 0 ≤ noise n)
    (small : Tendsto (fun n => rounds n * noise n) atTop (𝓝 0))
    (systems : ∀ᶠ n in atTop, admits n (F n / rounds n + noise n)) :
    ∀ᶠ n : ℕ in atTop, cStar / 32 * (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ F n := by
  rw [show cStar / 32 = cStar / 8 / 4 by ring]
  apply necessary F (fun n => F n / rounds n + noise n) noise
    (C := 1/8) (show 0 < cStar/8 by exact div_pos cStar_pos (by norm_num))
    contraction.1 contraction.2.1 contraction.2.2 small
  · filter_upwards [systems, hn, eventually_ge_atTop 5] with n hs he hn'
    linarith only [lower hn' hs, he]
  · exact Eventually.of_forall fun _ => le_rfl

end Prefactor
end
end Coin13
