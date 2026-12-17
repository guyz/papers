import Mathlib

/- ExampleOrbit -/
section
/-!
Arithmetic and coordinates for the 24-point example.
The block columns are indexed by (level, register coordinate). The right
columns are indexed by the levels. All coordinates are over the reals.
-/

noncomputable section

namespace Sturmfels

abbrev Reg := Fin 4 → ℝ
abbrev IX := Fin 3 × Fin 4
abbrev XVec := IX → ℝ
abbrev YVec := Fin 3 → ℝ

def basisReg (l : Fin 4) : Reg := Pi.single l 1

def vert (i : Fin 3) : YVec := Pi.single i 1

def E (i : Fin 3) : Reg →ₗ[ℝ] XVec where
  toFun b j := if j.1 = i then b j.2 else 0
  map_add' b c := by ext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' a b := by ext j; simp only [RingHom.id_apply, Pi.smul_apply]; split <;> simp

def block (i : Fin 3) : XVec →ₗ[ℝ] Reg where
  toFun x l := x (i,l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mass (i : Fin 3) : XVec →ₗ[ℝ] ℝ :=
  ∑ l : Fin 4, (LinearMap.proj (i,l) : XVec →ₗ[ℝ] ℝ)

def M : Reg →ₗ[ℝ] Reg where
  toFun b := ![b 0 / 2, b 1 / 4, b 2 + b 0 / 2 - 3 * b 1 / 4, b 3 + 3 * b 1 / 2]
  map_add' a b := by ext j; fin_cases j <;> simp <;> ring
  map_smul' a b := by ext j; fin_cases j <;> simp <;> ring

def orbit : ℕ → Reg →ₗ[ℝ] Reg
  | 0 => LinearMap.id
  | n+1 => (orbit n).comp M

def curve (t : ℝ) : Reg :=
  ![2*t/3, (15/16)/3, (t^2-2*t+15/16)/3, (3-t^2-30/16)/3]

def X (i : Fin 3) : Reg →ₗ[ℝ] XVec :=
  (2:ℝ) • E i - (E (i+1)).comp M

def Y (i : Fin 3) : YVec :=
  (2:ℝ) • vert i - vert (i+1)

def exitA (i : Fin 3) (l : Fin 4) : XVec × YVec :=
  (X i (basisReg l), vert i)

def exitB (i : Fin 3) (l : Fin 4) : XVec × YVec :=
  (E (i+1) (basisReg l), Y i)

def terminals : Set (XVec × YVec) :=
  {p | ∃ i l, p = exitA i l ∨ p = exitB i l}

theorem exitA_mem (i : Fin 3) (l : Fin 4) : exitA i l ∈ terminals :=
  ⟨i, l, Or.inl rfl⟩

theorem exitB_mem (i : Fin 3) (l : Fin 4) : exitB i l ∈ terminals :=
  ⟨i, l, Or.inr rfl⟩

@[simp] theorem vert_apply (i j : Fin 3) : vert i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] theorem basisReg_apply (l j : Fin 4) : basisReg l j = if j = l then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] theorem E_apply (i : Fin 3) (b : Reg) (j : IX) :
    E i b j = if j.1 = i then b j.2 else 0 := rfl

@[simp] theorem block_apply (i : Fin 3) (x : XVec) (l : Fin 4) :
    block i x l = x (i,l) := rfl

theorem mass_apply (i : Fin 3) (x : XVec) :
    mass i x = ∑ l : Fin 4, x (i,l) := by
  simp [mass, LinearMap.sum_apply]

@[simp] theorem block_self (i : Fin 3) (b : Reg) : block i (E i b) = b := by
  ext; simp

theorem block_other {i j : Fin 3} (h : i ≠ j) (b : Reg) : block i (E j b) = 0 := by
  ext; simp [h]

@[simp] theorem mass_E (i j : Fin 3) (b : Reg) :
    mass i (E j b) = if i = j then ∑ l, b l else 0 := by
  by_cases h : i = j <;> simp [mass_apply, h]

@[simp] theorem basisReg_sum (l : Fin 4) : ∑ j, basisReg l j = 1 := by simp

@[simp] theorem vert_sum (i : Fin 3) : ∑ j, vert i j = 1 := by simp

@[simp] theorem M_sum (b : Reg) : ∑ j, M b j = ∑ j, b j := by
  simp [Fin.sum_univ_four, M]
  ring

@[simp] theorem curve_sum (t : ℝ) : ∑ j, curve t j = 1 := by
  simp [Fin.sum_univ_four, curve]
  ring

@[simp] theorem orbit_zero (b : Reg) : orbit 0 b = b := rfl

theorem orbit_succ (n : ℕ) (b : Reg) : orbit (n+1) b = orbit n (M b) := rfl

theorem orbit_step (n : ℕ) (b : Reg) : orbit (n+1) b = M (orbit n b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (M b)

@[simp] theorem orbit_sum (n : ℕ) (b : Reg) : ∑ j, orbit n b j = ∑ j, b j := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbit_step, M_sum, ih]

theorem orbit_curve (n : ℕ) (t : ℝ) :
    orbit n (curve t) =
      ![2*t*(1/2)^n/3, (15/16)*((1/2)^n)^2/3,
        ((t - (1/2)^n)^2 - ((1/2)^n)^2 / 16) / 3,
        (3 - t^2 - (30/16)*((1/2)^n)^2)/3] := by
  induction n with
  | zero =>
    ext j
    fin_cases j <;> simp [curve]
    ring
  | succ n ih =>
    rw [orbit_step, ih]
    ext j
    fin_cases j <;> simp [M, pow_succ] <;> ring

theorem curve_nonneg_iff (t : ℝ) (ht : 0 < t) (ht' : t < 1/4) :
    (∀ n : ℕ, ∀ l : Fin 4, 0 ≤ orbit n (curve t) l) ↔
      ∀ n : ℕ, ((1/2:ℝ)^n)^2 / 16 ≤ (t - (1/2:ℝ)^n)^2 := by
  constructor
  · intro h n
    have a := h n 2
    rw [orbit_curve] at a
    change 0 ≤ ((t - (1/2:ℝ)^n)^2 - ((1/2:ℝ)^n)^2 / 16) / 3 at a
    linarith
  · intro h n l
    rw [orbit_curve]
    have hn : ((1/2:ℝ)^n)^2 ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    fin_cases l
    · change 0 ≤ 2*t*(1/2:ℝ)^n/3
      positivity
    · change 0 ≤ (15/16)*((1/2:ℝ)^n)^2/3
      positivity
    · change 0 ≤ ((t - (1/2:ℝ)^n)^2 - ((1/2:ℝ)^n)^2 / 16) / 3
      linarith [h n]
    · change 0 ≤ (3 - t^2 - (30/16)*((1/2:ℝ)^n)^2)/3
      nlinarith

end Sturmfels
end
end

/- Hull -/
section
/-! Block embedding into a matrix space and functional rank-one convex hulls. -/
noncomputable section
namespace Sturmfels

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
private lemma rc_sub_const {g : Mat I J → ℝ} (hg : RC g) (c : ℝ) :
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
    ∃ u v, Hull T u v ∧ v j = 0 ∧ 0 < L u v ∧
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
    exact (hc.trans_le hm').trans_eq he
  · intro l a hl
    have ct : Continuous (fun B : Mat I J => l (xs B 0)) :=
      l.continuous_of_finiteDimensional.comp
        (show Continuous (fun B : Mat I J => xs B 0) from
          continuous_pi fun i => continuous_id.matrix_elem (0 : Fin 2) (Sum.inl i : I ⊕ J))
    refine closure_minimal (s := S) (t := {B | l (xs B 0) ≤ a}) ?_
      (isClosed_le ct continuous_const) hA
    intro B hB
    exact (projected hB.1).prod' l (LinearMap.proj j) a 0 hl hB.2.1



end Sturmfels
end
end

/- ExamplePoints -/
section
/-! Enumeration, cardinality, rationality and support restrictions at the exits. -/
noncomputable section
namespace Sturmfels

theorem step_ne : ∀ i : Fin 3, i+1 ≠ i := by decide
theorem prev_ne : ∀ i : Fin 3, i+2 ≠ i := by decide
theorem prev_ne_step : ∀ i : Fin 3, i+2 ≠ i+1 := by decide
theorem third_step : ∀ i : Fin 3, i+1+1 = i+2 := by decide
theorem prev_step : ∀ i : Fin 3, i+2+1 = i := by decide

theorem cycle_sum {G : Type} [AddCommMonoid G] (g : Fin 3 → G) (i : Fin 3) :
    g i + g (i+1) + g (i+2) = ∑ j, g j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change g 1 + g 2 + g 0 = _
    ac_rfl
  · change g 2 + g 0 + g 1 = _
    ac_rfl

theorem cycle_cases : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide

@[simp] theorem X_apply (i : Fin 3) (b : Reg) : X i b = (2:ℝ) • E i b - E (i+1) (M b) := rfl

@[simp] theorem Y_self (i : Fin 3) : Y i i = 2 := by
  simp [Y, Ne.symm (step_ne i)]

@[simp] theorem Y_step (i : Fin 3) : Y i (i+1) = -1 := by
  simp [Y, step_ne i]

@[simp] theorem Y_prev (i : Fin 3) : Y i (i+2) = 0 := by
  simp [Y, prev_ne i, prev_ne_step i]

@[simp] theorem block_X_self (i : Fin 3) (b : Reg) : block i (X i b) = (2:ℝ) • b := by
  rw [X_apply, map_sub, map_smul, block_self, block_other (step_ne i).symm, sub_zero]

@[simp] theorem block_X_step (i : Fin 3) (b : Reg) : block (i+1) (X i b) = -M b := by
  rw [X_apply, map_sub, map_smul, block_self, block_other (step_ne i), smul_zero, zero_sub]

@[simp] theorem block_X_prev (i : Fin 3) (b : Reg) : block (i+2) (X i b) = 0 := by
  rw [X_apply, map_sub, map_smul, block_other (prev_ne i), block_other (prev_ne_step i)]
  simp

theorem positiveY_cases (p : XVec × YVec) (hp : p ∈ terminals) (i : Fin 3)
    (hy : 0 < p.2 i) : ∃ l, p = exitA i l ∨ p = exitB i l := by
  obtain ⟨j,l,hj|hj⟩ := hp
  · subst p
    by_cases h : i = j
    · exact ⟨l, Or.inl (by rw [h])⟩
    simp [exitA, h] at hy
  · subst p
    rcases cycle_cases j i with h|h|h
    · exact ⟨l, Or.inr (by rw [h])⟩
    · norm_num [exitB, h] at hy
    · norm_num [exitB, h] at hy

def exitPoint : Bool × Fin 3 × Fin 4 → XVec × YVec
  | (false, i, l) => exitA i l
  | (true, i, l) => exitB i l

theorem exit_range : terminals = Set.range exitPoint := by
  ext p
  constructor
  · rintro ⟨i,l,h|h⟩
    · exact ⟨(false,i,l),h.symm⟩
    · exact ⟨(true,i,l),h.symm⟩
  · rintro ⟨⟨b,i,l⟩,rfl⟩
    cases b
    · exact exitA_mem i l
    · exact exitB_mem i l

theorem terminals_finite : terminals.Finite := by
  rw [exit_range]
  exact Set.finite_range _

theorem exit_injective : Function.Injective exitPoint := by
  rintro ⟨a,i,l⟩ ⟨b,j,m⟩ h
  have hi : 0 < (exitPoint (b,j,m)).2 i := by
    rw [← h]
    cases a <;> simp [exitPoint, exitA, exitB]
  have hij : i = j := by
    rcases cycle_cases j i with r|r|r
    · exact r
    · rw [r] at hi
      cases b <;> norm_num [exitPoint, exitA, exitB] at hi
    · rw [r] at hi
      cases b <;> norm_num [exitPoint, exitA, exitB] at hi
  subst j
  have hab : a = b := by
    have h' := congrArg (fun p : XVec × YVec => p.2 i) h
    cases a <;> cases b <;> first | rfl | norm_num [exitPoint, exitA, exitB] at h'
  subst b
  have hlm : l = m := by
    by_contra hne
    cases a
    · have hx := congrArg (fun p : XVec × YVec => block i p.1) h
      change block i (X i (basisReg l)) = block i (X i (basisReg m)) at hx
      rw [block_X_self, block_X_self] at hx
      have hz := congrFun hx l
      norm_num [hne] at hz
    · have hx := congrArg (fun p : XVec × YVec => block (i+1) p.1) h
      change block (i+1) (E (i+1) (basisReg l)) = block (i+1) (E (i+1) (basisReg m)) at hx
      rw [block_self, block_self] at hx
      have hz := congrFun hx l
      norm_num [hne] at hz
  rw [hlm]

theorem terminals_ncard : terminals.ncard = 24 := by
  rw [exit_range, Set.ncard_range_of_injective exit_injective, Nat.card_eq_fintype_card]
  simp

private theorem basisReg_rat (l j : Fin 4) : ∃ r : ℚ, basisReg l j = (r : ℝ) :=
  ⟨if j = l then 1 else 0, by split <;> simp_all⟩

private theorem M_rat (l j : Fin 4) : ∃ r : ℚ, M (basisReg l) j = (r : ℝ) := by
  obtain ⟨a,ha⟩ := basisReg_rat l 0
  obtain ⟨b,hb⟩ := basisReg_rat l 1
  obtain ⟨c,hc⟩ := basisReg_rat l 2
  obtain ⟨d,hd⟩ := basisReg_rat l 3
  fin_cases j
  · exact ⟨a/2, by change basisReg l 0 / 2 = _; rw [ha]; push_cast; rfl⟩
  · exact ⟨b/4, by change basisReg l 1 / 4 = _; rw [hb]; push_cast; rfl⟩
  · refine ⟨c+a/2-3*b/4, ?_⟩
    change basisReg l 2 + basisReg l 0 / 2 - 3 * basisReg l 1 / 4 = _
    rw [ha,hb,hc]
    push_cast
    rfl
  · refine ⟨d+3*b/2, ?_⟩
    change basisReg l 3 + 3 * basisReg l 1 / 2 = _
    rw [hb,hd]
    push_cast
    rfl

theorem terminals_rat (p : XVec × YVec) (hp : p ∈ terminals) :
    (∀ i, ∃ r : ℚ, p.1 i = (r : ℝ)) ∧ (∀ j, ∃ r : ℚ, p.2 j = (r : ℝ)) := by
  obtain ⟨i,l,rfl|rfl⟩ := hp
  · constructor
    · intro j
      obtain ⟨a,ha⟩ := basisReg_rat l j.2
      obtain ⟨b,hb⟩ := M_rat l j.2
      refine ⟨2*(if j.1 = i then a else 0) - (if j.1 = i+1 then b else 0), ?_⟩
      simp only [exitA, X_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E_apply, ha, hb]
      split_ifs <;> simp
    · intro j
      exact ⟨if j = i then 1 else 0, by split <;> simp_all [exitA]⟩
  · constructor
    · intro j
      obtain ⟨a,ha⟩ := basisReg_rat l j.2
      refine ⟨if j.1 = i+1 then a else 0, ?_⟩
      simp only [exitB, E_apply, ha]
      split_ifs <;> simp
    · intro j
      exact ⟨2*(if j = i then 1 else 0) - (if j = i+1 then 1 else 0), by split_ifs <;> simp_all [exitB,Y]⟩

end Sturmfels
end
end

/- ExamplePositive -/
section
/-! Infinite admissible orbits imply the rank-one Jensen inequalities.
Only finite convex combinations and the Archimedean property are used.
-/
noncomputable section
namespace Sturmfels

abbrev Test := Mat IX (Fin 3) → ℝ

theorem jensen_register (f : Test) (hf : RC f) (y : YVec)
    (F : Reg →ₗ[ℝ] XVec) (b : Reg) (hb : ∀ l, 0 ≤ b l) (hs : ∑ l, b l = 1)
    (B : ℝ) (hB : ∀ l, f (pt (F (basisReg l)) y) ≤ B) :
    f (pt (F b) y) ≤ B := by
  have he : (∑ l, b l • F (basisReg l)) = F b := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, mul_ite]
  have h := (hf.left y).map_sum_le (p := fun l => F (basisReg l))
    (fun l _ => hb l) hs (fun _ _ => Set.mem_univ _)
  rw [he] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ l, b l • B :=
      Finset.sum_le_sum (fun l _ => smul_le_smul_of_nonneg_left (hB l) (hb l))
    _ = B := by rw [← Finset.sum_smul, hs, one_smul]

theorem amplify_step (f : Test) (hf : RC f) (ht : ∀ p ∈ terminals, f (pt p.1 p.2) ≤ 0)
    (i : Fin 3) (b : Reg) (hb : ∀ l, 0 ≤ b l) (hs : ∑ l, b l = 1)
    (hm : ∀ l, 0 ≤ M b l) :
    4 * f (pt (E i b) (vert i)) ≤ f (pt (E (i+1) (M b)) (vert (i+1))) := by
  have hA := jensen_register f hf (vert i) (X i) b hb hs 0
    (fun l => ht _ (exitA_mem i l))
  have hB := jensen_register f hf (Y i) (E (i+1)) (M b) hm (by rw [M_sum,hs]) 0
    (fun l => ht _ (exitB_mem i l))
  have havgX : (1/2:ℝ) • X i b + (1/2:ℝ) • E (i+1) (M b) = E i b := by
    change (1/2:ℝ) • ((2:ℝ) • E i b - E (i+1) (M b)) + _ = _
    module
  have havgY : (1/2:ℝ) • Y i + (1/2:ℝ) • vert (i+1) = vert i := by
    unfold Y
    module
  have h₁ := (hf.left (vert i)).2 (Set.mem_univ (X i b)) (Set.mem_univ (E (i+1) (M b)))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h₂ := (hf.right (E (i+1) (M b))).2 (Set.mem_univ (Y i)) (Set.mem_univ (vert (i+1)))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [havgX, smul_eq_mul, smul_eq_mul] at h₁
  rw [havgY, smul_eq_mul, smul_eq_mul] at h₂
  linarith only [hA,hB,h₁,h₂]

theorem admissible_mem (i : Fin 3) (b : Reg) (hs : ∑ l, b l = 1)
    (h : ∀ n : ℕ, ∀ l, 0 ≤ orbit n b l) : Hull terminals (E i b) (vert i) := by
  intro f hf ht
  let edge : IX → ℝ := fun j => f (pt (E j.1 (basisReg j.2)) (vert j.1))
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ edge Finset.univ_nonempty
  have hbound (n : ℕ) (j : Fin 3) :
      f (pt (E j (orbit n b)) (vert j)) ≤ edge k :=
    jensen_register f hf _ _ _ (h n) (by rw [orbit_sum,hs]) _
      (fun l => hk (j,l) (Finset.mem_univ _))
  by_contra! hpos
  have hgrow (n : ℕ) : ∃ j : Fin 3,
      ((n:ℝ)+1) * f (pt (E i b) (vert i)) ≤ f (pt (E j (orbit n b)) (vert j)) := by
    induction n with
    | zero => exact ⟨i, by simp⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      have hd := amplify_step f hf ht j _ (h n) (by rw [orbit_sum,hs])
        (by rw [← orbit_step]; exact h (n+1))
      refine ⟨j+1, ?_⟩
      rw [orbit_step, Nat.cast_succ]
      nlinarith only [hd,hj,hpos,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hpos.le]
  obtain ⟨n, hn⟩ := exists_nat_gt (edge k / f (pt (E i b) (vert i)))
  obtain ⟨j, hj⟩ := hgrow n
  have he := (div_lt_iff₀ hpos).mp hn
  linarith only [he,hj.trans (hbound n j),hpos]

end Sturmfels
end
end

/- ExampleRank -/
section
/-! Comparison with the usual rank-one line definition, using Mathlib matrix rank. -/
noncomputable section
namespace Sturmfels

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

end Sturmfels
end
end

/- ExampleRestrictions -/
section
/-! Affine and support restrictions inside the functional rank-one hull.
The boundary reached by a cut inherits all left inequalities valid on
terminals with positive right coordinate at the chosen level.
-/
noncomputable section
namespace Sturmfels

def totalX : XVec →ₗ[ℝ] ℝ := ∑ i, mass i
def totalY : YVec →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, (LinearMap.proj i : YVec →ₗ[ℝ] ℝ)

theorem totalX_apply (x : XVec) (i : Fin 3) :
    totalX x = mass i x + mass (i+1) x + mass (i+2) x := by
  rw [totalX, LinearMap.sum_apply, ← cycle_sum (fun j => mass j x) i]

theorem totalY_apply (y : YVec) (i : Fin 3) :
    totalY y = y i + y (i+1) + y (i+2) := by
  rw [cycle_sum]
  simp [totalY, LinearMap.sum_apply]

@[simp] theorem totalX_E (i : Fin 3) (b : Reg) : totalX (E i b) = ∑ l, b l := by
  simp [totalX, LinearMap.sum_apply]

@[simp] theorem totalY_vert (i : Fin 3) : totalY (vert i) = 1 := by
  simp [totalY, LinearMap.sum_apply]

theorem terminal_totals (p : XVec × YVec) (hp : p ∈ terminals) :
    totalX p.1 = 1 ∧ totalY p.2 = 1 := by
  obtain ⟨i,l,rfl|rfl⟩ := hp <;> norm_num [exitA,exitB,Y]

theorem hull_totals {x : XVec} {y : YVec} (h : Hull terminals x y) :
    totalX x = 1 ∧ totalY y = 1 := by
  constructor
  · apply le_antisymm
    · exact h.prod' totalX 0 1 (-1) (fun p hp _ => (terminal_totals p hp).1.le) (by simp)
    · have hn := h.prod' (-totalX) 0 (-1) (-1)
        (fun p hp _ => by simp [(terminal_totals p hp).1]) (by simp)
      simpa using hn
  · apply le_antisymm
    · exact h.prod 0 totalY (-1) 1 (fun p hp _ => (terminal_totals p hp).2.le) (by simp)
    · have hn := h.prod 0 (-totalY) (-1) (-1)
        (fun p hp _ => by simp [(terminal_totals p hp).2]) (by simp)
      simpa using hn

theorem terminal_mass_support (p : XVec × YVec) (hp : p ∈ terminals)
    (i : Fin 3) (hx : 0 < mass i p.1) : p.2 (i+1) = 0 := by
  obtain ⟨j,l,rfl|rfl⟩ := hp
  · by_cases e : i = j
    · subst i
      simp [exitA]
    · simp [exitA,e] at hx
      split_ifs at hx <;> norm_num at hx
  · by_cases e : i = j+1
    · subst i
      rw [third_step]
      exact Y_prev j
    · simp [exitB,e] at hx

theorem hull_mass_support {x : XVec} {y : YVec} (h : Hull terminals x y)
    (i : Fin 3) (hx : 0 < mass i x) : y (i+1) = 0 := by
  let r : YVec →ₗ[ℝ] ℝ := LinearMap.proj (i+1)
  have hz (p : XVec × YVec) (hp : p ∈ terminals) (hp' : 0 < mass i p.1) :
      r p.2 = 0 := terminal_mass_support p hp i hp'
  have h₁ := h.prod (mass i) r 0 0 (fun p hp hp' => (hz p hp hp').le) hx
  have h₂ := h.prod (mass i) (-r) 0 0
    (fun p hp hp' => by simp [hz p hp hp']) hx
  exact le_antisymm h₁ (by simpa [r] using h₂)

def LeftFace (i : Fin 3) (x : XVec) : Prop :=
  ∀ (l : XVec →ₗ[ℝ] ℝ) (a : ℝ),
    (∀ p ∈ terminals, 0 < p.2 i → l p.1 ≤ a) → l x ≤ a

theorem hull_face {x : XVec} {y : YVec} (h : Hull terminals x y)
    (i : Fin 3) (hy : 0 < y i) : LeftFace i x := by
  intro l a ht
  exact h.prod' l (LinearMap.proj i) a 0 ht hy

theorem face_nonneg {i : Fin 3} {x : XVec} (h : LeftFace i x) (l : Fin 4) :
    0 ≤ x (i,l) := by
  let L : XVec →ₗ[ℝ] ℝ := LinearMap.proj (i,l)
  have ht (p : XVec × YVec) (hp : p ∈ terminals) (hy : 0 < p.2 i) :
      0 ≤ L p.1 := by
    obtain ⟨j,rfl|rfl⟩ := positiveY_cases p hp i hy
    · change 0 ≤ block i (X i (basisReg j)) l
      rw [block_X_self]
      simp
      split <;> norm_num
    · change 0 ≤ block i (E (i+1) (basisReg j)) l
      rw [block_other (step_ne i).symm]
      simp
  have hh := h (-L) 0 (fun p hp hy => neg_nonpos.mpr (ht p hp hy))
  simpa [L] using hh

theorem face_prev {i : Fin 3} {x : XVec} (h : LeftFace i x) :
    block (i+2) x = 0 := by
  ext l
  let L : XVec →ₗ[ℝ] ℝ := LinearMap.proj (i+2,l)
  have ht (p : XVec × YVec) (hp : p ∈ terminals) (hy : 0 < p.2 i) :
      L p.1 = 0 := by
    obtain ⟨j,rfl|rfl⟩ := positiveY_cases p hp i hy
    · exact congrFun (block_X_prev i (basisReg j)) l
    · exact congrFun (block_other (prev_ne_step i) (basisReg j)) l
  have hu := h L 0 (fun p hp hy => (ht p hp hy).le)
  have hd := h (-L) 0 (fun p hp hy => neg_nonpos.mpr (ht p hp hy).ge)
  exact le_antisymm hu (by simpa [L] using hd)

theorem face_zero_of_nonpos_mass {i : Fin 3} {x : XVec} (h : LeftFace i x)
    (hs : mass i x ≤ 0) : block i x = 0 := by
  ext l
  have hu : x (i,l) ≤ ∑ m : Fin 4, x (i,m) :=
    Finset.single_le_sum (f := fun m => x (i,m)) (fun j _ => face_nonneg h j) (Finset.mem_univ l)
  rw [mass_apply] at hs
  exact le_antisymm (hu.trans hs) (face_nonneg h l)

theorem synchronize {i : Fin 3} {x : XVec} {y : YVec} (h : Hull terminals x y)
    (hface : LeftFace i x) (hy : y i = 0) (hs : mass i x ≤ 0) :
    x = E (i+1) (block (i+1) x) ∧ y = vert (i+1) := by
  have hzero := face_zero_of_nonpos_mass hface hs
  have hprev := face_prev hface
  have hx : x = E (i+1) (block (i+1) x) := by
    ext ⟨j,l⟩
    rcases cycle_cases i j with r|r|r <;> subst j
    · simpa [Ne.symm (step_ne i)] using congrFun hzero l
    · simp
    · simpa [prev_ne_step i] using congrFun hprev l
  obtain ⟨hxsum,hysum⟩ := hull_totals h
  have hkmass : mass (i+1) x = 1 := by
    have aux : mass (i+1) (E (i+1) (block (i+1) x)) =
        totalX (E (i+1) (block (i+1) x)) := by simp
    exact (congrArg (mass (i+1)) hx).trans
      (aux.trans ((congrArg totalX hx.symm).trans hxsum))
  have hp := hull_mass_support h (i+1) (by rw [hkmass]; norm_num)
  rw [third_step] at hp
  rw [totalY_apply y i,hy,hp,add_zero,zero_add] at hysum
  refine ⟨hx, ?_⟩
  ext j
  rcases cycle_cases i j with r|r|r <;> subst j
  · simp [hy,(step_ne i).symm]
  · simp [hysum]
  · simp [hp,prev_ne_step i]

end Sturmfels
end
end

/- Example -/
section
/-!
The transfer lemma uses one bilinear form for each test on the next register.
When the right coordinate first reaches zero in the hull cut, the only
possible place with a positive value is a synchronized successor.
-/

noncomputable section
namespace Sturmfels

def transferForm (i : Fin 3) (l : Reg →ₗ[ℝ] ℝ) : XVec →ₗ[ℝ] YVec →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => l (M (block i x)) * y i / 4 + l (block (i+1) x) * (y (i+1) + y i / 2))
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)

theorem transfer_apply (i : Fin 3) (l : Reg →ₗ[ℝ] ℝ) (x : XVec) (y : YVec) :
    transferForm i l x y =
      l (M (block i x)) * y i / 4 + l (block (i+1) x) * (y (i+1) + y i / 2) :=
  rfl

theorem transfer_start (i : Fin 3) (l : Reg →ₗ[ℝ] ℝ) (b : Reg) :
    transferForm i l (E i b) (vert i) = l (M b) / 4 := by
  rw [transfer_apply,block_self,block_other (step_ne i)]
  simp

theorem transfer_zero (i : Fin 3) (l : Reg →ₗ[ℝ] ℝ) (p : XVec × YVec)
    (hp : p ∈ terminals) (hy : 0 < p.2 i) : transferForm i l p.1 p.2 = 0 := by
  obtain ⟨m,rfl|rfl⟩ := positiveY_cases p hp i hy
  · change transferForm i l (X i (basisReg m)) (vert i) = 0
    rw [transfer_apply,block_X_self,block_X_step]
    simp
    ring
  · change transferForm i l (E (i+1) (basisReg m)) (Y i) = 0
    rw [transfer_apply,block_other (step_ne i).symm,block_self,Y_self,Y_step]
    norm_num

theorem transfer {i : Fin 3} {b : Reg} (h : Hull terminals (E i b) (vert i))
    (l : Reg →ₗ[ℝ] ℝ) (hl : 0 < l (M b)) :
    ∃ b' : Reg, Hull terminals (E (i+1) b') (vert (i+1)) ∧ 0 < l b' := by
  obtain ⟨x,y,hxy,hy,hpos,hface⟩ :=
    h.cut terminals_finite i (transferForm i l)
      (fun p hp hp' => (transfer_zero i l p hp hp').le)
      (by simp) (by rw [transfer_start]; positivity)
  rw [transfer_apply,hy,mul_zero,zero_div,zero_add,zero_div,add_zero] at hpos
  have hs : mass i x ≤ 0 := by
    by_contra! hh
    rw [hull_mass_support hxy i hh,mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨he,hv⟩ := synchronize hxy hface hy hs
  refine ⟨block (i+1) x, ?_, ?_⟩
  · rw [←he,←hv]
    exact hxy
  · rw [hv] at hpos
    simpa using hpos

theorem necessary (i : Fin 3) (b : Reg) (h : Hull terminals (E i b) (vert i))
    (n : ℕ) (l : Fin 4) : 0 ≤ orbit n b l := by
  induction n generalizing i b with
  | zero =>
    have hface := hull_face h i (by simp)
    simpa using face_nonneg hface l
  | succ n ih =>
    by_contra! hn
    rw [orbit_succ] at hn
    let L : Reg →ₗ[ℝ] ℝ := -((LinearMap.proj l : Reg →ₗ[ℝ] ℝ).comp (orbit n))
    have hL : 0 < L (M b) := neg_pos.mpr hn
    obtain ⟨b',hb',hl'⟩ := transfer h L hL
    exact (not_lt.mpr (ih (i+1) b' hb')) (neg_pos.mp hl')

theorem hull_iff (i : Fin 3) (b : Reg) :
    Hull terminals (E i b) (vert i) ↔
      (∑ l, b l) = 1 ∧ ∀ n : ℕ, ∀ l, 0 ≤ orbit n b l := by
  constructor
  · intro h
    exact ⟨by simpa using (hull_totals h).1,necessary i b h⟩
  · rintro ⟨hs,h⟩
    exact admissible_mem i b hs h

theorem curve_iff (t : ℝ) (ht : 0 < t) (ht' : t < 1/4) :
    Hull terminals (E 0 (curve t)) (vert 0) ↔
      ∀ n : ℕ, ((1/2:ℝ)^n)^2 / 16 ≤ (t - (1/2:ℝ)^n)^2 := by
  rw [hull_iff,curve_nonneg_iff t ht ht', and_iff_right (curve_sum t)]

end Sturmfels
end
end

/- ExampleConclusion -/
section
/-!
The embedded wells are 24 distinct rational matrices of size two by fifteen.
The quadratic curve lies outside the hull at dyadic centers and inside
at eleven eighths of the same centers, arbitrarily close to zero.
-/

noncomputable section
namespace Sturmfels

def wells : Set (Mat IX (Fin 3)) :=
  (fun p : XVec × YVec => pt p.1 p.2) '' terminals

theorem column_count : Fintype.card (IX ⊕ Fin 3) = 15 := by simp [IX]

theorem wells_finite : wells.Finite := terminals_finite.image _

theorem embed_injective :
    Function.Injective (fun p : XVec × YVec => pt p.1 p.2) := by
  intro p q hpq
  apply Prod.ext
  · ext i
    have he := congrArg (fun A : Mat IX (Fin 3) => A 0 (Sum.inl i)) hpq
    simpa [pt] using he
  · ext i
    have he := congrArg (fun A : Mat IX (Fin 3) => A 1 (Sum.inr i)) hpq
    simpa [pt] using he

theorem wells_ncard : wells.ncard = 24 := by
  rw [wells, Set.ncard_image_of_injective _ embed_injective, terminals_ncard]

theorem wells_rat (A : Mat IX (Fin 3)) (h : A ∈ wells) (i : Fin 2) (j : IX ⊕ Fin 3) :
    ∃ r : ℚ, A i j = (r : ℝ) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨hx,hy⟩ := terminals_rat p hp
  cases j with
  | inl j =>
    by_cases hi : i = 0
    · simpa [pt,hi] using hx j
    · exact ⟨0,by simp [pt,hi]⟩
  | inr j =>
    by_cases hi : i = 1
    · simpa [pt,hi] using hy j
    · exact ⟨0,by simp [pt,hi]⟩

theorem dyadic_gap (n m : ℕ) :
    ((1/2:ℝ)^m)^2 / 16 ≤ ((11/8:ℝ)*(1/2:ℝ)^n - (1/2:ℝ)^m)^2 := by
  have hn : 0 < (1/2:ℝ)^n := by positivity
  have hm : 0 < (1/2:ℝ)^m := by positivity
  have h₀ : 0 ≤ (1/2:ℝ)^m/4 := by positivity
  rcases le_or_gt n m with h|h
  · have hq := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num) h
    have h₁ : (1/2:ℝ)^m / 4 ≤ (11/8:ℝ)*(1/2:ℝ)^n - (1/2:ℝ)^m := by
      linarith only [hq,hn]
    nlinarith only [mul_self_le_mul_self h₀ h₁]
  · have hq := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num) (Nat.succ_le_iff.mpr h)
    rw [pow_succ] at hq
    have h₁ : (1/2:ℝ)^m / 4 ≤ (1/2:ℝ)^m - (11/8:ℝ)*(1/2:ℝ)^n := by
      linarith only [hq,hm]
    nlinarith only [mul_self_le_mul_self h₀ h₁]

theorem not_eventual_curve :
    ¬ ∃ (δ : ℝ) (p : Prop), 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      (Hull terminals (E 0 (curve t)) (vert 0) ↔ p) := by
  rintro ⟨δ,p,hδ,h⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < min (δ/2) (1/8) by positivity) (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨hd,hq⟩ := lt_min_iff.mp hn
  have hpos : 0 < (1/2:ℝ)^n := by positivity
  have hsmall : (11/8:ℝ)*(1/2:ℝ)^n < 1/4 := by linarith
  have hin := (curve_iff _ (by positivity) hsmall).mpr (dyadic_gap n)
  have hp := (h _ (by positivity) (by linarith : (11/8:ℝ)*(1/2:ℝ)^n < δ)).mp hin
  have hout := (h _ hpos (by linarith)).mpr hp
  have hbad := (curve_iff _ hpos (by linarith)).mp hout n
  rw [sub_self] at hbad
  exact (not_lt_of_ge hbad) (by simpa only [zero_pow (by decide : 2 ≠ 0)]
    using (show (0:ℝ) < ((1/2:ℝ)^n)^2 / 16 by positivity))

end Sturmfels
end
end

/- Semialgebraic -/
section
/-!
Semialgebraic sets are finite Boolean combinations of polynomial sign tests
with arbitrary real coefficients. We use weak inequalities and the Boolean
operations complement and intersection. Strict inequalities, equations and
unions are definable with these three constructors.
-/

noncomputable section
namespace Sturmfels

open Polynomial Set Topology

abbrev Ambient := Mat IX (Fin 3)
abbrev Coord := Fin 2 × (IX ⊕ Fin 3)

def path (t : ℝ) : Ambient := pt (E 0 (curve t)) (vert 0)

def coords (A : Ambient) (ij : Coord) : ℝ := A ij.1 ij.2

inductive Semialgebraic : Set Ambient → Prop
  | atom (P : MvPolynomial Coord ℝ) :
      Semialgebraic {A | 0 ≤ MvPolynomial.eval (coords A) P}
  | inter {S T} : Semialgebraic S → Semialgebraic T → Semialgebraic (S ∩ T)
  | compl {S} : Semialgebraic S → Semialgebraic Sᶜ

private lemma curvePolynomial (k : Fin 4) :
    ∃ p : ℝ[X], ∀ t, p.eval t = curve t k := by
  fin_cases k
  · exact ⟨C (2/3) * Polynomial.X, fun t => by simp [curve]; ring⟩
  · exact ⟨C (15/16/3), fun t => by simp [curve]⟩
  · exact ⟨(Polynomial.X^2 - C 2 * Polynomial.X + C (15/16)) * C (1/3), fun t => by simp [curve]; ring⟩
  · exact ⟨(C 3 - Polynomial.X^2 - C (30/16)) * C (1/3), fun t => by simp [curve]; ring⟩

lemma pathPolynomial (i : Coord) :
    ∃ p : ℝ[X], ∀ t, p.eval t = coords (path t) i := by
  rcases i with ⟨a, j | j⟩
  · by_cases h : a = 0 ∧ j.1 = 0
    · obtain ⟨p,hp⟩ := curvePolynomial j.2
      exact ⟨p,fun t => by simp [path,coords,pt,E,h.1,h.2,hp]⟩
    · refine ⟨0,fun t => ?_⟩
      by_cases ha : a = 0
      · simp [path,coords,pt,E,ha,show j.1 ≠ 0 from fun hj => h ⟨ha,hj⟩]
      · simp [path,coords,pt,ha]
  · exact ⟨C (if a = 1 then vert 0 j else 0),fun t => by simp [path,coords,pt]⟩

lemma restrict_polynomial (P : MvPolynomial Coord ℝ) :
    ∃ p : ℝ[X], ∀ t, p.eval t = MvPolynomial.eval (coords (path t)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨C r, fun _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun _ => by simp [hp,hq]⟩
  | mul_X P j hp =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := pathPolynomial j
    exact ⟨p*q,fun _ => by simp [hp,hq]⟩

/-- Remove the power of t at zero. The remaining polynomial has constant
strict sign near zero, by continuity. -/
lemma stable_sign (p : ℝ[X]) :
    ∃ (δ : ℝ) (z : Prop), 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → (0 ≤ p.eval t ↔ z) := by
  by_cases hz : p = 0
  · exact ⟨1, True, one_pos, fun t _ _ => by simp [hz]⟩
  obtain ⟨q,he,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hz 0
  have h0 : q.eval 0 ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have hcont : Continuous (fun t => q.eval t) := q.continuous
  have hw : {t | 0 < q.eval t * q.eval 0} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_const (hcont.mul continuous_const)).mem_nhds (mul_self_pos.mpr h0)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hw
  refine ⟨δ, 0 ≤ q.eval 0, hδ, fun t ht ht' => ?_⟩
  have hsign : 0 < q.eval t * q.eval 0 := hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact ht')
  rw [he, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero,
    mul_nonneg_iff_of_pos_left (pow_pos ht _)]
  rcases mul_pos_iff.mp hsign with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact iff_of_true h1.le h2.le
  · exact iff_of_false (not_le.mpr h1) (not_le.mpr h2)

lemma Semialgebraic.stable {S : Set Ambient} (h : Semialgebraic S) :
    ∃ (δ : ℝ) (z : Prop), 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → (path t ∈ S ↔ z) := by
  induction h with
  | atom P =>
    obtain ⟨p,hp⟩ := restrict_polynomial P
    obtain ⟨δ,z,hδ,hz⟩ := stable_sign p
    exact ⟨δ,z,hδ,fun t ht ht' => by rw [mem_ofPred_eq, ← hp]; exact hz t ht ht'⟩
  | inter _ _ hi hj =>
    obtain ⟨δ,z,hδ,hz⟩ := hi
    obtain ⟨ε,w,hε,hw⟩ := hj
    refine ⟨min δ ε,z ∧ w,lt_min hδ hε,fun t ht h => ?_⟩
    exact and_congr (hz t ht (lt_min_iff.mp h).1) (hw t ht (lt_min_iff.mp h).2)
  | compl _ ih =>
    obtain ⟨δ,z,hδ,hz⟩ := ih
    exact ⟨δ,¬z,hδ,fun t ht ht' => not_congr (hz t ht ht')⟩

/-- Functional rank-one hull, using the ordinary Mathlib matrix rank and all
real-valued tests convex on every rank-one line. The real threshold varies
over all upper bounds on the values at the wells. -/
def rankOneHull (K : Set Ambient) : Set Ambient :=
  {A | ∀ f : Ambient → ℝ, (∀ B D : Ambient, D.rank = 1 →
    ConvexOn ℝ univ (fun t : ℝ => f (B + t • D))) →
    ∀ c : ℝ, (∀ W ∈ K, f W ≤ c) → f A ≤ c}

lemma path_mem (t : ℝ) :
    path t ∈ rankOneHull wells ↔ Hull terminals (E 0 (curve t)) (vert 0) := by
  constructor
  · intro h f hf ht
    refine h f (rc_iff.mp hf) 0 ?_
    rintro _ ⟨p,hp,rfl⟩
    exact ht p hp
  · intro h f hf c hc
    have h' : RC (fun A => f A - c) := by
      intro A B hab a b ha hb he
      have hh := (rc_iff.mpr hf) hab ha hb he
      linear_combination hh + c * he
    exact sub_nonpos.mp (h _ h' fun p hp =>
      sub_nonpos.mpr (hc _ ⟨p,hp,rfl⟩))

theorem hull_not_semialgebraic : ¬ Semialgebraic (rankOneHull wells) := by
  intro hs
  obtain ⟨δ,z,hδ,hz⟩ := hs.stable
  exact not_eventual_curve ⟨δ,z,hδ,fun t ht ht' => (path_mem t).symm.trans (hz t ht ht')⟩

theorem counterexample :
    Fintype.card (IX ⊕ Fin 3) = 15 ∧
    ∃ K : Set Ambient, K.Finite ∧ K.ncard = 24 ∧
      (∀ A ∈ K, ∀ i j, ∃ r : ℚ, A i j = (r : ℝ)) ∧ ¬Semialgebraic (rankOneHull K) :=
  ⟨column_count,wells,wells_finite,wells_ncard,wells_rat,hull_not_semialgebraic⟩



end Sturmfels
end
end

#print axioms Sturmfels.Hull.cut
#print axioms Sturmfels.rc_iff
#print axioms Sturmfels.wells_ncard
#print axioms Sturmfels.wells_rat
#print axioms Sturmfels.curve_iff
#print axioms Sturmfels.not_eventual_curve
#print axioms Sturmfels.Semialgebraic.stable
#print axioms Sturmfels.path_mem
#print axioms Sturmfels.hull_not_semialgebraic
#print axioms Sturmfels.counterexample

/-! Deleting one column per block gives a counterexample with 13 columns. -/
noncomputable section
namespace Sturmfels.Compression
open Set

variable {U : Type} [Fintype U] [DecidableEq U]
abbrev Keep (d : U) := {j : U // j ≠ d}

/-- Recover the missing coordinate by prescribing the sum. -/
def fill (d : U) (c : ℝ) (x : Keep d → ℝ) (j : U) : ℝ :=
  if h : j ≠ d then x ⟨j,h⟩ else c - ∑ k, x k

lemma fill_orig (d : U) (f : U → ℝ) (c : ℝ) (hc : ∑ k, f k = c) (j : U) :
    fill d c (fun k => f k.val) j = f j := by
  by_cases hj : j ≠ d
  · simp [fill,hj]
  · have he : j = d := not_not.mp hj
    subst j
    have hs : (∑ k : Keep d, f k.val) + f d = c := by
      rw [← Finset.sum_subtype (Finset.univ.erase d) (p := fun x => x ≠ d)
        (by simp) f,Finset.sum_erase_add _ _ (Finset.mem_univ d),hc]
    simp only [fill,ne_eq,not_true_eq_false,dite_eq_right,not_false_eq_true]
    linarith

lemma fill_mix (d : U) (x y : Keep d → ℝ) (c a b : ℝ) (h : a+b = 1) (j : U) :
    fill d c (fun k => a * x k + b * y k) j =
      a * fill d c x j + b * fill d c y j := by
  by_cases hj : j ≠ d
  · simp [fill,hj]
  · simp only [fill,dite_eq_right hj,Finset.sum_add_distrib,← Finset.mul_sum]
    linear_combination -c * h

lemma fill_pair (d : U) (x y v : Keep d → ℝ) (c u : ℝ)
    (h : ∀ k, x k - y k = u * v k) (j : U) :
    fill d c x j - fill d c y j = u * fill d 0 v j := by
  by_cases hj : j ≠ d
  · simp [fill,hj,h]
  · have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h k)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
    simp only [fill,dite_eq_right hj]
    linarith

abbrev dx : IX := (2,3)
abbrev dy : Fin 3 := 2
abbrev Col := Keep dx ⊕ Keep dy
abbrev Small := Mat (Keep dx) (Keep dy)
def incl : Col → IX ⊕ Fin 3 := Sum.map Subtype.val Subtype.val
def project (A : Ambient) : Small := Matrix.of fun i j => A i (incl j)
def liftM (A : Small) : Ambient := Matrix.of fun i => Sum.elim
    (fill dx (if i = 0 then 1 else 0) (fun k => A i (.inl k)))
    (fill dy (if i = 1 then 1 else 0) (fun k => A i (.inr k)))

lemma fixed (x : XVec) (y : YVec) (hx : totalX x = 1) (hy : totalY y = 1) :
    liftM (project (pt x y)) = pt x y := by
  have hs : ∑ j, x j = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [totalX,LinearMap.sum_apply,mass_apply] using hx
  have ht : ∑ j, y j = 1 := by simpa [totalY,LinearMap.sum_apply] using hy
  ext i j
  cases j with
  | inl j =>
    exact fill_orig dx (fun k => if i = 0 then x k else 0)
      (if i = 0 then 1 else 0) (by split <;> simp_all) j
  | inr j =>
    exact fill_orig dy (fun k => if i = 1 then y k else 0)
      (if i = 1 then 1 else 0) (by split <;> simp_all) j

lemma fixed_well {A : Ambient} (ha : A ∈ wells) : liftM (project A) = A := by
  obtain ⟨p,hp,rfl⟩ := ha
  exact fixed _ _ (terminal_totals _ hp).1 (terminal_totals _ hp).2

lemma fixed_path (t : ℝ) : liftM (project (path t)) = path t :=
  fixed _ _ (by simp) (by simp)

lemma pull_project {f : Small → ℝ} (hf : RC f) : RC (f ∘ project) := by
  rintro A B ⟨u,v,h⟩ a b ha hb hab
  have hL : Linked (project A) (project B) := ⟨u,v ∘ incl,fun i j => h i (incl j)⟩
  exact hf hL ha hb hab

lemma pull_lift {f : Ambient → ℝ} (hf : RC f) : RC (f ∘ liftM) := by
  rintro A B ⟨u,v,h⟩ a b ha hb hab
  have hL : Linked (liftM A) (liftM B) := by
    refine ⟨u,Sum.elim (fill dx 0 (fun k => v (.inl k)))
      (fill dy 0 (fun k => v (.inr k))),?_⟩
    rintro i (j|j)
    · exact fill_pair dx (fun k => A i (.inl k)) (fun k => B i (.inl k))
        (fun k => v (.inl k)) _ (u i) (fun k => h i (.inl k)) j
    · exact fill_pair dy (fun k => A i (.inr k)) (fun k => B i (.inr k))
        (fun k => v (.inr k)) _ (u i) (fun k => h i (.inr k)) j
  have he : liftM (a • A + b • B) = a • liftM A + b • liftM B := by
    ext i j
    cases j with
    | inl j => exact fill_mix dx (fun k => A i (.inl k)) (fun k => B i (.inl k)) _ a b hab j
    | inr j => exact fill_mix dy (fun k => A i (.inr k)) (fun k => B i (.inr k)) _ a b hab j
  simp only [Function.comp_apply,he]
  exact hf hL ha hb hab

def hull (K : Set Small) : Set Small :=
  {A | ∀ f : Small → ℝ, (∀ B D : Small, D.rank = 1 →
    ConvexOn ℝ univ (fun t : ℝ => f (B + t • D))) →
    ∀ c : ℝ, (∀ W ∈ K, f W ≤ c) → f A ≤ c}

theorem project_mem (A : Ambient) (hA : liftM (project A) = A) :
    A ∈ rankOneHull wells ↔ project A ∈ hull (project '' wells) := by
  constructor
  · intro h f hf c hc
    exact h (f ∘ project) (rc_iff.mp (pull_project (rc_iff.mpr hf))) c
      fun W hw => hc _ ⟨W,hw,rfl⟩
  · intro h f hf c hc
    have hl := h (f ∘ liftM) (rc_iff.mp (pull_lift (rc_iff.mpr hf))) c
    rw [← hA]
    refine hl ?_
    rintro _ ⟨W,hw,rfl⟩
    simpa only [Function.comp_apply,fixed_well hw] using hc W hw

abbrev Index := Fin 2 × Col
def coord (A : Small) (i : Index) : ℝ := A i.1 i.2
inductive Semi : Set Small → Prop
  | atom (P : MvPolynomial Index ℝ) :
      Semi {A | 0 ≤ MvPolynomial.eval (coord A) P}
  | inter {S T} : Semi S → Semi T → Semi (S ∩ T)
  | compl {S} : Semi S → Semi Sᶜ

lemma preimage {S : Set Small} (h : Semi S) : Semialgebraic (project ⁻¹' S) := by
  induction h with
  | atom P =>
    let k : Index → Coord := fun i => (i.1,incl i.2)
    have he : project ⁻¹' {A | 0 ≤ MvPolynomial.eval (coord A) P} =
        {A | 0 ≤ MvPolynomial.eval (coords A) (MvPolynomial.rename k P)} := by
      ext A
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,MvPolynomial.eval_rename]
      rfl
    rw [he]
    exact .atom _
  | inter _ _ hi hj => exact .inter hi hj
  | compl _ hi => exact .compl hi

theorem counterexample13 : Fintype.card Col = 13 ∧
    ∃ K : Set Small, K.Finite ∧ K.ncard = 24 ∧
      (∀ A ∈ K, ∀ i j, ∃ r : ℚ, A i j = (r : ℝ)) ∧ ¬ Semi (hull K) := by
  refine ⟨by decide,project '' wells,wells_finite.image _,?_,?_,?_⟩
  · have hi : InjOn project wells := by
      intro A ha B hb he
      rw [← fixed_well ha,← fixed_well hb,he]
    exact hi.ncard_image.trans wells_ncard
  · rintro A ⟨B,hb,rfl⟩ i j
    exact wells_rat B hb i (incl j)
  · intro h
    obtain ⟨δ,z,hδ,hz⟩ := (preimage h).stable
    refine not_eventual_curve ⟨δ,z,hδ,fun t ht ht' => ?_⟩
    exact (path_mem t).symm.trans ((project_mem (path t) (fixed_path t)).trans (hz t ht ht'))

end Sturmfels.Compression
end

#print axioms Sturmfels.Compression.project_mem
#print axioms Sturmfels.Compression.counterexample13
