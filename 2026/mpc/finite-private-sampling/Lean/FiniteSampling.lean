import Mathlib

/-! ## GraphBase -/
section
/-! A fixed four-tile graph. The two groups of private intermediate vertices
ensure both the incoming and outgoing closed neighborhoods have small overlap. -/
namespace Finite29.Graph

abbrev Tile := Fin 4
abbrev Tiles := Tile → List Bool × List Bool

def Solvable (P : Tiles) : Prop :=
  ∃ w : List Tile, w ≠ [] ∧ w.flatMap (fun l => (P l).1) = w.flatMap (fun l => (P l).2)

inductive Node
  | start | prep | hub | mid (l : Tile) | pre (l : Tile)
  deriving Fintype, DecidableEq, Inhabited

inductive Edge
  | back | fromStart (l : Tile) | toHub (l : Tile) | fromPrep (l : Tile) | toStart (l : Tile)
  deriving Fintype, DecidableEq, Inhabited

abbrev V := Option Node
abbrev X := Node × Fin 6
abbrev Y := Node
abbrev Lab := Option ((Edge × Fin 6) ⊕ (Option Edge × Fin 6) ⊕ Fin 5)

lemma cardX : Fintype.card X = 66 := by decide
lemma cardY : Fintype.card Y = 11 := by decide
lemma cardLab : Fintype.card Lab = 216 := by
  simp [Lab,Fintype.card_sum,Fintype.card_prod,show Fintype.card Edge = 17 by decide]

open Node

def src : Edge → Node
  | .back => hub
  | .fromStart _ => start
  | .toHub l => mid l
  | .fromPrep _ => prep
  | .toStart l => pre l

def dst : Edge → Node
  | .back => start
  | .fromStart l => mid l
  | .toHub _ => hub
  | .fromPrep l => pre l
  | .toStart _ => start

def u : Option Edge → V := fun e => e.map src
def v : Option Edge → V := fun e => some (e.elim prep dst)

def next : V → V → Bool
  | none, some prep => true
  | some start, some (.mid _) => true
  | some prep, some (.pre _) => true
  | some (.mid _), some hub => true
  | some (.pre _), some start => true
  | some hub, some start => true
  | _, _ => false

def near (i k : V) : Prop := i = k ∨ next i k
instance (i k : V) : Decidable (near i k) := by unfold near; infer_instance

@[simp] lemma not_next (i : V) : next i i = false := by
  rcases i with _|i
  · rfl
  · cases i <;> rfl

lemma follows (a : Option Edge) : next (u a) (v a) := by
  rcases a with _|a
  · rfl
  · cases a <;> rfl

lemma moves {i k : V} (h : next i k) : i ≠ k := by
  rintro rfl
  simp at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma overlap : ∀ i j k l : V, near i k → near j k → near i l → near j l → i = j ∨ k = l := by
  decide +kernel

def tileOf : V → V → Option Tile
  | some start, some (mid l) => some l
  | some prep, some (pre l) => some l
  | _, _ => none

def needsWord : V → Bool
  | some prep => true
  | _ => false

lemma next_word {i k : V} (hi : i ≠ none) (h : next i k)
    (ht : tileOf i k = none) : needsWord i = false := by
  rcases i with _|i
  · contradiction
  rcases k with _|k
  · cases i <;> contradiction
  cases i <;> cases k <;> first | rfl | contradiction

lemma next_some {i k : V} (h : next i k) : k ≠ none := by
  rintro rfl
  rcases i with _|i
  · contradiction
  · cases i <;> contradiction

lemma entrance {k : V} (h : next none k) : k = some prep := by
  rcases k with _|k
  · contradiction
  · cases k <;> first | rfl | contradiction

end Finite29.Graph
end

/-! ## GraphMoment -/
section
/-! Six homogeneous moments. Three linear coordinates suffice for affine
updates, and the quadratic coordinates detect equality by a nonnegative form. -/
namespace Finite29.Graph
noncomputable section

abbrev Reg (K : Type) := Fin 6 → K
variable {K : Type} [Field K]

def mass (v : Reg K) := ∑ i, v i

def basis (a : Fin 6) : Reg K := fun j => if a = j then 1 else 0

@[simp] lemma mass_basis (a : Fin 6) : mass (basis a : Reg K) = 1 := by
  simp [mass,basis]

@[simp] lemma mass_zero : mass (0 : Reg K) = 0 := by simp [mass]

lemma mass_add (w v : Reg K) : mass (w + v) = mass w + mass v := by
  simp [mass,Finset.sum_add_distrib]

lemma mass_sub (w v : Reg K) : mass (w - v) = mass w - mass v := by
  simp [mass,Finset.sum_sub_distrib]

lemma mass_smul (a : K) (v : Reg K) : mass (a • v) = a * mass v := by
  simp [mass,Finset.mul_sum]

lemma ext_mass {v w : Reg K} (hm : mass v = mass w)
    (h : ∀ i : Fin 6, i ≠ 5 → v i = w i) : v = w := by
  funext i
  by_cases hi : i = 5
  · subst i
    have sum6 (v : Reg K) : mass v = v 0+(v 1+(v 2+(v 3+(v 4+v 5)))) := by
      simp [mass,Fin.sum_univ_succ]
    rw [sum6,sum6] at hm
    have h' (i : Fin 6) (e : i ≠ 5) := h i e
    linear_combination hm - h' 0 (by decide) - h' 1 (by decide) - h' 2 (by decide) -
      h' 3 (by decide) - h' 4 (by decide)
  · exact h i hi

def pack (m a b c d e : K) : Reg K := ![a,b,c,d,e,m-(a+b+c+d+e)]

@[simp] theorem mass_pack (m a b c d e : K) : mass (pack m a b c d e) = m := by
  simp [mass,pack,Fin.sum_univ_succ]
  ring

def pair (x y : K) : Reg K := pack 1 (x/6) (y/6) (x^2/6) (x*y/6) (y^2/6)

@[simp] lemma mass_pair (x y : K) : mass (pair x y) = 1 := mass_pack ..

def trans (a b r s : K) (v : Reg K) :=
  pack (mass v)
    (r*v 0 + a*mass v/6) (s*v 1 + b*mass v/6)
    (r^2*v 2 + 2*a*r*v 0 + a^2*mass v/6)
    (r*s*v 3 + a*s*v 1 + b*r*v 0 + a*b*mass v/6)
    (s^2*v 4 + 2*b*s*v 1 + b^2*mass v/6)

@[simp] lemma mass_trans (a b r s : K) (v : Reg K) :
    mass (trans a b r s v) = mass v := mass_pack ..

def update (a b r s : K) : Reg K →ₗ[K] Reg K where
  toFun := trans a b r s
  map_add' x y := by
    apply ext_mass (by simp [mass_add])
    intro i hi
    fin_cases i <;> first | contradiction | simp [trans,pack,mass_add]; ring
  map_smul' t x := by
    apply ext_mass (by simp [mass_smul])
    intro i hi
    fin_cases i <;> first | contradiction | simp [trans,pack,mass_smul]; ring

lemma update_pair (a b r s x y : K) :
    update a b r s (pair x y) = pair (a+r*x) (b+s*y) := by
  change trans a b r s (pair x y) = _
  apply ext_mass (by simp)
  intro i hi
  unfold trans
  rw [mass_pair]
  fin_cases i <;> first | contradiction | simp [pair,pack]; ring

def inverse (a b r s : K) : Reg K →ₗ[K] Reg K :=
  update (-a/r) (-b/s) r⁻¹ s⁻¹

@[simp] lemma mass_update (a b r s : K) (v : Reg K) :
    mass (update a b r s v) = mass v := mass_pack ..

@[simp] lemma mass_inverse (a b r s : K) (v : Reg K) :
    mass (inverse a b r s v) = mass v := mass_pack ..

lemma undo (a b r s : K) (hr : r ≠ 0) (hs : s ≠ 0) (v : Reg K) :
    update a b r s (inverse a b r s v) = v := by
  apply ext_mass (by simp)
  intro i hi
  change trans a b r s (trans (-a/r) (-b/s) r⁻¹ s⁻¹ v) i = _
  unfold trans
  rw [mass_pack]
  fin_cases i <;> first | contradiction | simp [pack]; field_simp; ring

lemma redo (a b r s : K) (hr : r ≠ 0) (hs : s ≠ 0) (v : Reg K) :
    inverse a b r s (update a b r s v) = v := by
  have he : inverse (-a/r) (-b/s) r⁻¹ s⁻¹ = update a b r s := by
    unfold inverse
    rw [show -(-a/r)/r⁻¹ = a by field_simp,
      show -(-b/s)/s⁻¹ = b by field_simp,inv_inv,inv_inv]
  have hh := undo (-a/r) (-b/s) r⁻¹ s⁻¹ (inv_ne_zero hr) (inv_ne_zero hs) v
  rw [he] at hh
  exact hh

end
end Finite29.Graph
end

/-! ## GraphWord -/
section
/-! A self-delimiting equality test for pairs of finite binary strings. -/
namespace Finite29.Graph
noncomputable section

variable (K : Type) [Field K]

def digit (i : Bool) : K := if i then 2 else 1

def enc : List Bool → K
  | [] => 0
  | i :: w => (digit K i + enc w) / 4

def fac (w : List Bool) : K := ((4 : K)⁻¹)^w.length

lemma enc_append (w t : List Bool) :
    enc K (w ++ t) = enc K w + fac K w * enc K t := by
  induction w with
  | nil => simp [enc,fac]
  | cons i w ih =>
    simp only [List.cons_append,enc,ih,fac,List.length_cons,pow_succ]
    ring

lemma enc_bounds (w : List Bool) : 0 ≤ enc ℝ w ∧ enc ℝ w < 1 := by
  induction w with
  | nil => simp [enc]
  | cons i w ih =>
    cases i <;> simp [enc,digit] <;> constructor <;> linarith

lemma enc_injective : Function.Injective (enc ℝ) := by
  intro w t
  induction w generalizing t with
  | nil =>
    cases t with
    | nil => simp
    | cons i t =>
      have ht := enc_bounds t
      cases i <;> simp [enc,digit] <;> linarith
  | cons i w ih =>
    have hw := enc_bounds w
    cases t with
    | nil => cases i <;> simp [enc,digit] <;> linarith
    | cons j t =>
      have ht := enc_bounds t
      cases i <;> cases j <;> simp [enc,digit] <;> intro h <;> first | exact ih h | linarith

lemma fac_ne (w : List Bool) : fac ℝ w ≠ 0 := by unfold fac; positivity

def forward (P : Tiles) (i k : V) : Reg K →ₗ[K] Reg K :=
  match tileOf i k with
  | none => LinearMap.id
  | some l => update (enc K (P l).1) (enc K (P l).2) (fac K (P l).1) (fac K (P l).2)

def backward (P : Tiles) (i k : V) : Reg K →ₗ[K] Reg K :=
  match tileOf i k with
  | none => LinearMap.id
  | some l => inverse (enc K (P l).1) (enc K (P l).2) (fac K (P l).1) (fac K (P l).2)

variable (P : Tiles) (i k : V)

@[simp] lemma mass_back (b : Reg K) : mass (backward K P i k b) = mass b := by
  unfold backward
  split <;> simp

@[simp] lemma undo_back (b : Reg ℝ) :
    forward ℝ P i k (backward ℝ P i k b) = b := by
  unfold forward backward
  cases tileOf i k with
  | none => rfl
  | some l => exact undo _ _ _ _ (fac_ne _) (fac_ne _) _

@[simp] lemma redo_back (b : Reg ℝ) :
    backward ℝ P i k (forward ℝ P i k b) = b := by
  unfold forward backward
  cases tileOf i k with
  | none => rfl
  | some l => exact redo _ _ _ _ (fac_ne _) (fac_ne _) _

abbrev left (w : List Tile) := enc ℝ (w.flatMap fun l => (P l).1)
abbrev right (w : List Tile) := enc ℝ (w.flatMap fun l => (P l).2)
def vector (w : List Tile) := pair (left P w) (right P w)

def push (w : List Tile) := (tileOf i k).elim w (fun l => l::w)

lemma step (w : List Tile) :
    forward ℝ P i k (vector P w) = vector P (push i k w) := by
  unfold forward push
  cases tileOf i k with
  | none => rfl
  | some l => simp [vector,left,right,update_pair,enc_append]

@[simp] theorem mass_vector (w : List Tile) : mass (vector P w) = 1 := mass_pair _ _

lemma pair_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (j : Fin 6) : 0 ≤ pair a b j := by
  fin_cases j <;> simp [pair,pack] <;> first | positivity | nlinarith [mul_le_mul ha' hb' hb zero_le_one]

lemma vector_nonneg (w : List Tile) (j : Fin 6) : 0 ≤ vector P w j :=
  pair_nonneg (enc_bounds _).1 (enc_bounds _).2.le (enc_bounds _).1 (enc_bounds _).2.le j

def gap (b : Reg ℝ) : ℝ := b 2 + b 4 - 2*b 3

@[simp] lemma gap_zero : gap 0 = 0 := by simp [gap]

lemma gap_add (v w : Reg ℝ) : gap (v+w) = gap v + gap w := by simp [gap]; ring
lemma gap_smul (a : ℝ) (w : Reg ℝ) : gap (a • w) = a * gap w := by simp [gap]; ring

lemma gap_pair (a b : ℝ) : gap (pair a b) = (a-b)^2 / 6 := by simp [gap,pair,pack]; ring

lemma vector_gap (h : ¬ Solvable P) {w : List Tile} (hw : w ≠ []) :
    0 < gap (vector P w) := by
  have hh : left P w ≠ right P w := fun hh => h ⟨w,hw,enc_injective hh⟩
  rw [vector,gap_pair]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hh)) (by norm_num)

end
end Finite29.Graph
end

/-! ## GraphData -/
section
/-! The finite rational configuration. The extra entrance block and its
vertex coordinate are suppressed in the actual output. -/
namespace Finite29.Graph
noncomputable section
open Node

variable {K : Type} [Field K]

def cutBasis : Fin 5 → Reg K :=
  ![basis 0, basis 1, basis 5, ((2:K)/3) • basis 2 + ((1:K)/3) • basis 3,
    ((2:K)/3) • basis 4 + ((1:K)/3) • basis 3]

lemma mass_cutBasis (j : Fin 5) : mass (cutBasis j : Reg ℝ) = 1 := by
  fin_cases j <;> norm_num [cutBasis,mass_add,mass_smul]

lemma gap_cutBasis (j : Fin 5) : gap (cutBasis j) = 0 := by
  fin_cases j <;> norm_num [gap,cutBasis,basis]

def weights (x : ℝ) : Fin 5 → ℝ := ![x/6,x/6,(pair x x) 5,x^2/4,x^2/4]

lemma sum_weights (x : ℝ) : ∑ j, weights x j = 1 := by
  simp [Fin.sum_univ_succ,weights,pair,pack]
  ring

lemma weights_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (j : Fin 5) : 0 ≤ weights x j := by
  fin_cases j <;> simp [weights] <;> first | positivity | exact pair_nonneg hx hx' hx hx' _

lemma weights_pair (x : ℝ) : ∑ j, weights x j • cutBasis j = pair x x := by
  funext i
  fin_cases i <;> norm_num [Fin.sum_univ_succ,weights,cutBasis,basis,pair,pack] <;> ring

abbrev Raw (K : Type) := V → Reg K

def E (i : V) : Reg K →ₗ[K] Raw K where
  toFun b k := if i = k then b else 0
  map_add' x y := by funext j; by_cases h : i = j <;> simp [h]
  map_smul' a x := by funext j; by_cases h : i = j <;> simp [h]

def e (i : V) : V → K := fun j => if i = j then 1 else 0

@[simp] lemma E_self (i : V) (b : Reg K) : E i b i = b := ite_eq_left rfl
lemma E_other {i j : V} (h : i ≠ j) (b : Reg K) : E i b j = 0 := ite_eq_right h

@[simp] lemma e_self (i : V) : (e i i : K) = 1 := ite_eq_left rfl
lemma e_other {i j : V} (h : i ≠ j) : (e i j : K) = 0 := ite_eq_right h

def tot (x : Raw K) := ∑ i, mass (x i)

@[simp] lemma tot_E (i : V) (b : Reg K) : tot (E i b) = mass b := by
  unfold tot
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun j _ h => by simp [E_other h.symm]
  · simp

@[simp] lemma tot_e (i : V) : ∑ j, (e i j : K) = 1 := by simp [e]

lemma tot_add (x y : Raw K) : tot (x+y) = tot x + tot y := by
  simp [tot,mass_add,Finset.sum_add_distrib]

lemma tot_sub (x y : Raw K) : tot (x-y) = tot x - tot y := by
  simp [tot,mass_sub,Finset.sum_sub_distrib]

lemma tot_smul (a : K) (x : Raw K) : tot (a • x) = a * tot x := by
  simp only [tot,Pi.smul_apply,mass_smul,Finset.mul_sum]

def ordinary (P : Tiles) (i k : V) : Reg K →ₗ[K] Raw K :=
  (2 : K) • E i - (E k).comp (backward K P i k)

lemma ordinary_eq (P : Tiles) (i k : V) (b : Reg K) :
    ordinary P i k b = (2:K) • E i b - E k (backward K P i k b) := rfl

def exceptional (j : Fin 5) : Raw K := (2:K) • E none (basis 0) - E (some prep) (cutBasis j)

def corner (i k : V) : V → K := (2:K) • e i - e k

variable (K : Type) [Field K]

def rawX (P : Tiles) : Lab → Raw K
  | none => E (some start) (pair 0 0)
  | some (.inl (a,t)) => ordinary P (u (some a)) (v (some a)) (basis t)
  | some (.inr (.inl (a,t))) => E (v a) (basis t)
  | some (.inr (.inr j)) => exceptional j

def rawY : Lab → V → K
  | none => e (some start)
  | some (.inl (a,_)) => e (u (some a))
  | some (.inr (.inl (a,_))) => corner (u a) (v a)
  | some (.inr (.inr _)) => e none

def px : Raw K →ₗ[K] X → K where
  toFun x i := x (some i.1) i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def py : (V → K) →ₗ[K] Y → K where
  toFun y i := y (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def x (P : Tiles) (z : Lab) := px ℚ (rawX ℚ P z)
def y (z : Lab) := py ℚ (rawY ℚ z)

@[simp] lemma px_none (b : Reg K) : px K (E none b) = 0 := by
  funext i
  exact congrFun (E_other (show none ≠ some i.1 by simp) b) i.2

@[simp] lemma py_none : py K (e none) = 0 := by
  funext i
  exact e_other (show none ≠ some i by simp)

end
end Finite29.Graph
end

/-! ## GraphCast -/
section
/-! Real interpretation of the rational data. -/
namespace Finite29.Graph
noncomputable section

@[simp] lemma cast_enc (w : List Bool) : (enc ℚ w : ℝ) = enc ℝ w := by
  induction w with
  | nil => simp [enc]
  | cons i w ih => cases i <;> simp [enc,digit,ih]

@[simp] lemma cast_fac (w : List Bool) : (fac ℚ w : ℝ) = fac ℝ w := by simp [fac]

lemma cast_ite (p : Prop) [Decidable p] (a b : ℚ) :
    (((if p then a else b : ℚ) : ℝ)) = if p then (a:ℝ) else (b:ℝ) := by split <;> rfl

@[simp] lemma cast_basis (j t : Fin 6) : ((basis j t : ℚ) : ℝ) = basis j t := by
  simp [basis,cast_ite]

@[simp] lemma cast_cut (j : Fin 5) (t : Fin 6) :
    ((cutBasis j t : ℚ) : ℝ) = cutBasis j t := by
  fin_cases j <;> simp [cutBasis]

lemma cast_pack (m a b c d e : ℚ) (i : Fin 6) :
    ((pack m a b c d e i : ℚ) : ℝ) = pack (m:ℝ) a b c d e i := by
  fin_cases i <;> simp [pack]

lemma cast_trans (a b r s : ℚ) (i j : Fin 6) :
    ((trans a b r s (basis i) j : ℚ) : ℝ) = trans (a:ℝ) b r s (basis i) j := by
  simp [trans,cast_pack]

lemma cast_backward (P : Tiles) (i k : V) (a b : Fin 6) :
    (backward ℚ P i k (basis a) b : ℝ) = backward ℝ P i k (basis a) b := by
  unfold backward
  cases tileOf i k with
  | none => exact cast_basis a b
  | some l =>
    simp [inverse,update]
    rw [cast_trans]
    simp

lemma cast_x (P : Tiles) (z : Lab) :
    (fun i => (x P z i : ℝ)) = px ℝ (rawX ℝ P z) := by
  funext i
  change (rawX ℚ P z (some i.1) i.2 : ℝ) = rawX ℝ P z (some i.1) i.2
  rcases z with _|⟨⟨a,t⟩|⟨a,t⟩|j⟩
  · simp [rawX,E,pair,cast_pack,ite_apply,cast_ite]
  · simp [rawX,ordinary_eq,E,ite_apply,cast_ite,cast_backward]
  · simp [rawX,E,ite_apply,cast_ite]
  · simp [rawX,exceptional,E,ite_apply,cast_ite]

lemma cast_y (z : Lab) : (fun i => (y z i : ℝ)) = py ℝ (rawY ℝ z) := by
  funext i
  change (rawY ℚ z (some i) : ℝ) = rawY ℝ z (some i)
  rcases z with _|⟨⟨a,t⟩|⟨a,t⟩|j⟩ <;> simp [rawY,e,corner,cast_ite]

end
end Finite29.Graph
end

/-! ## WeightsBase -/
section
/-! Finite trees of alternating-coordinate convex splits. Consecutive
splits of the same coordinate are allowed, and weights may be zero. -/
namespace Finite29

inductive Unmarked {X Y Z : Type} (x : Z → X → ℝ) (y : Z → Y → ℝ) :
    (X → ℝ) → (Y → ℝ) → Prop
| atom (z : Z) : Unmarked x y (x z) (y z)
| first {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : J → X → ℝ) (b : Y → ℝ) (h : ∀ j, Unmarked x y (a j) b) :
    Unmarked x y (∑ j, w j • a j) b
| second {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : X → ℝ) (b : J → Y → ℝ) (h : ∀ j, Unmarked x y a (b j)) :
    Unmarked x y a (∑ j, w j • b j)

inductive Marked {X Y Z : Type} [DecidableEq Z] (x : Z → X → ℝ) (y : Z → Y → ℝ) :
    (X → ℝ) → (Y → ℝ) → (Z → ℝ) → Prop
| atom (z : Z) : Marked x y (x z) (y z) (fun i => if i = z then 1 else 0)
| first {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : J → X → ℝ) (b : Y → ℝ) (p : J → Z → ℝ) (h : ∀ j, Marked x y (a j) b (p j)) :
    Marked x y (∑ j, w j • a j) b (∑ j, w j • p j)
| second {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : X → ℝ) (b : J → Y → ℝ) (p : J → Z → ℝ) (h : ∀ j, Marked x y a (b j) (p j)) :
    Marked x y a (∑ j, w j • b j) (∑ j, w j • p j)

end Finite29
end

/-! ## GraphYes -/
section
/-! A matching word yields a finite tree by running the graph in reverse. -/
namespace Finite29.Graph
noncomputable section

def Can (P : Tiles) (a : Raw ℝ) (b : V → ℝ) :=
  Unmarked (fun z i => (x P z i : ℝ)) (fun z i => (y z i : ℝ)) (px ℝ a) (py ℝ b)

lemma Can.atom (P : Tiles) (z : Lab) : Can P (rawX ℝ P z) (rawY ℝ z) := by
  unfold Can
  rw [← cast_x, ← cast_y]
  exact Unmarked.atom z

namespace Can
variable {P : Tiles} {J : Type} [Fintype J]

lemma first (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : J → Raw ℝ) (b : V → ℝ) (h : ∀ j, Can P (a j) b) :
    Can P (∑ j, w j • a j) b := by
  unfold Can
  rw [map_sum]
  simp only [map_smul]
  exact Unmarked.first w hw hs (fun j => px ℝ (a j)) _ h

lemma second (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Raw ℝ) (b : J → V → ℝ) (h : ∀ j, Can P a (b j)) :
    Can P a (∑ j, w j • b j) := by
  unfold Can
  rw [map_sum]
  simp only [map_smul]
  exact Unmarked.second w hw hs _ (fun j => py ℝ (b j)) h

lemma first_mid (a t : Raw ℝ) (b : V → ℝ) (ha : Can P ((2:ℝ) • a - t) b)
    (ht : Can P t b) : Can P a b := by
  have h := first (P:=P) (fun _ : Fin 2 => (1/2:ℝ)) (by intro; norm_num)
    (by norm_num [Fin.sum_univ_two]) ![(2:ℝ) • a - t,t] b (by
      intro j
      fin_cases j
      · exact ha
      · exact ht)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rwa [show (1/2:ℝ) • ((2:ℝ) • a - t) + (1/2:ℝ) • t = a by module] at h

lemma second_mid (a : Raw ℝ) (b t : V → ℝ) (hb : Can P a ((2:ℝ) • b - t))
    (ht : Can P a t) : Can P a b := by
  have h := second (P:=P) (fun _ : Fin 2 => (1/2:ℝ)) (by intro; norm_num)
    (by norm_num [Fin.sum_univ_two]) a ![(2:ℝ) • b - t,t] (by
      intro j
      fin_cases j
      · exact hb
      · exact ht)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rwa [show (1/2:ℝ) • ((2:ℝ) • b - t) + (1/2:ℝ) • t = b by module] at h

lemma basis_hull (b : Reg ℝ) (hb : ∀ j, 0 ≤ b j) (hs : mass b = 1)
    (A : Reg ℝ →ₗ[ℝ] Raw ℝ) (y : V → ℝ) (h : ∀ j, Can P (A (basis j)) y) :
    Can P (A b) y := by
  have h' := first b hb hs (fun j => A (basis j)) y h
  have hh : ∑ j, b j • basis j = b := by
    funext t
    simp [Finset.sum_apply,basis]
  simp only [← map_smul,← map_sum,hh] at h'
  exact h'

lemma shift (a : Option Edge) (w : List Tile)
    (h : Can P (E (v a) (vector P w)) (e (v a))) :
    Can P (E (v a) (vector P w)) (e (u a)) := by
  apply second_mid _ _ _ _ h
  exact basis_hull _ (vector_nonneg P w) (mass_vector P w) (E (v a)) _
    (fun j => atom P (some (.inr (.inl (a,j)))))

lemma travel (a : Edge) (w : List Tile)
    (h : Can P (E (v (some a)) (vector P w)) (e (v (some a)))) :
    Can P (E (u (some a)) (vector P (push (u (some a)) (v (some a)) w)))
      (e (u (some a))) := by
  apply first_mid _ _ _ _ (shift (some a) w h)
  have hh := basis_hull (P:=P) _ (vector_nonneg P (push (u (some a)) (v (some a)) w))
    (mass_vector P _) (ordinary P (u (some a)) (v (some a))) (e (u (some a)))
    (fun j => atom P (some (.inl (a,j))))
  rw [ordinary_eq] at hh
  simpa only [← step P (u (some a)) (v (some a)) w,redo_back] using hh

open Node

lemma at_start (P : Tiles) (w : List Tile) :
    Can P (E (some start) (vector P w)) (e (some start)) := by
  induction w with
  | nil => exact atom P none
  | cons l w ih => exact travel (.fromStart l) w (travel (.toHub l) w (travel .back w ih))

lemma at_prep (P : Tiles) {w : List Tile} (h : w ≠ []) :
    Can P (E (some prep) (vector P w)) (e (some prep)) := by
  cases w with
  | nil => contradiction
  | cons l w => exact travel (.fromPrep l) w (travel (.toStart l) w (at_start P w))

lemma at_entrance (P : Tiles) (h : Solvable P) :
    Can P (E none (basis 0)) (e none) := by
  obtain ⟨w,hw,he⟩ := h
  apply first_mid _ _ _ _ (shift none w (at_prep P hw))
  have ha : ∀ j, Can P (exceptional j) (e none) := fun j => atom P (some (.inr (.inr j)))
  have hh := first (weights (left P w)) (weights_nonneg (enc_bounds _).1 (enc_bounds _).2.le)
    (sum_weights _) exceptional _ ha
  simp only [exceptional,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum_weights,one_smul,
    ← map_smul,← map_sum,weights_pair] at hh
  have eq : right P w = left P w := congrArg (enc ℝ) he.symm
  rw [vector,eq]
  rw [map_smul] at hh
  exact hh

end Can

theorem yes (P : Tiles) (h : Solvable P) :
    Unmarked (fun z i => (x P z i : ℝ)) (fun z i => (y z i : ℝ)) 0 0 := by
  simpa only [Can,px_none,py_none] using Can.at_entrance P h

end
end Finite29.Graph
end

/-! ## GraphCone -/
section
/-! The cones need no closure operation. This preserves strict positivity
on the moment vectors of all nonempty words in a negative instance. -/
namespace Finite29.Graph
noncomputable section
open Node

inductive Cone (P : Tiles) (i : V) : Reg ℝ → Prop
  | zero : Cone P i 0
  | gen (w : List Tile) (hi : i ≠ none) (hw : needsWord i → w ≠ []) :
      Cone P i (vector P w)
  | add {b c : Reg ℝ} (hb : Cone P i b) (hc : Cone P i c) : Cone P i (b+c)
  | smul {b : Reg ℝ} {t : ℝ} (ht : 0 ≤ t) (hb : Cone P i b) : Cone P i (t • b)

variable {P : Tiles} {i k : V} {b : Reg ℝ}

lemma Cone.back (h : Cone P k b) (hi : i ≠ none) (hik : next i k) :
    Cone P i (forward ℝ P i k b) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | gen w _ _ =>
    rw [step]
    refine .gen _ hi fun hn => ?_
    unfold push
    cases ht : tileOf i k with
    | none => rw [next_word hi hik ht] at hn; contradiction
    | some l => exact List.cons_ne_nil _ _
  | add _ _ ih ig => rw [map_add]; exact ih.add ig
  | smul ht _ ih => rw [map_smul]; exact ih.smul ht

lemma Cone.at_none (h : Cone P none b) : b = 0 := by
  induction h with
  | zero => rfl
  | gen _ hi _ => exact (hi rfl).elim
  | add _ _ ih ig => simp [ih,ig]
  | smul _ _ ih => simp [ih]

lemma Cone.positive (h : Cone P (some prep) b) (hn : ¬ Solvable P) :
    0 < gap b ∨ b = 0 := by
  induction h with
  | zero => exact .inr rfl
  | gen w _ hw => exact .inl (vector_gap P hn (hw rfl))
  | add _ _ ih ig =>
    rcases ih with hh|rfl <;> rcases ig with hg|rfl
    · rw [gap_add]; exact .inl (add_pos hh hg)
    · rw [add_zero]; exact .inl hh
    · rw [zero_add]; exact .inl hg
    · exact .inr (add_zero _)
  | smul ht _ ih =>
    rcases ht.eq_or_lt with h|h
    · rw [← h,zero_smul]; exact .inr rfl
    rcases ih with hh|rfl
    · rw [gap_smul]; exact .inl (mul_pos h hh)
    · exact .inr (smul_zero _)

def shadow (P : Tiles) (i : V) : Raw ℝ →ₗ[ℝ] Reg ℝ where
  toFun a := a i + ∑ k, if next i k then (2:ℝ) • forward ℝ P i k (a k) else 0
  map_add' a b := by
    simp only [Pi.add_apply,map_add,smul_add]
    rw [add_add_add_comm,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
  map_smul' t a := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_add,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · exact smul_comm _ _ _
    · exact (smul_zero _).symm

lemma shadow_single (P : Tiles) (i k : V) (b : Reg ℝ) :
    shadow P i (E k b) = E k b i +
      if next i k then (2:ℝ) • forward ℝ P i k b else 0 := by
  change E k b i + ∑ j, (if next i j then (2:ℝ) • forward ℝ P i j (E k b j) else 0) = _
  rw [Finset.sum_eq_single k]
  · simp
  · exact fun j _ h => by simp [E_other h.symm]
  · simp

@[simp] lemma shadow_self (P : Tiles) (i : V) (b : Reg ℝ) :
    shadow P i (E i b) = b := by simp [shadow_single]

lemma shadow_next (P : Tiles) (h : next i k) (b : Reg ℝ) :
    shadow P i (E k b) = (2:ℝ) • forward ℝ P i k b := by
  simp [shadow_single,h,E_other (moves h).symm]

lemma shadow_ordinary (P : Tiles) (h : next i k) (b : Reg ℝ) :
    shadow P i (ordinary P i k b) = 0 := by
  rw [ordinary_eq,map_sub,map_smul,shadow_self,shadow_next P h,undo_back,sub_self]

end
end Finite29.Graph
end

/-! ## GraphRows -/
section
/-! Horizontal sections at a vertex. Each section includes the share
terminals and the pure registers that may reach it. -/
namespace Finite29.Graph
noncomputable section
open Node

inductive Rows (P : Tiles) : V → Raw ℝ → Prop
  | out {i k : V} (hi : i ≠ none) (hik : next i k) (a : Fin 6) :
      Rows P i (ordinary P i k (basis a))
  | enter (j : Fin 5) : Rows P none (exceptional j)
  | core {i k : V} {b : Reg ℝ} (hik : near i k) (hm : mass b = 1) (hc : Cone P k b) :
      Rows P i (E k b)
  | mix {i : V} {x y : Raw ℝ} {a b : ℝ} (hx : Rows P i x) (hy : Rows P i y)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) : Rows P i (a • x + b • y)

namespace Rows
variable {P : Tiles} {i j k : V} {x y : Raw ℝ} {b : Reg ℝ}

lemma total (h : Rows P i x) : tot x = 1 := by
  induction h with
  | out => norm_num [ordinary_eq,tot_sub,tot_smul]
  | enter => norm_num [exceptional,tot_sub,tot_smul,mass_cutBasis]
  | core _ hm _ => simp [hm]
  | mix _ _ _ _ hs ih ig => simp [tot_add,tot_smul,ih,ig,hs]

lemma support (h : Rows P i x) (hn : ¬near i j) : x j = 0 := by
  induction h with
  | @out i k _ hik a =>
    have hi : i ≠ j := fun e => hn (.inl e)
    have hk : k ≠ j := fun e => hn (.inr (e ▸ hik))
    simp [ordinary_eq,E_other hi,E_other hk]
  | enter =>
    have hi : none ≠ j := fun e => hn (.inl e)
    have hk : some prep ≠ j := fun e => hn (.inr (e ▸ (show next none (some prep) from rfl)))
    simp [exceptional,E_other hi,E_other hk]
  | @core i k b hik hm hc =>
    exact E_other (fun e : k = j => hn (e ▸ hik)) b
  | mix _ _ _ _ _ ih ig => simp [ih hn,ig hn]

lemma own (h : Rows P i x) : 0 ≤ mass (x i) := by
  induction h with
  | out _ hik _ => norm_num [ordinary_eq,E_other (moves hik).symm,mass_smul]
  | enter => norm_num [exceptional,E_other (show some prep ≠ none by simp),mass_smul]
  | @core i k b _ hm _ =>
    by_cases h : k = i
    · subst k; simp [hm]
    · simp [E_other h]
  | mix _ _ ha hb _ ih ig =>
    simp only [Pi.add_apply,Pi.smul_apply,mass_add,mass_smul]
    exact add_nonneg (mul_nonneg ha ih) (mul_nonneg hb ig)

private lemma at_zero {a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ mass (x i))
    (hz : a * mass (x i) ≤ 0) (ih : mass (x i) = 0 → Cone P j (x j)) : Cone P j (a • x j) := by
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_smul]; exact .zero
  have hm := le_antisymm (nonpos_of_mul_nonpos_right hz e) hx
  exact (ih hm).smul ha

lemma boundary (h : Rows P i x) (hz : mass (x i) = 0) (j : V) : Cone P j (x j) := by
  induction h with
  | out _ hik _ => norm_num [ordinary_eq,E_other (moves hik).symm,mass_smul] at hz
  | enter => norm_num [exceptional,E_other (show some prep ≠ none by simp),mass_smul] at hz
  | @core i k b _ hm hc =>
    by_cases h : k = j
    · subst j; rw [E_self]; exact hc
    · rw [E_other h]; exact .zero
  | @mix i x y a b hx hy ha hb _ ih ig =>
    simp only [Pi.add_apply,Pi.smul_apply,mass_add,mass_smul] at hz
    exact (at_zero ha hx.own (by linarith [mul_nonneg hb hy.own]) ih).add
      (at_zero hb hy.own (by linarith [mul_nonneg ha hx.own]) ig)

lemma propagate (h : Rows P i x) (hi : i ≠ none) : Cone P i (shadow P i x) := by
  induction h with
  | out _ hik _ => rw [shadow_ordinary P hik]; exact .zero
  | enter => contradiction
  | core hik _ hc =>
    rcases hik with rfl|hik
    · rw [shadow_self]; exact hc
    · rw [shadow_next P hik]; exact (hc.back hi hik).smul (by norm_num)
  | mix _ _ ha hb _ ih ig =>
    rw [map_add,map_smul,map_smul]
    exact ((ih hi).smul ha).add ((ig hi).smul hb)

private lemma at_zero_gap {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hz : a*x ≤ 0) (ih : x = 0 → y = 2) : a*y = a*2 := by
  rcases ha.eq_or_lt with e|e
  · simp [← e]
  rw [ih (le_antisymm (nonpos_of_mul_nonpos_right hz e) hx)]

lemma obstruction (hn : ¬ Solvable P) (h : Rows P i x) (hi : i = none) :
    0 ≤ gap (x (some prep)) ∧ (gap (x (some prep)) = 0 → mass (x none) = 2) := by
  induction h with
  | out => contradiction
  | enter =>
    have ng (b : Reg ℝ) : gap (-b) = -gap b := by simp [gap]; ring
    norm_num [exceptional,E_other (show some prep ≠ none by simp),
      E_other (show none ≠ some prep by simp),mass_smul,ng,gap_cutBasis]
  | @core i k b hik hm hc =>
    subst i
    rcases hik with h|h
    · subst k; simp [hc.at_none] at hm
    · have hk := entrance h
      subst k
      rw [E_self]
      rcases hc.positive hn with hp|he
      · exact ⟨hp.le,fun h => (hp.ne' h).elim⟩
      · simp [he] at hm
  | @mix i x y a b hx hy ha hb hs ih ig =>
    obtain ⟨px,qx⟩ := ih hi
    obtain ⟨py,qy⟩ := ig hi
    simp only [Pi.add_apply,Pi.smul_apply,mass_add,mass_smul,gap_add,gap_smul]
    refine ⟨add_nonneg (mul_nonneg ha px) (mul_nonneg hb py),fun hz => ?_⟩
    rw [at_zero_gap ha px (by linarith [mul_nonneg hb py]) qx,
      at_zero_gap hb py (by linarith [mul_nonneg ha px]) qy]
    linarith

lemma pure (hn : ¬ Solvable P) (h : Rows P i (E k b)) : Cone P k b := by
  by_cases he : k = i
  · subst i
    by_cases hi : k = none
    · subst k
      have hq := (h.obstruction hn rfl).2 (by simp [E_other (show none ≠ some prep by simp)])
      rw [E_self] at hq
      have hm := h.total
      rw [tot_E] at hm
      linarith
    simpa only [shadow_self] using h.propagate hi
  simpa only [E_self] using h.boundary (by simp [E_other he]) k

end Rows

end
end Finite29.Graph
end

/-! ## GraphOverlap -/
section
/-! The overlap bound is used in both directions. Except at a pure row
or a vertex, an entire section comes from a single vertex. -/
namespace Finite29.Graph
noncomputable section

def Pure (x : Raw ℝ) := ∃ k b, x = E k b ∧ mass b = 1
def Vertex (y : V → ℝ) := ∃ i, y = e i

structure Col (k : V) (y : V → ℝ) : Prop where
  total : ∑ i, y i = 1
  support : ∀ j, ¬near j k → y j = 0

variable {P : Tiles} {i j k l : V} {x : Raw ℝ} {y z : V → ℝ} {b c : Reg ℝ}

lemma eq_E (h : ∀ j, j ≠ k → x j = 0) : x = E k (x k) := by
  funext j
  by_cases hj : j = k
  · subst j; rw [E_self]
  · rw [h j hj,E_other (Ne.symm hj)]

lemma Rows.hit (h : Rows P i x) (hk : x k ≠ 0) : near i k :=
  by_contra fun hn => hk (h.support hn)

lemma Rows.unique (hn : ¬ Pure x) (hi : Rows P i x) (hj : Rows P j x) : i = j := by
  by_contra hij
  have he : ∃ k, x k ≠ 0 := by
    by_contra! h
    have ht := hi.total
    simp [tot,h] at ht
  obtain ⟨k,hk⟩ := he
  have hx : x = E k (x k) := eq_E fun l hl => by
    by_contra h
    exact hl ((overlap i j l k (hi.hit h) (hj.hit h) (hi.hit hk) (hj.hit hk)).resolve_left hij)
  apply hn
  exact ⟨k,x k,hx,by rw [← tot_E k,← hx,hi.total]⟩

lemma Col.hit (h : Col k y) (hj : y j ≠ 0) : near j k :=
  by_contra fun hn => hj (h.support j hn)

lemma Col.single (h : Col k y) (he : ∀ j, j ≠ i → y j = 0) : y = e i := by
  have hi := h.total
  rw [Finset.sum_eq_single i (fun j _ => he j) (by simp)] at hi
  funext j
  by_cases hj : j = i
  · subst j; rw [hi,e_self]
  · rw [he j hj,e_other (Ne.symm hj)]

lemma Col.unique (hn : ¬ Vertex y) (hk : Col k y) (hl : Col l y) : k = l := by
  by_contra hkl
  have he : ∃ i, y i ≠ 0 := by
    by_contra! h
    have ht := hk.total
    simp [h] at ht
  obtain ⟨i,hi⟩ := he
  apply hn
  refine ⟨i,hk.single fun j hj => ?_⟩
  by_contra h
  exact hj ((overlap j i k l (hk.hit h) (hk.hit hi) (hl.hit h) (hl.hit hi)).resolve_right hkl)

lemma Col.entrance (h : Col none y) : y = e none := by
  apply h.single
  intro j hj
  apply h.support
  rintro (e|e)
  · exact hj e
  · exact next_some e rfl

lemma Col.vertex (h : near i k) : Col k (e i) :=
  ⟨tot_e i,fun _ hn => e_other (by rintro rfl; contradiction)⟩

lemma Col.corner (h : next i k) : Col k (Graph.corner i k) := by
  constructor
  · simp only [Graph.corner,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,tot_e]
    norm_num
  intro j hj
  have hi : i ≠ j := by rintro rfl; exact hj (.inr h)
  have hk : k ≠ j := by rintro rfl; exact hj (.inl rfl)
  simp [Graph.corner,e_other hi,e_other hk]

lemma Col.mix {a b : ℝ} (hy : Col k y) (hz : Col k z) (hs : a+b=1) :
    Col k (a • y + b • z) := by
  constructor
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hy.total,hz.total,mul_one,hs]
  · intro j h
    simp [hy.support j h,hz.support j h]

lemma unique_E (h : E k b = E l c) (hm : mass b = 1) : k = l ∧ b = c := by
  have he : k = l := by
    by_contra hn
    have hh := congrFun h k
    rw [E_self,E_other (Ne.symm hn)] at hh
    simp [hh] at hm
  subst l
  exact ⟨rfl,by simpa only [E_self] using congrFun h k⟩

lemma unique_e (h : (e i : V → ℝ) = e j) : i = j := by
  by_contra hn
  have hh := congrFun h i
  simp [e_other (Ne.symm hn)] at hh

end
end Finite29.Graph
end

/-! ## GraphInvariant -/
section
/-! A separately convex invariant in full coordinates. -/
namespace Finite29.Graph
noncomputable section

def Safe (P : Tiles) (x : Raw ℝ) (y : V → ℝ) : Prop :=
  (∃ i, y = e i ∧ Rows P i x) ∨
  (∃ k b, x = E k b ∧ mass b = 1 ∧ Col k y ∧ (y k = -1 ∨ Cone P k b))

namespace Safe
variable {P : Tiles} {i j k : V} {x : Raw ℝ} {y : V → ℝ} {b : Reg ℝ}

lemma total (h : Safe P x y) : tot x = 1 ∧ ∑ i, y i = 1 := by
  rcases h with ⟨i,rfl,hr⟩|⟨k,b,rfl,hm,hc,_⟩
  · exact ⟨hr.total,tot_e i⟩
  · exact ⟨by rw [tot_E,hm],hc.total⟩

lemma vertex_iff : Safe P x (e i) ↔ Rows P i x := by
  refine ⟨?_,fun h => .inl ⟨i,rfl,h⟩⟩
  rintro (⟨j,he,hr⟩|⟨k,b,rfl,hm,hc,h⟩)
  · rw [unique_e he]; exact hr
  have hi : near i k := hc.hit (by simp : (e i i : ℝ) ≠ 0)
  refine .core hi hm (h.resolve_left ?_)
  by_cases he : i = k
  · subst k; norm_num
  · norm_num [e_other he]

lemma pure_iff (hn : ¬ Solvable P) (hm : mass b = 1) :
    Safe P (E k b) y ↔ Col k y ∧ (y k = -1 ∨ Cone P k b) := by
  refine ⟨?_,fun h => .inr ⟨k,b,rfl,hm,h⟩⟩
  rintro (⟨i,rfl,hr⟩|⟨l,c,he,_,hc,h⟩)
  · refine ⟨Col.vertex (hr.hit ?_), .inr (hr.pure hn)⟩
    rw [E_self]
    intro hh
    simp [hh] at hm
  obtain ⟨rfl,rfl⟩ := unique_E he hm
  exact ⟨hc,h⟩

lemma at_vertex (h : Safe P x y) (hn : ¬ Pure x) : ∃ i, y = e i ∧ Rows P i x :=
  h.resolve_right fun ⟨k,b,he,hm,_⟩ => hn ⟨k,b,he,hm⟩

lemma at_pure (h : Safe P x y) (hn : ¬ Vertex y) :
    ∃ k b, x = E k b ∧ mass b = 1 ∧ Col k y ∧ (y k = -1 ∨ Cone P k b) :=
  h.resolve_left fun ⟨i,he,_⟩ => hn ⟨i,he⟩

lemma same_x (hn : ¬ Solvable P) (x : Raw ℝ) : Convex ℝ { y | Safe P x y } := by
  intro y hy z hz a b ha hb hs
  change Safe P x y at hy
  change Safe P x z at hz
  change Safe P x (a • y + b • z)
  by_cases h : Pure x
  · obtain ⟨k,t,rfl,hm⟩ := h
    rw [pure_iff hn hm] at hy hz ⊢
    refine ⟨hy.1.mix hz.1 hs,?_⟩
    by_cases hc : Cone P k t
    · exact .inr hc
    left
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hy.2.resolve_right hc,hz.2.resolve_right hc]
    linarith
  obtain ⟨i,rfl,hi⟩ := hy.at_vertex h
  obtain ⟨j,rfl,hj⟩ := hz.at_vertex h
  obtain rfl := Rows.unique h hi hj
  rw [← add_smul,hs,one_smul]
  exact hy

lemma same_y (P : Tiles) (y : V → ℝ) : Convex ℝ { x | Safe P x y } := by
  intro x hx z hz a b ha hb hs
  change Safe P x y at hx
  change Safe P z y at hz
  change Safe P (a • x + b • z) y
  by_cases h : Vertex y
  · obtain ⟨i,rfl⟩ := h
    rw [vertex_iff] at hx hz ⊢
    exact hx.mix hz ha hb hs
  obtain ⟨k,t,rfl,ht,ck,pt⟩ := hx.at_pure h
  obtain ⟨l,w,rfl,hw,cl,pw⟩ := hz.at_pure h
  obtain rfl := Col.unique h ck cl
  refine .inr ⟨k,a • t + b • w,by rw [map_add,map_smul,map_smul],
    by simp [mass_add,mass_smul,ht,hw,hs],ck,?_⟩
  by_cases he : y k = -1
  · exact .inl he
  exact .inr (((pt.resolve_left he).smul ha).add ((pw.resolve_left he).smul hb))

lemma atom (P : Tiles) (z : Lab) : Safe P (rawX ℝ P z) (rawY ℝ z) := by
  rcases z with _|⟨⟨a,t⟩|⟨a,t⟩|j⟩
  · exact .inl ⟨some .start,rfl, .core (.inl rfl) (mass_vector P [])
      (.gen [] (by simp) (by simp [needsWord]))⟩
  · exact .inl ⟨u (some a),rfl, .out (by simp [u]) (follows (some a)) t⟩
  · refine .inr ⟨v a,basis t,rfl,mass_basis _,Col.corner (follows a), .inl ?_⟩
    simp [rawY,corner,e_other (moves (follows a))]
  · exact .inl ⟨none,rfl,.enter j⟩

lemma excludes (hn : ¬ Solvable P) (y : V → ℝ) : ¬ Safe P (E none (basis 0)) y := by
  rw [pure_iff hn (mass_basis 0)]
  rintro ⟨hc,h|h⟩
  · rw [hc.entrance,e_self] at h; norm_num at h
  · have hh : mass (basis 0 : Reg ℝ) = 1 := mass_basis 0
    simp [h.at_none] at hh

end Safe

end
end Finite29.Graph
end

/-! ## GraphNo -/
section
/-! Reinsert the entrance coordinates affinely. This sends the origin back
to the excluded point, and sends every projected terminal to its raw form. -/
namespace Finite29.Graph
noncomputable section

def extra (x : X → ℝ) := 1 - ∑ i : Node, mass (fun t => x (i,t))

def liftX (x : X → ℝ) : Raw ℝ
  | none => extra x • basis 0
  | some i => fun t => x (i,t)

def liftY (y : Y → ℝ) : V → ℝ
  | none => 1 - ∑ i, y i
  | some i => y i

lemma mixX (x z : X → ℝ) {a b : ℝ} (hs : a+b=1) :
    liftX (a • x + b • z) = a • liftX x + b • liftX z := by
  have he : extra (a • x + b • z) = a * extra x + b * extra z := by
    simp only [extra,mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum]
    linear_combination -hs
  funext i
  cases i with
  | none => simp only [liftX,Pi.add_apply,Pi.smul_apply,he,add_smul,mul_smul]
  | some i => rfl

lemma mixY (y z : Y → ℝ) {a b : ℝ} (hs : a+b=1) :
    liftY (a • y + b • z) = a • liftY y + b • liftY z := by
  funext i
  cases i with
  | none =>
    simp only [liftY,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linear_combination -hs
  | some i => rfl

lemma zeroX : liftX 0 = E none (basis 0) := by
  funext i
  cases i with
  | none => simp [liftX,extra,mass]
  | some i => rfl

lemma raw_none (P : Tiles) (z : Lab) :
    rawX ℝ P z none = mass (rawX ℝ P z none) • basis 0 := by
  rcases z with _|⟨⟨a,t⟩|⟨a,t⟩|j⟩
  · simp [rawX,E_other (show some Node.start ≠ none by simp)]
  · have ha : u (some a) ≠ none := by simp [u]
    have hb := next_some (follows (some a))
    simp [rawX,ordinary_eq,E_other ha,E_other hb]
  · simp [rawX,E_other (next_some (follows a))]
  · simp [rawX,exceptional,E_other (show some Node.prep ≠ none by simp),mass_smul]

lemma correctX (P : Tiles) (z : Lab) :
    liftX (fun i => (x P z i : ℝ)) = rawX ℝ P z := by
  rw [cast_x]
  funext i
  cases i with
  | some i => rfl
  | none =>
    have ht := (Safe.atom P z).total.1
    rw [tot,Fintype.sum_option] at ht
    change (1 - ∑ i : Node, mass (rawX ℝ P z (some i))) • basis 0 = rawX ℝ P z none
    rw [← eq_sub_of_add_eq ht]
    exact (raw_none P z).symm

lemma correctY (P : Tiles) (z : Lab) : liftY (fun i => (y z i : ℝ)) = rawY ℝ z := by
  rw [cast_y]
  funext i
  cases i with
  | some i => rfl
  | none =>
    have ht := (Safe.atom P z).total.2
    rw [Fintype.sum_option] at ht
    exact (eq_sub_of_add_eq ht).symm

theorem no (P : Tiles) (h : ¬ Solvable P) :
    ∃ B : (X → ℝ) → (Y → ℝ) → Prop,
      (∀ z, B (fun i => (x P z i : ℝ)) (fun i => (y z i : ℝ))) ∧
      (∀ x, Convex ℝ { y | B x y }) ∧ (∀ y, Convex ℝ { x | B x y }) ∧ (∀ y, ¬ B 0 y) := by
  refine ⟨fun a b => Safe P (liftX a) (liftY b),?_,?_,?_,?_⟩
  · intro z
    rw [correctX,correctY P]
    exact Safe.atom P z
  · intro a y hy z hz r s hr hs ht
    change Safe P (liftX a) (liftY (r • y + s • z))
    rw [mixY y z ht]
    exact Safe.same_x h _ hy hz hr hs ht
  · intro b x hx z hz r s hr hs ht
    change Safe P (liftX (r • x + s • z)) (liftY b)
    rw [mixX x z ht]
    exact Safe.same_y P _ hx hz hr hs ht
  · intro y
    change ¬ Safe P (liftX 0) (liftY y)
    rw [zeroX]
    exact Safe.excludes h _

end
end Finite29.Graph
end

/-! ## Code -/
section
/-!
Explicit effective presentation of rational vectors, with no reliance on
the choice of a denumeration of ℚ. Every triple of naturals is valid.
-/
namespace Finite29

abbrev RatCode := ℕ × ℕ × ℕ

def readQ (p : RatCode) : ℚ := ((p.1 : ℚ) - p.2.1) / ((p.2.2 : ℚ) + 1)

theorem readQ_surjective : Function.Surjective readQ := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hn : (q.num.toNat : ℤ) - (-q.num).toNat = q.num := by omega
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  have hn' : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by exact_mod_cast hn
  have hd' : ((q.den - 1 : ℕ) : ℚ) + 1 = q.den := by exact_mod_cast hd
  unfold readQ
  dsimp only
  rw [hn', hd', Rat.num_div_den]

def addQ (a b : RatCode) : RatCode :=
  (a.1 * (b.2.2 + 1) + b.1 * (a.2.2 + 1),
   a.2.1 * (b.2.2 + 1) + b.2.1 * (a.2.2 + 1),
   a.2.2 * b.2.2 + a.2.2 + b.2.2)

def mulQ (a b : RatCode) : RatCode :=
  (a.1 * b.1 + a.2.1 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.2.2 * b.2.2 + a.2.2 + b.2.2)

private lemma denom (x y : ℕ) : (x : ℚ)*y + x + y + 1 = (x+1:ℚ)*(y+1:ℚ) := by ring

lemma readQ_add (a b : RatCode) : readQ (addQ a b) = readQ a + readQ b := by
  simp [readQ,addQ,denom]
  field_simp
  ring

lemma readQ_mul (a b : RatCode) : readQ (mulQ a b) = readQ a * readQ b := by
  simp [readQ,mulQ,denom]
  field_simp
  ring

open Primrec

lemma addQ_prim : Primrec₂ addQ := by
  have ha := @Primrec.fst RatCode RatCode _ _
  have hb := @Primrec.snd RatCode RatCode _ _
  have ap := fst.comp ha
  have an := fst.comp (snd.comp ha)
  have ad := snd.comp (snd.comp ha)
  have bp := fst.comp hb
  have bn := fst.comp (snd.comp hb)
  have bd := snd.comp (snd.comp hb)
  have da := nat_add.comp ad (Primrec.const 1)
  have db := nat_add.comp bd (Primrec.const 1)
  exact (nat_add.comp (nat_mul.comp ap db) (nat_mul.comp bp da)).pair
    ((nat_add.comp (nat_mul.comp an db) (nat_mul.comp bn da)).pair
      (nat_add.comp (nat_add.comp (nat_mul.comp ad bd) ad) bd))

lemma mulQ_prim : Primrec₂ mulQ := by
  have ha := @Primrec.fst RatCode RatCode _ _
  have hb := @Primrec.snd RatCode RatCode _ _
  have ap := fst.comp ha
  have an := fst.comp (snd.comp ha)
  have ad := snd.comp (snd.comp ha)
  have bp := fst.comp hb
  have bn := fst.comp (snd.comp hb)
  have bd := snd.comp (snd.comp hb)
  exact (nat_add.comp (nat_mul.comp ap bp) (nat_mul.comp an bn)).pair
    ((nat_add.comp (nat_mul.comp ap bn) (nat_mul.comp an bp)).pair
      (nat_add.comp (nat_add.comp (nat_mul.comp ad bd) ad) bd))

variable {α : Type} [Primcodable α]

def HasCode (f : α → ℚ) : Prop :=
  ∃ g : α → RatCode, Primrec g ∧ ∀ x, readQ (g x) = f x

namespace HasCode

lemma const (q : ℚ) : HasCode (fun _ : α => q) := by
  obtain ⟨a, ha⟩ := readQ_surjective q
  exact ⟨_,Primrec.const a,fun _ => ha⟩

lemma read {f : α → RatCode} (hf : Primrec f) : HasCode fun x => readQ (f x) :=
  ⟨f,hf,fun _ => rfl⟩

lemma coord {n : ℕ} (i : Fin n) : HasCode fun p : Fin n → RatCode => readQ (p i) :=
  read (Primrec.fin_app.comp Primrec.id (Primrec.const i))

lemma add {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => f x + g x := by
  obtain ⟨u,hu,ru⟩ := hf
  obtain ⟨v,hv,rv⟩ := hg
  exact ⟨_,addQ_prim.comp hu hv,fun x => by rw [readQ_add,ru,rv]⟩

lemma mul {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => f x * g x := by
  obtain ⟨u,hu,ru⟩ := hf
  obtain ⟨v,hv,rv⟩ := hg
  exact ⟨_,mulQ_prim.comp hu hv,fun x => by rw [readQ_mul,ru,rv]⟩

lemma sum {I : Type} (s : Finset I) {f : I → α → ℚ} (hf : ∀ i, HasCode (f i)) :
    HasCode fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma nonneg {f : α → ℚ} (hf : HasCode f) : PrimrecPred fun x => 0 ≤ f x := by
  obtain ⟨u,hu,ru⟩ := hf
  refine (nat_le.comp (fst.comp (snd.comp hu)) (fst.comp hu)).of_eq fun x => ?_
  rw [← ru,readQ, le_div_iff₀ (by positivity),zero_mul,sub_nonneg]
  exact_mod_cast Iff.rfl

lemma eq_one {f : α → ℚ} (hf : HasCode f) : PrimrecPred fun x => f x = 1 := by
  obtain ⟨u,hu,ru⟩ := hf
  refine (Primrec.eq.comp (fst.comp hu) (nat_add.comp
    (nat_add.comp (snd.comp (snd.comp hu)) (Primrec.const 1))
    (fst.comp (snd.comp hu)))).of_eq fun x => ?_
  rw [← ru,readQ,div_eq_iff (by positivity),one_mul,sub_eq_iff_eq_add]
  exact_mod_cast Iff.rfl


lemma neg {f : α → ℚ} (hf : HasCode f) : HasCode fun x => -f x := by
  simpa using (HasCode.const (-1)).mul hf

lemma sub {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pow {f : α → ℚ} (hf : HasCode f) (n : ℕ) : HasCode fun x => f x ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma ite {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p)
    {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => if p x then f x else g x := by
  obtain ⟨u,hu,ru⟩ := hf
  obtain ⟨v,hv,rv⟩ := hg
  exact ⟨_,Primrec.ite hp hu hv,fun x => by by_cases h : p x <;> simp [h,ru,rv]⟩

lemma abs {f : α → ℚ} (hf : HasCode f) : HasCode fun x => |f x| := by
  have he : (fun x => |f x|) = fun x => if 0 ≤ f x then f x else -f x := by
    funext x
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (not_le.mp ‹_›)
  rw [he]
  exact ite hf.nonneg hf hf.neg

lemma invAux {f : α → ℚ} (hf : HasCode f) :
    HasCode fun x => if f x ≤ 0 then 0 else (f x)⁻¹ := by
  obtain ⟨u,hu,ru⟩ := hf
  have a := fst.comp hu
  have b := fst.comp (snd.comp hu)
  have d := snd.comp (snd.comp hu)
  refine ⟨_,Primrec.ite (nat_le.comp a b) (Primrec.const ((0,0,0) : RatCode))
    ((nat_add.comp d (Primrec.const 1)).pair ((Primrec.const 0).pair
      (nat_sub.comp (nat_sub.comp a b) (Primrec.const 1)))),fun x => ?_⟩
  have hn : f x ≤ 0 ↔ (u x).1 ≤ (u x).2.1 := by
    rw [← ru,readQ,div_le_iff₀ (by positivity),zero_mul,sub_nonpos]
    exact_mod_cast Iff.rfl
  dsimp only
  simp only [hn]
  by_cases h : (u x).1 ≤ (u x).2.1
  · simp [h,readQ]
  · have hd : (u x).1 - (u x).2.1 - 1 + 1 = (u x).1 - (u x).2.1 := by omega
    have he : (((u x).1 - (u x).2.1 - 1 : ℕ) : ℚ) + 1 = ((u x).1 : ℚ) - (u x).2.1 := by
      rw [← Nat.cast_add_one,hd,Nat.cast_sub (by omega)]
    simp [h,← ru,readQ,he,inv_div]

lemma inv {f : α → ℚ} (hf : HasCode f) : HasCode fun x => (f x)⁻¹ := by
  have he : (fun x => (f x)⁻¹) =
      fun x => (if f x ≤ 0 then 0 else (f x)⁻¹) - (if -f x ≤ 0 then 0 else (-f x)⁻¹) := by
    funext x
    rcases lt_trichotomy (f x) 0 with h|h|h
    · simp [h.le,not_le.mpr h]
    · simp [h]
    · simp [h.le,not_le.mpr h]
  rw [he]
  exact hf.invAux.sub hf.neg.invAux

lemma div {f g : α → ℚ} (hf : HasCode f) (hg : HasCode g) :
    HasCode fun x => f x / g x := by
  simp only [div_eq_mul_inv]; exact hf.mul hg.inv

end HasCode
end Finite29
end

/-! ## GraphCode -/
section
/-! Primitive recursive output on the usual Mathlib code of a four-tile
binary PCP instance, using explicit signed rational arithmetic. -/
namespace Finite29.Graph
noncomputable section

private lemma list_code {F : List Bool → ℚ} (g : Bool → ℚ → ℚ)
    (h : ∀ i w, F (i::w) = g i (F w))
    (hg : HasCode fun p : Bool × RatCode => g p.1 (readQ p.2)) :
    HasCode F := by
  obtain ⟨c,hc⟩ := readQ_surjective (F [])
  obtain ⟨f,hf,ef⟩ := hg
  let a (i : Bool) (q : RatCode) := f (i,q)
  refine ⟨fun w => w.foldr a c,?_,?_⟩
  · exact Primrec.list_foldr (h := fun (_ : List Bool) p => f p)
      Primrec.id (Primrec.const c) (hf.comp Primrec.snd).to₂
  intro w
  induction w with
  | nil => exact hc
  | cons i w ih =>
    change readQ ((i::w).foldr a c) = _
    rw [List.foldr_cons]
    unfold a
    rw [ef,h]
    exact congrArg (g i) ih

lemma enc_code : HasCode (enc ℚ) := by
  have hd : HasCode fun p : Bool × RatCode => digit ℚ p.1 :=
    HasCode.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (.const 2) (.const 1)
  exact list_code (fun i r => (digit ℚ i + r)/4) (fun i w => by rw [enc])
    ((hd.add (HasCode.read Primrec.snd)).div (.const 4))

lemma fac_code : HasCode (fac ℚ) :=
  list_code (fun _ r => r * (4:ℚ)⁻¹) (fun i w => by simp [fac,pow_succ])
    ((HasCode.read Primrec.snd).mul (.const _))

private lemma code_map {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → β} {g : β → ℚ} (hf : Primrec f) (hg : HasCode g) :
    HasCode fun t => g (f t) := by
  obtain ⟨y,hy,ey⟩ := hg
  exact ⟨_,hy.comp hf,fun x => ey (f x)⟩

private lemma pack_code {m a b c d e : Tiles → ℚ}
    (hm : HasCode m) (ha : HasCode a) (hb : HasCode b) (hc : HasCode c) (hd : HasCode d)
    (he : HasCode e) (j : Fin 6) :
    HasCode fun P => pack (m P) (a P) (b P) (c P) (d P) (e P) j := by
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hm.sub ((((ha.add hb).add hc).add hd).add he)

private lemma trans_code {a b r s : Tiles → ℚ}
    (ha : HasCode a) (hb : HasCode b) (hr : HasCode r) (hs : HasCode s)
    (v : Reg ℚ) (j : Fin 6) :
    HasCode fun P => trans (a P) (b P) (r P) (s P) v j := by
  unfold trans
  apply pack_code
  all_goals
    repeat' first
      | exact ha
      | exact hb
      | exact hr
      | exact hs
      | apply HasCode.const
      | apply HasCode.add
      | apply HasCode.div
      | apply HasCode.mul
      | apply HasCode.pow

lemma backward_code (i k : V) (v : Reg ℚ) (j : Fin 6) :
    HasCode fun P => backward ℚ P i k v j := by
  unfold backward
  cases tileOf i k with
  | none => exact .const _
  | some l =>
    have hl : Primrec fun P : Tiles => P l := Primrec.fin_app.comp Primrec.id (Primrec.const l)
    have hf := Primrec.fst.comp hl
    have hg := Primrec.snd.comp hl
    have hr := code_map hf fac_code
    have hs := code_map hg fac_code
    exact trans_code ((code_map hf enc_code).neg.div hr) ((code_map hg enc_code).neg.div hs)
      hr.inv hs.inv v j

lemma x_code (z : Lab) (i : X) : HasCode fun P : Tiles => x P z i := by
  rcases z with _|⟨⟨a,t⟩|⟨a,t⟩|j⟩
  · exact .const _
  · change HasCode fun P => ordinary P (u (some a)) (v (some a)) (basis t) (some i.1) i.2
    simp only [ordinary_eq,Pi.sub_apply]
    apply HasCode.sub (.const _)
    by_cases h : v (some a) = some i.1
    · simp only [h,E_self]
      exact backward_code _ _ _ _
    · simp only [E_other h]
      exact .const _
  · exact .const _
  · exact .const _

lemma y_code (z : Lab) (i : Y) : HasCode fun _ : Tiles => y z i := .const _

end
end Finite29.Graph
end

/-! ## WeightsData -/
section
/-! Explicit arithmetic of the auxiliary branches. All functions here
can be evaluated at rational coordinates. The original query is (0,0). -/
namespace Finite29

def hom {K X : Type} [One K] (x : X → K) : Option X → K
| none => 1
| some i => x i

def Moment {X Y Z : Type} [Fintype Z] (x : Z → X → ℝ) (y : Z → Y → ℝ)
    (a : X → ℝ) (b : Y → ℝ) (p : Z → ℝ) : Prop :=
  ∀ i j, ∑ z, p z * (hom (x z) i * hom (y z) j) = hom a i * hom b j

namespace Reserve

abbrev Basis (X : Type) := Option (Option X)
abbrev Lab (X Z : Type) := Z ⊕ Unit ⊕ (Basis X × Option Z)

variable {X Y Z K : Type} [Field K]

def emb (x : X → K) : Option X → K
| none => 0
| some i => x i

def vertex [DecidableEq X] (a : Basis X) : Option X → K
| none => -2 + (if a = some none then 1 else 0)
| some i => if a = some (some i) then 1 else 0

def coeff [Fintype X] (x : X → K) : Basis X → K
| none => -1 - ∑ i, x i
| some none => 2
| some (some i) => x i

def triggerY (Y K : Type) [Field K] : Option Y → K
| none => 1
| some _ => 0

def rootY (Y K : Type) [Field K] : Option Y → K
| none => 1/2
| some _ => 0

def share (X K : Type) [Fintype X] [Field K] : K := 1 / (Fintype.card (Basis X) : K)
def slot (Z K : Type) [Fintype Z] [Field K] : K := 1 / (4 * (Fintype.card Z : K))

def center (X K : Type) [Fintype X] [Field K] : Option X → K
| none => -2 + share X K
| some _ => share X K

def dummy [Fintype Z] (y : Z → Y → K) : Option Y → K
| none => 2/3
| some i => -(slot Z K * ∑ z, y z i) / (3/4)

def anchor [Fintype Z] (y : Z → Y → K) : Option Z → Option Y → K
| none => dummy y
| some i => emb (y i)

def major (X : Type) [Fintype X] (B : K) := ((Fintype.card X:K) + 2) * B
def beta (X : Type) [Fintype X] (B : K) := share X K / (4 * major X B)
def alpha (X Z : Type) [Fintype X] [Fintype Z] (B : K) :=
  slot Z K * beta X B / (32 * (major X B)^2)

def pointsX [DecidableEq X] (x : Z → X → K) : Lab X Z → Option X → K
| .inl z => emb (x z)
| .inr (.inl _) => 0
| .inr (.inr (a,_)) => vertex a

def pointsY (X : Type) [Fintype Z] (y : Z → Y → K) : Lab X Z → Option Y → K
| .inl z => emb (y z)
| .inr (.inl _) => triggerY Y K
| .inr (.inr (_,j)) => anchor y j

def rootX (X Z : Type) [Fintype X] [Fintype Z] (B : K) (i : Option X) :=
  (1 - alpha X Z B) * center X K i

def ordinary [Fintype X] [Fintype Z] (x : Z → X → K) (B : K) : Lab X Z → K
| .inl _ => slot Z K * beta X B / 2
| .inr (.inl _) => 0
| .inr (.inr (_,none)) => 3/4 * share X K
| .inr (.inr (a,some i)) =>
    slot Z K * (2 * share X K - beta X B * coeff (x i) a) / 2

def hard (X : Type) (w : Z → K) : Lab X Z → K
| .inl i => w i / 2
| .inr (.inl _) => 1/2
| .inr (.inr _) => 0

def mass [Fintype X] [Fintype Z] (x : Z → X → K) (w : Z → K) (B : K) (z : Lab X Z) :=
  alpha X Z B * hard X w z + (1-alpha X Z B) * ordinary x B z

end Reserve
end Finite29
end

/-! ## WeightsMoments -/
section
/-! Terminal laws and homogeneous moments of finite splitting trees. -/
namespace Finite29
open Finset

variable {X Y Z J : Type} {x : Z → X → ℝ} {y : Z → Y → ℝ}
    {a a' : X → ℝ} {b b' : Y → ℝ} {p q : Z → ℝ} {u v : ℝ}

theorem hom_sum [Fintype J] (w : J → ℝ) (hs : ∑ j, w j = 1)
    (A : J → X → ℝ) (i : Option X) :
    hom (∑ j, w j • A j) i = ∑ j, w j * hom (A j) i := by
  cases i <;> simp [hom,hs]

theorem hom_mix (hu : u+v = 1) (a a' : X → ℝ) (i : Option X) :
    hom (u • a + v • a') i = u*hom a i + v*hom a' i := by
  cases i <;> simp [hom,hu]

theorem Moment.total [Fintype Z] (h : Moment x y a b p) : ∑ z, p z = 1 := by
  simpa [hom] using h none none

theorem Moment.left [Fintype Z] (h : Moment x y a b p) (h' : Moment x y a' b q)
    (hs : u+v=1) : Moment x y (u • a + v • a') b (u • p + v • q) := by
  intro i j
  have lin (z : Z) : (u • p + v • q) z * (hom (x z) i * hom (y z) j) =
      u * (p z * (hom (x z) i * hom (y z) j)) + v * (q z * (hom (x z) i * hom (y z) j)) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [lin]
  rw [sum_add_distrib,← mul_sum,← mul_sum,h i j,h' i j,hom_mix hs]
  ring

theorem Moment.right [Fintype Z] (h : Moment x y a b p) (h' : Moment x y a b' q)
    (hs : u+v=1) : Moment x y a (u • b + v • b') (u • p + v • q) := by
  intro i j
  have lin (z : Z) : (u • p + v • q) z * (hom (x z) i * hom (y z) j) =
      u * (p z * (hom (x z) i * hom (y z) j)) + v * (q z * (hom (x z) i * hom (y z) j)) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [lin]
  rw [sum_add_distrib,← mul_sum,← mul_sum,h i j,h' i j,hom_mix hs]
  ring

variable [DecidableEq Z]

theorem Unmarked.mark (h : Unmarked x y a b) : ∃ p, Marked x y a b p := by
  induction h with
  | atom z => exact ⟨_,.atom z⟩
  | first w hw hs A b _ ih =>
    choose p hp using ih
    exact ⟨_,.first w hw hs A b p hp⟩
  | second w hw hs a B _ ih =>
    choose p hp using ih
    exact ⟨_,.second w hw hs a B p hp⟩

namespace Marked

theorem nonneg (h : Marked x y a b p) (z : Z) : 0 ≤ p z := by
  induction h with
  | atom i => by_cases h : z = i <;> simp [h]
  | first w hw _ _ _ _ _ ih | second w hw _ _ _ _ _ ih =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_nonneg (fun i _ => mul_nonneg (hw i) (ih i))

theorem moment [Fintype Z] (h : Marked x y a b p) : Moment x y a b p := by
  induction h with
  | atom z =>
    intro i j
    simp [ite_mul]
  | first w _ hs A b p _ ih =>
    intro i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    rw [sum_comm,hom_sum w hs A,sum_mul]
    apply sum_congr rfl
    intro z _
    simp_rw [mul_assoc,← mul_sum,ih z i j]
  | second w _ hs a B p _ ih =>
    intro i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    rw [sum_comm,hom_sum w hs B,mul_sum]
    apply sum_congr rfl
    intro z _
    simp_rw [mul_assoc,← mul_sum,ih z i j]
    ring

theorem le_one [Fintype Z] (h : Marked x y a b p) (z : Z) : p z ≤ 1 :=
  (single_le_sum (f := p) (fun z _ => h.nonneg z) (mem_univ z)).trans_eq h.moment.total

theorem left (h : Marked x y a b p) (h' : Marked x y a' b q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    Marked x y (u • a + v • a') b (u • p + v • q) := by
  have hh := first (J := Bool) (fun i => if i then u else v)
    (by rintro (_|_); exact hv; exact hu) (by simpa [Fintype.sum_bool] using hs)
    (fun i => if i then a else a') b (fun i => if i then p else q)
    (by rintro (_|_); exact h'; exact h)
  simpa [Fintype.sum_bool] using hh

theorem right (h : Marked x y a b p) (h' : Marked x y a b' q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    Marked x y a (u • b + v • b') (u • p + v • q) := by
  have hh := second (J := Bool) (fun i => if i then u else v)
    (by rintro (_|_); exact hv; exact hu) (by simpa [Fintype.sum_bool] using hs)
    a (fun i => if i then b else b') (fun i => if i then p else q)
    (by rintro (_|_); exact h'; exact h)
  simpa [Fintype.sum_bool] using hh

end Marked
end Finite29
end

/-! ## WeightsBounds -/
section
/-! Uniform rational margins for the two auxiliary branches. -/
namespace Finite29.Reserve
open Finset
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    {x : Z → X → ℝ} {B : ℝ} {w q : Z → ℝ}

structure Bounds (x : Z → X → ℝ) (w : Z → ℝ) (B : ℝ) : Prop where
  two : 2 ≤ B
  points : ∀ i j, |x i j| ≤ B
  signed : ∀ i, |w i| ≤ B

theorem share_pos (X : Type) [Fintype X] : 0 < share X ℝ := by
  have := Fintype.card_pos (α := Basis X)
  unfold share
  positivity

theorem share_le (X : Type) [Fintype X] : share X ℝ ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast Fintype.card_pos : (1:ℝ) ≤ Fintype.card (Basis X)) |>.trans (by norm_num)

theorem slot_pos (Z : Type) [Fintype Z] [Nonempty Z] : 0 < slot Z ℝ := by
  have := Fintype.card_pos (α := Z)
  unfold slot
  positivity

theorem slot_le (Z : Type) [Fintype Z] [Nonempty Z] : slot Z ℝ ≤ 1 := by
  have h : (1:ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  unfold slot
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem major_le (X : Type) [Fintype X] (hb : 2 ≤ B) : B ≤ major X B := by
  unfold major
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

theorem major_pos (X : Type) [Fintype X] (hb : 2 ≤ B) : 0 < major X B :=
  (show (0:ℝ) < 2 by norm_num).trans_le (hb.trans (major_le X hb))

theorem beta_pos (X : Type) [Fintype X] (hb : 2 ≤ B) : 0 < beta X B :=
  div_pos (share_pos _) (mul_pos (by norm_num) (major_pos _ hb))

theorem beta_id (X : Type) [Fintype X] (hb : 2 ≤ B) :
    beta X B * major X B = share X ℝ / 4 := by
  have h := major_pos X hb
  unfold beta
  field_simp

theorem beta_le (X : Type) [Fintype X] (hb : 2 ≤ B) : beta X B ≤ 1 := by
  have hm : 2 ≤ major X B := hb.trans (major_le _ hb)
  nlinarith only [beta_id X hb, beta_pos X hb,hm,share_le X]

theorem alpha_pos (X Z : Type) [Fintype X] [Fintype Z] [Nonempty Z] (hb : 2 ≤ B) :
    0 < alpha X Z B := by
  have := beta_pos X hb
  have := slot_pos Z
  have := major_pos X hb
  unfold alpha
  positivity

theorem alpha_id (X Z : Type) [Fintype X] (hb : 2 ≤ B) [Fintype Z] :
    alpha X Z B * (32 * (major X B)^2) = slot Z ℝ * beta X B :=
  div_mul_cancel₀ _ (by have := major_pos X hb; positivity)

theorem alpha_le (X Z : Type) [Fintype X] [Fintype Z] [Nonempty Z] (hb : 2 ≤ B) :
    alpha X Z B ≤ 1/2 := by
  have hm : 2 ≤ major X B := hb.trans (major_le _ hb)
  have ht : 1 ≤ major X B ^ 2 := by nlinarith
  have hu : slot Z ℝ * beta X B ≤ 1 :=
    (mul_le_of_le_one_left (beta_pos X hb).le (slot_le Z)).trans (beta_le X hb)
  linarith only [alpha_id X Z hb,hu,mul_le_mul_of_nonneg_left ht (alpha_pos X Z hb).le]

omit [Fintype Z] [Nonempty Z] in
theorem Bounds.c (h : Bounds x w B) (i : Z) (a : Basis X) : |coeff (x i) a| ≤ major X B := by
  rcases a with _|(_|a)
  · have hs := (abs_sum_le_sum_abs (x i) univ).trans (sum_le_sum
      (s := univ) (fun j _ => h.points i j))
    rw [sum_const,card_univ,nsmul_eq_mul] at hs
    rw [coeff]
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_one]
    unfold major
    linarith only [hs,h.two]
  · rw [coeff,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact h.two.trans (major_le _ h.two)
  · exact (h.points i a).trans (major_le _ h.two)

def adjust (X : Type) [Fintype X] (B : ℝ) (w q : Z → ℝ) (i : Z) :=
  alpha X Z B * (w i - q i) / (1-alpha X Z B)

theorem small (h : Bounds x w B) (i : Z) :
    alpha X Z B * (|w i| + 1) ≤ slot Z ℝ * beta X B / 8 := by
  have hm := major_le X h.two
  have h₁ : |w i| + 1 ≤ 4 * (major X B)^2 := by nlinarith [h.signed i,h.two]
  linarith only [alpha_id X Z h.two,
    mul_le_mul_of_nonneg_left h₁ (alpha_pos X Z h.two).le]

theorem adjust_le (h : Bounds x w B) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (i : Z) :
    |adjust X B w q i| ≤ slot Z ℝ * beta X B / 2 := by
  have hp : 0 < 1-alpha X Z B := by linarith [alpha_le X Z h.two]
  rw [adjust,abs_div,abs_mul,abs_of_pos (alpha_pos X Z h.two),abs_of_pos hp,div_le_iff₀ hp]
  have hr := abs_sub (w i) (q i)
  rw [abs_of_nonneg (hq i)] at hr
  have hs := hr.trans (add_le_add le_rfl (hq' i))
  have ht := mul_pos (slot_pos Z) (beta_pos X h.two)
  linarith only [ht,small h i,mul_le_mul_of_nonneg_left hs (alpha_pos X Z h.two).le,
    mul_le_mul_of_nonneg_left (alpha_le X Z h.two) ht.le]

end
end Finite29.Reserve
end

/-! ## WeightsSafe -/
section
/-! All probabilities are positive at the computed scale, including on
instances without a realizing tree. -/
namespace Finite29.Reserve
noncomputable section

variable {X Z : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    {x : Z → X → ℝ} {B : ℝ} {w D : Z → ℝ}

def takeX (X : Type) [Fintype X] (B : ℝ) (D : Z → ℝ) (i : Z) :=
  beta X B + D i / slot Z ℝ

def takeY (x : Z → X → ℝ) (D : Z → ℝ) (a : Basis X) (i : Z) :=
  slot Z ℝ + D i * coeff (x i) a / share X ℝ

structure Safe (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) : Prop where
  small : ∀ i, 0 < takeX X B D i
  rest : ∀ i a, 0 < share X ℝ - takeX X B D i * coeff (x i) a
  other : ∀ a i, 0 < takeY x D a i

theorem Bounds.safe (h : Bounds x w B)
    (hd : ∀ i, |D i| ≤ slot Z ℝ * beta X B / 2) : Safe x B D := by
  have hu (i : Z) : |D i / slot Z ℝ| ≤ beta X B / 2 := by
    rw [abs_div,abs_of_pos (slot_pos Z),div_le_iff₀ (slot_pos Z)]
    linarith only [hd i]
  have hv (i : Z) : 0 < takeX X B D i := by
    unfold takeX
    linarith only [(abs_le.mp (hu i)).1,beta_pos X h.two]
  have ht (i : Z) : takeX X B D i ≤ 2*beta X B := by
    unfold takeX
    linarith only [(abs_le.mp (hu i)).2,beta_pos X h.two]
  refine ⟨hv,?_,?_⟩
  · intro i a
    have hm := major_pos X h.two
    have hc := (le_abs_self _).trans (h.c i a)
    linarith only [beta_id X h.two,share_pos X,
      mul_le_mul_of_nonneg_left hc (hv i).le,mul_le_mul_of_nonneg_right (ht i) hm.le]
  · intro a i
    have hd' : |D i * coeff (x i) a| ≤ slot Z ℝ * share X ℝ / 8 := by
      rw [abs_mul]
      apply (mul_le_mul (hd i) (h.c i a) (abs_nonneg _) (by
        have := slot_pos Z
        have := beta_pos X h.two
        positivity)).trans
      linarith only [congrArg (fun z => slot Z ℝ * z) (beta_id X h.two)]
    unfold takeY
    rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ (share_pos X)]
    linarith only [(abs_le.mp hd').1,mul_pos (slot_pos Z) (share_pos X)]

theorem Bounds.unchanged (h : Bounds x w B) : Safe x B 0 :=
  h.safe (fun i => by
    simp only [Pi.zero_apply,abs_zero]
    have := slot_pos Z
    have := beta_pos X h.two
    positivity)

theorem Bounds.positive (h : Bounds x w B) (z : Lab X Z) : 0 < mass x w B z := by
  have hp := alpha_pos X Z h.two
  have ht := alpha_le X Z h.two
  have hu : 0 < 1-alpha X Z B := by linarith
  have hs := share_pos X
  have hg := slot_pos Z
  have hb := beta_pos X h.two
  rcases z with i|(_|⟨a,_|i⟩)
  · have hl := mul_le_mul_of_nonneg_left (neg_le_abs (w i)) hp.le
    have hv := mul_le_mul_of_nonneg_left ht (mul_pos hg hb).le
    rw [mass,hard,ordinary]
    linarith only [small h i,hl,hv,hp,mul_pos hg hb]
  · rw [mass,hard,ordinary]
    positivity
  · rw [mass,hard,ordinary]
    positivity
  · have h₁ : 0 < 2*share X ℝ - beta X B * coeff (x i) a := by
      have v := h.unchanged.rest i a
      simp only [takeX,Pi.zero_apply,zero_div,add_zero] at v
      linarith
    rw [mass,hard,ordinary]
    positivity

end
end Finite29.Reserve
end

/-! ## WeightsNull -/
section
/-! The affine basis and the identities expressing the kernel of the
prescribed tensor. -/
namespace Finite29.Reserve
open Finset
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Z]
    {x : Z → X → ℝ} {y : Z → Y → ℝ} {w q D : Z → ℝ}

theorem coeff_sum (u : X → ℝ) : ∑ a, coeff u a = 1 := by
  unfold Basis
  simp only [Fintype.sum_option,coeff]
  ring

theorem coeff_vertex [DecidableEq X] (u : X → ℝ) :
    ∑ a, coeff u a • (vertex a : Option X → ℝ) = emb u := by
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  cases j with
  | none =>
    simp only [vertex,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
      ← sum_mul,sum_ite_eq',mem_univ,↓reduceIte,coeff,emb]
    norm_num
  | some i => simp [vertex,emb,mul_ite,coeff]

theorem share_sum (X : Type) [Fintype X] : ∑ _ : Basis X, share X ℝ = 1 := by
  have hp := Fintype.card_pos (α := Basis X)
  rw [sum_const,card_univ,nsmul_eq_mul,share]
  field_simp

theorem center_vertex (X : Type) [Fintype X] [DecidableEq X] :
    ∑ a, share X ℝ • (vertex a : Option X → ℝ) = center X ℝ := by
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  cases j with
  | none =>
    simp only [vertex,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
      ← sum_mul,share_sum,sum_ite_eq',mem_univ,↓reduceIte,center]
    ring
  | some i => simp [vertex,center,mul_ite]

theorem coeff_moment {a : X → ℝ} {b : Y → ℝ} (h : Moment x y a b w)
    (u : Basis X) (j : Option Y) :
    ∑ z, w z * coeff (x z) u * hom (y z) j = coeff a u * hom b j := by
  rcases u with _|(_|i)
  · have part (z) : w z * coeff (x z) none * hom (y z) j =
        -(w z * (hom (x z) none * hom (y z) j)) -
        ∑ i : X, w z * (hom (x z) (some i) * hom (y z) j) := by
      simp only [coeff,hom,← mul_sum,← sum_mul]
      ring
    simp_rw [part]
    rw [sum_sub_distrib,sum_neg_distrib,h none j,sum_comm]
    simp_rw [h _ j]
    simp only [hom,coeff,← sum_mul]
    ring
  · calc
      _ = 2 * ∑ z, w z * (hom (x z) none * hom (y z) j) := by
        rw [mul_sum]
        exact sum_congr rfl (fun z _ => by simp only [coeff,hom]; ring)
      _ = _ := by rw [h none j]; simp [hom,coeff]
  · simp only [coeff,mul_assoc]
    exact h (some i) j

def Null (x : Z → X → ℝ) (y : Z → Y → ℝ) (D : Z → ℝ) : Prop :=
  ∀ a j, ∑ i, D i * coeff (x i) a * hom (y i) j = 0

theorem null_zero (x : Z → X → ℝ) (y : Z → Y → ℝ) : Null x y 0 := by
  intro a j
  simp

theorem null_adjust {u : X → ℝ} {v : Y → ℝ} (h : Moment x y u v w)
    (hp : Moment x y u v q) (B : ℝ) : Null x y (adjust X B w q) := by
  intro a j
  calc
    _ = alpha X Z B / (1-alpha X Z B) * ((∑ i, w i * coeff (x i) a * hom (y i) j) -
          ∑ i, q i * coeff (x i) a * hom (y i) j) := by
      rw [← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun i _ => by unfold adjust; ring
    _ = 0 := by rw [coeff_moment h,coeff_moment hp,sub_self,mul_zero]

theorem Null.total (h : Null x y D) (a : Basis X) :
    ∑ i, D i * coeff (x i) a = 0 := by simpa [hom] using h a none

end
end Finite29.Reserve
end

/-! ## WeightsBranches -/
section
/-! Conditional splits in the two auxiliary branches. The supplementary
label does not enter the perturbation. -/
namespace Finite29.Reserve
open Finset
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    {x : Z → X → ℝ} {y : Z → Y → ℝ} {B : ℝ} {D : Z → ℝ}

def fork (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) (i : Z) : Option (Basis X) → ℝ
| none => takeX X B D i
| some a => share X ℝ - takeX X B D i * coeff (x i) a

def original (Z : Type) [Fintype Z] : Option Z → ℝ
| none => 3/4
| some _ => slot Z ℝ

def shifted (x : Z → X → ℝ) (D : Z → ℝ) (a : Basis X) : Option Z → ℝ
| none => 3/4
| some i => takeY x D a i

omit [Nonempty Z] in
theorem fork_sum (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) (i : Z) :
    ∑ j, fork x B D i j = 1 := by
  rw [Fintype.sum_option]
  simp only [fork,sum_sub_distrib,← mul_sum,share_sum,coeff_sum]
  ring

omit [Nonempty Z] in
theorem fork_avg [DecidableEq X] (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) (i : Z) :
    ∑ j, fork x B D i j • (match j with
      | none => emb (x i)
      | some a => (vertex a : Option X → ℝ)) = center X ℝ := by
  rw [Fintype.sum_option]
  simp only [fork,sub_smul,sum_sub_distrib,mul_smul,← smul_sum,coeff_vertex]
  rw [← center_vertex X,← smul_sum]
  abel

theorem original_sum (Z : Type) [Fintype Z] [Nonempty Z] : ∑ j, original Z j = 1 := by
  have hp : (Fintype.card Z:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_option]
  simp only [original,slot,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem shifted_sum (h : Null x y D) (a : Basis X) : ∑ j, shifted x D a j = 1 := by
  calc
    _ = ∑ j, original Z j := by
      simp only [Fintype.sum_option,shifted,takeY,original,sum_add_distrib,
        ← sum_div,h.total,zero_div,add_zero]
    _ = 1 := original_sum _

omit [Nonempty Z] in
theorem original_avg (y : Z → Y → ℝ) :
    ∑ j, original Z j • anchor y j = rootY Y ℝ := by
  rw [Fintype.sum_option]
  ext r
  cases r <;> simp [original,anchor,dummy,emb,rootY,← mul_sum] <;> ring

omit [Nonempty Z] in
theorem shifted_avg (h : Null x y D) (a : Basis X) :
    ∑ j, shifted x D a j • anchor y j = rootY Y ℝ := by
  rw [Fintype.sum_option]
  ext r
  cases r with
  | none => norm_num [shifted,anchor,dummy,emb,rootY]
  | some r =>
    have hz : ∑ i, D i * coeff (x i) a * y i r = 0 := h a (some r)
    simp only [shifted,anchor,dummy,emb,rootY,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,takeY,add_mul,div_mul_eq_mul_div,sum_add_distrib,← sum_div,hz,← mul_sum]
    ring

variable [DecidableEq X] [DecidableEq Z]

def spike (i : Lab X Z) (j : Lab X Z) : ℝ := if j = i then 1 else 0

def lawX (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) : Option Z → Lab X Z → ℝ
| none => ∑ a, share X ℝ • spike (.inr (.inr (a,none)))
| some i => ∑ j, fork x B D i j • spike (match j with
    | none => .inl i
    | some a => .inr (.inr (a,some i)))

def lawY (x : Z → X → ℝ) (D : Z → ℝ) (a : Basis X) : Lab X Z → ℝ :=
  ∑ j, shifted x D a j • spike (.inr (.inr (a,j)))

omit [Nonempty Z] in
theorem lawX_tree (h : Safe x B D) (y : Z → Y → ℝ) (j : Option Z) :
    Marked (pointsX x) (pointsY X y) (center X ℝ) (anchor y j) (lawX x B D j) := by
  cases j with
  | none =>
    rw [← center_vertex X,lawX]
    exact .first _ (fun _ => (share_pos X).le) (share_sum X) _ _ _
      (fun a => Marked.atom (x := pointsX x) (y := pointsY X y) (.inr (.inr (a,none))))
  | some i =>
    rw [← fork_avg x B D i,lawX]
    refine .first _ ?_ (fork_sum x B D i) _ _ _ ?_
    · rintro (_|a)
      · exact (h.small i).le
      · exact (h.rest i a).le
    · rintro (_|a)
      · exact Marked.atom (x := pointsX x) (y := pointsY X y) (.inl i)
      · exact Marked.atom (x := pointsX x) (y := pointsY X y) (.inr (.inr (a,some i)))

theorem lawY_tree (h : Safe x B D) (hn : Null x y D) (a : Basis X) :
    Marked (pointsX x) (pointsY X y) (vertex a) (rootY Y ℝ) (lawY x D a) := by
  rw [← shifted_avg hn a,lawY]
  refine .second _ ?_ (shifted_sum hn a) _ _ _ ?_
  · rintro (_|i)
    · norm_num [shifted]
    · exact (h.other a i).le
  · exact fun j => Marked.atom (x := pointsX x) (y := pointsY X y) (.inr (.inr (a,j)))

def firstLaw (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) :=
  ∑ j, original Z j • lawX x B D j

def secondLaw (x : Z → X → ℝ) (D : Z → ℝ) :=
  ∑ a, share X ℝ • lawY x D a

theorem first_tree (h : Safe x B D) (y : Z → Y → ℝ) :
    Marked (pointsX x) (pointsY X y) (center X ℝ) (rootY Y ℝ) (firstLaw x B D) := by
  rw [← original_avg y,firstLaw]
  refine .second _ ?_ (original_sum Z) _ _ _ (lawX_tree h y)
  rintro (_|i)
  · norm_num [original]
  · exact (slot_pos Z).le

theorem second_tree (h : Safe x B D) (hn : Null x y D) :
    Marked (pointsX x) (pointsY X y) (center X ℝ) (rootY Y ℝ) (secondLaw x D) := by
  rw [← center_vertex X,secondLaw]
  exact .first _ (fun _ => (share_pos X).le) (share_sum X) _ _ _ (lawY_tree h hn)

end
end Finite29.Reserve
end

/-! ## WeightsCancel -/
section
/-! Cancellation in the label law after mixing the auxiliary branches. -/
namespace Finite29.Reserve
open Finset
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    [DecidableEq X] [DecidableEq Z] {x : Z → X → ℝ} {y : Z → Y → ℝ}
    {B : ℝ} {D w : Z → ℝ}

def spread (X : Type) (q : Z → ℝ) : Lab X Z → ℝ
| .inl i => q i
| .inr _ => 0

omit [Nonempty Z] in
theorem first_expand (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) :
    firstLaw x B D =
      (3/4:ℝ) • (∑ a, share X ℝ • spike (.inr (.inr (a,none)))) +
      ∑ i, slot Z ℝ • (takeX X B D i • spike (.inl i) +
        ∑ a, (share X ℝ - takeX X B D i * coeff (x i) a) • spike (.inr (.inr (a,some i)))) := by
  rw [firstLaw,Fintype.sum_option,lawX]
  apply congrArg₂ (· + ·) rfl
  apply sum_congr rfl
  intro i _
  rw [lawX,Fintype.sum_option]
  rfl

omit [Nonempty Z] in
theorem second_expand (x : Z → X → ℝ) (D : Z → ℝ) :
    secondLaw x D = ∑ a, share X ℝ •
      ((3/4:ℝ) • spike (.inr (.inr (a,none))) +
        ∑ i, takeY x D a i • spike (.inr (.inr (a,some i)))) := by
  apply sum_congr rfl
  intro a _
  rw [lawY,Fintype.sum_option]
  rfl

set_option maxHeartbeats 1500000 in
theorem merge_laws (x : Z → X → ℝ) (B : ℝ) (D : Z → ℝ) :
    (1/2:ℝ) • firstLaw x B D + (1/2:ℝ) • secondLaw x D =
      fun z => ordinary x B z + spread X D z / 2 := by
  have hg := slot_pos Z
  have hh := share_pos X
  rw [first_expand,second_expand]
  ext z
  rcases z with i|(_|⟨a,_|i⟩) <;>
    simp [-Fintype.sum_option,ordinary,spread,spike,ite_and,mul_ite]
  all_goals
    try simp only [takeX,takeY]
    field_simp
  all_goals ring

theorem mixed_tree (hs : Safe x B D) (hn : Null x y D) :
    Marked (pointsX x) (pointsY X y) (center X ℝ) (rootY Y ℝ)
      (fun z => ordinary x B z + spread X D z / 2) := by
  have h := (first_tree hs y).left (second_tree hs hn)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [merge_laws,Convex.combo_self (by norm_num : (1/2:ℝ)+1/2=1)] at h
  exact h

theorem ordinary_tree (h : Bounds x w B) (y : Z → Y → ℝ) :
    Marked (pointsX x) (pointsY X y) (center X ℝ) (rootY Y ℝ) (ordinary x B) := by
  have ht := mixed_tree h.unchanged (null_zero x y)
  have hs : spread X (0 : Z → ℝ) = 0 := by ext (_|_); rfl; rfl
  simpa [hs] using ht

end
end Finite29.Reserve
end

/-! ## WeightsPositive -/
section
/-! Inserting the input witness and preserving the tensor of the
prescribed masses, whether or not the input has such a witness. -/
namespace Finite29.Reserve
open Finset
noncomputable section

variable {X Y Z J : Type}

theorem emb_sum [Fintype J] (w : J → ℝ) (A : J → X → ℝ) :
    emb (∑ i, w i • A i) = ∑ i, w i • emb (A i) := by
  ext (_|i) <;> simp [emb]

theorem spread_sum [Fintype J] (X : Type) (w : J → ℝ) (p : J → Z → ℝ) :
    spread X (∑ i, w i • p i) = ∑ i, w i • spread X (p i) := by
  ext (_|z) <;> simp [spread]

theorem emb_zero (X : Type) : emb (0 : X → ℝ) = 0 := by ext (_|i) <;> rfl

theorem midpoint (Y : Type) :
    (1/2:ℝ) • (0 : Option Y → ℝ) + (1/2:ℝ) • triggerY Y ℝ = rootY Y ℝ := by
  ext (_|i) <;> simp [rootY,triggerY]

variable [Fintype Z] [DecidableEq X] [DecidableEq Z]
    {x : Z → X → ℝ} {y : Z → Y → ℝ} {w q : Z → ℝ}
    {a : X → ℝ} {b : Y → ℝ}

theorem lift_tree (h : Marked x y a b q) :
    Marked (pointsX x) (pointsY X y) (emb a) (emb b) (spread X q) := by
  induction h with
  | atom z =>
    have hl : spread X (fun i => if i = z then (1:ℝ) else 0) = spike (.inl z) := by
      ext (_|i) <;> simp [spike,spread]
    rw [hl]
    exact Marked.atom (x := pointsX x) (y := pointsY X y) (.inl z)
  | first u hu hs A b p _ ih =>
    rw [emb_sum,spread_sum]
    exact .first _ hu hs _ _ _ ih
  | second u hu hs a B p _ ih =>
    rw [emb_sum,spread_sum]
    exact .second _ hu hs _ _ _ ih

def key (X Z : Type) : Lab X Z := .inr (.inl ())

omit [Fintype Z] in
theorem hard_law (X : Type) [DecidableEq X] (q : Z → ℝ) :
    (1/2:ℝ) • spread X q + (1/2:ℝ) • spike (key X Z) = hard X q := by
  ext (_|(_|i)) <;> simp [hard,key,spread,spike]
  ring

theorem key_tree (x : Z → X → ℝ) (y : Z → Y → ℝ) :
    Marked (pointsX x) (pointsY X y) 0 (triggerY Y ℝ) (spike (key X Z)) :=
  .atom (key X Z)

theorem hard_tree (h : Marked x y 0 0 q) :
    Marked (pointsX x) (pointsY X y) 0 (rootY Y ℝ) (hard X q) := by
  have t := lift_tree h
  rw [emb_zero,emb_zero] at t
  rw [← midpoint,← hard_law]
  exact t.right (key_tree _ _) (by norm_num) (by norm_num) (by norm_num)

variable [Fintype X]

omit [DecidableEq Z] in
theorem hard_spread (hw : Moment x y 0 0 w) :
    Moment (pointsX x) (pointsY X y) 0 0 (spread X w) := by
  intro i j
  rw [Fintype.sum_sum_type]
  simp only [spread,pointsX,pointsY,zero_mul,sum_const_zero,add_zero]
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  · simpa [hom] using hw none none
  · simp [hom,emb]
  · simpa [hom,emb] using hw none (some j)
  · simp [hom,emb]
  · simp [hom,emb]
  · simp [hom,emb]
  · simpa [hom,emb] using hw (some i) none
  · simp [hom,emb]
  · simpa [hom,emb] using hw (some i) (some j)

theorem hard_moment (hw : Moment x y 0 0 w) :
    Moment (pointsX x) (pointsY X y) 0 (rootY Y ℝ) (hard X w) := by
  rw [← midpoint,← hard_law]
  exact (hard_spread hw).right (key_tree x y).moment (by norm_num)

variable [Nonempty Z] {B : ℝ}

omit [Nonempty Z] in
theorem left_root (X Z : Type) [Fintype X] [Fintype Z] (B : ℝ) :
    alpha X Z B • (0 : Option X → ℝ) + (1-alpha X Z B) • center X ℝ =
      rootX X Z B := by
  ext i
  simp [rootX]

theorem moment_real (hb : Bounds x w B) (hw : Moment x y 0 0 w) :
    Moment (pointsX x) (pointsY X y) (rootX X Z B) (rootY Y ℝ) (mass x w B) := by
  have h := (hard_moment hw).left (ordinary_tree hb y).moment
    (show alpha X Z B + (1-alpha X Z B) = 1 by ring)
  rw [left_root] at h
  exact h

omit [DecidableEq X] [DecidableEq Z] in
theorem final_masses (hb : Bounds x w B) (q : Z → ℝ) :
    alpha X Z B • hard X q + (1-alpha X Z B) •
      (fun z => ordinary x B z + spread X (adjust X B w q) z / 2) = mass x w B := by
  have hn : 1-alpha X Z B ≠ 0 := by linarith [alpha_le X Z hb.two]
  ext z
  rcases z with i|(_|⟨a,j⟩)
  · have he : (1-alpha X Z B)*adjust X B w q i = alpha X Z B * (w i-q i) :=
      mul_div_cancel₀ _ hn
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mass,hard,spread]
    linarith only [he]
  · simp [mass,hard,spread]
  · simp [mass,hard,spread]

theorem yes_real (hb : Bounds x w B) (hw : Moment x y 0 0 w)
    (h : Unmarked x y 0 0) :
    Marked (pointsX x) (pointsY X y) (rootX X Z B) (rootY Y ℝ) (mass x w B) := by
  obtain ⟨q,hq⟩ := h.mark
  have hs := hb.safe (adjust_le hb hq.nonneg hq.le_one)
  have h' := (hard_tree hq).left (mixed_tree hs (null_adjust hw hq.moment B))
    (alpha_pos X Z hb.two).le (show 0 ≤ 1-alpha X Z B by linarith [alpha_le X Z hb.two])
    (by ring)
  rw [left_root,final_masses hb] at h'
  exact h'

end
end Finite29.Reserve
end

/-! ## WeightsNegative -/
section
/-! In the negative case a separately convex invariant contains all
nontrigger labels. It shares neither projection with the trigger. -/

namespace Finite29.Reserve
open Finset
noncomputable section

variable {X Y Z : Type}

def project (a : Option X → ℝ) : X → ℝ := fun i => a (some i)

def guard (S : (X → ℝ) → (Y → ℝ) → Prop)
    (u : Option X → ℝ) (v : Option Y → ℝ) : Prop :=
  (u none < 0 ∧ v none ≤ 2/3) ∨
  (u none = 0 ∧ v none = 0 ∧ S (project u) (project v))

theorem convex_right {S : (X → ℝ) → (Y → ℝ) → Prop}
    (hs : ∀ a, Convex ℝ {b | S a b}) (u : Option X → ℝ) :
    Convex ℝ {v | guard S u v} := by
  intro x hx y hy r s hr ht he
  rcases hx with ⟨hu,hx⟩ | ⟨hu,hx,hx'⟩ <;>
    rcases hy with ⟨hu',hy⟩ | ⟨hu',hy,hy'⟩
  · refine Or.inl ⟨hu,?_⟩
    change r * x none + s * y none ≤ 2 / 3
    linarith only [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy ht, he]
  · exact False.elim (hu.ne hu')
  · exact False.elim (hu'.ne hu)
  · exact Or.inr ⟨hu, by simp [hx,hy], hs _ hx' hy' hr ht he⟩

theorem convex_left {S : (X → ℝ) → (Y → ℝ) → Prop}
    (hs : ∀ b, Convex ℝ {a | S a b}) (v : Option Y → ℝ) :
    Convex ℝ {u | guard S u v} := by
  intro x hx y hy r s hr ht he
  rcases hr.eq_or_lt with hr|hr
  · rw [← hr,zero_add] at he
    simpa [← hr,he] using hy
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,add_zero] at he
    simpa [← ht,he] using hx
  rcases hx with ⟨hx,hv⟩ | ⟨hx,hv,hx'⟩ <;>
    rcases hy with ⟨hy,hv'⟩ | ⟨hy,hv',hy'⟩
  · exact Or.inl ⟨add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hr hx)
      (mul_neg_of_pos_of_neg ht hy).le,hv⟩
  · exact Or.inl ⟨by simpa [hy] using mul_neg_of_pos_of_neg hr hx,hv⟩
  · exact Or.inl ⟨by simpa [hx] using mul_neg_of_pos_of_neg ht hy,hv'⟩
  · exact Or.inr ⟨by simp [hx,hy],hv,hs _ hx' hy' hr.le ht.le he⟩

theorem isolated [DecidableEq Z] {x : Z → X → ℝ} {y : Z → Y → ℝ}
    {a : X → ℝ} {b : Y → ℝ} {p : Z → ℝ}
    (k : Z) (G : (X → ℝ) → (Y → ℝ) → Prop)
    (hz : ∀ z, z ≠ k → G (x z) (y z))
    (hy : ∀ u, Convex ℝ {v | G u v}) (hx : ∀ v, Convex ℝ {u | G u v})
    (hr : ∀ u, ¬ G u (y k)) (hl : ∀ v, ¬ G (x k) v)
    (h : Marked x y a b p) :
    (G a b ∧ p k = 0) ∨ (a = x k ∧ b = y k) := by
  induction h with
  | atom z =>
    by_cases e : z = k
    · exact Or.inr ⟨congrArg x e, congrArg y e⟩
    · exact Or.inl ⟨hz z e,ite_eq_right (Ne.symm e)⟩
  | first w hw hs A b p _ ih =>
    by_cases e : b = y k
    · subst b
      have ha : ∀ j, A j = x k :=
        fun j => ((ih j).resolve_left (fun g => hr _ g.1)).1
      right
      simp_rw [ha]
      rw [← sum_smul, hs, one_smul]
      simp
    · have hg : ∀ j, G (A j) b ∧ p j k = 0 :=
        fun j => (ih j).resolve_right (fun g => e g.2)
      exact Or.inl ⟨(hx b).sum_mem (fun j _ => hw j) hs (fun j _ => (hg j).1),
        by simp [fun j => (hg j).2]⟩
  | second w hw hs a B p _ ih =>
    by_cases e : a = x k
    · subst a
      have hb : ∀ j, B j = y k :=
        fun j => ((ih j).resolve_left (fun g => hl _ g.1)).2
      right
      simp_rw [hb]
      rw [← sum_smul, hs, one_smul]
      simp
    · have hg : ∀ j, G a (B j) ∧ p j k = 0 :=
        fun j => (ih j).resolve_right (fun g => e g.1)
      exact Or.inl ⟨(hy a).sum_mem (fun j _ => hw j) hs (fun j _ => (hg j).1),
        by simp [fun j => (hg j).2]⟩

variable [Fintype Z] [DecidableEq X]
    {x : Z → X → ℝ} {y : Z → Y → ℝ} {w : Z → ℝ} {B : ℝ}

theorem outside {S : (X → ℝ) → (Y → ℝ) → Prop}
    (hs : ∀ z, S (x z) (y z)) (z : Lab X Z) (hz : z ≠ key X Z) :
    guard S (pointsX x z) (pointsY X y z) := by
  rcases z with i|(_|⟨a,j⟩)
  · exact Or.inr ⟨rfl,rfl,hs i⟩
  · exact False.elim (hz rfl)
  · left
    constructor
    · simp only [pointsX,vertex]
      split <;> norm_num
    · cases j <;> norm_num [pointsY,anchor,dummy,emb]

theorem no_real [Fintype X] [Nonempty Z] [DecidableEq Z]
    (hb : Bounds x w B)
    (S : (X → ℝ) → (Y → ℝ) → Prop)
    (hs : ∀ z, S (x z) (y z))
    (hsy : ∀ a, Convex ℝ {b | S a b}) (hsx : ∀ b, Convex ℝ {a | S a b})
    (hn : ∀ b, ¬ S 0 b) :
    ¬ Marked (pointsX x) (pointsY X y) (rootX X Z B) (rootY Y ℝ) (mass x w B) := by
  intro h
  have hr : ∀ u, ¬ guard S u (pointsY X y (key X Z)) := by
    intro u
    norm_num [guard,pointsY,key,triggerY]
  have hl : ∀ v, ¬ guard S (pointsX x (key X Z)) v := by
    intro v
    change ¬ guard S 0 v
    rintro (⟨e,_⟩|⟨_,_,e⟩)
    · exact lt_irrefl _ e
    · exact hn _ e
  rcases isolated (key X Z) (guard S) (outside hs)
      (convex_right hsy) (convex_left hsx) hr hl h with hy|hy
  · exact (hb.positive _).ne' hy.2
  · have hh := congrFun hy.2 none
    norm_num [pointsY,key,rootY,triggerY] at hh

end
end Finite29.Reserve
end

/-! ## Weights -/
section
/-! Rational formulas for the prescribed masses and the two enlarged
point sets. The tensor equation and the tree use real weights. -/
namespace Finite29.Reserve

variable {X Y Z : Type} {B : ℚ} {x : Z → X → ℚ} {y : Z → Y → ℚ} {w : Z → ℚ}

theorem cast_pointsX [DecidableEq X] (x : Z → X → ℚ) :
    (fun z i => ((pointsX x z i : ℚ) : ℝ)) = pointsX (fun z i => (x z i : ℝ)) := by
  ext (z|(_|⟨a,j⟩)) (_|i) <;> simp [pointsX,emb,vertex,apply_ite Rat.cast]

theorem cast_pointsY [Fintype Z] (X : Type) (y : Z → Y → ℚ) :
    (fun z i => ((pointsY X y z i : ℚ) : ℝ)) = pointsY X (fun z i => (y z i : ℝ)) := by
  ext (z|(_|⟨a,(_|j)⟩)) (_|i) <;> simp [pointsY,emb,triggerY,anchor,dummy,slot]

theorem cast_rootY (Y : Type) : (fun j => (rootY Y ℚ j : ℝ)) = rootY Y ℝ := by
  ext (_|j) <;> simp [rootY]

theorem cast_rootX (X Z : Type) [Fintype X] [Fintype Z] (B : ℚ) :
    (fun i => ((rootX X Z B i : ℚ) : ℝ)) = rootX X Z (B : ℝ) := by
  ext (_|i) <;> simp [rootX,alpha,beta,major,slot,center,share]

theorem cast_mass [Fintype X] [Fintype Z] (x : Z → X → ℚ) (w : Z → ℚ) (B : ℚ) :
    (fun z => ((mass x w B z : ℚ) : ℝ)) =
      mass (fun z i => (x z i : ℝ)) (fun z => (w z : ℝ)) (B : ℝ) := by
  ext (z|(_|⟨(_|(_|i)),(_|j)⟩)) <;>
    simp [mass,alpha,beta,major,slot,share,hard,ordinary,coeff]

theorem cast_bounds (hb : 2 ≤ B) (hx : ∀ i j, |x i j| ≤ B)
    (hw : ∀ i, |w i| ≤ B) :
    Bounds (fun i j => (x i j : ℝ)) (fun i => (w i : ℝ)) (B : ℝ) :=
  ⟨by exact_mod_cast hb, fun i j => by exact_mod_cast hx i j,
    fun i => by exact_mod_cast hw i⟩

variable [Fintype X] [Fintype Z] [Nonempty Z]

theorem positive_cast (hb : 2 ≤ B) (hx : ∀ i j, |x i j| ≤ B)
    (hw : ∀ i, |w i| ≤ B) (z : Lab X Z) : 0 < ((mass x w B z : ℚ) : ℝ) := by
  have h := (cast_bounds hb hx hw).positive
  rw [← cast_mass] at h
  exact h z

theorem positive (hb : 2 ≤ B) (hx : ∀ i j, |x i j| ≤ B)
    (hw : ∀ i, |w i| ≤ B) (z : Lab X Z) : 0 < mass x w B z := by
  exact_mod_cast positive_cast hb hx hw z

variable [DecidableEq X] [DecidableEq Z]

theorem moment (hb : 2 ≤ B) (hx : ∀ i j, |x i j| ≤ B)
    (hw : ∀ i, |w i| ≤ B)
    (hm : Moment (fun i j => (x i j : ℝ)) (fun i j => (y i j : ℝ)) 0 0
      (fun i => (w i : ℝ))) :
    Moment (fun z i => ((pointsX x z i : ℚ) : ℝ)) (fun z j => ((pointsY X y z j : ℚ) : ℝ))
      (fun i => ((rootX X Z B i : ℚ) : ℝ)) (fun j => (rootY Y ℚ j : ℝ))
      (fun z => ((mass x w B z : ℚ) : ℝ)) := by
  rw [cast_pointsX,cast_pointsY,cast_rootX,cast_rootY,cast_mass]
  exact moment_real (cast_bounds hb hx hw) hm

theorem yes (hb : 2 ≤ B) (hx : ∀ i j, |x i j| ≤ B)
    (hw : ∀ i, |w i| ≤ B)
    (hm : Moment (fun i j => (x i j : ℝ)) (fun i j => (y i j : ℝ)) 0 0
      (fun i => (w i : ℝ)))
    (h : Unmarked (fun i j => (x i j : ℝ)) (fun i j => (y i j : ℝ)) 0 0) :
    Marked (fun z i => ((pointsX x z i : ℚ) : ℝ)) (fun z j => ((pointsY X y z j : ℚ) : ℝ))
      (fun i => ((rootX X Z B i : ℚ) : ℝ)) (fun j => (rootY Y ℚ j : ℝ))
      (fun z => ((mass x w B z : ℚ) : ℝ)) := by
  rw [cast_pointsX,cast_pointsY,cast_rootX,cast_rootY,cast_mass]
  exact yes_real (cast_bounds hb hx hw) hm h

theorem no (hb : 2 ≤ B) (hx : ∀ i j, |x i j| ≤ B)
    (hw : ∀ i, |w i| ≤ B)
    (S : (X → ℝ) → (Y → ℝ) → Prop)
    (hs : ∀ i, S (fun j => (x i j : ℝ)) (fun j => (y i j : ℝ)))
    (hsy : ∀ a, Convex ℝ {b | S a b}) (hsx : ∀ b, Convex ℝ {a | S a b})
    (hn : ∀ b, ¬ S 0 b) :
    ¬ Marked (fun z i => ((pointsX x z i : ℚ) : ℝ)) (fun z j => ((pointsY X y z j : ℚ) : ℝ))
      (fun i => ((rootX X Z B i : ℚ) : ℝ)) (fun j => (rootY Y ℚ j : ℝ))
      (fun z => ((mass x w B z : ℚ) : ℝ)) := by
  rw [cast_pointsX,cast_pointsY,cast_rootX,cast_rootY,cast_mass]
  exact no_real (cast_bounds hb hx hw) S hs hsy hsx hn

end Finite29.Reserve
end

/-! ## WeightsCode -/
section
/-! Primitive recursive evaluation of each rational entry. The label
and coordinate types are fixed throughout the reduction. -/
namespace Finite29.Reserve

variable {A X Z : Type} [Primcodable A] {B : A → ℚ} {x : A → Z → X → ℚ}

theorem code_pointsX [DecidableEq X] (hx : ∀ z i, HasCode fun u => x u z i)
    (z : Lab X Z) (i : Option X) : HasCode fun u => pointsX (x u) z i := by
  rcases z with z | (_ | ⟨a,j⟩)
  · cases i with
    | none => exact HasCode.const 0
    | some i => exact hx z i
  · exact HasCode.const 0
  · exact HasCode.const (vertex a i)

theorem code_major (X : Type) [Fintype X] (hb : HasCode B) :
    HasCode fun u => major X (B u) :=
  (HasCode.const _).mul hb

theorem code_beta (X : Type) [Fintype X] (hb : HasCode B) :
    HasCode fun u => beta X (B u) :=
  (HasCode.const _).div ((HasCode.const _).mul (code_major X hb))

theorem code_alpha (X Z : Type) [Fintype X] [Fintype Z] (hb : HasCode B) :
    HasCode fun u => alpha X Z (B u) :=
  ((HasCode.const _).mul (code_beta X hb)).div
    ((HasCode.const _).mul ((code_major X hb).pow 2))

theorem code_rootX (X Z : Type) [Fintype X] [Fintype Z] (hb : HasCode B)
    (i : Option X) : HasCode fun u => rootX X Z (B u) i :=
  ((HasCode.const 1).sub (code_alpha X Z hb)).mul (HasCode.const _)

theorem code_coeff [Fintype X] (hx : ∀ z i, HasCode fun u => x u z i)
    (z : Z) (a : Basis X) : HasCode fun u => coeff (x u z) a := by
  rcases a with _|(_|i)
  · exact (HasCode.const (-1)).sub
      (HasCode.sum Finset.univ (f := fun i u => x u z i) (hx z))
  · exact HasCode.const 2
  · exact hx z i

theorem code_ordinary [Fintype X] [Fintype Z] (hx : ∀ z i, HasCode fun u => x u z i)
    (hb : HasCode B) (z : Lab X Z) : HasCode fun u => ordinary (x u) (B u) z := by
  rcases z with _|(_|⟨a,(_|j)⟩)
  · exact ((HasCode.const (slot Z ℚ)).mul (code_beta X hb)).div (HasCode.const 2)
  · exact HasCode.const 0
  · exact HasCode.const (3/4 * share X ℚ)
  · exact ((HasCode.const (slot Z ℚ)).mul ((HasCode.const (2 * share X ℚ)).sub
      ((code_beta X hb).mul (code_coeff hx j a)))).div (HasCode.const 2)

theorem code_mass [Fintype X] [Fintype Z] (hx : ∀ z i, HasCode fun u => x u z i)
    (w : Z → ℚ) (hb : HasCode B) (z : Lab X Z) :
    HasCode fun u => mass (x u) w (B u) z :=
  ((code_alpha X Z hb).mul (HasCode.const (hard X w z))).add
    (((HasCode.const 1).sub (code_alpha X Z hb)).mul (code_ordinary hx hb z))

end Finite29.Reserve
end

/-! ## Pad -/
section
/-! Three isolated pairs give a signed representation of the origin.
Their values exceed all the original coordinates. -/
namespace Finite29.Pad
variable {X Y Z : Type}
abbrev Plus (Z : Type) := Z ⊕ Fin 3

def sign : Plus Z → ℚ
| .inl _ => 0
| .inr k => ![3,-3,1] k

def cap [Fintype X] [Fintype Z] (x : Z → X → ℚ) : ℚ :=
  4 + ∑ z, ∑ i, |x z i|

lemma cap_lt [Fintype X] [Fintype Z] (x : Z → X → ℚ) (z : Z) (i : X) :
    |x z i| < cap x := by
  have h : |x z i| ≤ ∑ z, ∑ j, |x z j| :=
    (Finset.single_le_sum (f := fun j => |x z j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun u => ∑ j, |x u j|) (fun _ _ => by positivity) (Finset.mem_univ z))
  unfold cap; linarith

lemma cap_ge [Fintype X] [Fintype Z] (x : Z → X → ℚ) : 4 ≤ cap x :=
  le_add_of_nonneg_right (by positivity)

def pt [Fintype X] [Fintype Z] (x : Z → X → ℚ) : Plus Z → X → ℚ
| .inl z => x z
| .inr k => fun _ => (k.val+1 : ℚ) * cap x

noncomputable def realPt [Fintype X] [Fintype Z] (x : Z → X → ℚ) (z : Plus Z) (i : X) : ℝ :=
  pt x z i

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem signed (x : Z → X → ℚ) (y : Z → Y → ℚ) :
    Moment (realPt x) (realPt y) 0 0 (fun z => (sign z : ℝ)) := by
  intro i j
  rw [Fintype.sum_sum_type,Fin.sum_univ_three]
  cases i <;> cases j <;>
    norm_num [sign,realPt,pt,hom] <;> ring

theorem yes {x : Z → X → ℚ} {y : Z → Y → ℚ} {a b}
    (h : Unmarked (fun z i => (x z i : ℝ)) (fun z j => (y z j : ℝ)) a b) :
    Unmarked (realPt x) (realPt y) a b := by
  induction h with
  | atom z => exact Unmarked.atom (x := realPt x) (y := realPt y) (.inl z)
  | first w hw hs _ _ _ ih => exact Unmarked.first w hw hs _ _ ih
  | second w hw hs _ _ _ ih => exact Unmarked.second w hw hs _ _ ih

theorem codes {α : Type} [Primcodable α] {x : α → Z → X → ℚ}
    (hx : ∀ z i, HasCode fun p => x p z i) :
    HasCode (fun p => cap (x p)) ∧ ∀ z i, HasCode (fun p => pt (x p) z i) := by
  have hc : HasCode fun p => cap (x p) := by
    unfold cap
    exact (HasCode.const 4).add (HasCode.sum _ fun z => HasCode.sum _ fun i => (hx z i).abs)
  refine ⟨hc,fun z i => ?_⟩
  cases z with
  | inl z => exact hx z i
  | inr k => exact (HasCode.const _).mul hc

def low (x : Z → X → ℚ) (a : X → ℝ) := ∀ i, a i < (cap x : ℝ)
lemma lowMix {x : Z → X → ℚ} {a b : X → ℝ} (ha : low x a) (hb : low x b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) : low x (s • a + t • b) := by
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (ha i).le hs
  have h2 := mul_le_mul_of_nonneg_left (hb i).le ht
  have h3 := congrArg (fun v : ℝ => v * (cap x : ℝ)) hst
  rcases hs.eq_or_lt with h|h
  · subst s; rw [zero_add] at hst; subst t; simpa using hb i
  · nlinarith [mul_lt_mul_of_pos_left (ha i) h]

lemma high {x : Z → X → ℚ} (k : Fin 3) (i : X) :
    0 < (cap x : ℝ) ∧ (cap x : ℝ) ≤ realPt x (.inr k) i := by
  have hp : 0 < cap x := lt_of_lt_of_le (by norm_num) (cap_ge x)
  have hk : cap x ≤ ((k.val : ℚ) + 1) * cap x := by nlinarith [(show 0 ≤ (k.val:ℚ) by positivity)]
  exact ⟨by exact_mod_cast hp,by simp only [realPt,pt]; exact_mod_cast hk⟩

lemma disjoint [Nonempty X] {x : Z → X → ℚ} {a : X → ℝ} (h : low x a)
    (k : Fin 3) : a ≠ realPt x (.inr k) := by
  obtain ⟨i⟩ := ‹Nonempty X›
  rintro rfl
  exact (h i).not_ge (high _ _).2

lemma unique [Nonempty X] {x : Z → X → ℚ} {k l : Fin 3}
    (h : realPt x (.inr k) = realPt x (.inr l)) : k = l := by
  obtain ⟨i⟩ := ‹Nonempty X›
  have e := congrFun h i
  simp [realPt,pt] at e
  exact Fin.ext (e.resolve_right (ne_of_gt (lt_of_lt_of_le (by norm_num) (cap_ge x))))

theorem no [Nonempty X] [Nonempty Y] {x : Z → X → ℚ} {y : Z → Y → ℚ}
    (B : (X → ℝ) → (Y → ℝ) → Prop)
    (hb : ∀ z, B (fun i => (x z i : ℝ)) (fun j => (y z j : ℝ)))
    (hr : ∀ a, Convex ℝ {b | B a b}) (hc : ∀ b, Convex ℝ {a | B a b})
    (hn : ∀ b, ¬B 0 b) :
    ∃ R : (X → ℝ) → (Y → ℝ) → Prop,
      (∀ z, R (realPt x z) (realPt y z)) ∧ (∀ a, Convex ℝ {b | R a b}) ∧
      (∀ b, Convex ℝ {a | R a b}) ∧ ∀ b, ¬R 0 b := by
  refine ⟨fun a b => (B a b ∧ low x a ∧ low y b) ∨
    ∃ k : Fin 3, a = realPt x (.inr k) ∧ b = realPt y (.inr k), ?_,?_,?_,?_⟩
  · rintro (z|k)
    · exact Or.inl ⟨hb z,fun i => by simp only [realPt,pt]; exact_mod_cast (le_abs_self _).trans_lt (cap_lt x z i),
        fun j => by simp only [realPt,pt]; exact_mod_cast (le_abs_self _).trans_lt (cap_lt y z j)⟩
    · exact Or.inr ⟨k,rfl,rfl⟩
  · intro a b hb' c hc' s t hs ht hst
    rcases hb' with ⟨h1,h2,h3⟩|⟨k,h1,h2⟩ <;> rcases hc' with ⟨g1,g2,g3⟩|⟨l,g1,g2⟩
    · exact Or.inl ⟨hr a h1 g1 hs ht hst,h2,lowMix h3 g3 hs ht hst⟩
    · exact (disjoint h2 l g1).elim
    · exact (disjoint g2 k h1).elim
    · have e := unique (h1.symm.trans g1)
      subst l; subst b; subst c
      exact Or.inr ⟨k,h1,by rw [← add_smul,hst,one_smul]⟩
  · intro b a ha c hc' s t hs ht hst
    rcases ha with ⟨h1,h2,h3⟩|⟨k,h1,h2⟩ <;> rcases hc' with ⟨g1,g2,g3⟩|⟨l,g1,g2⟩
    · exact Or.inl ⟨hc b h1 g1 hs ht hst,lowMix h2 g2 hs ht hst,h3⟩
    · exact (disjoint h3 l g2).elim
    · exact (disjoint g3 k h2).elim
    · have e := unique (h2.symm.trans g2)
      subst l; subst a; subst c
      exact Or.inr ⟨k,by rw [← add_smul,hst,one_smul],h2⟩
  · rintro b (⟨h,_,_⟩|⟨k,h,_⟩)
    · exact hn b h
    · obtain ⟨i⟩ := ‹Nonempty X›
      have hp := high (x := x) k i
      exact (hp.1.trans_le hp.2).ne (congrFun h i)
end Finite29.Pad
end

/-! ## Protocol -/
section
/-! Transcript flows. Each path carries a product of local likelihoods.
The two leaf equations are the privacy requirements for the two transcript
marginals. Edge weights are scalar factors, which can be absorbed by the
party speaking on that edge. -/
namespace Finite29

variable {I J Z X Y : Type} [DecidableEq Z]

inductive Tree (T : I → J → Z → ℝ) :
    (I → ℝ) → (J → ℝ) → (I → J → Z → ℝ) → Prop
| leaf (z : Z) (f : I → ℝ) (g : J → ℝ) (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j)
    (A : I → ℝ) (B : J → ℝ)
    (ha : ∀ i j, f i * g j = A i * T i j z)
    (hb : ∀ i j, f i * g j = B j * T i j z) :
    Tree T f g (fun i j k => if k = z then f i * g j else 0)
| first {L : Type} [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (f : L → I → ℝ) (g : J → ℝ) (H : L → I → J → Z → ℝ)
    (h : ∀ l, Tree T (f l) g (H l)) : Tree T (∑ l, w l • f l) g (∑ l, w l • H l)
| second {L : Type} [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (f : I → ℝ) (g : L → J → ℝ) (H : L → I → J → Z → ℝ)
    (h : ∀ l, Tree T f (g l) (H l)) : Tree T f (∑ l, w l • g l) (∑ l, w l • H l)

def Private (T : I → J → Z → ℝ) : Prop := Tree T 1 1 T

namespace Protocol
variable {L : Type} [Fintype L] {w : L → ℝ}
lemma some_pos (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1) : ∃ l, 0 < w l := by
  by_contra! h
  have ht : ∑ l, w l = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
  linarith

lemma mix_pos (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    {f : L → I → ℝ} (hf : ∀ l i, 0 < f l i) (i : I) :
    0 < (∑ l, w l • f l) i := by
  obtain ⟨l,hl⟩ := some_pos hw hs
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hw k) (hf k i).le)
    ⟨l,Finset.mem_univ l,mul_pos hl (hf l i)⟩

theorem positive {T : I → J → Z → ℝ} {f g H} (h : Tree T f g H) :
    (∀ i, 0 < f i) ∧ (∀ j, 0 < g j) := by
  induction h with
  | leaf _ _ _ hf hg => exact ⟨hf,hg⟩
  | first w hw hs a b H _ ih =>
    obtain ⟨l,_⟩ := some_pos hw hs
    exact ⟨mix_pos hw hs fun k => (ih k).1,(ih l).2⟩
  | second w hw hs a b H _ ih =>
    obtain ⟨l,_⟩ := some_pos hw hs
    exact ⟨(ih l).1,mix_pos hw hs fun k => (ih k).2⟩

noncomputable def prob (w : L → ℝ) (f : L → I → ℝ) (i : I) (l : L) : ℝ :=
  w l * f l i / (∑ k, w k • f k) i

theorem stochastic (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    {f : L → I → ℝ} (hf : ∀ l i, 0 < f l i) (i : I) :
    (∀ l, 0 ≤ prob w f i l) ∧ (∑ l, prob w f i l = 1) ∧
    ∀ l, (∑ k, w k • f k) i * prob w f i l = w l * f l i := by
  have hp := mix_pos hw hs hf i
  unfold prob
  refine ⟨fun l => div_nonneg (mul_nonneg (hw l) (hf l i).le) hp.le, ?_, fun l => ?_⟩
  · rw [← Finset.sum_div,div_eq_iff hp.ne',one_mul]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · field_simp

theorem normalize {T : I → J → Z → ℝ} [Fintype Z] {f g H} (h : Tree T f g H)
    (i : I) (j : J) : ∑ z, H i j z = f i * g j := by
  induction h with
  | leaf => simp
  | first w hw hs a b H _ ih =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm,Finset.sum_mul]
    simp only [← Finset.mul_sum,ih,mul_assoc]
  | second w hw hs a b H _ ih =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm,Finset.mul_sum]
    simp only [← Finset.mul_sum,ih]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

def enc {K : Type} [Field K] (e : K) (o a : X → K) : Option X → K
| none => 1
| some i => 1 + e * (a i - o i)

def law {K : Type} [Field K] (F : Z → I → K) (G : Z → J → K) (p : Z → K)
    (i : I) (j : J) (z : Z) : K := p z * (F z i * G z j)

noncomputable def dec (e : ℝ) (o : X → ℝ) (f : Option X → ℝ) (i : X) :=
  o i + (f (some i) / f none - 1) / e

lemma enc_mix (hs : ∑ l, w l = 1) (e : ℝ) (o : X → ℝ) (a : L → X → ℝ) :
    enc e o (∑ l, w l • a l) = ∑ l, w l • enc e o (a l) := by
  funext i
  cases i with
  | none => simpa [Finset.sum_apply,enc] using hs.symm
  | some i =>
    simp only [enc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_add,mul_one,mul_left_comm (w _) e,mul_sub]
    rw [Finset.sum_add_distrib,hs,Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum,← Finset.sum_mul,hs]
    ring

omit [DecidableEq Z] in
lemma law_mix (F : Z → I → ℝ) (G : Z → J → ℝ) (p : L → Z → ℝ) :
    law F G (∑ l, w l • p l) = ∑ l, w l • law F G (p l) := by
  funext i j z
  simp only [law,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem construct {x : Z → X → ℝ} {y : Z → Y → ℝ} {a b p} {e d : ℝ}
    {o : X → ℝ} {u : Y → ℝ} (r : Z → ℝ) (hr : ∀ z, 0 < r z)
    (hx : ∀ z i, 0 < enc e o (x z) i) (hy : ∀ z j, 0 < enc d u (y z) j)
    (h : Marked x y a b p) :
    Tree (law (enc e o ∘ x) (enc d u ∘ y) r) (enc e o a) (enc d u b)
      (law (enc e o ∘ x) (enc d u ∘ y) p) := by
  induction h with
  | atom z =>
    convert Tree.leaf (T := law (enc e o ∘ x) (enc d u ∘ y) r) z _ _ (hx z) (hy z)
      (fun _ => (r z)⁻¹) (fun _ => (r z)⁻¹)
      (fun i j => by simp [law,← mul_assoc,(hr z).ne'])
      (fun i j => by simp [law,← mul_assoc,(hr z).ne']) using 1
    funext i j k
    by_cases hk : k = z <;> simp [law,hk]
  | first w hw hs a b p _ ih =>
    rw [enc_mix hs,law_mix]
    exact Tree.first w hw hs _ _ _ ih
  | second w hw hs a b p _ ih =>
    rw [enc_mix hs,law_mix]
    exact Tree.second w hw hs _ _ _ ih

end Protocol
end Finite29
end

/-! ## Converse -/
section
namespace Finite29.Protocol
variable {L X Y Z : Type} [Fintype L] {w : L → ℝ}

noncomputable def normW (w : L → ℝ) (f : L → Option X → ℝ) :=
  prob w f none

lemma dec_mix {f : L → Option X → ℝ} (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (hf : ∀ l i, 0 < f l i) {e : ℝ} (_he : 0 < e) (o : X → ℝ) :
    dec e o (∑ l, w l • f l) = ∑ l, normW w f l • dec e o (f l) := by
  have ht : ∑ l, normW w f l = 1 := (stochastic hw hs hf none).2.1
  have hp := mix_pos hw hs hf none
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,dec]
  have sum : (∑ x, w x * f x (some i)) / (∑ x, w x * f x none) =
      ∑ x, normW w f x * (f x (some i) / f x none) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [normW,prob,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    have hk := hf k none
    field_simp
  rw [sum]
  simp_rw [mul_add,mul_div_assoc',mul_sub,mul_one]
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,ht]
  ring_nf

noncomputable def freq (H : Option X → Option Y → Z → ℝ)
    (f : Option X → ℝ) (g : Option Y → ℝ) (z : Z) :=
  H none none z / (f none * g none)

lemma freq_mix {f : L → Option X → ℝ} (hf : ∀ l i, 0 < f l i) (g : Option Y → ℝ)
    (H : L → Option X → Option Y → Z → ℝ) :
    freq (∑ l, w l • H l) (∑ l, w l • f l) g =
      ∑ l, normW w f l • freq (H l) (f l) g := by
  funext z
  simp only [freq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normW,prob]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hf k none
  rw [div_mul_div_comm]
  field_simp

lemma freq_mix' {g : L → Option Y → ℝ} (hg : ∀ l j, 0 < g l j) (f : Option X → ℝ)
    (H : L → Option X → Option Y → Z → ℝ) :
    freq (∑ l, w l • H l) f (∑ l, w l • g l) =
      ∑ l, normW w g l • freq (H l) f (g l) := by
  funext z
  simp only [freq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normW,prob]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hg k none
  rw [div_mul_div_comm]
  field_simp

lemma dec_ratio {e : ℝ} (he : 0 < e) {o a : X → ℝ} {f : Option X → ℝ} {g : ℝ}
    (hf : 0 < f none) (hg : 0 < g) (h : ∀ i, f i * g = f none * g * enc e o a i) :
    dec e o f = a := by
  funext i
  have ha : f (some i) / f none = 1 + e * (a i - o i) := by
    rw [div_eq_iff hf.ne']
    apply mul_right_cancel₀ hg.ne'
    rw [h,enc]
    ring
  unfold dec
  rw [ha]
  field_simp
  ring

variable [DecidableEq Z]
theorem extract {x : Z → X → ℝ} {y : Z → Y → ℝ} {e d : ℝ} (he : 0 < e) (hd : 0 < d)
    {o : X → ℝ} {u : Y → ℝ} {r : Z → ℝ} {f g H}
    (h : Tree (law (enc e o ∘ x) (enc d u ∘ y) r) f g H) :
    Marked x y (dec e o f) (dec d u g) (freq H f g) := by
  induction h with
  | leaf z f g hf hg A B ha hb =>
    have h1 : dec e o f = x z := by
      apply dec_ratio he (hf none) (hg none)
      intro i
      rw [hb i none,hb none none]
      simp [law,enc,mul_assoc]
    have h2 : dec d u g = y z := by
      apply dec_ratio hd (hg none) (hf none)
      intro j
      rw [mul_comm (g j),mul_comm (g none),ha none j,ha none none]
      simp [law,enc,mul_assoc]
    rw [h1,h2]
    convert Marked.atom (x := x) (y := y) z using 1
    funext k
    have hf' := hf none
    have hg' := hg none
    by_cases h : k = z <;> simp [freq,h,hf'.ne',hg'.ne']
  | first w hw hs f g H h ih =>
    have hf := fun l => (positive (h l)).1
    obtain ⟨h1,h2,_⟩ := stochastic hw hs hf none
    rw [dec_mix hw hs hf he,freq_mix hf]
    exact Marked.first _ h1 h2 _ _ _ ih
  | second w hw hs f g H h ih =>
    have hg := fun l => (positive (h l)).2
    obtain ⟨h1,h2,_⟩ := stochastic hw hs hg none
    rw [dec_mix hw hs hg hd,freq_mix' hg]
    exact Marked.second _ h1 h2 _ _ _ ih

theorem iff_marked {x : Z → X → ℝ} {y : Z → Y → ℝ} {e d : ℝ} (he : 0 < e) (hd : 0 < d)
    {o : X → ℝ} {u : Y → ℝ} {p : Z → ℝ} (hp : ∀ z, 0 < p z)
    (hx : ∀ z i, 0 < enc e o (x z) i) (hy : ∀ z j, 0 < enc d u (y z) j) :
    Private (law (enc e o ∘ x) (enc d u ∘ y) p) ↔ Marked x y o u p := by
  constructor
  · intro h
    have hh := extract he hd (show Tree _ 1 1 _ from h)
    convert hh using 1
    · funext i; simp [dec]
    · funext j; simp [dec]
    · funext z; simp [freq,law,enc]
  · intro h
    have h1 : enc e o o = 1 := by funext i; cases i <;> simp [enc]
    have h2 : enc d u u = 1 := by funext i; cases i <;> simp [enc]
    unfold Private
    simpa only [h1,h2] using construct p hp hx hy h

end Finite29.Protocol
end

/-! ## Table -/
section
namespace Finite29.Protocol

/-! A rectangular probability table from the prescribed mixed moment.
The input none is a reference input, on which every likelihood is 1. -/
variable {X Y Z : Type} [Fintype Z]

lemma enc_eq (e : ℝ) (o v : X → ℝ) (i : Option X) :
    enc e o v i = 1 + e * (hom v i - hom o i) := by
  cases i <;> simp [enc,hom]

lemma rowSum {x : Z → X → ℝ} {y : Z → Y → ℝ} {o u p} (h : Moment x y o u p)
    (e d : ℝ) (i : Option X) (j : Option Y) :
    ∑ z, law (enc e o ∘ x) (enc d u ∘ y) p i j z = 1 := by
  have hx : ∑ z, p z * hom (x z) i = hom o i := by simpa [hom] using h i none
  have hy : ∑ z, p z * hom (y z) j = hom u j := by simpa [hom] using h none j
  have eq : ∀ z, law (enc e o ∘ x) (enc d u ∘ y) p i j z =
      (1 - e * hom o i) * (1 - d * hom u j) * p z +
      e * (1 - d * hom u j) * (p z * hom (x z) i) +
      d * (1 - e * hom o i) * (p z * hom (y z) j) +
      e * d * (p z * (hom (x z) i * hom (y z) j)) := by
    intro z
    simp only [law,Function.comp_apply,enc_eq]
    ring
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,h.total,hx,hy,h i j]
  ring

variable [Fintype X] [Fintype Y]
def shrink (x : Z → X → ℚ) (o : X → ℚ) := (Pad.cap (fun z i => x z i - o i))⁻¹

noncomputable def up {I : Type} (x : I → ℚ) (i : I) := (x i : ℝ)
noncomputable def liftPts (x : Z → X → ℚ) : Z → X → ℝ := fun z => up (x z)

def table (x : Z → X → ℚ) (y : Z → Y → ℚ) (o : X → ℚ) (u : Y → ℚ) (p : Z → ℚ) :=
  law (enc (shrink x o) o ∘ x) (enc (shrink y u) u ∘ y) p

omit [Fintype X] in
lemma castEnc (e : ℚ) (o v : X → ℚ) (i : Option X) :
    ((enc e o v i : ℚ) : ℝ) = enc (e : ℝ) (up o) (up v) i := by
  cases i <;> simp [enc,up]

lemma shrink_pos (x : Z → X → ℚ) (o : X → ℚ) : 0 < (shrink x o : ℝ) := by
  unfold shrink
  exact_mod_cast inv_pos.mpr (lt_of_lt_of_le (by norm_num) (Pad.cap_ge _))

lemma enc_pos (x : Z → X → ℚ) (o : X → ℚ) (z : Z) (i : Option X) :
    0 < enc (shrink x o : ℝ) (up o) (liftPts x z) i := by
  rw [liftPts,← castEnc]
  suffices h : 0 < enc (shrink x o) o (x z) i by exact_mod_cast h
  cases i with
  | none => simp [enc]
  | some i =>
    let B := Pad.cap (fun z i => x z i - o i)
    have h : |x z i-o i| < B := Pad.cap_lt (fun z i => x z i-o i) z i
    have hl := (abs_lt.mp h).1
    have hp : 0 < B := lt_of_le_of_lt (abs_nonneg _) h
    change 0 < 1 + B⁻¹ * (x z i-o i)
    field_simp
    linarith

noncomputable def castTable {I J : Type} (T : I → J → Z → ℚ) (i : I) (j : J) (z : Z) :=
  (T i j z : ℝ)

theorem cast_eq (x : Z → X → ℚ) (y : Z → Y → ℚ) (o : X → ℚ) (u : Y → ℚ) (p : Z → ℚ) :
    castTable (table x y o u p) =
      law (enc (shrink x o : ℝ) (up o) ∘ liftPts x)
        (enc (shrink y u : ℝ) (up u) ∘ liftPts y) (up p) := by
  funext i j z
  simp only [castTable,table,law,Function.comp_apply,Rat.cast_mul,castEnc,liftPts,up]

def Valid {I J : Type} (T : I → J → Z → ℚ) :=
  (∀ i j z, 0 < T i j z) ∧ (∀ i j, ∑ z, T i j z = 1) ∧
  (∀ i i' j j' z, T i j z * T i' j' z = T i j' z * T i' j z)

theorem valid {x : Z → X → ℚ} {y : Z → Y → ℚ} {o u p}
    (h : Moment (liftPts x) (liftPts y) (up o) (up u) (up p)) (hp : ∀ z, 0 < up p z) :
    Valid (table x y o u p) := by
  refine ⟨?_,?_,?_⟩
  · intro i j z
    suffices h : 0 < castTable (table x y o u p) i j z by
      unfold castTable at h; exact_mod_cast h
    rw [cast_eq]
    exact mul_pos (hp z) (mul_pos (enc_pos _ _ z i) (enc_pos _ _ z j))
  · intro i j
    suffices h : ∑ z, castTable (table x y o u p) i j z = 1 by
      unfold castTable at h; exact_mod_cast h
    rw [cast_eq]
    exact rowSum h _ _ i j
  · intro i i' j j' z
    unfold table law
    ring

theorem equivalence [DecidableEq Z] (x : Z → X → ℚ) (y : Z → Y → ℚ) (o : X → ℚ)
    (u : Y → ℚ) (p : Z → ℚ) (hp : ∀ z, 0 < up p z) :
    Private (castTable (table x y o u p)) ↔
      Marked (liftPts x) (liftPts y) (up o) (up u) (up p) := by
  rw [cast_eq]
  exact iff_marked (shrink_pos x o) (shrink_pos y u) hp (enc_pos x o) (enc_pos y u)

variable {α : Type} [Primcodable α]
omit [Fintype X] in
lemma enc_code {e : α → ℚ} {o v : α → X → ℚ}
    (he : HasCode e) (ho : ∀ i, HasCode fun p => o p i) (hv : ∀ i, HasCode fun p => v p i)
    (i : Option X) : HasCode fun p => enc (e p) (o p) (v p) i := by
  cases i with
  | none => exact HasCode.const _
  | some i => exact (HasCode.const 1).add (he.mul ((hv i).sub (ho i)))

lemma shrink_code {x : α → Z → X → ℚ} {o : α → X → ℚ}
    (hx : ∀ z i, HasCode fun p => x p z i) (ho : ∀ i, HasCode fun p => o p i) :
    HasCode fun p => shrink (x p) (o p) :=
  (Pad.codes (x := fun p z i => x p z i - o p i) fun z i => (hx z i).sub (ho i)).1.inv

theorem table_code {x : α → Z → X → ℚ} {y : α → Z → Y → ℚ}
    {o : α → X → ℚ} {u : α → Y → ℚ} {p : α → Z → ℚ}
    (hx : ∀ z i, HasCode fun t => x t z i) (hy : ∀ z j, HasCode fun t => y t z j)
    (ho : ∀ i, HasCode fun t => o t i) (hu : ∀ j, HasCode fun t => u t j)
    (hp : ∀ z, HasCode fun t => p t z) (i j z) :
    HasCode fun t => table (x t) (y t) (o t) (u t) (p t) i j z :=
  (hp z).mul ((enc_code (v := fun t => x t z) (shrink_code hx ho) ho (hx z) i).mul
    (enc_code (v := fun t => y t z) (shrink_code hy hu) hu (hy z) j))

end Finite29.Protocol
end

/-! ## Reduction -/
section
/-! The complete, fixed-size table and the reduction on finite strings. -/
namespace Finite29.Reduction

open _root_.Finite29.Graph
open Protocol

abbrev Old := Pad.Plus Lab
abbrev Out := Reserve.Lab X Old
abbrev Row := Option (Option X)
abbrev Col := Option (Option Y)

theorem sizes : Fintype.card Row = 68 ∧ Fintype.card Col = 13 ∧ Fintype.card Out = 15180 := by
  have hv : Fintype.card Old = 219 := by
    rw [show Fintype.card Old = Fintype.card Lab + Fintype.card (Fin 3) from Fintype.card_sum,
      cardLab,Fintype.card_fin]
  have hb : Fintype.card (Reserve.Basis X) = 68 := by
    simp only [Reserve.Basis,Fintype.card_option,cardX]
  change Fintype.card (Option (Option X)) = _ ∧ Fintype.card (Option (Option Y)) = _ ∧
    Fintype.card (Old ⊕ Unit ⊕ (Reserve.Basis X × Option Old)) = _
  simp only [Fintype.card_sum,Fintype.card_prod,hb,hv,Fintype.card_option,
    cardY,Fintype.card_unit]
  norm_num

noncomputable section
local instance : DecidableEq Old := Classical.typeDecidableEq _
def labEq (A Z : Type) [DecidableEq A] [DecidableEq Z] : DecidableEq (Reserve.Lab A Z) := inferInstance
instance outDec : DecidableEq Out := labEq X Old
def xx (P : Tiles) := Pad.pt (x P)
def yy := Pad.pt y
def bound (P : Tiles) := Pad.cap (xx P)
def dist (P : Tiles) := Reserve.mass (xx P) Pad.sign (bound P)
def payload (P : Tiles) : Row → Col → Out → ℚ :=
  table (Reserve.pointsX (xx P)) (Reserve.pointsY X yy)
    (Reserve.rootX X Old (bound P)) (Reserve.rootY Y ℚ) (dist P)

lemma lower (P : Tiles) : 2 ≤ bound P := le_trans (by norm_num) (Pad.cap_ge (xx P))
lemma rangeX (P : Tiles) (z : Old) (j : X) : |xx P z j| ≤ bound P :=
  (Pad.cap_lt _ _ _).le
lemma rangeW (P : Tiles) (z : Old) : |Pad.sign z| ≤ bound P := by
  apply le_trans _ (Pad.cap_ge _)
  rcases z with z|k
  · norm_num [Pad.sign]
  · fin_cases k <;> norm_num [Pad.sign]

lemma strict (P : Tiles) (z : Out) : 0 < up (dist P) z :=
  Reserve.positive_cast (lower P) (rangeX P) (rangeW P) z

theorem valid (P : Tiles) : Valid (payload P) :=
  Protocol.valid (Reserve.moment (x := xx P) (y := yy) (lower P) (rangeX P) (rangeW P)
    (Pad.signed (x P) y)) (strict P)

set_option maxHeartbeats 1200000 in
theorem iff_private (P : Tiles) : Solvable P ↔ Private (castTable (payload P)) := by
  unfold payload
  rw [equivalence _ _ _ _ _ (strict P)]
  constructor
  · intro h
    exact Reserve.yes (x := xx P) (y := yy) (lower P) (rangeX P) (rangeW P)
      (Pad.signed (x P) y) (Pad.yes (Graph.yes P h))
  · intro h
    by_contra hn
    obtain ⟨B,hb,hr,hc,he⟩ := Graph.no P hn
    obtain ⟨S,hs,hr',hc',he'⟩ := Pad.no (x:=x P) (y:=y) B hb hr hc he
    exact Reserve.no (x := xx P) (y := yy) (lower P) (rangeX P) (rangeW P) S hs hr' hc' he' h

set_option maxHeartbeats 1200000 in
theorem effective (i : Row) (j : Col) (z : Out) : HasCode fun P => payload P i j z := by
  have hx : ∀ z i, HasCode fun P => xx P z i := (Pad.codes (x:=x) Graph.x_code).2
  have hb : HasCode bound := (Pad.codes (x:=xx) hx).1
  exact table_code (x := fun P => Reserve.pointsX (xx P)) (y := fun _ => Reserve.pointsY X yy)
    (o := fun P => Reserve.rootX X Old (bound P)) (u := fun _ => Reserve.rootY Y ℚ) (p := dist)
    (Reserve.code_pointsX (x:=xx) hx) (fun _ _ => HasCode.const _)
    (Reserve.code_rootX X Old hb) (fun _ => HasCode.const _)
    (Reserve.code_mass (x:=xx) hx Pad.sign hb) i j z

abbrev Entry := Row × Col × Out
abbrev Tape := List.Vector RatCode (Fintype.card Entry)

def unpack (c : Tape) (i : Row) (j : Col) (z : Out) :=
  readQ (c.get (Fintype.equivFin Entry (i,j,z)))

theorem encode :
    ∃ f : Tiles → Tape, Primrec f ∧ ∀ P, unpack (f P) = payload P := by
  let e := Fintype.equivFin Entry
  have hc : ∀ a : Fin (Fintype.card Entry),
      HasCode fun P => payload P (e.symm a).1 (e.symm a).2.1 (e.symm a).2.2 :=
    fun _ => effective _ _ _
  unfold HasCode at hc
  choose f hf hu using hc
  refine ⟨_,Primrec.vector_ofFn hf,fun P => ?_⟩
  funext i j z
  unfold unpack
  rw [List.Vector.get_ofFn]
  change readQ (f (e (i,j,z)) P) = _
  rw [hu,e.symm_apply_apply]

def Solves (D : Tape → Prop) : Prop :=
  ∀ c, Valid (unpack c) → (D c ↔ Private (castTable (unpack c)))

theorem undecidable (hpcp : ¬ ComputablePred Solvable) :
    ¬ ∃ D : Tape → Prop, ComputablePred D ∧ Solves D := by
  rintro ⟨D,hd,hs⟩
  obtain ⟨f,hf,he⟩ := encode
  apply hpcp
  apply ComputablePred.computable_of_manyOneReducible _ hd
  refine ⟨f,hf.to_comp,fun P => ?_⟩
  have hv : Valid (unpack (f P)) := by rw [he]; exact valid P
  rw [hs _ hv,he,iff_private]

end
end Finite29.Reduction
end

/-! ## ViewsBase -/
section
/-! Local message kernels with finite branching. A complete public transcript
is a path to a leaf, including its output. Zero transition probabilities are
permitted, including entire subtrees that never run. -/
namespace Finite29.Views
noncomputable section

inductive Kernel (I J Z : Type) : Type 1
  | leaf (z : Z)
  | first {L : Type} [Fintype L] (p : I → L → ℝ) (h : ∀ i l, 0 ≤ p i l)
      (s : ∀ i, ∑ l, p i l = 1) (K : L → Kernel I J Z)
  | second {L : Type} [Fintype L] (p : J → L → ℝ) (h : ∀ j l, 0 ≤ p j l)
      (s : ∀ j, ∑ l, p j l = 1) (K : L → Kernel I J Z)

structure Paths (I J Z : Type) where
  End : Type
  [finite : Fintype End]
  label : End → Z
  A : I → End → ℝ
  B : J → End → ℝ

attribute [instance] Paths.finite

variable {I J Z L : Type} [Fintype L]

namespace Kernel

def paths : Kernel I J Z → Paths I J Z
  | .leaf z => ⟨Unit,fun _ => z,fun _ _ => 1,fun _ _ => 1⟩
  | @Kernel.first _ _ _ M inst p _ _ K =>
    letI := inst
    ⟨Σ l : M, (K l).paths.End,
     fun t => (K t.1).paths.label t.2,
     fun i t => p i t.1 * (K t.1).paths.A i t.2,fun j t => (K t.1).paths.B j t.2⟩
  | @Kernel.second _ _ _ M inst p _ _ K =>
    letI := inst
    ⟨Σ l : M, (K l).paths.End,
     fun t => (K t.1).paths.label t.2,
     fun i t => (K t.1).paths.A i t.2,fun j t => p j t.1 * (K t.1).paths.B j t.2⟩

abbrev End (K : Kernel I J Z) := K.paths.End
abbrev label (K : Kernel I J Z) := K.paths.label
abbrev A (K : Kernel I J Z) := K.paths.A
abbrev B (K : Kernel I J Z) := K.paths.B

def prob (K : Kernel I J Z) (i : I) (j : J) (t : K.End) := K.A i t * K.B j t

lemma factors (K : Kernel I J Z) (i : I) (j : J) (t : K.End) :
    0 ≤ K.A i t ∧ 0 ≤ K.B j t := by
  induction K with
  | leaf => exact ⟨zero_le_one,zero_le_one⟩
  | first p h s K ih =>
    rcases t with ⟨l,t⟩
    exact ⟨mul_nonneg (h i l) (ih l t).1,(ih l t).2⟩
  | second p h s K ih =>
    rcases t with ⟨l,t⟩
    exact ⟨(ih l t).1,mul_nonneg (h j l) (ih l t).2⟩

lemma nonneg (K : Kernel I J Z) (i : I) (j : J) (t : K.End) :
    0 ≤ K.prob i j t := mul_nonneg (K.factors i j t).1 (K.factors i j t).2

lemma prob_first (p : I → L → ℝ) (h s) (K : L → Kernel I J Z) (i : I) (j : J)
    (l : L) (t : (K l).End) :
    (first p h s K).prob i j ⟨l,t⟩ = p i l * (K l).prob i j t :=
  mul_assoc _ _ _

lemma prob_second (p : J → L → ℝ) (h s) (K : L → Kernel I J Z) (i : I) (j : J)
    (l : L) (t : (K l).End) :
    (second p h s K).prob i j ⟨l,t⟩ = p j l * (K l).prob i j t :=
  mul_left_comm _ _ _

lemma sum_first (p : I → L → ℝ) (h s) (K : L → Kernel I J Z)
    (F : (first p h s K).End → ℝ) :
    ∑ t, F t = ∑ l, ∑ t : (K l).End, F ⟨l,t⟩ :=
  Fintype.sum_sigma (fun t : Σ l, (K l).End => F t)

lemma sum_second (p : J → L → ℝ) (h s) (K : L → Kernel I J Z)
    (F : (second p h s K).End → ℝ) :
    ∑ t, F t = ∑ l, ∑ t : (K l).End, F ⟨l,t⟩ :=
  Fintype.sum_sigma (fun t : Σ l, (K l).End => F t)

theorem total (K : Kernel I J Z) (i : I) (j : J) : ∑ t, K.prob i j t = 1 := by
  induction K with
  | leaf z => change ∑ _ : Unit, (1:ℝ) * 1 = 1; simp
  | @first L _ p h s K ih =>
    rw [sum_first]
    simp only [prob_first,← Finset.mul_sum,ih,mul_one,s i]
  | @second L _ p h s K ih =>
    rw [sum_second]
    simp only [prob_second,← Finset.mul_sum,ih,mul_one,s j]

variable [DecidableEq Z]

def joint (K : Kernel I J Z) (i : I) (j : J) (z : Z) (t : K.End) :=
  if z = K.label t then K.prob i j t else 0

def out (K : Kernel I J Z) (i : I) (j : J) (z : Z) := ∑ t, K.joint i j z t

lemma out_leaf (v : Z) (i : I) (j : J) (z : Z) :
    (leaf v).out i j z = if z = v then 1 else 0 := by
  change ∑ _ : Unit, (if z = v then (1:ℝ)*1 else 0) = _
  simp

lemma out_first (p : I → L → ℝ) (h s) (K : L → Kernel I J Z) (i : I) (j : J) (z : Z) :
    (first p h s K).out i j z = ∑ l, p i l * (K l).out i j z := by
  rw [out,sum_first]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [out,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [joint,prob_first,mul_ite,mul_zero]
  rfl

lemma out_second (p : J → L → ℝ) (h s) (K : L → Kernel I J Z) (i : I) (j : J) (z : Z) :
    (second p h s K).out i j z = ∑ l, p j l * (K l).out i j z := by
  rw [out,sum_second]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [out,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [joint,prob_second,mul_ite,mul_zero]
  rfl

end Kernel

def Distribution {U : Type} [Fintype U] (p : U → ℝ) : Prop :=
  (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1

variable [DecidableEq Z]

def Simulates (T : I → J → Z → ℝ) (K : Kernel I J Z) : Prop :=
  (∃ S : I → Z → K.End → ℝ, (∀ i z, Distribution (S i z)) ∧
    ∀ i j z t, K.joint i j z t = S i z t * T i j z) ∧
  (∃ S : J → Z → K.End → ℝ, (∀ j z, Distribution (S j z)) ∧
    ∀ i j z t, K.joint i j z t = S j z t * T i j z)

def Realizes (T : I → J → Z → ℝ) : Prop :=
  ∃ K : Kernel I J Z, K.out = T ∧ Simulates T K

end
end Finite29.Views
end

/-! ## ViewsLaw -/
section
/-! Finite distributions for pre-sampling complete contingent plans. -/
namespace Finite29.Views
noncomputable section

structure Law (U : Type) [Fintype U] where
  w : U → ℝ
  nonneg : ∀ u, 0 ≤ w u
  total : ∑ u, w u = 1

namespace Law
variable {U V L : Type} [Fintype U] [Fintype V] [Fintype L]

def unit : Law Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩

def avg (m : Law U) (g : U → ℝ) := ∑ u, m.w u * g u

lemma avg_const (m : Law U) (c : ℝ) : m.avg (fun _ => c) = c := by
  rw [avg,← Finset.sum_mul,m.total,one_mul]

lemma avg_nonneg (m : Law U) {g : U → ℝ} (hg : ∀ u, 0 ≤ g u) :
    0 ≤ m.avg g := Finset.sum_nonneg fun u _ => mul_nonneg (m.nonneg u) (hg u)

lemma atom_le (m : Law U) {g : U → ℝ} (hg : ∀ u, 0 ≤ g u) (u : U) :
    m.w u * g u ≤ m.avg g :=
  Finset.single_le_sum (f := fun u => m.w u * g u)
    (fun k _ => mul_nonneg (m.nonneg k) (hg k)) (Finset.mem_univ u)

def prod (m : Law U) (n : Law V) : Law (U × V) where
  w x := m.w x.1 * n.w x.2
  nonneg x := mul_nonneg (m.nonneg _) (n.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,n.total,mul_one,m.total]

lemma avg_prod (m : Law U) (n : Law V) (g : U × V → ℝ) :
    (m.prod n).avg g = m.avg (fun x => n.avg (fun y => g (x,y))) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [prod,avg,mul_assoc,Finset.mul_sum]

def map (m : Law U) (f : U → V) : Law V := by
  classical
  refine ⟨fun v => ∑ u, if f u = v then m.w u else 0,
    fun v => Finset.sum_nonneg fun u _ => ?_,?_⟩
  · split
    · exact m.nonneg u
    · exact le_rfl
  · rw [Finset.sum_comm]
    simp [m.total]

lemma avg_map (m : Law U) (f : U → V) (g : V → ℝ) :
    (m.map f).avg g = m.avg (fun u => g (f u)) := by
  classical
  simp only [avg,map,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

lemma map_mass [DecidableEq V] (m : Law U) (f : U → V) (v : V) :
    (m.map f).w v = ∑ u, if f u = v then m.w u else 0 := by
  unfold map
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

def cond [DecidableEq V] (m : Law U) (f : U → V) (v : V) : Law U :=
  if h : 0 < (m.map f).w v then
    ⟨fun u => (if f u = v then m.w u else 0)/(m.map f).w v,
     fun u => div_nonneg (by split; exact m.nonneg u; exact le_rfl) h.le,
     by rw [← Finset.sum_div,← map_mass,div_self h.ne']⟩
  else m

lemma avg_cond [DecidableEq V] (m : Law U) (f : U → V) (v : V) (g : U → ℝ) :
    m.avg (fun u => if f u = v then g u else 0) =
      (m.map f).w v * (m.cond f v).avg g := by
  simp only [avg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : 0 < (m.map f).w v
  · by_cases he : f u = v <;> simp [cond,h,he,← mul_assoc,mul_div_cancel₀ _ h.ne']
  ·
    have hz := le_antisymm (not_lt.mp h) ((m.map f).nonneg v)
    rw [hz,zero_mul]
    by_cases he : f u = v
    · have hub : m.w u ≤ (m.map f).w v := by
        rw [map_mass]
        simpa [he] using Finset.single_le_sum
          (f := fun w => if f w = v then m.w w else 0)
          (fun i _ => by split; exact m.nonneg i; exact le_rfl) (Finset.mem_univ u)
      rw [le_antisymm (hub.trans hz.le) (m.nonneg _),zero_mul]
    · simp [he]

variable [DecidableEq L] {D : L → Type} [∀ l, Fintype (D l)]

def family (m : ∀ l, Law (D l)) : Law ((l : L) → D l) where
  w s := ∏ l, (m l).w (s l)
  nonneg s := Finset.prod_nonneg fun l _ => (m l).nonneg _
  total := by rw [← Fintype.prod_sum (fun l => (m l).w)]; simp [total]

lemma avg_family (m : ∀ l, Law (D l)) (l : L) (g : D l → ℝ) :
    (family m).avg (fun s => g (s l)) = (m l).avg g := by
  let F : ∀ j, D j → ℝ := Function.update (fun j _ => (1:ℝ)) l g
  have hh (s : (j : L) → D j) : ∏ j, F j (s j) = g (s l) := by
    rw [Finset.prod_eq_single l]
    · simp [F]
    · intro j _ h; simp [F,h]
    · simp
  calc
    _ = ∑ s : (j : L) → D j, ∏ j, (m j).w (s j) * F j (s j) := by
      unfold avg
      exact Finset.sum_congr rfl fun s _ => by rw [Finset.prod_mul_distrib,hh]; rfl
    _ = _ := by
      rw [← Fintype.prod_sum (fun j u => (m j).w u * F j u),Finset.prod_eq_single l]
      · simp [F,avg]
      · intro j _ h; simp [F,h,total]
      · simp

lemma map_family (m : ∀ l, Law (D l)) (l : L) :
    (family m).map (fun s => s l) = m l := by
  have h (u : D l) : ((family m).map (fun s => s l)).w u = (m l).w u := by
    classical
    have eq := (avg_map (family m) (fun s => s l) (fun t => if t = u then 1 else 0)).trans
      (avg_family m l (fun t => if t = u then 1 else 0))
    simpa [avg] using eq
  cases hm : (family m).map (fun s => s l)
  cases hm' : m l
  rw [hm,hm'] at h
  congr
  exact funext h

end Law
end
end Finite29.Views
end

/-! ## ViewsBoard -/
section
/-! A deterministic public tree. Each player selects a complete contingent
plan, specifying a message at each of that player's nodes. This includes
choices off the executed path. -/
namespace Finite29.Views
noncomputable section

inductive Board (Z : Type) : Type 1
  | leaf (z : Z)
  | first {L : Type} [Fintype L] [DecidableEq L] (D : L → Board Z)
  | second {L : Type} [Fintype L] [DecidableEq L] (D : L → Board Z)

structure Plans (Z : Type) where
  End : Type
  [fEnd : Fintype End]
  Left : Type
  [fLeft : Fintype Left]
  Right : Type
  [fRight : Fintype Right]
  label : End → Z
  hitA : Left → End → ℝ
  hitB : Right → End → ℝ

attribute [instance] Plans.fEnd Plans.fLeft Plans.fRight

namespace Board
variable {Z : Type}

def plans : Board Z → Plans Z
  | .leaf z => ⟨Unit,Unit,Unit,fun _ => z,fun _ _ => 1,fun _ _ => 1⟩
  | @Board.first _ L fL dL D =>
    letI := fL
    letI := dL
    ⟨Σ l : L, (D l).plans.End, L × ((l : L) → (D l).plans.Left),
      (l : L) → (D l).plans.Right,fun t => (D t.1).plans.label t.2,
      fun a t => if a.1 = t.1 then (D t.1).plans.hitA (a.2 t.1) t.2 else 0,
      fun b t => (D t.1).plans.hitB (b t.1) t.2⟩
  | @Board.second _ L fL dL D =>
    letI := fL
    letI := dL
    ⟨Σ l : L, (D l).plans.End,(l : L) → (D l).plans.Left,
      L × ((l : L) → (D l).plans.Right),fun t => (D t.1).plans.label t.2,
      fun a t => (D t.1).plans.hitA (a t.1) t.2,
      fun b t => if b.1 = t.1 then (D t.1).plans.hitB (b.2 t.1) t.2 else 0⟩

abbrev End (D : Board Z) := D.plans.End
abbrev Left (D : Board Z) := D.plans.Left
abbrev Right (D : Board Z) := D.plans.Right
abbrev label (D : Board Z) := D.plans.label
abbrev hitA (D : Board Z) := D.plans.hitA
abbrev hitB (D : Board Z) := D.plans.hitB

lemma hits (D : Board Z) (t : D.End) :
    (∀ a, 0 ≤ D.hitA a t) ∧ (∀ b, 0 ≤ D.hitB b t) := by
  induction D with
  | leaf => exact ⟨fun _ => zero_le_one,fun _ => zero_le_one⟩
  | first D ih =>
    rcases t with ⟨l,t⟩
    refine ⟨fun a => ?_,fun b => (ih l t).2 _⟩
    change 0 ≤ if a.1 = l then (D l).hitA (a.2 l) t else 0
    split
    · exact (ih l t).1 _
    · exact le_rfl
  | second D ih =>
    rcases t with ⟨l,t⟩
    refine ⟨fun a => (ih l t).1 _,fun b => ?_⟩
    change 0 ≤ if b.1 = l then (D l).hitB (b.2 l) t else 0
    split
    · exact (ih l t).2 _
    · exact le_rfl

theorem deterministic (D : Board Z) (a : D.Left) (b : D.Right) :
    ∃ t, D.hitA a t * D.hitB b t = 1 ∧ ∀ s, s ≠ t → D.hitA a s * D.hitB b s = 0 := by
  induction D with
  | leaf =>
    refine ⟨(),one_mul _,fun s h => ?_⟩
    cases s; contradiction
  | first D ih =>
    rcases a with ⟨l,a⟩
    obtain ⟨t,ht,he⟩ := ih l (a l) (b l)
    refine ⟨⟨l,t⟩,?_,?_⟩
    · change (if l = l then (D l).hitA (a l) t else 0) * (D l).hitB (b l) t = 1
      simpa using ht
    rintro ⟨j,s⟩ h
    change (if l = j then (D j).hitA (a j) s else 0) * (D j).hitB (b j) s = 0
    by_cases hj : l = j
    · subst j
      simp only [ite_true]
      exact he _ (by rintro rfl; contradiction)
    · simp [hj]
  | second D ih =>
    rcases b with ⟨l,b⟩
    obtain ⟨t,ht,he⟩ := ih l (a l) (b l)
    refine ⟨⟨l,t⟩,?_,?_⟩
    · change (D l).hitA (a l) t * (if l = l then (D l).hitB (b l) t else 0) = 1
      simpa using ht
    rintro ⟨j,s⟩ h
    change (D j).hitA (a j) s * (if l = j then (D j).hitB (b j) s else 0) = 0
    by_cases hj : l = j
    · subst j
      simp only [ite_true]
      exact he _ (by rintro rfl; contradiction)
    · simp [hj]

end Board

structure Link {I J Z : Type} (K : Kernel I J Z) (D : Board Z)
    (a : I → Law D.Left) (b : J → Law D.Right) where
  e : D.End ≃ K.End
  label : ∀ t, D.label t = K.label (e t)
  first : ∀ i t, (a i).avg (fun s => D.hitA s t) = K.A i (e t)
  second : ∀ j t, (b j).avg (fun s => D.hitB s t) = K.B j (e t)

end
end Finite29.Views
end

/-! ## ViewsStrategies -/
section
/-! Marginalizing a pre-sampled contingent plan gives a behavioral kernel.
Conversely, independent sampling at each node realizes a kernel as a law
on complete plans. -/
namespace Finite29.Views
noncomputable section

variable {I J Z L : Type} [Fintype L] [DecidableEq L]
  {K : L → Kernel I J Z} {D : L → Board Z}
  {f : (l : L) → I → Law (D l).Left} {g : (l : L) → J → Law (D l).Right}

def link_first (p : I → L → ℝ) (h s)
    (a : I → Law (L × ((l : L) → (D l).Left)))
    (b : J → Law ((l : L) → (D l).Right))
    (ha : ∀ i l (u : (D l).Left → ℝ),
      (a i).avg (fun v => if v.1 = l then u (v.2 l) else 0) = p i l * (f l i).avg u)
    (hb : ∀ j l (u : (D l).Right → ℝ), (b j).avg (fun v => u (v l)) = (g l j).avg u)
    (r : ∀ l, Link (K l) (D l) (f l) (g l)) :
    Link (.first p h s K) (.first D) a b where
  e := Equiv.sigmaCongrRight (fun l : L => (r l).e)
  label := by rintro ⟨l,t⟩; exact (r l).label t
  first := by
    rintro i ⟨l,t⟩
    exact (ha i l (fun v => (D l).hitA v t)).trans
      (congrArg (p i l * ·) ((r l).first i t))
  second := by
    rintro j ⟨l,t⟩
    exact (hb j l (fun v => (D l).hitB v t)).trans ((r l).second j t)

def link_second (p : J → L → ℝ) (h s)
    (a : I → Law ((l : L) → (D l).Left))
    (b : J → Law (L × ((l : L) → (D l).Right)))
    (ha : ∀ i l (u : (D l).Left → ℝ), (a i).avg (fun v => u (v l)) = (f l i).avg u)
    (hb : ∀ j l (u : (D l).Right → ℝ),
      (b j).avg (fun v => if v.1 = l then u (v.2 l) else 0) = p j l * (g l j).avg u)
    (r : ∀ l, Link (K l) (D l) (f l) (g l)) :
    Link (.second p h s K) (.second D) a b where
  e := Equiv.sigmaCongrRight (fun l : L => (r l).e)
  label := by rintro ⟨l,t⟩; exact (r l).label t
  first := by
    rintro i ⟨l,t⟩
    exact (ha i l (fun v => (D l).hitA v t)).trans ((r l).first i t)
  second := by
    rintro j ⟨l,t⟩
    exact (hb j l (fun v => (D l).hitB v t)).trans
      (congrArg (p j l * ·) ((r l).second j t))

variable {U : L → Type} [∀ l, Fintype (U l)]

lemma Law.selected (p : Law L) (m : ∀ l, Law (U l)) (l : L) (u : U l → ℝ) :
    (p.prod (Law.family m)).avg (fun v => if v.1 = l then u (v.2 l) else 0) =
      p.w l * (m l).avg u := by
  rw [Law.avg_prod]
  unfold Law.avg
  rw [Finset.sum_eq_single l]
  · simp only [ite_true]
    exact congrArg (p.w l * ·) (Law.avg_family m l u)
  · intro j _ h; simp [h]
  · simp

lemma implement (P : Kernel I J Z) :
    ∃ (W : Board Z) (a : I → Law W.Left) (b : J → Law W.Right), Nonempty (Link P W a b) := by
  classical
  induction P with
  | leaf z =>
    refine ⟨.leaf z,fun _ => Law.unit,fun _ => Law.unit,⟨⟨Equiv.refl Unit,fun _ => rfl,
      fun _ _ => ?_,fun _ _ => ?_⟩⟩⟩
    · exact Law.unit.avg_const 1
    · exact Law.unit.avg_const 1
  | @first L _ p h s K ih =>
    choose D f g r using ih
    let w (i : I) : Law L := ⟨p i,h i,s i⟩
    let a (i : I) := (w i).prod (Law.family fun l => f l i)
    let b (j : J) := Law.family fun l => g l j
    refine ⟨.first D,a,b,⟨link_first p h s a b ?_ ?_ (fun l => Classical.choice (r l))⟩⟩
    · exact fun i => Law.selected (w i) fun l => f l i
    · exact fun j => Law.avg_family fun l => g l j
  | @second L _ p h s K ih =>
    choose D f g r using ih
    let w (j : J) : Law L := ⟨p j,h j,s j⟩
    let a (i : I) := Law.family fun l => f l i
    let b (j : J) := (w j).prod (Law.family fun l => g l j)
    refine ⟨.second D,a,b,⟨link_second p h s a b ?_ ?_ (fun l => Classical.choice (r l))⟩⟩
    · exact fun i => Law.avg_family fun l => f l i
    · exact fun j => Law.selected (w j) fun l => g l j

lemma behavioral (W : Board Z) (a : I → Law W.Left) (b : J → Law W.Right) :
    ∃ P : Kernel I J Z, Nonempty (Link P W a b) := by
  classical
  induction W with
  | leaf z =>
    exact ⟨.leaf z,⟨⟨Equiv.refl Unit,fun _ => rfl,fun i _ => (a i).avg_const 1,
      fun j _ => (b j).avg_const 1⟩⟩⟩
  | @first L _ _ D ih =>
    let u : I → Law (L × ((l : L) → (D l).Left)) := a
    let v : J → Law ((l : L) → (D l).Right) := b
    let w (i : I) := (u i).map Prod.fst
    let F (l : L) (i : I) := ((u i).cond Prod.fst l).map (fun x => x.2 l)
    let G (l : L) (j : J) := (v j).map fun x => x l
    choose K r using fun l => ih l (F l) (G l)
    refine ⟨.first (fun i => (w i).w) (fun i => (w i).nonneg) (fun i => (w i).total) K,
      ⟨link_first _ _ _ u v ?_ ?_ (fun l => Classical.choice (r l))⟩⟩
    · intro i l t
      dsimp only [F,w]
      rw [Law.avg_map,Law.avg_cond]
    · intro j l t
      exact (Law.avg_map (v j) _ t).symm
  | @second L _ _ D ih =>
    let u : I → Law ((l : L) → (D l).Left) := a
    let v : J → Law (L × ((l : L) → (D l).Right)) := b
    let w (j : J) := (v j).map Prod.fst
    let F (l : L) (i : I) := (u i).map fun x => x l
    let G (l : L) (j : J) := ((v j).cond Prod.fst l).map (fun x => x.2 l)
    choose K r using fun l => ih l (F l) (G l)
    refine ⟨.second (fun j => (w j).w) (fun j => (w j).nonneg) (fun j => (w j).total) K,
      ⟨link_second _ _ _ u v ?_ ?_ (fun l => Classical.choice (r l))⟩⟩
    · intro i l t
      exact (Law.avg_map (u i) _ t).symm
    · intro j l t
      dsimp only [G,w]
      rw [Law.avg_map,Law.avg_cond]

end
end Finite29.Views
end

/-! ## ViewsTapes -/
section
/-! Independent private tapes with arbitrary finite real-valued laws. A
player's input and tape determine that player's entire contingent plan. -/
namespace Finite29.Views
noncomputable section

structure Play (I J Z : Type) where
  D : Board Z
  U : Type
  [fU : Fintype U]
  V : Type
  [fV : Fintype V]
  a : Law U
  b : Law V
  alice : I → U → D.Left
  bob : J → V → D.Right

attribute [instance] Play.fU Play.fV

variable {I J Z : Type} {K : Kernel I J Z}

namespace Play

def auxA (P : Play I J Z) (i : I) := (P.a).map (P.alice i)
def auxB (P : Play I J Z) (j : J) := (P.b).map (P.bob j)
abbrev Implements (K : Kernel I J Z) (P : Play I J Z) := Link K P.D P.auxA P.auxB

theorem as_kernel (P : Play I J Z) : ∃ K, Nonempty (Implements K P) :=
  behavioral _ _ _

theorem of_kernel [Fintype I] [Fintype J] (K : Kernel I J Z) :
    ∃ P, Nonempty (Implements K P) := by
  classical
  obtain ⟨D,f,g,h⟩ := implement K
  let P : Play I J Z := ⟨D,I → D.Left,J → D.Right,Law.family f,Law.family g,
    fun i u => u i,fun j v => v j⟩
  have ha : P.auxA = f := funext (Law.map_family f)
  have hb : P.auxB = g := funext (Law.map_family g)
  refine ⟨P,?_⟩
  unfold Implements
  rw [ha,hb]
  exact h

def eventA (P : Play I J Z) (i : I) (t : P.D.End) (u : P.U) :=
  P.a.w u * P.D.hitA (P.alice i u) t
def eventB (P : Play I J Z) (j : J) (t : P.D.End) (v : P.V) :=
  P.b.w v * P.D.hitB (P.bob j v) t

lemma positiveA (P : Play I J Z) (i : I) (t : P.D.End) (u : P.U) :
    0 ≤ P.eventA i t u := mul_nonneg (P.a.nonneg u) ((P.D.hits t).1 _)
lemma positiveB (P : Play I J Z) (j : J) (t : P.D.End) (v : P.V) :
    0 ≤ P.eventB j t v := mul_nonneg (P.b.nonneg v) ((P.D.hits t).2 _)

variable [DecidableEq Z]

def joint (P : Play I J Z) (i : I) (j : J) (z : Z) (t : P.D.End) (u : P.U) (v : P.V) :=
  if z = P.D.label t then P.eventA i t u * P.eventB j t v else 0

def viewA (P : Play I J Z) (i : I) (j : J) (z : Z) (t : P.D.End) (u : P.U) :=
  ∑ v, P.joint i j z t u v
def viewB (P : Play I J Z) (i : I) (j : J) (z : Z) (t : P.D.End) (v : P.V) :=
  ∑ u, P.joint i j z t u v

def publicLaw (P : Play I J Z) (i : I) (j : J) (z : Z) (t : P.D.End) :=
  ∑ u, P.viewA i j z t u

def out (P : Play I J Z) (i : I) (j : J) (z : Z) := ∑ t, P.publicLaw i j z t

lemma sumB (P : Play I J Z) (i : I) (j : J) (z : Z) (t : P.D.End) :
    ∑ v, P.viewB i j z t v = P.publicLaw i j z t := Finset.sum_comm

lemma nonneg (P : Play I J Z) (i : I) (j : J) (z : Z) (t : P.D.End) (u : P.U) (v : P.V) :
    0 ≤ P.joint i j z t u v := by
  unfold joint
  split
  · exact mul_nonneg (P.positiveA i t u) (P.positiveB j t v)
  · exact le_rfl

def Simulates (P : Play I J Z) (T : I → J → Z → ℝ) : Prop :=
  (∃ S : I → Z → P.D.End × P.U → ℝ, (∀ i z, Distribution (S i z)) ∧
    ∀ i j z t u, P.viewA i j z t u = S i z (t,u) * T i j z) ∧
  (∃ S : J → Z → P.D.End × P.V → ℝ, (∀ j z, Distribution (S j z)) ∧
    ∀ i j z t v, P.viewB i j z t v = S j z (t,v) * T i j z)

end Play

def Tapes [DecidableEq Z] (T : I → J → Z → ℝ) : Prop :=
  ∃ P : Play I J Z, P.out = T ∧ P.Simulates T

namespace Link
variable {P : Play I J Z}

lemma eventsA (r : Play.Implements K P) (i : I) (t : P.D.End) :
    ∑ u, P.eventA i t u = K.A i (r.e t) := by
  rw [← r.first i t, Play.auxA,Law.avg_map]
  rfl

lemma eventsB (r : Play.Implements K P) (j : J) (t : P.D.End) :
    ∑ v, P.eventB j t v = K.B j (r.e t) := by
  rw [← r.second j t, Play.auxB,Law.avg_map]
  rfl

variable [DecidableEq Z]

lemma margA (r : Play.Implements K P) (i : I) (j : J) (z : Z) (t : P.D.End) (u : P.U) :
    P.viewA i j z t u = if z = P.D.label t then P.eventA i t u * K.B j (r.e t) else 0 := by
  by_cases hz : z = P.D.label t <;> simp [Play.viewA,Play.joint,hz,← Finset.mul_sum,r.eventsB]

lemma margB (r : Play.Implements K P) (i : I) (j : J) (z : Z) (t : P.D.End) (v : P.V) :
    P.viewB i j z t v = if z = P.D.label t then K.A i (r.e t) * P.eventB j t v else 0 := by
  by_cases hz : z = P.D.label t <;> simp [Play.viewB,Play.joint,hz,← Finset.sum_mul,r.eventsA]

lemma public_eq (r : Play.Implements K P) (i : I) (j : J) (z : Z) (t : P.D.End) :
    P.publicLaw i j z t = K.joint i j z (r.e t) := by
  by_cases hz : z = P.D.label t <;>
    simp [Play.publicLaw,Kernel.joint,Kernel.prob,r.margA,← r.label,hz,← Finset.sum_mul,r.eventsA]

lemma out_eq (r : Play.Implements K P) : P.out = K.out := by
  funext i j z
  exact Fintype.sum_equiv r.e _ _ (r.public_eq i j z)

end Link

end
end Finite29.Views
end

/-! ## ViewsPrivacy -/
section
/-! Positive tables turn the two transcript simulation identities into a
single likelihood ratio, constant on every input pair. -/
namespace Finite29.Views
noncomputable section

variable {I J Z : Type}

def Secure (T : I → J → Z → ℝ) (K : Kernel I J Z) (f : I → ℝ) (g : J → ℝ) :=
  ∀ t : K.End, ∃ c : ℝ, ∀ i j, f i * g j * K.prob i j t = c * T i j (K.label t)

variable {T : I → J → Z → ℝ} {K : Kernel I J Z} {f : I → ℝ} {g : J → ℝ}

lemma Secure.live (ht : ∀ i j z, 0 < T i j z) (h : Secure T K f g)
    {i : I} {j : J} (hp : 0 < f i * g j) : ∀ u v, 0 < f u * g v := by
  obtain ⟨t,hp'⟩ := Protocol.some_pos (K.nonneg i j) (K.total i j)
  obtain ⟨c,hc⟩ := h t
  have hpos : 0 < c * T i j (K.label t) := by rw [← hc]; exact mul_pos hp hp'
  have hcp := pos_of_mul_pos_left hpos (ht _ _ _).le
  intro u v
  apply pos_of_mul_pos_left _ (K.nonneg u v t)
  rw [hc]
  exact mul_pos hcp (ht _ _ _)

variable [Nonempty I] [Nonempty J]

omit [Nonempty I] in
lemma common (ht : ∀ i j z, 0 < T i j z) {z : Z} {p : I → J → ℝ}
    (A : I → ℝ) (B : J → ℝ) (ha : ∀ i j, p i j = A i * T i j z)
    (hb : ∀ i j, p i j = B j * T i j z) : ∃ c, ∀ i j, p i j = c * T i j z := by
  let j₀ : J := Classical.arbitrary J
  refine ⟨B j₀,fun i j => ?_⟩
  have he := mul_right_cancel₀ (ht i j₀ z).ne' ((ha i j₀).symm.trans (hb i j₀))
  rw [ha,he]

variable [DecidableEq Z]

theorem secure_iff (ht : ∀ i j z, 0 < T i j z) (ho : K.out = T) :
    Secure T K 1 1 ↔ Simulates T K := by
  constructor
  · intro h
    choose c hc using h
    let S (z : Z) (t : K.End) := if z = K.label t then c t else 0
    have he (i : I) (j : J) (z : Z) (t : K.End) :
        K.joint i j z t = S z t * T i j z := by
      by_cases hz : z = K.label t
      · subst z
        simpa [Kernel.joint,S] using hc t i j
      · simp [Kernel.joint,S,hz]
    have hs (z : Z) : Distribution (S z) := by
      let i : I := Classical.arbitrary I
      let j : J := Classical.arbitrary J
      refine ⟨fun t => ?_,?_⟩
      · apply nonneg_of_mul_nonneg_left _ (ht i j z)
        rw [← he]
        unfold Kernel.joint
        split
        · exact K.nonneg i j t
        · exact le_rfl
      apply mul_right_cancel₀ (ht i j z).ne'
      rw [Finset.sum_mul,one_mul]
      simp_rw [← he]
      exact congrFun (congrFun (congrFun ho i) j) z
    exact ⟨⟨fun _ => S,fun _ => hs,he⟩,⟨fun _ => S,fun _ => hs,he⟩⟩
  rintro ⟨⟨A,_,ha⟩,⟨B,_,hb⟩⟩ t
  exact common ht (fun i => A i (K.label t) t) (fun j => B j (K.label t) t)
    (fun i j => by simpa [Kernel.joint] using ha i j (K.label t) t)
    (fun i j => by simpa [Kernel.joint] using hb i j (K.label t) t)

end
end Finite29.Views
end

/-! ## ViewsConstruct -/
section
/-! From a normalized flow, emit the local conditional probabilities.
No conditioning on a zero factor is needed, even at unused children. -/
namespace Finite29.Views
noncomputable section

variable {I J Z : Type} [DecidableEq Z]

def flow (K : Kernel I J Z) (f : I → ℝ) (g : J → ℝ) (i : I) (j : J) (z : Z) :=
  f i * g j * K.out i j z

lemma flow_one (K : Kernel I J Z) : flow K 1 1 = K.out := by
  funext i j z
  simp [flow]

variable [Nonempty I] [Nonempty J] {T : I → J → Z → ℝ}

omit [Nonempty I] in
theorem kernels (ht : ∀ i j z, 0 < T i j z) {f g H} (h : Tree T f g H) :
    ∃ K : Kernel I J Z, flow K f g = H ∧ Secure T K f g := by
  induction h with
  | leaf z f g hf hg A B ha hb =>
    refine ⟨.leaf z,?_,fun t => ?_⟩
    · funext i j t
      by_cases he : t = z <;> simp [flow,Kernel.out_leaf,he]
    obtain ⟨c,hc⟩ := common ht A B ha hb
    refine ⟨c,fun i j => ?_⟩
    change f i * g j * (1 * 1) = c * T i j z
    rw [one_mul,mul_one,hc]
  | @first L _ w hw hs f g H h ih =>
    choose K he hh using ih
    have hf (l : L) := (Protocol.positive (h l)).1
    let p := Protocol.prob w f
    have hp := Protocol.stochastic hw hs hf
    let hp₁ : ∀ i l, 0 ≤ p i l := fun i => (hp i).1
    let hp₂ : ∀ i, ∑ l, p i l = 1 := fun i => (hp i).2.1
    have hp₃ (i : I) (l : L) : (∑ k, w k • f k) i * p i l = w l * f l i := (hp i).2.2 l
    refine ⟨.first p hp₁ hp₂ K,?_,?_⟩
    · funext i j z
      rw [flow,Kernel.out_first,Finset.mul_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← he,flow]
      have hh' := hp₃ i l
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh'
      linear_combination g j * (K l).out i j z * hh'
    rintro ⟨l,t⟩
    obtain ⟨c,hc⟩ := hh l t
    refine ⟨w l * c,fun i j => ?_⟩
    rw [Kernel.prob_first]
    change _ = w l * c * T i j ((K l).label t)
    linear_combination g j * (K l).prob i j t * hp₃ i l + w l * hc i j
  | @second L _ w hw hs f g H h ih =>
    choose K he hh using ih
    have hg (l : L) := (Protocol.positive (h l)).2
    let p := Protocol.prob w g
    have hp := Protocol.stochastic hw hs hg
    let hp₁ : ∀ j l, 0 ≤ p j l := fun j => (hp j).1
    let hp₂ : ∀ j, ∑ l, p j l = 1 := fun j => (hp j).2.1
    have hp₃ (j : J) (l : L) : (∑ k, w k • g k) j * p j l = w l * g l j := (hp j).2.2 l
    refine ⟨.second p hp₁ hp₂ K,?_,?_⟩
    · funext i j z
      rw [flow,Kernel.out_second,Finset.mul_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← he,flow]
      have hh' := hp₃ j l
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh'
      linear_combination f i * (K l).out i j z * hh'
    rintro ⟨l,t⟩
    obtain ⟨c,hc⟩ := hh l t
    refine ⟨w l * c,fun i j => ?_⟩
    rw [Kernel.prob_second]
    change _ = w l * c * T i j ((K l).label t)
    linear_combination f i * (K l).prob i j t * hp₃ j l + w l * hc i j

theorem from_private (ht : ∀ i j z, 0 < T i j z) (h : Private T) :
    Realizes T := by
  obtain ⟨K,he,hs⟩ := kernels ht h
  rw [flow_one] at he
  exact ⟨K,he,(secure_iff ht he).mp hs⟩

end
end Finite29.Views
end

/-! ## ViewsBranches -/
section
/-! Omit a message exactly when it has zero probability at every local
input. Multiply the remaining likelihoods by the number of live messages,
so the convex weights can all be equal. -/
namespace Finite29.Views
noncomputable section

variable {I J Z L : Type} [Fintype L] {T : I → J → Z → ℝ}

lemma prune [Nonempty I] {p : I → L → ℝ} (h : ∀ i l, 0 ≤ p i l)
    (s : ∀ i, ∑ l, p i l = 1) {f : I → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ (M : Type) (_ : Fintype M) (a : M → L) (w : M → ℝ) (r : M → I → ℝ),
      (∀ l, 0 < w l) ∧ (∑ l, w l = 1) ∧
      (∀ l, ∃ i, 0 < r l i) ∧ (∀ l i, w l * r l i = f i * p i (a l)) ∧
      (∑ l, w l • r l = f) ∧
      ∀ (i : I) (u : L → ℝ), ∑ l, w l * r l i * u (a l) = f i * ∑ l, p i l * u l := by
  classical
  let D := Finset.univ.filter (fun l => ∃ i, 0 < p i l)
  have d (l : L) : l ∈ D ↔ ∃ i, 0 < p i l := by simp [D]
  have nd : D.Nonempty := by
    let i : I := Classical.arbitrary I
    obtain ⟨l,hl⟩ := Protocol.some_pos (h i) (s i)
    exact ⟨l,(d l).mpr ⟨i,hl⟩⟩
  let n : ℝ := D.card
  have hn : 0 < n := by unfold n; exact_mod_cast Finset.card_pos.mpr nd
  let w (_ : D) := n⁻¹
  let r (l : D) (i : I) := n * (f i * p i l)
  have hw (l : D) (i : I) : w l * r l i = f i * p i l := by
    exact inv_mul_cancel_left₀ hn.ne' _
  have he (i : I) (u : L → ℝ) :
      ∑ l : D, w l * r l i * u l = f i * ∑ l, p i l * u l := by
    simp only [hw,mul_assoc,← Finset.mul_sum]
    congr 1
    refine (Finset.sum_attach D (fun l => p i l * u l)).trans ?_ -- retain only active summands
    exact Finset.sum_subset (Finset.subset_univ D) fun l _ hl => by
      have he : p i l = 0 := le_antisymm (not_lt.mp (fun hp => hl ((d l).mpr ⟨i,hp⟩))) (h i l)
      simp [he]
  refine ⟨D,inferInstance,Subtype.val,w,r,fun _ => inv_pos.mpr hn,?_,?_,hw,?_,he⟩
  · simp only [w,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  · intro l
    obtain ⟨i,hi⟩ := (d l).mp l.property
    exact ⟨i,mul_pos hn (mul_pos (hf i) hi)⟩
  · funext i
    simpa [Finset.sum_apply,s i] using he i (fun _ => 1)

end
end Finite29.Views
end

/-! ## ViewsEquiv -/
section
/-! A message which is possible on even one input pair is possible on
every pair, by positivity of the output table and transcript privacy. -/
namespace Finite29.Views
noncomputable section

variable {I J Z L : Type} [Fintype L] {T : I → J → Z → ℝ}
  {K : L → Kernel I J Z} {f : I → ℝ} {g : J → ℝ}

lemma Secure.first {p : I → L → ℝ} {h s} (hs : Secure T (.first p h s K) f g)
    (l : L) {w : ℝ} (hw : 0 < w) {r : I → ℝ} (hr : ∀ i, w * r i = f i * p i l) :
    Secure T (K l) r g := by
  intro t
  obtain ⟨c,hc⟩ := hs ⟨l,t⟩
  refine ⟨c/w,fun i j => ?_⟩
  have he := hc i j
  rw [Kernel.prob_first] at he
  change _ = c * T i j ((K l).label t) at he
  rw [div_mul_eq_mul_div,eq_div_iff hw.ne']
  linear_combination g j * (K l).prob i j t * hr i + he

lemma Secure.second {p : J → L → ℝ} {h s} (hs : Secure T (.second p h s K) f g)
    (l : L) {w : ℝ} (hw : 0 < w) {r : J → ℝ} (hr : ∀ j, w * r j = g j * p j l) :
    Secure T (K l) f r := by
  intro t
  obtain ⟨c,hc⟩ := hs ⟨l,t⟩
  refine ⟨c/w,fun i j => ?_⟩
  have he := hc i j
  rw [Kernel.prob_second] at he
  change _ = c * T i j ((K l).label t) at he
  rw [div_mul_eq_mul_div,eq_div_iff hw.ne']
  linear_combination f i * (K l).prob i j t * hr j + he

variable [Nonempty I] [Nonempty J] [DecidableEq Z]

theorem to_tree (ht : ∀ i j z, 0 < T i j z) {P : Kernel I J Z}
    (hs : Secure T P f g) (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) :
    Tree T f g (flow P f g) := by
  induction P generalizing f g with
  | leaf z =>
    obtain ⟨c,hc⟩ := hs ()
    have he (i : I) (j : J) : f i * g j = c * T i j z := by
      have h := hc i j
      change f i * g j * (1*1) = c * T i j z at h
      simpa using h
    have e : flow (.leaf z) f g = fun i j k => if k = z then f i * g j else 0 := by
      funext i j k
      by_cases h : k = z <;> simp [flow,Kernel.out_leaf,h]
    rw [e]
    exact .leaf z f g hf hg (fun _ => c) (fun _ => c) he he
  | @first L _ p h s K ih =>
    obtain ⟨M,inst,a,w,r,hw,hw',hr,he,hm,hu⟩ := prune h s hf
    have child (l : M) : Tree T (r l) g (flow (K (a l)) (r l) g) := by
      have hq := hs.first (a l) (hw l) (he l)
      obtain ⟨i,hi⟩ := hr l
      let j : J := Classical.arbitrary J
      have hp := hq.live ht (mul_pos hi (hg j))
      exact ih _ hq (fun k => pos_of_mul_pos_left (hp k j) (hg j).le) hg
    have htree := Tree.first w (fun l => (hw l).le) hw' r g _ child
    have heq : ∑ l, w l • flow (K (a l)) (r l) g = flow (.first p h s K) f g := by
      funext i j z
      rw [flow,Kernel.out_first]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,flow]
      calc
        _ = (∑ l, w l * r l i * (K (a l)).out i j z) * g j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        _ = _ := by rw [hu i (fun l => (K l).out i j z)]; ring
    rw [hm,heq] at htree
    exact htree
  | @second L _ p h s K ih =>
    obtain ⟨M,inst,a,w,r,hw,hw',hr,he,hm,hu⟩ := prune h s hg
    have child (l : M) : Tree T f (r l) (flow (K (a l)) f (r l)) := by
      have hq := hs.second (a l) (hw l) (he l)
      obtain ⟨j,hj⟩ := hr l
      let i : I := Classical.arbitrary I
      have hp := hq.live ht (mul_pos (hf i) hj)
      exact ih _ hq hf (fun k => pos_of_mul_pos_right (hp i k) (hf i).le)
    have htree := Tree.second w (fun l => (hw l).le) hw' f r _ child
    have heq : ∑ l, w l • flow (K (a l)) f (r l) = flow (.second p h s K) f g := by
      funext i j z
      rw [flow,Kernel.out_second]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,flow]
      calc
        _ = (∑ l, w l * r l j * (K (a l)).out i j z) * f i := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        _ = _ := by rw [hu j (fun l => (K l).out i j z)]; ring
    rw [hm,heq] at htree
    exact htree

theorem realizes_iff (T : I → J → Z → ℝ) (ht : ∀ i j z, 0 < T i j z) :
    Realizes T ↔ Private T := by
  refine ⟨?_,from_private ht⟩
  rintro ⟨K,ho,hs⟩
  have hs' := (secure_iff ht ho).mpr hs
  have hh := to_tree ht hs' (by simp) (by simp)
  rw [flow_one,ho] at hh
  exact hh

end
end Finite29.Views
end

/-! ## ViewsFull -/
section
/-! Full simulation, including each player's entire private tape. -/
namespace Finite29.Views
noncomputable section

variable {I J Z : Type} [DecidableEq Z] {K : Kernel I J Z} {P : Play I J Z}
  {T : I → J → Z → ℝ}

lemma Link.splitA (r : Play.Implements K P) (i : I) (j : J) (z : Z) (t : P.D.End) (u : P.U) :
    P.viewA i j z t u =
      P.eventA i t u / K.A i (r.e t) * K.joint i j z (r.e t) := by
  rw [r.margA,Kernel.joint,← r.label,Kernel.prob]
  split
  · by_cases h : K.A i (r.e t) = 0
    · have he : P.eventA i t u = 0 := by
        apply le_antisymm _ (P.positiveA i t u)
        rw [← h,← r.eventsA]
        exact Finset.single_le_sum (fun x _ => P.positiveA i t x) (Finset.mem_univ u)
      simp [he]
    · field_simp
  · rw [mul_zero]

lemma Link.splitB (r : Play.Implements K P) (i : I) (j : J) (z : Z) (t : P.D.End) (v : P.V) :
    P.viewB i j z t v =
      P.eventB j t v / K.B j (r.e t) * K.joint i j z (r.e t) := by
  rw [r.margB,Kernel.joint,← r.label,Kernel.prob]
  split
  · by_cases h : K.B j (r.e t) = 0
    · have he : P.eventB j t v = 0 := by
        apply le_antisymm _ (P.positiveB j t v)
        rw [← h,← r.eventsB]
        exact Finset.single_le_sum (fun x _ => P.positiveB j t x) (Finset.mem_univ v)
      simp [he]
    · field_simp
  · rw [mul_zero]

private lemma normalized {U V : Type} [Fintype U] [Fintype V] {c : ℝ} (hc : 0 < c)
    (g : U → V → ℝ) {S : U × V → ℝ} (he : ∀ u v, g u v = S (u,v) * c)
    (hp : ∀ u v, 0 ≤ g u v) (hs : ∑ u, ∑ v, g u v = c) : Distribution S := by
  constructor
  · rintro ⟨u,v⟩
    exact nonneg_of_mul_nonneg_left (by rw [← he]; exact hp u v) hc
  · apply mul_right_cancel₀ hc.ne'
    rw [Fintype.sum_prod_type,Finset.sum_mul,one_mul]
    simp_rw [Finset.sum_mul,← he]
    exact hs

variable [Nonempty I] [Nonempty J]

theorem Link.extend (r : Play.Implements K P) (ht : ∀ i j z, 0 < T i j z)
    (ho : K.out = T) (hs : Simulates T K) : P.Simulates T := by
  obtain ⟨⟨A,_,ha⟩,⟨B,_,hb⟩⟩ := hs
  have hout := r.out_eq.trans ho
  let A' (i : I) (z : Z) (s : P.D.End × P.U) :=
    P.eventA i s.1 s.2 / K.A i (r.e s.1) * A i z (r.e s.1)
  let B' (j : J) (z : Z) (s : P.D.End × P.V) :=
    P.eventB j s.1 s.2 / K.B j (r.e s.1) * B j z (r.e s.1)
  have ha' (i : I) (j : J) (z : Z) (t : P.D.End) (u : P.U) :
      P.viewA i j z t u = A' i z (t,u) * T i j z := by
    rw [r.splitA,ha,← mul_assoc]
  have hb' (i : I) (j : J) (z : Z) (t : P.D.End) (v : P.V) :
      P.viewB i j z t v = B' j z (t,v) * T i j z := by
    rw [r.splitB,hb,← mul_assoc]
  refine ⟨⟨A',?_,ha'⟩,⟨B',?_,hb'⟩⟩
  · intro i z
    let j : J := Classical.arbitrary J
    exact normalized (ht i j z) (P.viewA i j z) (ha' i j z)
      (fun t u => Finset.sum_nonneg fun v _ => P.nonneg i j z t u v)
      (congrFun (congrFun (congrFun hout i) j) z)
  · intro j z
    let i : I := Classical.arbitrary I
    apply normalized (ht i j z) (P.viewB i j z) (hb' i j z)
      (fun t v => Finset.sum_nonneg fun u _ => P.nonneg i j z t u v)
    simp_rw [P.sumB]
    exact congrFun (congrFun (congrFun hout i) j) z

omit [Nonempty I] in
theorem Link.forget (r : Play.Implements K P) (ht : ∀ i j z, 0 < T i j z)
    (hs : P.Simulates T) : Secure T K 1 1 := by
  obtain ⟨⟨A,_,ha⟩,⟨B,_,hb⟩⟩ := hs
  intro t
  obtain ⟨s,rfl⟩ := r.e.surjective t
  let z := K.label (r.e s)
  have he (i : I) (j : J) : (1:I → ℝ) i * (1:J → ℝ) j * K.prob i j (r.e s) =
      P.publicLaw i j z s := by
    simp [r.public_eq,Kernel.joint,z]
  apply common ht (fun i => ∑ u, A i z (s,u)) (fun j => ∑ v, B j z (s,v))
  · intro i j
    rw [he,Play.publicLaw,Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => ha i j z s u
  · intro i j
    rw [he,← P.sumB,Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => hb i j z s v

theorem private_of_tapes (ht : ∀ i j z, 0 < T i j z) (h : Tapes T) : Private T := by
  obtain ⟨P,ho,hs⟩ := h
  obtain ⟨K,⟨r⟩⟩ := P.as_kernel
  have hh := to_tree ht (r.forget ht hs) (by simp) (by simp)
  rw [flow_one,← r.out_eq,ho] at hh
  exact hh

theorem tapes_iff [Fintype I] [Fintype J] (T : I → J → Z → ℝ)
    (ht : ∀ i j z, 0 < T i j z) : Tapes T ↔ Private T := by
  refine ⟨private_of_tapes ht,fun h => ?_⟩
  obtain ⟨K,ho,hs⟩ := from_private ht h
  obtain ⟨P,⟨r⟩⟩ := Play.of_kernel K
  exact ⟨P,r.out_eq.trans ho,r.extend ht ho hs⟩

end
end Finite29.Views
end

/-! ## FiniteMain -/
section
namespace Finite29.Reduction
open _root_.Finite29.Graph Protocol

theorem protocol_iff (P : Tiles) :
    Solvable P ↔ Views.Realizes (castTable (payload P)) := by
  have h : ∀ i j z, 0 < castTable (payload P) i j z := by
    intro i j z
    unfold castTable
    exact_mod_cast (valid P).1 i j z
  rw [Views.realizes_iff _ h,iff_private]

theorem no_decider (pcp : ¬ ComputablePred Solvable) :
    ¬ ∃ D : Tape → Prop, ComputablePred D ∧
      ∀ c, Valid (unpack c) → (D c ↔ Views.Realizes (castTable (unpack c))) := by
  rintro ⟨D,hd,hs⟩
  obtain ⟨f,hf,he⟩ := encode
  apply pcp
  apply ComputablePred.computable_of_manyOneReducible _ hd
  refine ⟨f,hf.to_comp,fun P => ?_⟩
  have hv : Valid (unpack (f P)) := by rw [he]; exact valid P
  rw [hs _ hv,he,protocol_iff]

theorem tapes_iff (P : Tiles) :
    Solvable P ↔ Views.Tapes (castTable (payload P)) := by
  have h : ∀ i j z, 0 < castTable (payload P) i j z := by
    intro i j z
    unfold castTable
    exact_mod_cast (valid P).1 i j z
  rw [Views.tapes_iff _ h,iff_private]

theorem impossible (pcp : ¬ ComputablePred Solvable) :
    ¬ ∃ D : Tape → Prop, ComputablePred D ∧
      ∀ c, Valid (unpack c) → (D c ↔ Views.Tapes (castTable (unpack c))) := by
  rintro ⟨D,hd,hs⟩
  obtain ⟨f,hf,he⟩ := encode
  apply pcp
  apply ComputablePred.computable_of_manyOneReducible _ hd
  refine ⟨f,hf.to_comp,fun P => ?_⟩
  have hv : Valid (unpack (f P)) := by rw [he]; exact valid P
  rw [hs _ hv,he,tapes_iff]

end Finite29.Reduction
end

/-! ## Slice -/
section
/-! A polynomial curve in a single rational configuration. Its parameter
set is a strictly increasing sequence, including the empty word. -/
namespace Finite29.Slice
open _root_.Finite29.Graph _root_.Finite29.Graph.Node
noncomputable section

def tiles : Tiles := fun _ => ([false],[true])

theorem impossible : ¬ Solvable tiles := by
  rintro ⟨w,hw,he⟩
  cases w with
  | nil => exact hw rfl
  | cons => simp [tiles] at he

def q : ℕ → ℝ
  | 0 => 0
  | n+1 => (1+q n)/4

theorem closed (n : ℕ) : q n = (1 - ((4:ℝ)⁻¹)^n) / 3 := by
  induction n with
  | zero => simp [q]
  | succ n ih => rw [q,ih,pow_succ]; ring

theorem strict : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro n
  change q n < (1 + q n)/4
  rw [closed]
  have hp : 0 < ((4:ℝ)⁻¹)^n := by positivity
  linarith

lemma coded (w : List Tile) :
    Graph.left tiles w = q w.length ∧ Graph.right tiles w = 2*q w.length := by
  induction w with
  | nil => simp [Graph.left,Graph.right,enc,q]
  | cons l w ih =>
    simp only [Graph.left,Graph.right] at ih
    simp only [Graph.left,Graph.right,List.flatMap_cons,List.length_cons,q]
    change (1 + enc ℝ (w.flatMap (fun i => (tiles i).1))) / 4 = _ ∧
      (2 + enc ℝ (w.flatMap (fun i => (tiles i).2))) / 4 = _
    rw [ih.1,ih.2]
    constructor <;> ring

lemma vector_eq (w : List Tile) :
    vector tiles w = pair (q w.length) (2*q w.length) := by
  rw [vector,(coded w).1,(coded w).2]

def variance (t : ℝ) (b : Reg ℝ) := 6*b 2 - 12*t*b 0 + t^2 * mass b

lemma variance_pair (t x y : ℝ) : variance t (pair x y) = (x-t)^2 := by
  rw [variance,mass_pair]
  simp [pair,pack]
  ring

lemma positive {t : ℝ} (h : ¬ ∃ n, t = q n) {i : V} {b : Reg ℝ}
    (hc : Cone tiles i b) : 0 < variance t b ∨ b = 0 := by
  induction hc with
  | zero => exact .inr rfl
  | gen w _ _ =>
    left
    rw [vector_eq,variance_pair]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun e => h ⟨w.length,e.symm⟩)
  | @add b c _ _ ih ig =>
    rcases ih with h'|rfl <;> rcases ig with h''|rfl
    · have he : variance t (b+c) = variance t b + variance t c := by
        simp only [variance,Pi.add_apply,mass_add]
        ring
      exact .inl (he.symm ▸ add_pos h' h'')
    · rw [add_zero]; exact .inl h'
    · rw [zero_add]; exact .inl h''
    · exact .inr (add_zero _)
  | @smul b a ha _ ih =>
    rcases ha.eq_or_lt with he|hp
    · rw [← he,zero_smul]; exact .inr rfl
    rcases ih with h'|rfl
    · have he : variance t (a • b) = a * variance t b := by
        simp only [variance,Pi.smul_apply,smul_eq_mul,mass_smul]
        ring
      rw [he]
      exact .inl (mul_pos hp h')
    · exact .inr (smul_zero _)

lemma safe {a : X → ℝ} {b : Y → ℝ}
    (h : Unmarked (fun z i => (x tiles z i : ℝ)) (fun z j => (y z j : ℝ)) a b) :
    Safe tiles (liftX a) (liftY b) := by
  induction h with
  | atom z =>
    rw [correctX,correctY tiles]
    exact Safe.atom tiles z
  | first w hw hs A b _ ih =>
    have hc : Convex ℝ {a | Safe tiles (liftX a) (liftY b)} := by
      intro u hu v hv r s hr ht he
      change Safe tiles (liftX (r • u + s • v)) (liftY b)
      rw [mixX u v he]
      exact Safe.same_y tiles _ hu hv hr ht he
    exact hc.sum_mem (fun i _ => hw i) hs (fun i _ => ih i)
  | second w hw hs a B _ ih =>
    have hc : Convex ℝ {b | Safe tiles (liftX a) (liftY b)} := by
      intro u hu v hv r s hr ht he
      change Safe tiles (liftX a) (liftY (r • u + s • v))
      rw [mixY u v he]
      exact Safe.same_x impossible _ hu hv hr ht he
    exact hc.sum_mem (fun i _ => hw i) hs (fun i _ => ih i)

def curve (t : ℝ) := px ℝ (E (some start) (pair t (2*t)))
def height := py ℝ (e (some start))

lemma raw_curve (t : ℝ) : liftX (curve t) = E (some start) (pair t (2*t)) := by
  have ht : tot (E (some start) (pair t (2*t))) = 1 := by simp
  rw [tot,Fintype.sum_option,E_other (show some start ≠ none by simp),mass_zero,zero_add] at ht
  funext i
  cases i with
  | some i => rfl
  | none =>
    change (1 - ∑ i : Node, mass (E (some start) (pair t (2*t)) (some i))) •
      basis 0 = _
    rw [ht,sub_self,zero_smul,E_other (show some start ≠ none by simp)]

lemma raw_height : liftY height = e (some start) := by
  have ht := tot_e (K:=ℝ) (some start)
  rw [Fintype.sum_option,e_other (show some start ≠ none by simp),zero_add] at ht
  funext i
  cases i with
  | some i => rfl
  | none =>
    change 1 - ∑ i : Node, e (some start) (some i) = _
    rw [ht,sub_self,e_other (show some start ≠ none by simp)]

def Hits (t : ℝ) : Prop :=
  Unmarked (fun z i => (x tiles z i : ℝ)) (fun z j => (y z j : ℝ)) (curve t) height

theorem iff_mem (t : ℝ) : Hits t ↔ ∃ n, t = q n := by
  constructor
  · intro h
    by_contra hn
    have hs := safe h
    rw [raw_curve,raw_height,Safe.vertex_iff] at hs
    rcases positive hn (hs.pure impossible) with hp|he
    · simp [variance_pair] at hp
    · have hm := mass_pair t (2*t)
      simp [he] at hm
  · rintro ⟨n,rfl⟩
    have h := Can.at_start tiles (List.replicate n 0)
    rw [vector_eq,List.length_replicate] at h
    exact h

lemma gap {n : ℕ} {t : ℝ} (hl : q n < t) (hu : t < q (n+1)) : ¬ Hits t := by
  rw [iff_mem]
  rintro ⟨m,rfl⟩
  rcases le_or_gt m n with h|h
  · exact hl.not_ge (strict.monotone h)
  · exact hu.not_ge (strict.monotone h)

theorem not_finite_union {I : Type} [Finite I] (S : I → Set ℝ)
    (hs : ∀ i, (S i).OrdConnected) :
    {t | Hits t} ≠ ⋃ i, S i := by
  intro h
  have ex (n : ℕ) : ∃ i, q n ∈ S i := by
    apply Set.mem_iUnion.mp
    rw [← h]
    exact (iff_mem _).mpr ⟨n,rfl⟩
  choose i hi using ex
  have disjoint {n m : ℕ} (hn : n < m) (he : i n = i m) : False := by
    obtain ⟨t,hl,hu⟩ := exists_between (strict (Nat.lt_succ_self n))
    have hh := (hs _).out (hi n) (show q m ∈ S (i n) by rw [he]; exact hi m)
    apply gap hl hu
    change t ∈ {s | Hits s}
    rw [h]
    exact Set.mem_iUnion.mpr ⟨i n,hh ⟨hl.le,hu.le.trans (strict.monotone hn)⟩⟩
  obtain ⟨n,m,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite i
  exact (lt_or_gt_of_ne hne).elim (fun h => disjoint h he) (fun h => disjoint h he.symm)

/-! A sign description on the curve would require a distinct real root
in each of infinitely many disjoint intervals. -/

private lemma change_of_sign (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ¬ (0 ≤ p.eval a ↔ 0 ≤ p.eval b)) :
    ∃ u ∈ p.roots, a ≤ u ∧ u ≤ b := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
  have hi : (0:ℝ) ∈ (fun t => p.eval t) '' Set.Icc a b := by
    by_cases ha : 0 ≤ p.eval a
    · have hb : p.eval b < 0 := lt_of_not_ge (fun hb => h (iff_of_true ha hb))
      exact intermediate_value_Icc' hab p.continuous.continuousOn ⟨hb.le,ha⟩
    · have hb : 0 ≤ p.eval b := by
        by_contra hb
        exact h (iff_of_false ha hb)
      exact intermediate_value_Icc hab p.continuous.continuousOn ⟨(lt_of_not_ge ha).le,hb⟩
  obtain ⟨u,hu,he⟩ := hi
  exact ⟨u,(Polynomial.mem_roots hp).mpr he,hu⟩

theorem no_sign_tests {I : Type} [Finite I] (p : I → Polynomial ℝ)
    (F : (I → Prop) → Prop) :
    ¬ ∀ t, Hits t ↔ F (fun i => 0 ≤ (p i).eval t) := by
  intro h
  let S : Set ℝ := ⋃ i, {t | t ∈ (p i).roots}
  have hs : S.Finite := Set.finite_iUnion fun i => (p i).roots.finite_toSet
  let _ := hs.fintype
  have root (n : ℕ) : ∃ u : S, q n ≤ u.val ∧ u.val < q (n+1) := by
    obtain ⟨t,hl,hu⟩ := exists_between (strict (Nat.lt_succ_self n))
    have hdiff : ∃ i, ¬ (0 ≤ (p i).eval (q n) ↔ 0 ≤ (p i).eval t) := by
      by_contra! he
      have e : (fun i => 0 ≤ (p i).eval (q n)) = (fun i => 0 ≤ (p i).eval t) :=
        funext fun i => propext (he i)
      have hh := (h (q n)).mp ((iff_mem _).mpr ⟨n,rfl⟩)
      rw [e] at hh
      exact gap hl hu ((h _).mpr hh)
    obtain ⟨i,hi⟩ := hdiff
    obtain ⟨u,hr,hl',hu'⟩ := change_of_sign (p i) hl.le hi
    exact ⟨⟨u,Set.mem_iUnion.mpr ⟨i,hr⟩⟩,hl',hu'.trans_lt hu⟩
  choose u hu using root
  have hmono : StrictMono (fun n => (u n).val) :=
    fun n m hnm => (hu n).2.trans_le ((strict.monotone hnm).trans (hu m).1)
  obtain ⟨n,m,hnm,e⟩ := Finite.exists_ne_map_eq_of_infinite u
  exact hnm (hmono.injective (congrArg Subtype.val e))

/-- All the input coordinates for the sign tests form a polynomial curve. -/
lemma curve_polynomial (i : X ⊕ Y) :
    ∃ p : Polynomial ℝ, ∀ t, p.eval t = Sum.elim (curve t) height i := by
  rcases i with ⟨i,j⟩|j
  · change ∃ p : Polynomial ℝ, ∀ t, p.eval t = E (some start) (pair t (2*t)) (some i) j
    by_cases hs : i = start
    · subst i
      simp only [E_self]
      let u := (Polynomial.X : Polynomial ℝ)
      let v := Polynomial.C 2 * u
      let c := Polynomial.C ((6:ℝ)⁻¹)
      let b := ![u*c,v*c,u^2*c,u*v*c,v^2*c,1-(u*c+v*c+u^2*c+u*v*c+v^2*c)]
      refine ⟨b j,fun t => ?_⟩
      fin_cases j <;> simp [pair,b,pack,u,v,c] <;> ring
    · exact ⟨0,fun t => by simp [E_other (show some start ≠ some i by simp [Ne.symm hs])]⟩
  · exact ⟨Polynomial.C (height j),fun t => by simp⟩

lemma pullback (p : MvPolynomial (X ⊕ Y) ℝ) :
    ∃ r : Polynomial ℝ, ∀ t,
      r.eval t = MvPolynomial.eval (Sum.elim (curve t) height) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    exact ⟨a+b,fun t => by simp [ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := curve_polynomial i
    exact ⟨a*b,fun t => by simp [ha,hb]⟩

/-- No finite family of real polynomial sign tests determines membership
in the finite-split hull of this one rational set. -/
theorem not_semialgebraic {I : Type} [Finite I] (p : I → MvPolynomial (X ⊕ Y) ℝ)
    (F : (I → Prop) → Prop) :
    ¬ ∀ a b, Unmarked (fun z i => (x tiles z i : ℝ)) (fun z j => (y z j : ℝ)) a b ↔
      F (fun i => 0 ≤ MvPolynomial.eval (Sum.elim a b) (p i)) := by
  intro h
  choose r hr using fun i => pullback (p i)
  apply no_sign_tests r F
  intro t
  simp only [hr]
  exact h (curve t) height

end
end Finite29.Slice
end

#print axioms Finite29.Graph.enc_injective
#print axioms Finite29.Graph.Can.at_start
#print axioms Finite29.Graph.yes
#print axioms Finite29.Graph.Rows.pure
#print axioms Finite29.Graph.Safe.same_x
#print axioms Finite29.Graph.Safe.same_y
#print axioms Finite29.Graph.no
#print axioms Finite29.Graph.x_code
#print axioms Finite29.Graph.y_code
#print axioms Finite29.Pad.signed
#print axioms Finite29.Pad.no
#print axioms Finite29.Marked.moment
#print axioms Finite29.Reserve.positive
#print axioms Finite29.Reserve.moment
#print axioms Finite29.Reserve.yes
#print axioms Finite29.Reserve.no
#print axioms Finite29.Protocol.stochastic
#print axioms Finite29.Protocol.construct
#print axioms Finite29.Protocol.extract
#print axioms Finite29.Protocol.iff_marked
#print axioms Finite29.Protocol.valid
#print axioms Finite29.Protocol.equivalence
#print axioms Finite29.Views.realizes_iff
#print axioms Finite29.Reduction.sizes
#print axioms Finite29.Reduction.valid
#print axioms Finite29.Reduction.iff_private
#print axioms Finite29.Reduction.protocol_iff
#print axioms Finite29.Reduction.effective
#print axioms Finite29.Reduction.encode
#print axioms Finite29.Reduction.undecidable
#print axioms Finite29.Reduction.no_decider
#print axioms Finite29.Slice.iff_mem
#print axioms Finite29.Slice.strict
#print axioms Finite29.Slice.closed
#print axioms Finite29.Slice.not_finite_union
#print axioms Finite29.Slice.no_sign_tests
#print axioms Finite29.Slice.not_semialgebraic
#print axioms Finite29.Views.tapes_iff
#print axioms Finite29.Reduction.tapes_iff
#print axioms Finite29.Reduction.impossible
