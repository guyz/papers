import Mathlib

/-!
One additive answer from each of three replicas.

The theorem is parameterized by two control functions and by permutations
on their mask spaces. The rectangular case and the construction from coefficient lists are included.
-/

namespace OneReply

abbrev Server := Fin 3
abbrev State := Fin 8
abbrev Trit := Fin 3

def C : Server → State → Trit → ℤ :=
  ![![![1, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 0, 0]],
    ![![0, -1, -1], ![0, 0, 1], ![1, 1, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![-1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1], ![-1, 0, -1], ![0, -1, 0], ![0, 0, -1]]]

def pi : Server → State → State :=
  ![![0,1,2,3,4,5,6,7], ![6,7,4,5,2,0,3,1], ![1,0,3,2,6,4,7,5]]

def shift (t : Server) (a : Bool) (x : State) := if a then pi t x else x
def move (t : Server) (b : Bool) (y : Trit) := if b then y+t else y
def D (x : State) (y : Trit) : ℤ := C 0 x y + C 1 x y + C 2 x y

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem unit_table : ∀ (x : State) (y : Trit), y ≠ 1 → D x y = 1 ∨ D x y = -1 := by
  decide +kernel

theorem shift_commutes : ∀ (t : Server) (b : Bool) (y : Trit),
    move t b y + 1 = move t b (y+1) := by decide +kernel

theorem cancel : ∀ (x : State) (y : Trit) (a b : Bool),
    C 0 (shift 0 a x) (move 0 b y) + C 1 (shift 1 a x) (move 1 b y) +
    C 2 (shift 2 a x) (move 2 b y) =
    if a = false ∧ b = false then D x y else 0 := by
  decide +kernel

variable {I X Y : Type}

structure Masks (I X Y : Type) where
  getX : X → I → State
  getY : Y → I → Trit
  a : I → I → Bool
  b : I → I → Bool
  hits : ∀ j i, (a j i = false ∧ b j i = false) ↔ i = j
  active : Server → I → Equiv.Perm X
  inactive : Server → Equiv.Perm X
  translate : Server → I → Equiv.Perm Y
  on : ∀ t j x i, getX (active t j x) i = shift t (a j i) (getX x i)
  off : ∀ t x i, getX (inactive t x) i = shift t true (getX x i)
  trit : ∀ t j y i, getY (translate t j y) i = move t (b j i) (getY y i)

variable (m : Masks I X Y)

abbrev Seed (X Y : Type) := X × X × Y

def first (t : Server) (j : I) (y : Y) : Equiv.Perm X :=
  if m.getY y j = 1 then m.inactive t else m.active t j

def second (t : Server) (j : I) (y : Y) : Equiv.Perm X :=
  if m.getY y j = 1 then m.active t j else m.inactive t

def query (t : Server) (j : I) : Equiv.Perm (Seed X Y) where
  toFun s := (first m t j s.2.2 s.1, second m t j s.2.2 s.2.1, m.translate t j s.2.2)
  invFun s :=
    let y := (m.translate t j).symm s.2.2
    ((first m t j y).symm s.1, (second m t j y).symm s.2.1, y)
  left_inv := by rintro ⟨x,w,y⟩; simp
  right_inv := by rintro ⟨x,w,y⟩; simp

theorem privacy [Fintype X] [Fintype Y] (t : Server) (j k : I)
    (stat : Seed X Y → ℕ) :
    ∑ s, stat (query m t j s) = ∑ s, stat (query m t k s) := by
  rw [Equiv.sum_comp (query m t j) stat, Equiv.sum_comp (query m t k) stat]

def coeff (t : Server) (s : Seed X Y) (i : I) : ℤ :=
  C t (m.getX s.1 i) (m.getY s.2.2 i) -
  C t (m.getX s.2.1 i) (m.getY s.2.2 i + 1)

def sign (j : I) (s : Seed X Y) : ℤ :=
  if m.getY s.2.2 j = 1 then -D (m.getX s.2.1 j) (m.getY s.2.2 j+1)
  else D (m.getX s.1 j) (m.getY s.2.2 j)

theorem sign_unit (j : I) (s : Seed X Y) : sign m j s = 1 ∨ sign m j s = -1 := by
  by_cases h : m.getY s.2.2 j = 1
  · have a := unit_table (m.getX s.2.1 j) 2 (by decide)
    rcases a with a|a <;> simp [sign,h,a]
  · simpa [sign,h] using unit_table (m.getX s.1 j) _ h

theorem row [DecidableEq I] (j i : I) (s : Seed X Y) :
    coeff m 0 (query m 0 j s) i + coeff m 1 (query m 1 j s) i +
    coeff m 2 (query m 2 j s) i = if i = j then sign m j s else 0 := by
  have sep (a b c d e f : ℤ) : a-b+(c-d)+(e-f)=a+c+e-(b+d+f) := by ring
  by_cases h : m.getY s.2.2 j = 1
  · simp only [coeff,query,Equiv.coe_fn_mk,first,second,h,ite_true,m.on,m.off,m.trit,shift_commutes]
    rw [sep,cancel,cancel]
    simp only [m.hits, Bool.true_eq_false, false_and, ite_false,zero_sub]
    split_ifs with he
    · subst i; simp [sign,h]
    · simp
  · simp only [coeff,query,Equiv.coe_fn_mk,first,second,h,ite_false,m.on,m.off,m.trit,shift_commutes]
    rw [sep,cancel,cancel]
    simp only [m.hits, Bool.true_eq_false, false_and, ite_false,sub_zero]
    split_ifs with he
    · subst i; simp [sign,h]
    · simp

variable {G : Type} [AddCommGroup G] [Fintype I]

def answer (t : Server) (q : Seed X Y) (db : I → G) : G :=
  ∑ i, coeff m t q i • db i

theorem retrieval (j : I) (s : Seed X Y) (db : I → G) :
    sign m j s • (answer m 0 (query m 0 j s) db + answer m 1 (query m 1 j s) db +
      answer m 2 (query m 2 j s) db) = db j := by
  classical
  simp only [answer, ← Finset.sum_add_distrib, ← add_smul, row m j _ s]
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rcases sign_unit m j s with h|h <;> simp [h]

-- The concrete rectangular layout uses one independent state per row and
-- one independent trit per column. No closure assumption is required.
def rev : Server → State → State :=
  ![![0,1,2,3,4,5,6,7], ![5,7,4,6,2,3,0,1], ![1,0,3,2,5,7,4,6]]

theorem rev_pi : ∀ t x, rev t (pi t x) = x := by decide +kernel
theorem pi_rev : ∀ t x, pi t (rev t x) = x := by decide +kernel

def permuteRows {R : Type} (t : Server) (test : R → Bool) : Equiv.Perm (R → State) where
  toFun f r := shift t (test r) (f r)
  invFun f r := if test r then rev t (f r) else f r
  left_inv f := by funext r; simp [shift]; split <;> simp_all [rev_pi]
  right_inv f := by funext r; simp [shift]; split <;> simp_all [pi_rev]

def permuteCols {L : Type} (t : Server) (test : L → Bool) : Equiv.Perm (L → Trit) where
  toFun f l := move t (test l) (f l)
  invFun f l := if test l then f l - t else f l
  left_inv f := by funext l; simp [move]; split <;> simp_all
  right_inv f := by funext l; simp [move]; split <;> simp_all

def grid (R L : Type) [DecidableEq R] [DecidableEq L] :
    Masks (R × L) (R → State) (L → Trit) where
  getX f i := f i.1
  getY f i := f i.2
  a j i := decide (i.1 ≠ j.1)
  b j i := decide (i.2 ≠ j.2)
  hits j i := by simp [Prod.ext_iff]
  active t j := permuteRows t (fun r => decide (r ≠ j.1))
  inactive t := permuteRows t (fun _ => true)
  translate t j := permuteCols t (fun c => decide (c ≠ j.2))
  on _ _ _ _ := rfl
  off _ _ _ := rfl
  trit _ _ _ _ := rfl

#print axioms OneReply.grid

#print axioms OneReply.privacy
#print axioms OneReply.retrieval
end OneReply
namespace OneReply
open scoped Fin.CommRing
set_option maxHeartbeats 1000000

-- A description is a coefficient vector, whether or not the columns are independent.
abbrev Bit := Fin 2
abbrev Binary (P : Type) := (P → Bit) × (P → Bit) × (P × P × P → Bit)
def dot {P R : Type} [Fintype P] [CommRing R] (x f : P → R) := ∑ p, x p * f p
theorem dot_add {P R : Type} [Fintype P] [CommRing R] (x y f : P → R) :
    dot (x + y) f = dot x f + dot y f := by
  simp [dot,add_mul,Finset.sum_add_distrib]
def tensor {P : Type} (a b c : P → Bit) (p : P × P × P) :=
  a p.1 * b p.2.1 * c p.2.2
theorem tensor_eval {P : Type} [Fintype P] (a b c f : P → Bit) :
    dot (tensor a b c) (tensor f f f) = dot a f * dot b f * dot c f := by
  rw [mul_comm (dot a f * dot b f) (dot c f), mul_comm (dot a f) (dot b f), ← mul_assoc]
  simp only [dot, tensor, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

def code (h v w : Bit) : State := ⟨4*h.val+2*w.val+(v+w).val, by omega⟩
def u₁ (t : Server) (x : Bit) := if t=1 then x else 0
def u₂ (t : Server) (x : Bit) := if t=0 then 0 else x
def u₃ (t : Server) (x h v : Bit) :=
  if t=0 then 0 else if t=1 then x*(1+h*v) else x*h*(1+v)
theorem triangular : ∀ (t : Server) (a : Bool) (h v w : Bit),
    let x : Bit := if a then 1 else 0
    code (h+u₁ t x) (v+u₂ t x) (w+u₃ t x h v) = shift t a (code h v w) := by
  decide +kernel

variable {P Q I : Type}

def maskPerm (t : Server) (c a : P → Bit) : Equiv.Perm (Binary P) :=
  let r := if t=1 then a else 0
  let s := if t=0 then 0 else a
  let delta := fun h v => if t=0 then 0 else if t=1 then
    tensor a c c + tensor a h v else tensor a h c + tensor a h v
  { toFun := fun x => (x.1+r,x.2.1+s,x.2.2+delta x.1 x.2.1)
    invFun := fun x => (x.1-r,x.2.1-s,x.2.2-delta (x.1-r) (x.2.1-s))
    left_inv := by rintro ⟨h,v,w⟩; simp
    right_inv := by rintro ⟨h,v,w⟩; simp }

variable [Fintype P] [Fintype Q]
def value (x : Binary P) (f : P → Bit) :=
  code (dot x.1 f) (dot x.2.1 f) (dot x.2.2 (tensor f f f))

theorem mask_eval (t : Server) (c a f : P → Bit) (b : Bool)
    (hc : dot c f = 1) (ha : dot a f = if b then 1 else 0) (x : Binary P) :
    value (maskPerm t c a x) f = shift t b (value x f) := by
  have h := triangular t b (dot x.1 f) (dot x.2.1 f) (dot x.2.2 (tensor f f f))
  fin_cases t <;>
    simp [value, maskPerm, u₁, u₂, u₃, dot_add, tensor_eval, hc, ha,
      mul_add] at h ⊢ <;> exact h

def tritPerm (t : Server) (a : Q → Trit) : Equiv.Perm (Q → Trit) :=
  Equiv.addRight (fun p => t*a p)

theorem trit_eval (t : Server) (a f : Q → Trit) (b : Bool)
    (ha : dot a f = if b then 1 else 0) (x : Q → Trit) :
    dot (tritPerm t a x) f = move t b (dot x f) := by
  change dot (x + fun p => t*a p) f = _
  rw [dot_add]
  have h : dot (fun p => t*a p) f = t * dot a f := by
    simp only [dot, mul_assoc, Finset.mul_sum]
  rw [h, ha]
  cases b <;> simp [move]

def fromControls (f : I → P → Bit) (g : I → Q → Trit)
    (c : P → Bit) (A : I → P → Bit) (B : I → Q → Trit)
    (a b : I → I → Bool)
    (hc : ∀ i, dot c (f i) = 1)
    (ha : ∀ j i, dot (A j) (f i) = if a j i then 1 else 0)
    (hb : ∀ j i, dot (B j) (g i) = if b j i then 1 else 0)
    (hz : ∀ j i, (a j i = false ∧ b j i = false) ↔ i = j) :
    Masks I (Binary P) (Q → Trit) where
  getX x i := value x (f i)
  getY y i := dot y (g i)
  a := a
  b := b
  hits := hz
  active t j := maskPerm t c (A j)
  inactive t := maskPerm t c c
  translate t j := tritPerm t (B j)
  on t j x i := mask_eval t c (A j) (f i) _ (hc i) (ha j i) x
  off t x i := mask_eval t c c (f i) true (hc i) (hc i) x
  trit t j x i := trit_eval t (B j) (g i) _ (hb j i) x

theorem seed_card (P Q : Type) [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] :
    Fintype.card (Seed (Binary P) (Q → Trit)) =
      2^(4*Fintype.card P+2*(Fintype.card P)^3)*3^Fintype.card Q := by
  simp only [Seed, Binary, Bit, Trit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  simp only [← mul_assoc, ← pow_add]
  congr 2
  ring

#print axioms OneReply.fromControls
#print axioms OneReply.seed_card
end OneReply
namespace OneReply

variable {I X Y : Type} (m : Masks I X Y)
variable [Fintype X] [Fintype Y]

theorem uniform_slot (t : Server) (j : I) (stat : Seed X Y → ℕ) :
    ∑ s, stat (query m t j s) = ∑ s, stat s :=
  Equiv.sum_comp (query m t j) stat

-- Each corrupt location spoils at most one seed. Mark any hit, not just decoding errors.
theorem corruption (j : I) (bad : Server → Seed X Y → Bool) :
    (∑ s, if ∃ t, bad t (query m t j s) = true then 1 else 0 : ℕ)
      ≤ ∑ t, ∑ q, if bad t q = true then 1 else 0 := by
  calc
    _ ≤ ∑ s, ∑ t, if bad t (query m t j s) = true then 1 else 0 := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs with h
      · obtain ⟨t, ht⟩ := h
        have key := Finset.single_le_sum
          (f := fun v => if bad v (query m v j s) = true then 1 else (0 : ℕ))
          (fun v _ => Nat.zero_le _) (Finset.mem_univ t)
        simpa only [ht, ite_true] using key
      · exact Nat.zero_le _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      exact uniform_slot m t j (fun q => if bad t q = true then 1 else 0)

theorem small : ∀ t x w y, -2 ≤ C t x y - C t w (y+1) ∧ C t x y - C t w (y+1) ≤ 2 := by
  set_option maxRecDepth 8000 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

#print axioms OneReply.uniform_slot
#print axioms OneReply.corruption
#print axioms OneReply.small
end OneReply
namespace OneReply
-- Index-independent query marginals force a zero mean for the signed multiplier.
-- No structure on the answer alphabet beyond integer coefficient vectors is used.
theorem zero_mean {I S : Type} [Fintype S] [DecidableEq I]
    (q : Server → I → S → S) (a : Server → S → I → ℤ) (eps : I → S → ℤ)
    (marg : ∀ t j k (f : S → ℤ), ∑ s, f (q t j s) = ∑ s, f (q t k s))
    (ident : ∀ j s i, (∑ t, a t (q t j s) i) = if i = j then eps j s else 0)
    (j k : I) (h : j ≠ k) : ∑ s, eps j s = 0 := by
  calc
    _ = ∑ s, ∑ t, a t (q t j s) j := by simp [ident]
    _ = ∑ s, ∑ t, a t (q t k s) j := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := S))]
      exact Finset.sum_congr rfl fun t _ => marg t j k (fun x => a t x j)
    _ = 0 := by simp [ident, h]
#print axioms OneReply.zero_mean
end OneReply
