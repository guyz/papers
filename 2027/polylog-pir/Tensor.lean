import Std

/- Indices of a monomial in the sparse tensor, using the alphabet order
   in the rectangular circuit proof. -/
namespace Thin

abbrev Cell := Fin 5 × Fin 4 × Fin 3

def table (a : Fin 5) (b : Fin 4) (c : Fin 3) : Bool :=
  let p := ((a == 0 || a == 1) && (b == 2 || b == 0) && c == 0)
  let q := ((a == 0 || a == 2) && b == 3 && (c == 0 || c == 2))
  let r := ((a == 0 || a == 3) && (b == 2 || b == 1) && c == 1)
  let s := ((a == 0 || a == 4) && (b == 3 || b == 1) && (c == 1 || c == 2))
  let t := (a == 0 && (b == 2 || b == 3) && (c == 0 || c == 1))
  xor p (xor q (xor r (xor s t)))

def traceTerm (a : Fin 5) (b : Fin 4) (c : Fin 3) : Bool :=
  (a == 0 && b == 0 && c == 0) ||
  (a == 1 && b == 2 && c == 0) ||
  (a == 2 && b == 3 && c == 0) ||
  (a == 3 && b == 2 && c == 1) ||
  (a == 4 && b == 3 && c == 1) ||
  (a == 0 && b == 1 && c == 2)

def lhs (u : Cell) := table u.1 u.2.1 u.2.2
def rhs (u : Cell) := traceTerm u.1 u.2.1 u.2.2
def ja (u : Cell) : Nat := if u.1 == 0 then 0 else 1
def jb (u : Cell) : Nat := if u.2.1.val ≥ 2 then 1 else 0
def kb (u : Cell) : Nat := if u.2.1 == 1 then 1 else 0
def kc (u : Cell) : Nat := if u.2.2 == 2 then 1 else 0

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem localWeight :
    ∀ a : Fin 5, ∀ b : Fin 4, ∀ c : Fin 3,
      let u : Cell := (a,b,c)
      (lhs u = true → 2 * jb u + kb u ≤ 2 * ja u + kc u) ∧
      (rhs u = true ↔ lhs u = true ∧ 2 * jb u + kb u = 2 * ja u + kc u) := by
  decide

def weight (g : Cell → Nat) (us : List Cell) : Nat := (us.map g).sum

theorem consWeight (g : Cell → Nat) (u : Cell) (us : List Cell) :
    weight g (u :: us) = g u + weight g us := by
  simp [weight]

theorem weighted (us : List Cell) :
    (us.all lhs = true → 2 * weight jb us + weight kb us ≤ 2 * weight ja us + weight kc us) ∧
    (us.all rhs = true ↔ us.all lhs = true ∧
      2 * weight jb us + weight kb us = 2 * weight ja us + weight kc us) := by
  induction us with
  | nil => simp [weight]
  | cons u us ih =>
    have h := localWeight u.1 u.2.1 u.2.2
    change (lhs u = true → 2 * jb u + kb u ≤ 2 * ja u + kc u) ∧
      (rhs u = true ↔ lhs u = true ∧ 2 * jb u + kb u = 2 * ja u + kc u) at h
    simp only [List.all_cons, Bool.and_eq_true, consWeight]
    constructor
    · rintro ⟨hu,hv⟩
      have h₁ := h.1 hu
      have h₂ := ih.1 hv
      omega
    · constructor
      · rintro ⟨hu,hv⟩
        obtain ⟨h1,h2⟩ := h.2.mp hu
        obtain ⟨h3,h4⟩ := ih.2.mp hv
        exact ⟨⟨h1,h3⟩,by omega⟩
      · rintro ⟨⟨hu,hv⟩,he⟩
        have h₁ := h.1 hu
        have h₂ := ih.1 hv
        exact ⟨h.2.mpr ⟨hu,by omega⟩,ih.2.mpr ⟨hv,by omega⟩⟩

theorem restrictedTensor (us : List Cell)
    (middle : weight ja us = weight jb us)
    (outer : weight kb us = weight kc us) :
    us.all lhs = us.all rhs := by
  have h := (weighted us).2
  rw [middle, outer] at h
  cases h1 : us.all lhs <;> cases h2 : us.all rhs <;> simp only [h1,h2] at h <;> simp_all

#print axioms restrictedTensor
end Thin
