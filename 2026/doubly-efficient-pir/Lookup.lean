import Std
/-!
The fixed-XOR decoding calculation. The label type may contain the slice,
field reduction and destination, and a public support pattern. The same
label may occur more than once in the list. The address picks a stored
function, whose input is a record, not the target.
-/
namespace Lookup
variable {I L J : Type}

def parity (xs : List I) (f : I → Bool) : Bool :=
  xs.foldr (fun x b => f x ^^ b) false

theorem linear (xs : List I) (f g : I → Bool) :
    parity xs (fun x => f x ^^ g x) = (parity xs f ^^ parity xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x ^^ g x ^^ parity xs (fun y => f y ^^ g y)) =
        (f x ^^ parity xs f ^^ (g x ^^ parity xs g))
    rw [ih]
    simp only [Bool.xor_assoc]
    rw [Bool.xor_left_comm (g x) (parity xs f)]

theorem scale (xs : List I) (b : Bool) (f : I → Bool) :
    parity xs (fun x => b && f x) = (b && parity xs f) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih =>
    change ((b && f x) ^^ parity xs (fun y => b && f y)) = (b && (f x ^^ parity xs f))
    rw [ih]
    cases b <;> simp

theorem empty (xs : List I) (f : I → Bool) (hp : ∀ i ∈ xs, f i = false) :
    parity xs f = false := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    change (f i ^^ parity l f) = false
    rw [hp i (by simp), ih (by intro a ha; exact hp a (by simp [ha]))]
    rfl

theorem exchange (xs : List I) (ys : List J) (f : I → J → Bool) :
    parity xs (fun i => parity ys (f i)) =
    parity ys (fun j => parity xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (empty ys (fun _ => false) (by simp)).symm
  | cons x l ih =>
    change (parity ys (f x) ^^ parity l (fun i => parity ys (f i))) =
      parity ys (fun j => f x j ^^ parity l (fun i => f i j))
    rw [ih, linear]

variable [DecidableEq I]

theorem unit (xs : List I) (db : I → Bool) (a : I)
    (mem : a ∈ xs) (nd : xs.Nodup) :
    parity xs (fun i => db i && decide (i = a)) = db a := by
  induction xs with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    change ((db x && decide (x = a)) ^^ parity l (fun i => db i && decide (i = a))) = db a
    by_cases h : x = a
    · subst x
      have hz : ∀ i ∈ l, (db i && decide (i = a)) = false := by
        intro i hi
        have z : i ≠ a := by intro eq; subst i; exact ne hi
        simp [z]
      rw [empty _ _ hz]
      simp
    · have ha := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      rw [ih ha nd']
      simp [h]

def store (records : List I) (db : I → Bool)
    (kernel : L → J → I → Bool) (l : L) (a : J) :=
  parity records (fun z => db z && kernel l a z)

theorem retrieve (records : List I) (db : I → Bool) (labels : List L)
    (kernel : L → J → I → Bool) (addr : L → J) (weight : L → Bool)
    (a : I) (mem : a ∈ records) (nd : records.Nodup)
    (coeff : ∀ z, parity labels (fun l => weight l && kernel l (addr l) z) = decide (z = a)) :
    parity labels (fun l => weight l && store records db kernel l (addr l)) = db a := by
  let f := fun (l : L) (z : I) => weight l && (db z && kernel l (addr l) z)
  have h : ∀ l, (weight l && store records db kernel l (addr l)) = parity records (f l) :=
    fun l => (scale records (weight l) (fun z => db z && kernel l (addr l) z)).symm
  simp only [h]
  rw [exchange labels records f]
  have hc : ∀ z, parity labels (fun l => f l z) = (db z && decide (z = a)) := by
    intro z
    unfold f
    simp only [Bool.and_left_comm (weight _) (db z)]
    rw [scale, coeff]
  simp only [hc]
  exact unit records db a mem nd

#print axioms Lookup.retrieve
end Lookup
