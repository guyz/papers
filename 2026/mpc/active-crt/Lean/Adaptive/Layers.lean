module
public import Adaptive.Signals

/-!
# Visible masked products in a parallel layer

At position j, the most recent j−i wires may depend on as yet
uncommitted replies. A gate that uses none of those wires can send
its masked product immediately. The transcript exposes the longest
initial segment satisfying this wiring condition. In particular a
rushing king sees every product of a parallel layer before choosing
the first reply in that layer.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Signals
open Circuit Gates

variable {J : Type}

/-- Every wire reference in this argument has index at least k. -/
def ReadsFrom (k : ℕ) : Arg → Prop
| .literal _ => True
| .wire n => k ≤ n
| .plus n m | .minus n m => k ≤ n ∧ k ≤ m

instance (k : ℕ) (a : Arg) : Decidable (ReadsFrom k a) := by
  cases a <;> simp only [ReadsFrom] <;> infer_instance

def OpenAt (i j : ℕ) (o : Instruction J) : Prop :=
  ReadsFrom (j-i) o.left ∧ ReadsFrom (j-i) o.right

instance (i j : ℕ) (o : Instruction J) : Decidable (OpenAt i j o) := by
  unfold OpenAt
  infer_instance

theorem ReadsFrom.mono {a : Arg} {k l : ℕ} (h : ReadsFrom k a) (le : l ≤ k) :
    ReadsFrom l a := by
  cases a <;> simp only [ReadsFrom] at h ⊢ <;> omega

theorem ReadsFrom.zero (a : Arg) : ReadsFrom 0 a := by
  cases a <;> simp [ReadsFrom]

theorem OpenAt.mono {o : Instruction J} {i j i' : ℕ} (h : OpenAt i j o) (le : i ≤ i') :
    OpenAt i' j o :=
  ⟨h.1.mono (by omega), h.2.mono (by omega)⟩

theorem openAtPrior {i j : ℕ} (le : j ≤ i) (o : Instruction J) : OpenAt i j o := by
  rw [OpenAt, Nat.sub_eq_zero_of_le le]
  exact ⟨ReadsFrom.zero _, ReadsFrom.zero _⟩

/-- Scan the remaining program from its absolute position j, with
the replies for the first i gates fixed. -/
def scan (i j : ℕ) : Code J → ℕ
| [] => 0
| o :: os => if OpenAt i j o then scan i (j+1) os + 1 else 0

def available (os : Code J) (i : ℕ) : ℕ := scan i 0 os

theorem scan_spec (os : Code J) (i j k : ℕ) :
    k ≤ scan i j os ↔ k ≤ os.length ∧
      ∀ d < k, ∀ o, os[d]? = some o → OpenAt i (j+d) o := by
  induction os generalizing j k with
  | nil =>
    cases k <;> simp [scan]
  | cons o os ih =>
    cases k with
    | zero => simp
    | succ k =>
      have head : k+1 ≤ scan i j (o :: os) ↔ OpenAt i j o ∧ k ≤ scan i (j+1) os := by
        by_cases h : OpenAt i j o <;> simp [scan, h]
      rw [head, ih, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨ok, le, rest⟩
        refine ⟨le, ?_⟩
        rintro (_|d) hd a e
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at e
          subst a
          exact ok
        · rw [show j + (d+1) = j+1+d by omega]
          exact rest d (by omega) a e
      · rintro ⟨le, all⟩
        refine ⟨all 0 (by omega) o rfl, le, ?_⟩
        intro d hd a e
        rw [show j+1+d = j + (d+1) by omega]
        exact all (d+1) (by omega) a e

/-- A prefix is visible precisely when every instruction it contains
can use the already committed wires. -/
theorem available_spec (os : Code J) (i k : ℕ) :
    k ≤ available os i ↔ k ≤ os.length ∧
      ∀ j < k, ∀ o, os[j]? = some o → OpenAt i j o := by
  simpa only [available, zero_add] using scan_spec os i 0 k

theorem available_le (os : Code J) (i : ℕ) : available os i ≤ os.length :=
  ((available_spec os i _).mp le_rfl).1

theorem available_mono (os : Code J) : Monotone (available os) := by
  intro i i' le
  obtain ⟨len, ok⟩ := (available_spec os i _).mp le_rfl
  exact (available_spec os i' _).mpr ⟨len, fun j hj o e => (ok j hj o e).mono le⟩

/-- It is enough to check the new layer. All positions before the
layer are available unconditionally. -/
theorem layer_visible (os : Code J) {i k : ℕ} (len : k ≤ os.length)
    (ready : ∀ j, i ≤ j → j < k → ∀ o, os[j]? = some o → OpenAt i j o) :
    k ≤ available os i := by
  apply (available_spec os i k).mpr
  refine ⟨len, ?_⟩
  intro j hj o e
  rcases le_total j i with prior | fresh
  · exact openAtPrior prior o
  · exact ready j fresh hj o e

theorem lt_available (os : Code J) {i : ℕ} (hi : i < os.length) :
    i < available os i :=
  layer_visible os (k := i+1) hi (fun _ _ hj o _ => openAtPrior (by omega) o)

theorem available_eq_length (os : Code J) {i : ℕ} (hi : os.length ≤ i) :
    available os i = os.length := by
  apply le_antisymm (available_le os i)
  exact layer_visible os le_rfl (fun _ _ hj o _ => openAtPrior (by omega) o)

/-- The two states may differ on precisely the recent wires that
the argument cannot read. -/
theorem ReadsFrom.agree {k : ℕ} {a : Arg} (ok : ReadsFrom k a) {x x' : Wires}
    (same : ∀ l, k ≤ l → x' l = x l) : a.read x' = a.read x := by
  cases a with
  | literal => rfl
  | wire n => exact same n ok
  | plus n m => exact congrArg₂ (· + ·) (same n ok.1) (same m ok.2)
  | minus n m => exact congrArg₂ (· - ·) (same n ok.1) (same m ok.2)

/-- At absolute position j, fixing the first i replies leaves the
most recent j−i wires unrestricted. Pushing another result increases
that number only after the committed prefix ends. -/
theorem scanProducts (os : Code J) (z z' : Row J) (i j : ℕ)
    (eq : ∀ o ∈ os.take (i-j), z' o.key = z o.key)
    (v : J → Tape) (x x' : Wires) (same : ∀ l, j-i ≤ l → x' l = x l) :
    (main z' v x' os).take (scan i j os) = (main z v x os).take (scan i j os) := by
  induction os generalizing j x x' with
  | nil => rfl
  | cons o os ih =>
    by_cases ready : OpenAt i j o
    · have head : factors o x' = factors o x :=
        Factors.ext (ready.1.agree same) (ready.2.agree same)
      rw [scan, ite_eq_left ready, main, main, List.take_succ_cons, List.take_succ_cons, head]
      refine congrArg (List.cons _) (ih (j+1) ?_ _ _ ?_)
      · intro a ha
        by_cases prior : j < i
        · apply eq
          rw [show i-j = i-(j+1)+1 by omega, List.take_succ_cons]
          exact List.mem_cons_of_mem _ ha
        · rw [show i-(j+1) = 0 by omega] at ha
          simp at ha
      · rintro (_|l) hl
        · have fixed := eq o (by
            rw [show i-j = i-(j+1)+1 by omega, List.take_succ_cons]
            exact List.mem_cons_self)
          simp only [next, push, fixed]
        · exact same l (by omega)
    · simp [scan, ready]

theorem availableProducts (os : Code J) (z z' : Row J) (i : ℕ)
    (eq : ∀ o ∈ os.take i, z' o.key = z o.key) (v : J → Tape) (x : Wires) :
    (main z' v x os).take (available os i) = (main z v x os).take (available os i) :=
  scanProducts os z z' i 0 eq v x x (fun _ _ => rfl)

end CRTActive.Signals
