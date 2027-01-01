import Std

namespace PrivateBatches

/-- Every assignment of the parts has a repeated owner. -/
theorem matchingPair {k : Nat} (owner : Fin (k+1) → Fin k) :
    ∃ i j, i < j ∧ owner i = owner j := by
  classical
  apply Classical.byContradiction
  intro h
  let xs := List.ofFn (fun i => (owner i).val)
  have sub : xs ⊆ List.range k := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    exact List.mem_range.mpr (hi ▸ (owner i).isLt)
  have clean : xs.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have lo : i < k+1 := by simpa [xs] using hi
    have hi' : j < k+1 := by simpa [xs] using hj
    apply h
    refine ⟨⟨i,lo⟩, ⟨j,hi'⟩, lt, Fin.ext ?_⟩
    simpa only [xs, List.getElem_ofFn] using eq
  have bad := clean.length_le_of_subset sub
  simp [xs] at bad
  omega

/-- A fixed path can be absent in some slots. -/
def PathOrdered (s : Nat → Option Nat) : Prop :=
  ∀ i j a b, i ≤ j → s i = some a → s j = some b → a ≤ b

/-- Taking a fixed offset in packets, repeating packets and omitting leaves.
    Packet starts may be irregular and may repeat. -/
theorem inherited {s : Nat → Option Nat} (order : PathOrdered s)
    (start : Nat → Nat) (mono : ∀ i j, i ≤ j → start i ≤ start j)
    (offset : Nat) (keep : Nat → Bool) :
    PathOrdered (fun i => if keep i then s (start i + offset) else none) := by
  intro i j a b h h1 h2
  change (if keep i then s (start i + offset) else none) = some a at h1
  change (if keep j then s (start j + offset) else none) = some b at h2
  split at h1 <;> split at h2
  · exact order _ _ _ _ (Nat.add_le_add_right (mono i j h) offset) h1 h2
  all_goals contradiction

/-- The first n transitions among successive appearances of one path. -/
def changes (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => changes w i + (if w i = w (i+1) then 0 else 1)

theorem transitionBound (w : Nat → Nat) (n : Nat)
    (mono : ∀ i, i < n → w i ≤ w (i+1)) : changes w n ≤ w n := by
  induction n with
  | zero => simp [changes]
  | succ i ih =>
    have prev := ih (fun j h => mono j (by omega))
    have next := mono i (by omega)
    rw [changes]
    split <;> omega

/-- Encode a weakly increasing offset list as a strictly increasing list. -/
theorem encode (i j x y width len : Nat)
    (lt : i < j) (inList : j < len) (order : x ≤ y) (inWindow : y < width) :
    x+i < y+j ∧ y+j < width + len ∧ x+i-i = x ∧ y+j-j = y := by omega

/-- Assumes that every completed group is charged to either a full group
    or a change of window along one path. -/
theorem groupCount (g full window d w size n : Nat)
    (cuts : g ≤ 1 + full + window) (space : full*size ≤ n)
    (movement : window ≤ d*w) :
    g*size ≤ (1+d*w)*size + n := by
  calc
    g*size ≤ (1+d*w+full)*size := Nat.mul_le_mul_right _ (by omega)
    _ = (1+d*w)*size + full*size := Nat.add_mul _ _ _
    _ ≤ (1+d*w)*size + n := Nat.add_le_add_left space _

/-- Width .17 leaves positive slack above 1/6. -/
theorem slack (m : Nat) (hm : 0 < m) : 100*m < 17*(6*m) := by omega

#print axioms matchingPair
#print axioms inherited
#print axioms transitionBound
#print axioms encode
#print axioms groupCount
#print axioms slack
end PrivateBatches
