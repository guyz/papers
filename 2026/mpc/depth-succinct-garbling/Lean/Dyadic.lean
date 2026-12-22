import Std

/- Each crossing is assigned to one split in a power-of-two time tree.
   At either endpoint, possible bundles are indexed by ancestor height. -/
namespace Dyadic

def Split (i j h : Nat) : Prop :=
  i / 2^h ≠ j / 2^h ∧ i / 2^(h+1) = j / 2^(h+1)

theorem halve (i h : Nat) : i / 2^(h+1) = i / 2^h / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem sharedAbove {i j h k : Nat} (s : Split i j h) (le : h < k) :
    i / 2^k = j / 2^k := by
  obtain ⟨d, hd⟩ : ∃ d, k = h + 1 + d := ⟨k - (h+1), by omega⟩
  rw [hd, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, s.2]

theorem unique {i j h k : Nat} (s : Split i j h) (r : Split i j k) : h = k := by
  by_cases a : h < k
  · exact False.elim (r.1 (sharedAbove s a))
  by_cases b : k < h
  · exact False.elim (s.1 (sharedAbove r b))
  omega

theorem existsOfSame {i j d : Nat} (neq : i ≠ j)
    (same : i / 2^d = j / 2^d) : ∃ h, h < d ∧ Split i j h := by
  induction d with
  | zero => simp [neq] at same
  | succ d ih =>
    by_cases e : i / 2^d = j / 2^d
    · obtain ⟨h, hh, sh⟩ := ih e
      exact ⟨h, by omega, sh⟩
    · exact ⟨d, Nat.lt_succ_self d, e, same⟩

theorem route {i j d : Nat} (ij : i < j) (bound : j < 2^d) :
    ∃ h, h < d ∧ Split i j h ∧ ∀ k, Split i j k → h = k := by
  have same : i / 2^d = j / 2^d := by
    rw [Nat.div_eq_of_lt (Nat.lt_trans ij bound), Nat.div_eq_of_lt bound]
  obtain ⟨h, hh, sh⟩ := existsOfSame (Nat.ne_of_lt ij) same
  exact ⟨h, hh, sh, fun _ sk => unique sh sk⟩

theorem sides {i j h : Nat} (ij : i < j) (s : Split i j h) :
    i / 2^h = 2 * (i / 2^(h+1)) ∧ j / 2^h = 2 * (i / 2^(h+1)) + 1 := by
  obtain ⟨neq, eq⟩ := s
  rw [halve, halve] at eq
  rw [halve]
  have le : i / 2^h ≤ j / 2^h := Nat.div_le_div_right (Nat.le_of_lt ij)
  omega

def possible (times height : Nat) : List (Nat × Nat) :=
  (List.range times).flatMap fun i => (List.range height).map fun h => (i, h)

theorem possibleCount (times height : Nat) :
    (possible times height).length = times * height := by
  induction times with
  | zero => simp [possible]
  | succ t ih =>
    unfold possible at *
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]
    simp

theorem bundleCount {times height : Nat} (keys : List (Nat × Nat))
    (uniqueKeys : keys.Nodup)
    (inRange : ∀ x ∈ keys, x.1 < times ∧ x.2 < height) :
    keys.length ≤ times * height := by
  rw [← possibleCount]
  apply uniqueKeys.length_le_of_subset
  rintro ⟨i, h⟩ hx
  have w := inRange (i, h) hx
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr w.1, ?_⟩
  exact List.mem_map.mpr ⟨h, List.mem_range.mpr w.2, rfl⟩

def slots (width x : Nat) : Nat := (x + width - 1) / width * width

theorem padding {width : Nat} (pos : 0 < width) (x : Nat) :
    x ≤ slots width x ∧ slots width x ≤ x + (width - 1) := by
  have e := Nat.div_add_mod (x + width - 1) width
  have b := Nat.mod_lt (x + width - 1) pos
  unfold slots
  rw [Nat.mul_comm]
  omega

theorem allBundles {width : Nat} (pos : 0 < width) (xs : List Nat) :
    (xs.map (slots width)).sum ≤ xs.sum + xs.length * (width - 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have b := (padding pos x).2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem twoLegs {width count depth edges : Nat} (pos : 0 < width)
    (outgoing incoming : List Nat)
    (sourceCount : outgoing.length ≤ count * depth)
    (targetCount : incoming.length ≤ count * depth)
    (sourceEdges : outgoing.sum = edges)
    (targetEdges : incoming.sum = edges) :
    (outgoing.map (slots width)).sum + (incoming.map (slots width)).sum ≤
      2 * edges + 2 * (count * depth * (width - 1)) := by
  have h1 := allBundles pos outgoing
  have h2 := allBundles pos incoming
  have c1 := Nat.mul_le_mul_right (width - 1) sourceCount
  have c2 := Nat.mul_le_mul_right (width - 1) targetCount
  omega

end Dyadic

#print axioms Dyadic.route
#print axioms Dyadic.sides
#print axioms Dyadic.bundleCount
#print axioms Dyadic.twoLegs
