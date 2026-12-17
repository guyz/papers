module
public import Strong23.Access
public import Strong23.Ordinary

/-! The two edge positions read at each vertex lie in the same block. A
coalition meeting all inputs for one label must already meet all assignments
on some single block. Constant players have an additional empty block. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical
namespace Matching
namespace Partitions

variable {H Q : Type} [Fintype H] [DecidableEq H] {g : Matching H} (d : g.Partitions)

def pair : (i : Wing) → Partition (g.first i) (g.second i)
  | .x => d.x
  | .y => d.y
  | .z => d.z

def blockOf (i : Wing) (k : H) : Option H := some ((d.pair i).block k)

theorem joined (i : Wing) (v : Vertex H) :
    d.blockOf i (position (g.first i) v) = d.blockOf i (position (g.second i) v) := by
  rcases v with ⟨_ | _,k⟩
  · rfl
  · have e := (d.pair i).same ((g.first i).symm k)
    rw [Equiv.apply_symm_apply] at e
    exact congrArg some e

abbrev Places (i : Wing) (c : Option H) := {k : H // d.blockOf i k = c}

theorem bounded (i : Wing) (c : Option H) : card (d.Places i c) ≤ 16 := by
  rw [card_subtype]
  cases c with
  | none => simp [blockOf]
  | some k => simpa [blockOf] using (d.pair i).small k

abbrev Values (i : Wing) (c : Option H) (Q : Type) := d.Places i c → Pair (Symb Q)

def project (i : Wing) (c : Option H) (x : Input H Q) : d.Values i c Q := fun k => x k.val

def fill (i : Wing) (c : Option H) (w : d.Values i c Q) : Input H Q :=
  fun k => if h : d.blockOf i k = c then w ⟨k,h⟩ else ((none,none),(none,none))

def paste (i : Wing) (w : ∀ c, d.Values i c Q) : Input H Q :=
  fun k => w (d.blockOf i k) ⟨k,rfl⟩

theorem project_paste (i : Wing) (w : ∀ c, d.Values i c Q) (c : Option H) :
    d.project i c (d.paste i w) = w c := by
  funext k
  rcases k with ⟨k,rfl⟩
  rfl

theorem reads (i : Wing) (x : Input H Q) (v : Vertex H) :
    let c := d.blockOf i (position (g.first i) v)
    g.readAt i v (d.fill i c (d.project i c x)) = g.readAt i v x := by
  simp [readAt, fill, project, (d.joined i v).symm]

variable {root : Vertex H} [DecidableEq Q]

def branch (i : Wing) : Player root Q → Option H
  | .inl ⟨_,r⟩ => d.blockOf i (position (g.first i) r.val.1)
  | .inr _ => none

def leaf (l : Tag) (c : Option H) (w : d.Values l.2 c Q) (p : Player root Q) : Prop :=
  d.branch l.2 p = c ∧ p ∈ g.survivor root (l,d.fill l.2 c w)

theorem leaf_project (l : Tag) (x : Input H Q) (c : Option H) (p : Player root Q) :
    d.leaf l c (d.project l.2 c x) p ↔ d.branch l.2 p = c ∧ p ∈ g.survivor root (l,x) := by
  unfold leaf
  refine and_congr_right fun h => ?_
  subst c
  rcases p with ⟨b,r⟩ | s
  · simp [survivor,sees,branch,d.reads]
  · rfl

variable (root : Vertex H)

theorem alternatives (E : Set (Player root Q)) (l : Tag) :
    (∃ c, ∀ a, ∃ p ∈ E, d.leaf l c a p) ↔
    ∀ x, ∃ p ∈ E, p ∈ g.survivor root (l,x) := by
  constructor
  · rintro ⟨c,h⟩ x
    obtain ⟨p,hp,w⟩ := h (d.project l.2 c x)
    exact ⟨p,hp,((d.leaf_project l x c p).mp w).2⟩
  · intro hall
    by_contra! hn
    choose w hw using hn
    let x := d.paste l.2 w
    obtain ⟨p,hp,hx⟩ := hall x
    let c := d.branch l.2 p
    have he := (d.leaf_project l x c p).mpr ⟨rfl,hx⟩
    rw [show d.project l.2 c x = w c from d.project_paste _ w c] at he
    exact hw c p hp he

variable [Fintype Q]

def formula : Formula (Player root Q) where
  L := Tag
  C _ := Option H
  A l c := d.Values l.2 c Q
  finL := inferInstance
  finC _ := inferInstance
  finA _ _ := inferInstance
  leaf := d.leaf

theorem correct (E : Set (Player root Q)) :
    (d.formula root).holds E ↔ ¬ g.corrupt root E := by
  change (∀ l, ∃ c, ∀ a, ∃ p ∈ E, d.leaf l c a p) ↔ _
  rw [g.qualifies]
  simp only [d.alternatives, Index, Prod.forall]

omit [DecidableEq Q] in
theorem valuesBound (i : Wing) (c : Option H) :
    card (d.Values i c Q) ≤ (card Q + 1)^64 := by
  rw [card_fun]
  have e : card (Pair (Symb Q)) = (card Q + 1)^4 := by
    simp only [Pair,Symb,card_prod,card_option]
    ring
  rw [e, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by have := d.bounded i c; omega)

theorem leafBound (l : Tag) (p : Player root Q) :
    (∑ c, ∑ a : d.Values l.2 c Q, if d.leaf l c a p then 1 else 0) ≤ (card Q + 1)^64 := by
  apply le_trans (b := ∑ c, if d.branch l.2 p = c then (card Q + 1)^64 else 0)
  · refine Finset.sum_le_sum fun c _ => ?_
    by_cases h : d.branch l.2 p = c
    · rw [ite_eq_left h]
      refine le_trans (b := ∑ _ : d.Values l.2 c Q, (1 : ℕ)) ?_ ?_
      · exact Finset.sum_le_sum fun a _ => by split <;> omega
      · simpa using d.valuesBound (Q := Q) l.2 c
    · simp [leaf,h]
  · simp

theorem sizeBound :
    (d.formula (Q := Q) root).size ≤ 6 * (card Q + 1)^64 * card (Player root Q) := by
  change (∑ l : Tag, ∑ c, ∑ a : d.Values l.2 c Q, ∑ p : Player root Q,
    if d.leaf l c a p then 1 else 0) ≤ _
  refine le_trans (b := ∑ _ : Tag, ∑ _ : Player root Q, (card Q + 1)^64) ?_ ?_
  · refine Finset.sum_le_sum fun l _ => ?_
    simp_rw [Finset.sum_comm (f := fun (a : d.Values l.2 _ Q) (p : Player root Q) =>
      if d.leaf l _ a p then 1 else 0)]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ => d.leafBound root l p
  · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, tagCard]
    exact le_of_eq (by ring)

theorem ordinary (K : Type) [Field K] :
    ∃ s : Ordinary (Player root Q) K (fun E => ¬g.corrupt root E),
      s.size = (d.formula (Q := Q) root).size := by
  have he : (d.formula (Q := Q) root).holds = fun E => ¬g.corrupt root E :=
    funext fun E => propext (d.correct _ E)
  rw [← he]
  exact (d.formula root).ordinary K ⟨(false,Wing.x)⟩ (fun _ _ => ⟨fun _ => ((none,none),(none,none))⟩)

end Partitions
end Matching
end Strong23
