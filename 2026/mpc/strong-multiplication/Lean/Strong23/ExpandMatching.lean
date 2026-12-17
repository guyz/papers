module
public import Strong23.ExpandFourier
public import Strong23.Bipartite

/-! The replacement by cubic bipartite blocks. The three matchings and
the bounded partitions for the three color pairs are given explicitly. -/
@[expose] public section
namespace Strong23
namespace Expand
open Fintype

abbrev Slot := ZMod 8
abbrev Edge (L : ℕ) := Vec L × Slot × Slot
abbrev Port (L : ℕ) := Vec L × Slot
variable {L : ℕ}

theorem edgeCard (L : ℕ) [NeZero L] : card (Edge L) = 64 * L^2 := by
  rw [card_prod, vecCard, card_prod, ZMod.card]
  ring

/-- Even slots are outgoing. Each odd slot is the corresponding incoming one. -/
def outgoing (i : Slot) : Bool := decide (i.val % 2 = 0)
def partner (i : Slot) : Slot := if outgoing i then i+1 else i-1

theorem partnerTwice : ∀ i : Slot, partner (partner i) = i := by decide
theorem partnerOut : ∀ i : Slot, outgoing (partner i) = !outgoing i := by decide

def route (i : Slot) : Equiv.Perm (Vec L) :=
  if i = 0 then shiftX else if i = 2 then shiftY else if i = 4 then shearX else shearY

def step (i : Slot) : Equiv.Perm (Vec L) :=
  if outgoing i then route i else (route (partner i)).symm

theorem stepBack (i : Slot) : step (L := L) (partner i) = (step i).symm := by
  cases e : outgoing i <;> simp [step, partnerTwice, partnerOut, e]

def swapPort (p : Port L) : Port L := (step p.2 p.1, partner p.2)

theorem swapTwice (p : Port L) : swapPort (swapPort p) = p := by
  simp [swapPort, stepBack, partnerTwice]

def diagonal (k : Edge L) : Edge L :=
  if k.2.1 = k.2.2 then
    (step k.2.1 k.1, partner k.2.1, partner k.2.1) else k

theorem diagonalTwice (k : Edge L) : diagonal (diagonal k) = k := by
  rcases k with ⟨x,i,j⟩
  by_cases e : i = j
  · subst j
    simp [diagonal, stepBack, partnerTwice]
  · simp [diagonal, e]

def matching (L : ℕ) : Matching (Edge L) where
  xy := ⟨diagonal, diagonal, diagonalTwice, diagonalTwice⟩
  xz := Equiv.addRight (0,1,0)
  yz := Equiv.addRight (0,0,1)

def start (p : Port L) : Port L := if outgoing p.2 then p else swapPort p

theorem start_swap (p : Port L) : start (swapPort p) = start p := by
  have h : outgoing (swapPort p).2 = !outgoing p.2 := partnerOut _
  cases e : outgoing p.2 <;> simp [start, swapTwice, h, e]

theorem start_inj {p q : Port L} (h : start p = start q)
    (e : outgoing p.2 = outgoing q.2) : p = q := by
  cases b : outgoing q.2
  · have hs : swapPort p = swapPort q := by simpa [start, e, b] using h
    simpa [swapTwice] using congrArg swapPort hs
  · simpa [start, e, b] using h

def code (p : Port L) : Edge L := (p.1,p.2,0)

theorem partitionSize [NeZero L] (tag : Edge L → Port L) (free : Edge L → Slot)
    (h : ∀ a b, tag a = tag b → free a = free b → a = b) (k : Edge L) :
    (Finset.univ.filter fun a => code (start (tag a)) = k).card ≤ 16 := by
  let idx := fun a : Edge L => (outgoing (tag a).2, free a)
  have c : (Finset.univ : Finset (Bool × Slot)).card = 16 := by
    rw [Finset.card_univ, card_prod, card_bool, ZMod.card]
  rw [← c]
  apply Finset.card_le_card_of_injOn idx (fun _ _ => Finset.mem_univ _)
  intro a ha b hb hab
  have e := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have e' : start (tag a) = start (tag b) :=
    congrArg (fun u : Edge L => (u.1,u.2.1)) e
  exact h a b (start_inj e' (congrArg Prod.fst hab)) (congrArg Prod.snd hab)

/-- XY and XZ are confined to two paired rows, identified by their outgoing
port. The same argument with columns works for XY and YZ. -/
def rows (L : ℕ) [NeZero L] : Matching.Partition (matching L).xy (matching L).xz where
  block k := code (start (k.1,k.2.2))
  same := by
    rintro ⟨x,i,j⟩
    by_cases h : i = j
    · subst j
      simp only [matching, Equiv.coe_fn_mk, diagonal, ite_true,
        Equiv.addRight_symm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, neg_zero, add_zero]
      exact congrArg code (start_swap (x,i)).symm
    · simp [matching, diagonal, h]
  small k := partitionSize (fun a => (a.1,a.2.2)) (fun a => a.2.1)
    (fun _ _ h e => Prod.ext (Prod.mk.inj h).1 (Prod.ext e (Prod.mk.inj h).2)) k

def columns (L : ℕ) [NeZero L] : Matching.Partition (matching L).xy (matching L).yz where
  block k := code (start (k.1,k.2.1))
  same := by
    rintro ⟨x,i,j⟩
    by_cases h : i = j
    · subst j
      simp only [matching, Equiv.coe_fn_mk, diagonal, ite_true,
        Equiv.addRight_symm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, neg_zero, add_zero]
      exact congrArg code (start_swap (x,i)).symm
    · simp [matching, diagonal, h]
  small k := partitionSize (fun a => (a.1,a.2.1)) (fun a => a.2.2)
    (fun _ _ h e => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj h).2 e)) k

/-- XZ and YZ preserve the index sum in the black half of a block. -/
def sums (L : ℕ) [NeZero L] : Matching.Partition (matching L).xz (matching L).yz where
  block k := (k.1, k.2.1 + k.2.2, 0)
  same := by
    rintro ⟨x,i,j⟩
    simp [matching]
    ring
  small k := by
    have c : (Finset.univ : Finset Slot).card ≤ 16 := by
      rw [Finset.card_univ, ZMod.card]
      decide
    refine le_trans (Finset.card_le_card_of_injOn (fun a : Edge L => a.2.1)
      (fun _ _ => Finset.mem_univ _) ?_) c
    rintro ⟨x,i,j⟩ ha ⟨y,u,v⟩ hb ei
    have e := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    change i = u at ei
    subst u
    simp at e
    exact Prod.ext e.1 (Prod.ext rfl e.2)

def partitions (L : ℕ) [NeZero L] : (matching L).Partitions where
  x := rows L
  y := columns L
  z := sums L

end Expand
end Strong23
