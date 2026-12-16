import Std

/- The two colours mark selected leaves. Each node stores an abstract
   number of distinct labels. No implementations of the labels, matrices,
   arithmetic on curves, or running-time model are part of the statement. -/
namespace MergeAudit

inductive Kind where
  | left | right | other

inductive Tree where
  | leaf (kind : Kind) (labels : Nat)
  | join (l r : Tree) (labels : Nat)

open Tree

def count : Tree → Nat
  | leaf _ c | join _ _ c => c

def lefts : Tree → Nat
  | leaf .left _ => 1
  | leaf _ _ => 0
  | join l r _ => lefts l + lefts r

def rights : Tree → Nat
  | leaf .right _ => 1
  | leaf _ _ => 0
  | join l r _ => rights l + rights r

def covered (k : Nat) (t : Tree) : Prop := k ≤ lefts t ∨ k ≤ rights t

/- Fin (2^s) enumerates assignments to s bits. The two injections are
   separate. They need not give an injection on the joint assignments. -/
def injects (s labels : Nat) : Prop :=
  ∃ f : Fin (2^s) → Fin labels, Function.Injective f

def separated (k : Nat) (t : Tree) : Prop :=
  ¬ covered k t → injects (lefts t) (count t) ∧ injects (rights t) (count t)

def throughout (k : Nat) : Tree → Prop
  | leaf a c => separated k (leaf a c)
  | join l r c => separated k (join l r c) ∧ throughout k l ∧ throughout k r

inductive Siblings (l r : Tree) : Tree → Prop where
  | here (c) : Siblings l r (join l r c)
  | inLeft {a} (b c) : Siblings l r a → Siblings l r (join a b c)
  | inRight {b} (a c) : Siblings l r b → Siblings l r (join a b c)

theorem labelCount {s m : Nat} (h : injects s m) : 2^s ≤ m := by
  obtain ⟨f, hf⟩ := h
  have hd : ((List.finRange (2^s)).map f).Nodup :=
    (List.nodup_finRange _).map f (fun _ _ hne => hf.ne hne)
  have hs : (List.finRange (2^s)).map f ⊆ List.finRange m :=
    fun _ _ => List.mem_finRange _
  simpa using hd.length_le_of_subset hs

theorem rootSeparated {k : Nat} {t : Tree} (h : throughout k t) : separated k t := by
  cases t with
  | leaf _ _ => exact h
  | join _ _ _ => exact h.1

def large (k : Nat) (l r : Tree) : Prop :=
  2^k ≤ count l * count r ∧
  (2^((k+1)/2) ≤ count l ∨ 2^((k+1)/2) ≤ count r)

theorem atMerge {k : Nat} {l r : Tree} {c : Nat}
    (hc : covered k (join l r c))
    (hl : throughout k l) (hr : throughout k r)
    (nl : ¬covered k l) (nr : ¬covered k r) : large k l r := by
  obtain ⟨hl1, hl2⟩ := rootSeparated hl nl
  obtain ⟨hr1, hr2⟩ := rootSeparated hr nr
  let a := max (lefts l) (rights l)
  let b := max (lefts r) (rights r)
  have ha : 2^a ≤ count l := by
    unfold a
    cases Nat.le_total (lefts l) (rights l) with
    | inl h => rw [Nat.max_eq_right h]; exact labelCount hl2
    | inr h => rw [Nat.max_eq_left h]; exact labelCount hl1
  have hb : 2^b ≤ count r := by
    unfold b
    cases Nat.le_total (lefts r) (rights r) with
    | inl h => rw [Nat.max_eq_right h]; exact labelCount hr2
    | inr h => rw [Nat.max_eq_left h]; exact labelCount hr1
  have hab : k ≤ a+b := by
    simp only [covered, lefts, rights] at hc
    unfold a b
    omega
  constructor
  · calc
      2^k ≤ 2^(a+b) := Nat.pow_le_pow_right (by decide) hab
      _ = 2^a * 2^b := Nat.pow_add _ _ _
      _ ≤ count l * count r := Nat.mul_le_mul ha hb
  · have h : (k+1)/2 ≤ a ∨ (k+1)/2 ≤ b := by omega
    cases h with
    | inl x => exact Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) x) ha)
    | inr x => exact Or.inr (Nat.le_trans (Nat.pow_le_pow_right (by decide) x) hb)

theorem firstCovered {k : Nat} (hk : 1 < k) (t : Tree)
    (hc : covered k t) (hs : throughout k t) :
    ∃ l r, Siblings l r t ∧ large k l r := by
  induction t with
  | leaf a c =>
    cases a <;> simp only [covered, lefts, rights] at hc <;> omega
  | join l r c ihl ihr =>
    obtain ⟨_, hl, hr⟩ := hs
    by_cases h : covered k l
    · obtain ⟨u,v,hu,hv⟩ := ihl h hl
      exact ⟨u,v,.inLeft r c hu,hv⟩
    by_cases h' : covered k r
    · obtain ⟨u,v,hu,hv⟩ := ihr h' hr
      exact ⟨u,v,.inRight l c hu,hv⟩
    exact ⟨l,r,.here c,atMerge hc hl hr h h'⟩

theorem audit240 (t : Tree) (hl : lefts t = 240) (_hr : rights t = 240)
    (h : throughout 240 t) :
    ∃ l r, Siblings l r t ∧ 2^240 ≤ count l * count r ∧
      (2^120 ≤ count l ∨ 2^120 ≤ count r) :=
  firstCovered (k := 240) (by decide) t (Or.inl (Nat.le_of_eq hl.symm)) h

end MergeAudit
#print axioms MergeAudit.labelCount
#print axioms MergeAudit.atMerge
#print axioms MergeAudit.firstCovered
#print axioms MergeAudit.audit240

#print axioms MergeAudit.rootSeparated
