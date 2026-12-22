module
public import Adaptive.Office

/-! Observations increase with the schedule. Fresh challenge bits are
not read until the roster of gates and the ordinary replies are fixed. -/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Spec
open Finset Protocol Replay Signals Concrete Interaction

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ}
variable (c : Spec γ d t s) (x : Circuit.Wires)

theorem firstProducts {J : Type} (os : Code J) (z z' : Row J) (i : ℕ)
    (eq : ∀ o ∈ os.take i, z' o.key = z o.key)
    (v : J → Gates.Tape) (y : Circuit.Wires) :
    (Signals.main z' v y os).take (Signals.available os i) =
      (Signals.main z v y os).take (Signals.available os i) :=
  Signals.availableProducts os z z' i eq v y

theorem priorGate (T U : Roster d) (v w : Coins γ d s)
    (b : Batch γ d t) (i : ℕ) (z : Row (K γ d t)) (agree : c.PrefixOK b i z)
    (eq : c.trace x U (deck v) v.1 (.gates {b with z := z} (i+1)) =
      c.trace x T (deck w) w.1 (.gates {b with z := z} (i+1))) :
    c.trace x U (deck v) v.1 (.gates b i) = c.trace x T (deck w) w.1 (.gates b i) := by
  simp only [trace,Transcript.mk.injEq,and_true] at eq ⊢
  refine ⟨eq.1,?_⟩
  have p := congrArg (List.take (Signals.available c.code i)) eq.2
  rw [List.take_take,List.take_take,min_eq_left (Signals.available_mono c.code (Nat.le_succ i)),
    firstProducts _ _ _ _ agree,firstProducts _ _ _ _ agree] at p
  exact p

theorem priorTick (T U : Roster d) (v w : Coins γ d s)
    (r : Roster d) (h : Clock γ d t) (log : Transcript s) (q : Submission γ d t)
    (eq : c.trace x U (deck v) v.1 (c.tick r log q h) =
      c.trace x T (deck w) w.1 (c.tick r log q h)) :
    c.trace x U (deck v) v.1 h = c.trace x T (deck w) w.1 h := by
  cases h with
  | setup => rfl
  | aux m =>
    rw [tick] at eq
    split at eq
    · simpa only [trace,Transcript.mk.injEq,true_and,and_true] using
        (congrArg Transcript.aux eq)
    · exact eq
  | gates b i =>
    rw [tick] at eq
    split at eq
    · split at eq
      · rename_i a
        exact c.priorGate x T U v w b i _ a.2 eq
      · exact eq
    · simp only [trace,preView,Transcript.mk.injEq] at eq ⊢
      exact ⟨eq.1,congrArg _ eq.2.1,by trivial,by trivial,by trivial,by trivial,by trivial⟩
  | coin b =>
    rw [tick] at eq
    split at eq
    · simp only [trace,testView,preView,Transcript.mk.injEq] at eq ⊢
      exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,by trivial,by trivial,by trivial⟩
    · exact eq
  | test b de =>
    rw [tick] at eq
    split at eq
    · simp only [trace,testView,preView,Transcript.mk.injEq] at eq ⊢
      exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,by trivial,by trivial⟩
    · exact eq
  | released b de flag =>
    cases flag with
    | some => exact eq
    | none =>
      simp only [tick,trace,testView,preView,Transcript.mk.injEq] at eq ⊢
      exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2.1,by trivial⟩

theorem preserve (r : Roster d) (h : Clock γ d t) (a : View γ d s)
    (q : Option (Submission γ d t)) (b : Batch γ d t)
    (eq : h.anchor = some b) : (c.update r h a q).anchor = some b := by
  cases q with
  | none => exact eq
  | some q =>
    cases h with
    | setup | aux | gates => contradiction
    | released _ _ v => cases v <;> exact eq
    | coin | test =>
      simp only [update,tick]
      split <;> exact eq

theorem earlierReveal (T U : Roster d) (v w : Deck γ) (r : Roster d) (j : Fin d.n)
    (eq : c.disclosedAt x U v (insert j r) = c.disclosedAt x T w (insert j r)) :
    c.disclosedAt x U v r = c.disclosedAt x T w r := by
  funext i
  by_cases e : i ∈ r
  · simpa only [disclosedAt,e,mem_insert_of_mem,↓reduceIte] using congrFun eq i
  · simp [disclosedAt,e]

variable [DecidableEq γ]

theorem earlier (T : Roster d) (w : Coins γ d s) (r : Roster d) (h : Clock γ d t)
    (r' : Roster d) (h' : Clock γ d t) (path : (c.kernel x).Path T w r h r' h')
    (U : Roster d) (v : Coins γ d s)
    (eq : c.read x U v r' h' = c.read x T w r' h') :
    c.read x U v r h = c.read x T w r h := by
  induction path with
  | same => exact eq
  | send r h q _ ih =>
    have p := ih eq
    cases q with
    | none => exact p
    | some q =>
      have first := congrArg Prod.fst p
      exact Prod.ext first
        (c.priorTick x T U v w r h (c.read x T w r h).2 q (congrArg Prod.snd p))
  | expose r h i _ _ _ ih =>
    have p := ih eq
    have second := congrArg Prod.snd p
    exact Prod.ext (c.earlierReveal x T U _ _ r i (congrArg Prod.fst p)) second

abbrev Numbers (γ : Type) (d : Sizes Empty) := ∀ i : Index γ d, Fin (2*rad d i)

def freeze : Freeze (c.kernel x) (Numbers γ d) (Batch γ d t) s where
  split := Equiv.prodComm _ _
  anchor := Clock.anchor
  initial := rfl
  preserve := c.preserve
  unseen := by
    rintro T ⟨a,v⟩ ⟨b,w⟩ r h (same : v = w) blank
    subst w
    cases h <;> first | rfl | contradiction

def rows (T : Roster d) (v : Numbers γ d) (b : Batch γ d t) :=
  let w := deck (γ := γ) (d := d) ((),v)
  Signals.fixed b.z b.c (c.masks b.mask w) (c.inputs x T b w) c.code

end CRTActive.Hybrid.Spec
