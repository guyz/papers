import Std
/-!
Finite random tapes. For a fixed initial state (including every hidden
query), each visible translated coin uses only previous coin values for
its shift. Pad coins on the other kinds of pairs undergo the identity.
These permutations are composed in the given public order.
-/
namespace PadTape

structure Step (S : Type) where
  shift : S → Bool
  step  : S → Bool → S

def applyTape {S : Type} : List (Step S) → S → List Bool → List Bool
  | [], _, r => r
  | _::_, _, [] => []
  | a::l, s, b::r => (b ^^ a.shift s) :: applyTape l (a.step s b) r

def invertTape {S : Type} : List (Step S) → S → List Bool → List Bool
  | [], _, r => r
  | _::_, _, [] => []
  | a::l, s, c::r =>
      let b := c ^^ a.shift s
      b :: invertTape l (a.step s b) r


theorem inverseLeft {S : Type} (l : List (Step S)) (s : S) (r : List Bool) :
    invertTape l s (applyTape l s r) = r := by
  induction l generalizing s r with
  | nil => rfl
  | cons a l ih =>
    cases r <;> simp [applyTape, invertTape, ih]

theorem inverseRight {S : Type} (l : List (Step S)) (s : S) (r : List Bool) :
    applyTape l s (invertTape l s r) = r := by
  induction l generalizing s r with
  | nil => rfl
  | cons a l ih =>
    cases r <;> simp [applyTape, invertTape, ih]

theorem lengthTape {S : Type} (l : List (Step S)) (s : S) (r : List Bool) :
    (applyTape l s r).length = r.length ∧ (invertTape l s r).length = r.length := by
  induction l generalizing s r with
  | nil => simp [applyTape, invertTape]
  | cons a l ih =>
    cases r <;> simp [applyTape, invertTape, (ih _ _).1, (ih _ _).2]

def Bijective {X : Type} (f : X → X) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ ∀ y, ∃ x, f x = y

theorem tapePermutation {S : Type} (l : List (Step S)) (s : S) (n : Nat) :
    Bijective (fun r : { r : List Bool // r.length = n } =>
        (⟨applyTape l s r.val, (lengthTape l s r.val).1.trans r.property⟩ :
          { r : List Bool // r.length = n })) := by
  constructor
  · intro x y eq
    have h := congrArg (fun z : { r : List Bool // r.length = n } =>
                         invertTape l s z.val) eq
    apply Subtype.ext
    simpa [inverseLeft] using h
  · intro y
    refine ⟨⟨invertTape l s y.val, (lengthTape l s y.val).2.trans y.property⟩, ?_⟩
    apply Subtype.ext
    exact inverseRight l s y.val

#print axioms PadTape.tapePermutation
end PadTape

/-! The observer gets the pad if the old endpoint is visible and the
translated bit if the incoming endpoint is visible. Visibility can differ
at every step. The hidden state can contain all initial strings, target
and prior queries. The only locality condition is that, when both
endpoints are visible, the shift can be computed from the current view. -/
namespace Coalition

abbrev Obs := Option Bool × Option Bool

def see (old incoming pad shift : Bool) : Obs :=
  (if old then some pad else none, if incoming then some (pad ^^ shift) else none)

def localSee (old incoming coin visibleShift : Bool) : Obs :=
  (if old then some coin else none,
   if incoming then some (if old then coin ^^ visibleShift else coin) else none)

def move (old incoming shift : Bool) := (!old && incoming && shift)

theorem pair (old incoming pad shift visibleShift : Bool)
    (locality : old = true → incoming = true → visibleShift = shift) :
    see old incoming pad shift =
      localSee old incoming (pad ^^ move old incoming shift) visibleShift := by
  cases old <;> cases incoming <;> simp_all [see, localSee, move]

variable {H V : Type}
structure Pass (view : H → V) where
  old : Bool
  incoming : Bool
  shift : H → Bool
  visibleShift : V → Bool
  update : H → Bool → H
  append : V → Obs → V
  endpoints : ∀ s, old = true → incoming = true → visibleShift (view s) = shift s
  updateView : ∀ s b, view (update s b) = append (view s) (see old incoming b (shift s))

variable {view : H → V}

def toStep (p : Pass view) : PadTape.Step H :=
  ⟨fun s => move p.old p.incoming (p.shift s), p.update⟩

def real : List (Pass view) → H → List Bool → H
  | [], s, _ => s
  | _::_, s, [] => s
  | p::ps, s, b::bs => real ps (p.update s b) bs

def sim : List (Pass view) → V → List Bool → V
  | [], v, _ => v
  | _::_, v, [] => v
  | p::ps, v, c::cs =>
    sim ps (p.append v (localSee p.old p.incoming c (p.visibleShift v))) cs

theorem simulation (ps : List (Pass view)) (s : H) (t : List Bool) :
    view (real ps s t) =
      sim ps (view s) (PadTape.applyTape (ps.map toStep) s t) := by
  induction ps generalizing s t with
  | nil => rfl
  | cons p ps ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [real, List.map_cons, PadTape.applyTape, toStep, sim]
      rw [ih, p.updateView, pair _ _ _ _ _ (p.endpoints s)]

/-- Explicitly match pad strings for two worlds with the same initial view. -/
def matchTape (ps : List (Pass view)) (s s' : H) (t : List Bool) :=
  PadTape.invertTape (ps.map toStep) s' (PadTape.applyTape (ps.map toStep) s t)

theorem sameView (ps : List (Pass view)) (s s' : H) (agree : view s = view s')
    (t : List Bool) :
    let t' := matchTape ps s s' t
    t'.length = t.length ∧ matchTape ps s' s t' = t ∧
      view (real ps s t) = view (real ps s' t') := by
  dsimp only [matchTape]
  refine ⟨?_, ?_, ?_⟩
  · exact (PadTape.lengthTape _ _ _).2.trans (PadTape.lengthTape _ _ _).1
  · rw [PadTape.inverseRight, PadTape.inverseLeft]
  · rw [simulation ps s t, simulation ps s' _, PadTape.inverseRight, agree]

#print axioms Coalition.sameView
end Coalition

namespace Coalition
variable {H V : Type} {view : H → V}

/-- Sum a test over all strings of n fair bits, with exact integer weights. -/
def allTapes : Nat → (List Bool → Nat) → Nat
  | 0, test => test []
  | n+1, test => allTapes n (fun t => test (false::t)) +
                 allTapes n (fun t => test (true::t))

def countReal (ps : List (Pass view)) (test : V → Nat) (s : H) :=
  allTapes ps.length (fun t => test (view (real ps s t)))

def countSim (ps : List (Pass view)) (test : V → Nat) (v : V) :=
  allTapes ps.length (fun t => test (sim ps v t))

theorem conditional (ps : List (Pass view)) (test : V → Nat) (s : H) :
    countReal ps test s = countSim ps test (view s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    let step := fun b => p.append (view s) (localSee p.old p.incoming b (p.visibleShift (view s)))
    let shift := move p.old p.incoming (p.shift s)
    have obs (b : Bool) : view (p.update s b) = step (b ^^ shift) := by
      exact (p.updateView s b).trans (congrArg (p.append (view s)) (pair _ _ b _ _ (p.endpoints s)))
    change countReal ps test (p.update s false) + countReal ps test (p.update s true) =
      countSim ps test (step false) + countSim ps test (step true)
    rw [ih, ih, obs, obs]
    cases shift
    · rfl
    · exact Nat.add_comm _ _

/-- Finite lists of equally many equally likely initial states. Multiplicities
matter. Equality holds for all functions of the visible transcript, in
particular indicator tests, with the same denominator on both sides. -/
theorem identicalLaw (ps : List (Pass view)) (xs ys : List H)
    (initial : ∀ f : V → Nat, (xs.map (fun s => f (view s))).sum =
                              (ys.map (fun s => f (view s))).sum)
    (test : V → Nat) :
    (xs.map (countReal ps test)).sum = (ys.map (countReal ps test)).sum := by
  have eq : countReal ps test = fun s => countSim ps test (view s) :=
    funext (conditional ps test)
  rw [eq]
  exact initial (countSim ps test)

#print axioms Coalition.identicalLaw
end Coalition
