module
public import Adaptive.Layout
public import Adaptive.Distribution

/-!
A frozen branch tabulates the king's replies and the already opened
test windows. Both may depend on prior messages. The distinguished
rows are indexed independently of the circuit's topological order.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Branch
open Distribution Gates Circuit Masks

variable {γ δ : Type}
abbrev Conf (γ δ : Type) := Config γ δ ℕ
abbrev Key (c : Conf γ δ) := γ × Fin c.S.card
abbrev Table (c : Conf γ δ) := Key c → Tape
abbrev Deck (γ δ : Type) := Coins γ δ ℕ

inductive Datum (K : Type)
| zero
| input (i : ℕ)
| low (k : K)
| a (k : K)
| b (k : K)
| aux (k : K)

def Datum.read {K : Type} (x : Wires) (v : K → Tape) : Datum K → ℤ
| .zero => 0
| .input i => x i
| .low k => (v k).u
| .a k => (v k).a
| .b k => (v k).b
| .aux k => (v k).uAux

structure Schedule (c : Conf γ δ) where
  layout : Layout (Key c)
  unique : (layout.map Prod.snd).Nodup
  tests : δ → ℕ → ℕ → Datum (Key c)
  base : Wires

variable {c : Conf γ δ}
def table (c : Conf γ δ) (w : Deck γ δ) : Table c := fun k =>
  projected c w k.1 k.2.val

def wires (f : Schedule c) (a : Wires) (w : Deck γ δ) : Wires := fun i =>
  f.base i + (a i + c.p * w.input i)

def planned (c : Conf γ δ) (a b x : Wires) : Wires := fun i =>
  x i + signedLift c.p c.D (b i-a i)

def data (f : Schedule c) (a x : Wires) (v : Table c) : Data δ ℕ :=
  ⟨a, fun j k i => (f.tests j k i).read x v⟩

def expand (r : Table c) (j : γ) (k : ℕ) : Tape :=
  if hk : k < c.S.card then r (j,⟨k,hk⟩) else blank

theorem expandNeg (r : Table c) : expand (-r) = -expand r := by
  funext j k
  simp only [expand,Pi.neg_apply]
  split
  · rfl
  · ext <;> exact neg_zero.symm

variable [DecidableEq γ]

def goals (f : Schedule c) (A B : ℤ) (x y : Wires) (v : Table c) : Table c :=
  scatter f.layout (requests c.p c.D A B x y (load f.layout v))

def run (f : Schedule c) (A B : ℤ) (a b : Wires) (w : Deck γ δ) :=
  let x := wires f a w
  let y := planned c a b x
  let v := table c w
  let r := goals f A B x y v
  Distribution.move c (data f a x v) (data f b y (v+r)) (expand r) w

def visible (f : Schedule c) (A : ℤ) (a : Wires) (w : Deck γ δ) :=
  let x := wires f a w
  let v := table c w
  (view c c.P (data f a x v) w, openings c.p A x (load f.layout v))

structure Ready (f : Schedule c) (B : ℤ) (a b : Wires) (w : Deck γ δ) : Prop where
  geom : Geometry c
  cop : IsCoprime c.p B
  nested : c.D ∣ B
  fixed : ∀ i, c.fixed i → b i = a i
  auth : authenticated c.p (wires f a w) (load f.layout (table c w))

variable {f : Schedule c} {B : ℤ} {a b : Wires} {w : Deck γ δ}

omit [DecidableEq γ] in
theorem same (c : Conf γ δ) (a b x : Wires) : agrees c.D x (planned c a b x) := by
  intro i
  rw [planned,Int.modEq_iff_dvd,add_sub_cancel_left]
  exact liftDvd _ _ _

omit [DecidableEq γ] in
theorem datumShift {x y : Wires} {r v : Table c} (h : agrees c.D x y)
    (hr : ∀ k, Admissible c.p c.D (r k)) (d : Datum (Key c)) :
    c.D ∣ d.read y (v+r) - d.read x v := by
  have aux (u : Tape → ℤ) (hu : ∀ t z, u (t+z) = u t + u z)
      (k : Key c) (hd : c.D ∣ u (r k)) :
      c.D ∣ u ((v+r) k) - u (v k) := by
    rwa [Pi.add_apply,hu,add_sub_cancel_left]
  cases d with
  | zero => simp [Datum.read]
  | input i => exact (h i).dvd
  | low k => exact aux Tape.u (by intros; rfl) k (hr k).u
  | a k => exact aux Tape.a (by intros; rfl) k (hr k).a
  | b k => exact aux Tape.b (by intros; rfl) k (hr k).b
  | aux k => exact aux Tape.uAux (by intros; rfl) k (hr k).uAux

theorem legal (h : Ready f B a b w) :
    let x := wires f a w
    let y := planned c a b x
    let v := table c w
    let r := goals f c.D B x y v
    Legal c (data f a x v) (data f b y (v+r)) (expand r) := by
  intro x y v r
  have hr (k : Key c) : Admissible c.p c.D (r k) :=
    scatterValid h.geom.cop h.cop h.nested (same c a b x) _ h.auth f.layout k
  constructor
  · intro j k hk
    rw [expand,dite_eq_left hk]
    exact hr (j,⟨k,hk⟩)
  · intro j k _ u _ i _
    exact datumShift (v := v) (same c a b x) hr (f.tests j k i)
  · exact h.fixed

theorem project (h : Ready f B a b w) :
    let x := wires f a w
    let y := planned c a b x
    let v := table c w
    let r := goals f c.D B x y v
    let w' := run f c.D B a b w
    wires f b w' = y ∧ table c w' = v+r := by
  intro x y v r w'
  constructor
  · funext i
    change f.base i + (b i + c.p * translateInput c.p c.D (a i) (b i) (w.input i)) = _
    rw [inputExact h.geom.cop, ← add_assoc]
    rfl
  · funext k
    have e := gateExact h.geom (legal h) w k.1 k.2.val k.2.isLt
    rw [expand,dite_eq_left k.2.isLt] at e
    exact e

theorem readCells (f : Schedule c) (A B : ℤ) (x y : Wires) (v : Table c) :
    load f.layout (v + goals f A B x y v) =
      shift c.p c.D A B x y (load f.layout v) :=
  reload f.layout f.unique (fun _ _ => rfl)

theorem publicEq (h : Ready f B a b w) :
    visible f B b (run f c.D B a b w) = visible f c.D a w := by
  have hxy := project h
  unfold visible
  dsimp only
  rw [hxy.1,hxy.2,readCells,openingsEq]
  exact Prod.ext (viewEq h.geom (legal h) w (dvd_refl c.P)) rfl

omit [DecidableEq γ] in
theorem plannedBack (geom : Geometry c) (a b x : Wires) :
    planned c b a (planned c a b x) = x := by
  funext i
  simp only [planned,show a i-b i = -(b i-a i) by ring,liftNeg geom.positive geom.odd,
    add_neg_cancel_right]

theorem goalsBack (geom : Geometry c) (f : Schedule c) (A B : ℤ)
    (x y : Wires) (v : Table c) :
    goals f B A y x (v+goals f A B x y v) = -goals f A B x y v := by
  unfold goals
  have h := readCells f A B x y v
  unfold goals at h
  rw [h,backRequests geom.positive geom.odd]
  exact funext (scatterNeg _ _)

omit [DecidableEq γ] in
theorem tableCancel (v r : Table c) : v+r+ -r = v := by
  funext k
  simp only [Pi.add_apply, Pi.neg_apply]
  ext <;> exact add_neg_cancel_right _ _

/-- The second pass computes its own inputs, circuit, requests and test
data from the translated dealer tape. Only the first pass has a
soundness hypothesis. -/
theorem recover (h : Ready f B a b w) :
    run f B c.D b a (run f c.D B a b w) = w := by
  have hxy := project h
  rw [run]
  rw [hxy.1,hxy.2,plannedBack h.geom,goalsBack h.geom,tableCancel,expandNeg]
  exact Distribution.reverse h.geom (legal h) w

def Datum.level {K : Type} : Datum K → ℕ
| .zero => 0
| .input _ | .low _ => 1
| .a _ | .b _ => 3
| .aux _ => 9

variable {R L : ℤ} {lev : δ → ℕ}

structure Scaled (f : Schedule c) (B R L : ℤ) (lev : δ → ℕ)
    (a b : Wires) (w : Deck γ δ) : Prop where
  old : Scale c.p c.D R L
  new : Scale c.p B R L
  norm : rowNorm c.m c.S ≤ L^2
  aBound : ∀ i, 2*|a i| < c.p
  bBound : ∀ i, 2*|b i| < c.p
  rows : ∀ j k, k < c.S.card → ∀ u, c.rows j k = some u →
    (u.len : ℤ) ≤ L ∧ ∀ i < u.len, (f.tests j k i).level ≤ lev j
  control : Circuit.bounded R L (wires f a w) (load f.layout (table c w))

omit [DecidableEq γ] in
theorem datumBound {x y : Wires} {r v : Table c} (hr : 1 ≤ R) (hl : 2 ≤ L)
    (h : close R L x y) (hb : ∀ k, RequestBounds R L (r k)) (d : Datum (Key c))
    {n : ℕ} (hn : d.level ≤ n) :
    |d.read y (v+r) - d.read x v| ≤ R * L^n := by
  refine le_trans (b := R * L^d.level) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) hn) (by omega))
  have aux (u : Tape → ℤ) (hu : ∀ t z, u (t+z) = u t + u z) (k : Key c) :
      u ((v+r) k) - u (v k) = u (r k) := by rw [Pi.add_apply,hu,add_sub_cancel_left]
  cases d with
  | zero => simp only [Datum.read,Datum.level,sub_self,abs_zero,pow_zero,mul_one]; omega
  | input i => rw [Datum.level,pow_one]; exact h i
  | low k => rw [Datum.level,pow_one,Datum.read,Datum.read,aux Tape.u (by intros; rfl)]
             exact (hb k).u
  | a k => rw [Datum.read,Datum.read,aux Tape.a (by intros; rfl)]; exact (hb k).a
  | b k => rw [Datum.read,Datum.read,aux Tape.b (by intros; rfl)]; exact (hb k).b
  | aux k => rw [Datum.read,Datum.read,aux Tape.uAux (by intros; rfl)]; exact (hb k).uAux

theorem displacement (h : Ready f B a b w) (hs : Scaled f B R L lev a b w) :
    Bounds R L lev w (run f c.D B a b w) := by
  let x := wires f a w
  let y := planned c a b x
  let v := table c w
  have cc : close R L x y := by
    intro i
    change |x i + signedLift c.p c.D (b i-a i) - x i| ≤ R*L
    rw [add_sub_cancel_left]
    exact hs.old.lift _
  have gb (k : Key c) : RequestBounds R L (goals f c.D B x y v k) := by
    refine scatterProp ?_ f.layout _ (costs hs.old hs.new cc _ hs.control) k
    have := hs.old.hr
    have := hs.old.hl
    constructor <;> simp only [blank,abs_zero] <;> positivity
  apply Distribution.bounded h.geom (legal h)
  refine ⟨hs.old,hs.norm,?_,hs.aBound,hs.bBound,?_⟩
  · intro j k hk
    rw [expand,dite_eq_left hk]
    exact gb (j,⟨k,hk⟩)
  · intro j k hk u hu
    obtain ⟨len,hlev⟩ := hs.rows j k hk u hu
    exact ⟨len,fun i hi => datumBound (v := v) hs.old.hr hs.old.hl cc gb _ (hlev i hi)⟩

end CRTActive.Branch
