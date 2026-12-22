module

public import Adaptive.Gates

/-!
# Joint translation of the independent distributions

Here γ indexes groups of masks, δ indexes groups of private pads and ι
indexes inputs. A row of a pad group may check any block of any private
test. Unused rows and rows yet to be opened have no window. Fixed offsets
include unmodified contributions, which may be inconsistent between holders.
-/
@[expose] public section
namespace CRTActive.Distribution
open Finset Masks Gates
noncomputable section

structure Window where
  len : ℕ
  seed : Finset ℕ
  row : ℕ

structure Config (γ δ ι : Type) where
  m : ℕ
  S : Finset ℕ
  A : Finset ℕ
  p : ℤ
  P : ℤ
  gateOffset : γ → ℕ → Tape
  padOffset : δ → ℕ → ℤ
  rows : δ → ℕ → Option Window
  fixed : ι → Prop

structure Data (δ ι : Type) where
  input : ι → ℤ
  test : δ → ℕ → ℕ → ℤ

@[ext] structure Coins (γ δ ι : Type) where
  gate : γ → Dealers
  pad : δ → ℕ → ℤ
  input : ι → ℤ

variable {γ δ ι : Type} (cfg : Config γ δ ι)

def Config.D (cfg : Config γ δ ι) := cfg.P * cfg.m.factorial

structure Geometry (cfg : Config γ δ ι) : Prop where
  positive : 0 < cfg.p
  odd : cfg.p % 2 = 1
  cop : IsCoprime cfg.p cfg.D
  selected : cfg.S ⊆ range (cfg.m+1)
  included : cfg.S ⊆ cfg.A

/-- Fixed input slots include every previously exposed input. An honest
input holder may change its quotient even if it was not selected for
the interpolation of the independent masks. -/
structure Legal (cfg : Config γ δ ι) (old new : Data δ ι) (r : γ → ℕ → Tape) : Prop where
  gate : ∀ j, Rows cfg.m cfg.S cfg.p cfg.P (r j)
  pad : ∀ j k, k < cfg.S.card → ∀ w, cfg.rows j k = some w →
    ∀ i < w.len, cfg.D ∣ new.test j k i - old.test j k i
  input : ∀ i, cfg.fixed i → new.input i = old.input i

def requestPad (old new : Data δ ι) (j : δ) (k : ℕ) : ℤ :=
  match cfg.rows j k with
  | none => 0
  | some w => padMove w.len w.seed (new.test j k - old.test j k) w.row

def move (old new : Data δ ι) (r : γ → ℕ → Tape) (t : Coins γ δ ι) : Coins γ δ ι where
  gate j := distribute cfg.m cfg.S cfg.p cfg.P (r j) (t.gate j)
  pad j := t.pad j + solve cfg.m cfg.S cfg.P (requestPad cfg old new j)
  input i := translateInput cfg.p cfg.D (old.input i) (new.input i) (t.input i)

def projected (t : Coins γ δ ι) (j : γ) : ℕ → Tape :=
  aggregate cfg.p cfg.A (cfg.gateOffset j) (t.gate j)

def padValue (t : Coins γ δ ι) (j : δ) (k : ℕ) : ℤ :=
  cfg.padOffset j k + moment cfg.A (t.pad j) k

def inputValue (x : Data δ ι) (t : Coins γ δ ι) (i : ι) : ℤ :=
  x.input i + cfg.p * t.input i

def opening (x : Data δ ι) (t : Coins γ δ ι) (j : δ) (k : ℕ) : Option ℤ :=
  (cfg.rows j k).map fun w =>
    padValue cfg t j k + window w.len w.seed (x.test j k) w.row

/-- Residues of the six distributions sent by a dealer. -/
def reduce (q : ℤ) (t : Tape) : Tape :=
  ⟨t.u % q,t.v % q,t.a % q,t.b % q,t.uAux % q,t.vAux % q⟩

/-- The unmodified dealer coins include both quotients. -/
def rawCoins (d : Dealers) (i : ℕ) : Tape :=
  ⟨d.main.1 i,d.main.2 i,d.a i,d.b i,d.aux.1 i,d.aux.2 i⟩

@[ext] structure View (cfg : Config γ δ ι) where
  gateMessages : γ → ℕ → Tape
  padMessages : δ → ℕ → ℤ
  inputMessages : ι → ℤ
  gateCoins : γ → {i // i ∉ cfg.S} → Tape
  padCoins : δ → {i // i ∉ cfg.S} → ℤ
  inputCoins : {i // cfg.fixed i} → ℤ
  inputs : {i // cfg.fixed i} → ℤ
  opened : δ → Fin cfg.S.card → Option ℤ

def view (q : ℤ) (x : Data δ ι) (t : Coins γ δ ι) : View cfg where
  gateMessages j i := reduce q (distributions cfg.p (t.gate j) i)
  padMessages j i := t.pad j i % q
  inputMessages i := inputValue cfg x t i % q
  gateCoins j i := rawCoins (t.gate j) i.val
  padCoins j i := t.pad j i.val
  inputCoins i := t.input i.val
  inputs i := x.input i.val
  opened j k := opening cfg x t j k.val

variable {cfg} {old new : Data δ ι} {r : γ → ℕ → Tape}

theorem padLegal (h : Legal cfg old new r) (j : δ) :
    multiple cfg.m cfg.S cfg.P (requestPad cfg old new j) := by
  intro k hk
  unfold requestPad
  cases hw : cfg.rows j k with
  | none => exact dvd_zero _
  | some w => exact padDvd (dx := new.test j k - old.test j k) (h.pad j k hk w hw) w.seed w.row

theorem reversePad (cfg : Config γ δ ι) (old new : Data δ ι) (j : δ) :
    requestPad cfg new old j = -requestPad cfg old new j := by
  funext k
  simp only [requestPad, Pi.neg_apply]
  cases cfg.rows j k with
  | none => exact neg_zero.symm
  | some w =>
    dsimp only
    rw [show old.test j k - new.test j k = -(new.test j k - old.test j k) by rw [neg_sub],
      padReverse, Pi.neg_apply]

theorem reverse (geom : Geometry cfg) (h : Legal cfg old new r) (t : Coins γ δ ι) :
    move cfg new old (-r) (move cfg old new r t) = t := by
  apply Coins.ext
  · funext j
    exact replayDealers geom.cop (h.gate j) (t.gate j)
  · funext j
    simp only [move,reversePad cfg old new]
    exact replaySingle (padLegal h j) (t.pad j)
  · funext i
    exact replayInput geom.positive geom.odd geom.cop _ _ _

theorem gateExact (geom : Geometry cfg) (h : Legal cfg old new r) (t : Coins γ δ ι)
    (j : γ) (k : ℕ) (hk : k < cfg.S.card) :
    projected cfg (move cfg old new r t) j k = projected cfg t j k + r j k :=
  aggregateExact geom.selected geom.included geom.cop (h.gate j) (cfg.gateOffset j) (t.gate j) k hk

theorem padExact (geom : Geometry cfg) (h : Legal cfg old new r) (t : Coins γ δ ι)
    (j : δ) (k : ℕ) (hk : k < cfg.S.card) :
    padValue cfg (move cfg old new r t) j k =
    padValue cfg t j k + requestPad cfg old new j k := by
  simp only [padValue,move,singleExact geom.selected geom.included (padLegal h j) (t.pad j) k hk,
    add_assoc]

theorem openedExact (geom : Geometry cfg) (h : Legal cfg old new r) (t : Coins γ δ ι)
    (j : δ) (k : ℕ) (hk : k < cfg.S.card) :
    opening cfg new (move cfg old new r t) j k = opening cfg old t j k := by
  unfold opening
  cases hw : cfg.rows j k with
  | none => rfl
  | some w =>
    have e := windowAdd w.len w.seed (old.test j k) (new.test j k - old.test j k) w.row
    rw [add_sub_cancel] at e
    simp only [Option.map_some,Option.some.injEq,padExact geom h t j k hk,requestPad,hw,padMove,e]
    ring


theorem inputShift (geom : Geometry cfg) (old new : Data δ ι) (r : γ → ℕ → Tape)
    (t : Coins γ δ ι) (i : ι) :
    inputValue cfg new (move cfg old new r t) i =
    inputValue cfg old t i + signedLift cfg.p cfg.D (new.input i - old.input i) :=
  inputExact geom.cop _ _ _

theorem viewEq (geom : Geometry cfg) (h : Legal cfg old new r) (t : Coins γ δ ι)
    {q : ℤ} (hq : q ∣ cfg.P) :
    view cfg q new (move cfg old new r t) = view cfg q old t := by
  apply View.ext
  · funext j i
    obtain ⟨hu,hv,ha,hb,hw,hx⟩ := dealersInvisible hq geom.cop (h.gate j) (t.gate j) i
    exact Tape.ext hu.symm hv.symm ha.symm hb.symm hw.symm hx.symm
  · funext j i
    exact (singleInvisible (m := cfg.m) (S := cfg.S) (v := requestPad cfg old new j)
      hq (t.pad j) i).symm
  · funext i
    exact (inputInvisible geom.cop (hq.trans (dvd_mul_right _ _))
      (old.input i) (new.input i) (t.input i)).symm
  · funext j i
    obtain ⟨hu,hw,hu',hw',ha,hb⟩ := dealersOutside cfg.m cfg.p cfg.P (r j) (t.gate j) i.property
    exact Tape.ext hu hw ha hb hu' hw'
  · funext j i
    simp only [view,move,Pi.add_apply,solveOutside i.property,add_zero]
  · funext i
    have zero : signedLift cfg.p cfg.D (old.input i.val - old.input i.val) = 0 :=
      terminalFinal geom.positive geom.odd (Int.ModEq.refl _)
    simp only [view,move,translateInput,h.input i.val i.property,zero]
    simp
  · funext i
    exact h.input i.val i.property
  · funext j k
    exact openedExact geom h t j k.val k.isLt

/-- A single target tape realizes all requested rows and preserves all
observations simultaneously. The same old set and interpolation columns
are used by the inverse. -/
structure Realizes (cfg : Config γ δ ι) (old new : Data δ ι) (r : γ → ℕ → Tape)
    (t v : Coins γ δ ι) : Prop where
  observations : ∀ q, q ∣ cfg.P → view cfg q new v = view cfg q old t
  gates : ∀ j k, k < cfg.S.card → projected cfg v j k = projected cfg t j k + r j k
  pads : ∀ j k, k < cfg.S.card →
    padValue cfg v j k = padValue cfg t j k + requestPad cfg old new j k
  inputs : ∀ i, inputValue cfg new v i =
    inputValue cfg old t i + signedLift cfg.p cfg.D (new.input i - old.input i)
  undo : move cfg new old (-r) v = t

theorem jointly (geom : Geometry cfg) (h : Legal cfg old new r) (t : Coins γ δ ι) :
    Realizes cfg old new r t (move cfg old new r t) :=
  ⟨fun _ hq => viewEq geom h t hq, gateExact geom h t, padExact geom h t,
    inputShift geom old new r t, reverse geom h t⟩


/-- The level a is constant within a pad group. Length, seed and test
data can vary from one row to the next. -/
structure Sizes (cfg : Config γ δ ι) (R L : ℤ) (a : δ → ℕ)
    (old new : Data δ ι) (r : γ → ℕ → Tape) : Prop where
  scale : Scale cfg.p cfg.D R L
  norm : rowNorm cfg.m cfg.S ≤ L^2
  shifts : ∀ j k, k < cfg.S.card → RequestBounds R L (r j k)
  before : ∀ i, 2 * |old.input i| < cfg.p
  after : ∀ i, 2 * |new.input i| < cfg.p
  windows : ∀ j k, k < cfg.S.card → ∀ w, cfg.rows j k = some w →
    (w.len : ℤ) ≤ L ∧ ∀ i < w.len, |new.test j k i - old.test j k i| ≤ R * L^(a j)

structure Bounds (R L : ℤ) (a : δ → ℕ) (t v : Coins γ δ ι) : Prop where
  gates : ∀ j i, DealerBounds R L (t.gate j) (v.gate j) i
  pads : ∀ j i, |v.pad j i - t.pad j i| ≤ R * L^(a j + 3)
  inputs : ∀ i, |v.input i - t.input i| ≤ R * L^3

variable {R L : ℤ} {a : δ → ℕ}

theorem padSize (size : Sizes cfg R L a old new r) (j : δ) (k : ℕ) (hk : k < cfg.S.card) :
    |requestPad cfg old new j k| ≤ R * L^(a j + 1) := by
  have hr := size.scale.hr
  have hl := size.scale.hl
  unfold requestPad
  cases hw : cfg.rows j k with
  | none => rw [abs_zero]; positivity
  | some w =>
    obtain ⟨hwlen,hd⟩ := size.windows j k hk w hw
    apply le_trans (padBound (dx := new.test j k - old.test j k) (by positivity) hd w.seed w.row)
    rw [pow_succ, ← mul_assoc R, mul_comm _ L]
    exact mul_le_mul_of_nonneg_right hwlen (by positivity)

theorem bounded (geom : Geometry cfg) (h : Legal cfg old new r) (size : Sizes cfg R L a old new r)
    (t : Coins γ δ ι) : Bounds R L a t (move cfg old new r t) := by
  have hr := size.scale.hr
  have hl := size.scale.hl
  refine ⟨fun j i => dealerBounds geom.selected size.norm hr hl (h.gate j) (size.shifts j)
    (t.gate j) i, ?_, fun i => size.scale.input (size.before i) (size.after i) _⟩
  intro j i
  simp only [move,Pi.add_apply,add_sub_cancel_left]
  have bound := solveBound geom.selected (padLegal h j) (by positivity) (padSize size j) i
  rw [← mul_assoc] at bound
  refine bound.trans ((mul_le_mul_of_nonneg_right size.norm (by positivity)).trans_eq ?_)
  rw [pow_succ, pow_add]
  ring

end
end CRTActive.Distribution
