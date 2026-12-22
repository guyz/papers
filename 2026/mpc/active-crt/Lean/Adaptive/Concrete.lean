module

public import Adaptive.HybridCost
public import Adaptive.Release

/-!
# Physical dealer and input coordinates in the three-service protocol

An instruction is indexed by a mask group and a row below n−t. This
index does not depend on the current corrupt set. The roster affects
the change of variables through the public product, the interpolation
columns, and the set of input slots that must remain fixed.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Concrete
open Finset Gates Protocol Distribution HybridCost

/-- Dealer contributions and input submissions already replaced on
the recorded branch. The saved quotient belongs to the input owner
and is used only in the conversion to the additive representation. -/
structure Frame (γ : Type) where
  corrupt : Finset ℕ
  dealer : γ → ℕ → Tape
  owner : ℕ → ℕ
  replace : Finset ℕ
  submitted : ℕ → ℤ
  saved : ℕ → ℤ

abbrev Key (γ : Type) (n t : ℕ) := γ × Fin (n-t)
abbrev Layout (γ : Type) (n t : ℕ) := Circuit.Layout (Key γ n t)
abbrev Deck (γ : Type) := Branch.Deck γ Empty

variable {γ Rest : Type} {d : Sizes Empty} {s t n : ℕ}

def wires (f : Frame γ) (p : ℤ) (a : Circuit.Wires) (z : Deck γ) : Circuit.Wires :=
  fun i => if f.owner i ∈ f.replace then f.submitted i else a i + p * z.input i

def sent (f : Frame γ) (p : ℤ) (z : Deck γ) (j : γ) (i : ℕ) : Tape :=
  if i ∈ f.corrupt then f.dealer j i else distributions p (z.gate j) i

def moments (A : Finset ℕ) (m : ℕ → Tape) (k : ℕ) : Tape :=
  ⟨Masks.moment A (fun i => (m i).u) k, Masks.moment A (fun i => (m i).v) k,
   Masks.moment A (fun i => (m i).a) k, Masks.moment A (fun i => (m i).b) k,
   Masks.moment A (fun i => (m i).uAux) k, Masks.moment A (fun i => (m i).vAux) k⟩

def table (f : Frame γ) (n t : ℕ) (p : ℤ) (z : Deck γ) : Key γ n t → Tape :=
  fun k => moments (range n) (sent f p z k.1) k.2.val

/-- The full next set is a marker for the final comparison. -/
structure Setup (d : Sizes Empty) (s t : ℕ) where
  p : ℕ
  q : ℕ → ℕ
  old : Finset ℕ
  next : Finset ℕ
  S : Finset ℕ
  count : S.card = d.n-t
  selected : S ⊆ range d.n \ old
  prior : old ⊆ range d.n
  later : old ⊆ next
  inside : next ⊆ range d.n
  positive : 2 ≤ d.n

namespace Setup
variable (u : Setup d s t)

def prod : ℕ := Checks.modulus u.q u.old

def effective : Finset ℕ := if u.next = range d.n then u.old else u.next

def nextProd : ℕ := Checks.modulus u.q u.effective

def D : ℤ := (u.prod : ℤ) * (d.n-1).factorial
def nextD : ℤ := (u.nextProd : ℤ) * (d.n-1).factorial

theorem subset : u.old ⊆ u.effective := by
  unfold effective
  split
  · exact Subset.rfl
  · exact u.later

theorem effective_sub : u.effective ⊆ range d.n := by
  unfold effective
  split
  · exact u.prior
  · exact u.inside

theorem nested : u.D ∣ u.nextD := by
  have z : u.prod ∣ u.nextProd := Finset.prod_dvd_prod_of_subset _ _ _ u.subset
  exact mul_dvd_mul (show (u.prod:ℤ) ∣ u.nextProd by exact_mod_cast z) (dvd_refl _)

structure Arithmetic : Prop where
  odd : u.p % 2 = 1
  pos : 0 < u.p
  length : d.B = Parameters.budgetBits d.n u.p s
  seed : d.n ≤ s
  valid : Checks.Valid u.q (range d.n)
  oldLe : u.prod ≤ d.R
  nextLe : u.nextProd ≤ d.R
  cop : IsCoprime (u.p:ℤ) u.D
  cop' : IsCoprime (u.p:ℤ) u.nextD

end Setup

variable (u : Setup d s t) (f : Frame γ)

def config : Branch.Conf γ Empty where
  m := d.n-1
  S := u.S
  A := range d.n \ f.corrupt
  p := u.p
  P := u.prod
  gateOffset j := moments f.corrupt (f.dealer j)
  padOffset j := nomatch j
  rows j := nomatch j
  fixed i := f.owner i ∈ u.old

def key (k : Key γ d.n t) : Branch.Key (config u f) :=
  (k.1,Fin.cast u.count.symm k.2)

theorem key_injective : Function.Injective (key u f) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have e : i = j := congrArg Prod.fst h
  have q : k.val = l.val := congrArg (fun z => z.2.val) h
  exact Prod.ext e (Fin.ext q)

def recode (ls : Layout γ d.n t) : Circuit.Layout (Branch.Key (config u f)) :=
  ls.map (fun e => (e.1,key u f e.2))

theorem recode_unique {ls : Layout γ d.n t} (uniq : (ls.map Prod.snd).Nodup) :
    ((recode u f ls).map Prod.snd).Nodup := by
  have h := uniq.map (key_injective u f)
  simpa only [recode,List.map_map,Function.comp_def] using h

def schedule (ls : Layout γ d.n t) (uniq : (ls.map Prod.snd).Nodup)
    (a : Circuit.Wires) : Branch.Schedule (config u f) where
  layout := recode u f ls
  unique := recode_unique u f uniq
  tests j := nomatch j
  base i := if f.owner i ∈ f.replace then
    f.submitted i - (a i + u.p * f.saved i) else 0

structure Assign (a b : Circuit.Wires) : Prop where
  frozen : ∀ i, f.owner i ∈ u.old → b i = a i
  unused : ∀ i, d.inputs ≤ i → b i = a i
  before : ∀ i, 2*|a i| < u.p
  after : ∀ i, 2*|b i| < u.p

def cut (ls : Layout γ d.n t) (uniq : (ls.map Prod.snd).Nodup)
    (a b : Circuit.Wires) (inputs : Assign u f a b) : Cut γ d where
  cfg := config u f
  sched := schedule u f ls uniq a
  nextD := u.nextD
  before := a
  after := b
  covers := by
    have := u.positive
    change d.n-1+1 ≤ d.n
    omega
  unused := inputs.unused


def cells (ls : Layout γ d.n t) (z : Deck γ) : List Circuit.Cell :=
  Circuit.load ls (table f d.n t u.p z)

def planned (p D : ℤ) (a b x : Circuit.Wires) : Circuit.Wires :=
  fun i => x i + Masks.signedLift p D (b i - a i)

def Saved (z : Deck γ) := ∀ i, f.owner i ∈ f.replace → f.saved i = z.input i

structure Exposed : Prop where
  dealer : f.corrupt ⊆ u.old
  inputs : f.replace ⊆ u.old

section Read
variable {u f} {ls : Layout γ d.n t} {a b : Circuit.Wires}

theorem wiresEq (u : Setup d s t) (f : Frame γ) (ls : Layout γ d.n t)
    (uniq : (ls.map Prod.snd).Nodup) (a : Circuit.Wires) (z : Deck γ) (h : Saved f z) :
    Branch.wires (schedule u f ls uniq a) a z = wires f u.p a z := by
  funext i
  by_cases hi : f.owner i ∈ f.replace
  · simp [Branch.wires,schedule,config,wires,hi,h i hi]
  · simp [Branch.wires,schedule,config,wires,hi]

theorem afterEq (u : Setup d s t) (f : Frame γ) (ls : Layout γ d.n t)
    (uniq : (ls.map Prod.snd).Nodup) (a b : Circuit.Wires)
    (inputs : Assign u f a b) (z : Deck γ) (h : Saved f z) (e : Exposed u f) :
    Branch.wires (schedule u f ls uniq a) b z = wires f u.p b z := by
  funext i
  by_cases hi : f.owner i ∈ f.replace
  · simp [Branch.wires,schedule,config,wires,hi,h i hi,inputs.frozen i (e.inputs hi)]
  · simp [Branch.wires,schedule,config,wires,hi]

theorem splitMoment (sub : f.corrupt ⊆ range n) (j : γ) (p : ℤ) (z : Deck γ)
    (r : Tape → ℤ) (k : ℕ) :
    Masks.moment f.corrupt (fun i => r (f.dealer j i)) k +
    Masks.moment (range n \ f.corrupt) (fun i => r (distributions p (z.gate j) i)) k =
    Masks.moment (range n) (fun i => r (sent f p z j i)) k := by
  unfold Masks.moment
  conv_rhs => rw [← sum_sdiff sub,add_comm]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    simp [sent,hi]
  · apply sum_congr rfl
    intro i hi
    simp [sent,(mem_sdiff.mp hi).2]

theorem tableEq (u : Setup d s t) (f : Frame γ) (z : Deck γ) (e : Exposed u f)
    (k : Key γ d.n t) :
    Branch.table (config u f) z (key u f k) = table f d.n t u.p z k := by
  have aux := splitMoment (e.dealer.trans u.prior) k.1 u.p z
  exact Tape.ext (aux Tape.u _) (aux Tape.v _) (aux Tape.a _)
    (aux Tape.b _) (aux Tape.uAux _) (aux Tape.vAux _)

theorem cellsEq (u : Setup d s t) (f : Frame γ) (ls : Layout γ d.n t) (z : Deck γ)
    (e : Exposed u f) :
    Circuit.load (recode u f ls) (Branch.table (config u f) z) = cells u f ls z := by
  simp only [cells,Circuit.load,recode,List.map_map,Function.comp_def,tableEq u f z e]

end Read

section Forward
variable [DecidableEq γ] {u f} {ls : Layout γ d.n t} {a b : Circuit.Wires}
  {uniq : (ls.map Prod.snd).Nodup} {inputs : Assign u f a b}
  {w : Space γ Rest d}

/-- The raw quotient of each previously disclosed input owner is
unchanged, including slots where the owner submitted an alternative. -/
theorem oldInputs (h : (cut u f ls uniq a b inputs).OK w) {i : ℕ}
    (hi : f.owner i ∈ u.old) :
    ((cut u f ls uniq a b inputs).changed w).input i = (deck w).input i := by
  have z : Masks.signedLift u.p u.D (a i-a i) = 0 :=
    Masks.terminalFinal h.1.geom.positive h.1.geom.odd (Int.ModEq.refl _)
  change Masks.translateInput u.p u.D (a i) (b i) ((deck w).input i) = _
  rw [inputs.frozen i hi,Masks.translateInput,z]
  simp

theorem oldDealers (_h : (cut u f ls uniq a b inputs).OK w) (j : γ) {i : ℕ} (hi : i ∈ u.old) :
    rawCoins (((cut u f ls uniq a b inputs).changed w).gate j) i =
    rawCoins ((deck w).gate j) i := by
  have outside : i ∉ u.S := fun hm => (mem_sdiff.mp (u.selected hm)).2 hi
  let c := cut u f ls uniq a b inputs
  let x := Branch.wires c.sched a (deck w)
  let y := Branch.planned c.cfg a b x
  let r := Branch.expand (Branch.goals c.sched c.cfg.D c.nextD x y
    (Branch.table c.cfg (deck w)))
  obtain ⟨hu,hw,hu',hw',ha,hb⟩ :=
    dealersOutside c.cfg.m c.cfg.p c.cfg.P (r j) ((deck w).gate j) outside
  exact Tape.ext hu hw ha hb hu' hw'

theorem inputReadback (h : (cut u f ls uniq a b inputs).OK w) (e : Exposed u f)
    (saved : Saved f (deck w)) :
    wires f u.p b ((cut u f ls uniq a b inputs).changed w) =
      planned u.p u.D a b (wires f u.p a (deck w)) := by
  have h' : Saved f ((cut u f ls uniq a b inputs).changed w) :=
    fun i hi => (saved i hi).trans (oldInputs h (e.inputs hi)).symm
  rw [← afterEq u f ls uniq a b inputs _ h' e,← wiresEq u f ls uniq a (deck w) saved]
  exact (Branch.project h.1).1

theorem tableReadback (h : (cut u f ls uniq a b inputs).OK w) (e : Exposed u f)
    (saved : Saved f (deck w)) :
    let x := wires f u.p a (deck w)
    let y := planned u.p u.D a b x
    cells u f ls ((cut u f ls uniq a b inputs).changed w) =
      Circuit.shift u.p u.D u.D u.nextD x y (cells u f ls (deck w)) := by
  intro x y
  rw [← cellsEq u f _ _ e, ← cellsEq u f _ (deck w) e]
  let c := cut u f ls uniq a b inputs
  have v := (Branch.project h.1).2
  change Circuit.load c.sched.layout (Branch.table c.cfg (c.changed w)) =
    Circuit.shift c.cfg.p c.cfg.D c.cfg.D c.nextD x y
    (Circuit.load c.sched.layout (Branch.table c.cfg (deck w)))
  have wx : Branch.wires c.sched a (deck w) = x := wiresEq u f ls uniq a (deck w) saved
  have v' : Branch.table c.cfg (c.changed w) = Branch.table c.cfg (deck w) +
      Branch.goals c.sched c.cfg.D c.nextD (Branch.wires c.sched a (deck w))
        (Branch.planned c.cfg a b (Branch.wires c.sched a (deck w))) (Branch.table c.cfg (deck w)) := v
  rw [v',wx,Branch.readCells]
  rfl
end Forward

section Residues
variable [DecidableEq γ] {u f} {ls : Layout γ d.n t} {a b : Circuit.Wires}
  {uniq : (ls.map Prod.snd).Nodup} {inputs : Assign u f a b}
  {w : Space γ Rest d}

theorem oldWire (h : (cut u f ls uniq a b inputs).OK w) (e : Exposed u f)
    (saved : Saved f (deck w)) (i : ℕ) :
    wires f u.p a (deck w) i ≡
    wires f u.p b ((cut u f ls uniq a b inputs).changed w) i [ZMOD u.prod] := by
  rw [inputReadback h e saved,planned,Int.modEq_iff_dvd,add_sub_cancel_left]
  exact (dvd_mul_right (u.prod:ℤ) ((d.n-1).factorial:ℤ)).trans (Masks.liftDvd _ _ _)

theorem oldSends (h : (cut u f ls uniq a b inputs).OK w) (j : γ) (i : ℕ) :
    SameResidues u.prod (sent f u.p (deck w) j i)
      (sent f u.p ((cut u f ls uniq a b inputs).changed w) j i) := by
  unfold sent
  split
  · exact ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _,
      Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
  · exact dealersInvisible (dvd_refl _) h.1.geom.cop
      ((Branch.legal h.1).gate j) ((deck w).gate j) i

theorem oldResidue (u : Setup d s t) {i : ℕ} (hi : i ∈ u.old) :
    (u.q i : ℤ) ∣ u.prod := by
  have z : u.q i ∣ u.prod := dvd_prod_of_mem u.q hi
  exact_mod_cast z

theorem oldCoordinate (h : (cut u f ls uniq a b inputs).OK w) (j : γ) (i : ℕ)
    {k : ℕ} (hk : k ∈ u.old) (r : Fin 6) :
    Slots.point (sent f u.p (deck w) j i) r ≡
      Slots.point (sent f u.p ((cut u f ls uniq a b inputs).changed w) j i) r [ZMOD u.q k] := by
  apply Int.ModEq.of_dvd (oldResidue u hk)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := oldSends h j i
  fin_cases r
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

end Residues

/-- Bounds for the substituted columns. No conditions on either high
component occur here. All other contributions come from the physical deck. -/
structure Short (R L : ℤ) (f : Frame γ) : Prop where
  inputs : ∀ i, f.owner i ∈ f.replace → accepts (R*L^7) (f.submitted i)
  u : ∀ j i, i ∈ f.corrupt → accepts (R*L^5) (f.dealer j i).u
  a : ∀ j i, i ∈ f.corrupt → accepts (R*L^14) (f.dealer j i).a
  b : ∀ j i, i ∈ f.corrupt → accepts (R*L^14) (f.dealer j i).b
  aux : ∀ j i, i ∈ f.corrupt → accepts (R*L^14) (f.dealer j i).uAux

def literal (L : ℤ) : Circuit.Arg → Prop
  | .literal z => |z| ≤ L
  | _ => True

/-- A reply field can be set to zero until its bound call succeeds.
The adversary's actual packets are retained separately. -/
structure Allowed (p L : ℤ) (o : Circuit.Op) : Prop where
  left : literal L o.left
  right : literal L o.right
  reply : accepts p o.reply
  challenge : match o.stage with
    | .checked α d e => |α| ≤ L ∧ accepts p d ∧ accepts p e
    | .challenged α => |α| ≤ L
    | _ => True

abbrev level (d : Sizes Empty) : ℤ := ((2^d.B : ℕ) : ℤ)


section Physical
variable {u f} {R L : ℤ}

theorem slotBound (w : Space γ Rest d) (i : Index γ d) :
    |(Boxed.widen w).2 i| ≤ (rad d i : ℤ) := by
  have h := Boxed.fits_widen w i
  exact abs_le.mpr ⟨h.1,h.2.le⟩

theorem quotientBound (w : Space γ Rest d) (i : ℕ) :
    |(deck w).input i| ≤ d.R * level d ^ 5 := by
  by_cases hi : i < d.inputs
  · have h := slotBound w (.inr (.inr ⟨i,hi⟩))
    change |(Slots.unpack (Boxed.widen w).2).input i| ≤ _
    simp only [Slots.unpack,Slots.extend,dite_eq_left hi]
    simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level] using h
  · have hz := (Slots.padded (Boxed.widen w).2).inputs i (not_lt.mp hi)
    rw [show (deck w).input i = 0 from hz,abs_zero]
    unfold level
    positivity

theorem physicalRaw (w : Space γ Rest d) (j : γ) (i : ℕ) (hi : i < d.n) :
    let t := (deck w).gate j
    |t.main.1 i| ≤ d.R * level d ^ 5 ∧ |t.a i| ≤ d.R * level d ^ 14 ∧
      |t.b i| ≤ d.R * level d ^ 14 ∧ |t.aux.1 i| ≤ d.R * level d ^ 14 := by
  simp only [deck,Slots.unpack,Slots.extend,dite_eq_left hi]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level]
      using slotBound w (.inl (j,⟨i,hi⟩,0))
  · simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level]
      using slotBound w (.inl (j,⟨i,hi⟩,2))
  · simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level]
      using slotBound w (.inl (j,⟨i,hi⟩,3))
  · simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level]
      using slotBound w (.inl (j,⟨i,hi⟩,4))

theorem rawBounds (w : Space γ Rest d)
    (h : Short d.R (level d) f) (j : γ) (i : ℕ) (hi : i < d.n) (p : ℤ) :
    let z := sent f p (deck w) j i
    accepts (d.R * level d ^ 5) z.u ∧ accepts (d.R * level d ^ 14) z.a ∧
      accepts (d.R * level d ^ 14) z.b ∧ accepts (d.R * level d ^ 14) z.uAux := by
  dsimp only [sent]
  split
  · rename_i hc
    exact ⟨h.u j i hc,h.a j i hc,h.b j i hc,h.aux j i hc⟩
  · obtain ⟨hu,ha,hb,hc⟩ := physicalRaw w j i hi
    exact ⟨acceptsSmall hu,acceptsSmall ha,acceptsSmall hb,acceptsSmall hc⟩

end Physical

section Scales
variable {u f}

theorem oldScale (h : u.Arithmetic) : Scale u.p u.D d.R (level d) := by
  have pos : 0 < u.prod := Nat.pos_of_ne_zero
    (Checks.Valid.nezero (h.valid.mono u.prior)).out
  have hn := u.positive
  have hs := h.seed
  have m : d.n-1+1 = d.n := by omega
  have high := Parameters.scale (m := d.n-1) h.pos h.odd
    (show 1 ≤ s by omega) pos h.oldLe
  simpa only [m,level,h.length,Int.natCast_pow,Nat.cast_ofNat,Setup.D] using high

theorem newScale (h : u.Arithmetic) : Scale u.p u.nextD d.R (level d) := by
  have pos : 0 < u.nextProd := Nat.pos_of_ne_zero
    (Checks.Valid.nezero (h.valid.mono u.effective_sub)).out
  have hn := u.positive
  have hs := h.seed
  have m : d.n-1+1 = d.n := by omega
  have high := Parameters.scale (m := d.n-1) h.pos h.odd
    (show 1 ≤ s by omega) pos h.nextLe
  simpa only [m,level,h.length,Int.natCast_pow,Nat.cast_ofNat,Setup.nextD] using high

theorem selected (u : Setup d s t) : u.S ⊆ range (d.n-1+1) := by
  have := u.positive
  rw [show d.n-1+1 = d.n by omega]
  exact u.selected.trans sdiff_subset

theorem geometry (h : u.Arithmetic) (e : Exposed u f) : Geometry (config u f) := by
  refine ⟨(oldScale h).hp,(oldScale h).odd,h.cop,selected u,?_⟩
  intro i hi
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (u.selected hi)
  exact mem_sdiff.mpr ⟨hm,fun h => hn (e.dealer h)⟩

theorem norm (h : u.Arithmetic) : Masks.rowNorm (d.n-1) u.S ≤ (level d)^2 := by
  have ht := Parameters.rowFit (selected u) h.pos s
  have := u.positive
  have m : d.n-1+1 = d.n := by omega
  have hr : Masks.rowNorm (d.n-1) u.S ≤ level d := by
    simpa only [m,level,h.length,Int.natCast_pow,Nat.cast_ofNat] using ht
  have high : 2 ≤ level d := (oldScale h).hl
  rw [pow_two]
  exact hr.trans (le_mul_of_one_le_right (by omega) (by omega))

theorem scales (h : u.Arithmetic) :
    1 ≤ (d.R:ℤ) ∧ 4 ≤ level d ∧ (u.p:ℤ) ≤ level d ∧ (d.n:ℤ)^d.n ≤ level d := by
  have he := arithmeticScale u.positive h.seed h.pos 0 0
  have hr : (1:ℤ) ≤ d.R := by exact_mod_cast d.hr
  refine ⟨hr,?_⟩
  simpa only [level,h.length,Int.natCast_pow,Nat.cast_ofNat] using
    And.intro he.2.1 (And.intro he.2.2.1 he.2.2.2.2)

end Scales

structure BoundedRow (R L : ℤ) (z : Tape) : Prop where
  u : |z.u| ≤ R*L^15
  a : |z.a| ≤ R*L^24
  b : |z.b| ≤ R*L^24
  aux : |z.uAux| ≤ R*L^24

section Walk
variable {u f} {R L p : ℤ} {a b : Circuit.Wires}

theorem rowBound (h : u.Arithmetic) (values : Short d.R (level d) f)
    (w : Space γ Rest d) (k : Key γ d.n t) :
    BoundedRow d.R (level d) (table f d.n t u.p (deck w) k) := by
  obtain ⟨hr,hl,_,size⟩ := scales h
  have hk := k.2.isLt.trans_le (Nat.sub_le d.n t)
  have each (i : ℕ) (hi : i < d.n) := rawBounds w values k.1 i hi u.p
  exact ⟨(ordinaryRow hr hl size hk (fun i hi => (each i hi).1)).2,
    (auxiliaryRow hr hl size hk (fun i hi => (each i hi).2.1)).2,
    (auxiliaryRow hr hl size hk (fun i hi => (each i hi).2.2.1)).2,
    (auxiliaryRow hr hl size hk (fun i hi => (each i hi).2.2.2)).2⟩

theorem initialBound (h : u.Arithmetic) (values : Short d.R (level d) f)
    (w : Space γ Rest d) (ha : ∀ i, 2*|a i| < u.p) (i : ℕ) :
    |wires f u.p a (deck w) i| ≤ d.R * level d ^ 16 := by
  obtain ⟨hr,hl,pl,_⟩ := scales h
  unfold wires
  split
  · rename_i hi
    exact (inputSlack hr hl (values.inputs i hi)).2.2
  · exact (inputSlack hr hl
      (honestInput hr hl (oldScale h).hp pl (ha i) (quotientBound w i)).2).2.2

theorem argBound (hr : 1 ≤ R) (hl : 4 ≤ L) (x : Circuit.Wires)
    (wire : ∀ i, |x i| ≤ R*L^16) (v : Circuit.Arg) (ok : literal L v) :
    |v.read x| ≤ R*L^18 := by
  have h₂ : 2 ≤ L := by omega
  cases v with
  | literal z =>
    have hz : |z| ≤ L := ok
    exact (Parameters.unitScale hr (show |z| ≤ L^1 by simpa)).trans
      (Parameters.grow (by omega) h₂ (by decide))
  | wire i => exact (wire i).trans (Parameters.grow (by omega) h₂ (by decide))
  | plus i j => exact (Parameters.factors hr h₂ (wire i) (wire j)).1
  | minus i j => exact (Parameters.factors hr h₂ (wire i) (wire j)).2

theorem walk {K : Type} (hr : 1 ≤ R) (hl : 4 ≤ L) (pl : p ≤ L)
    (x : Circuit.Wires) (wire : ∀ i, |x i| ≤ R*L^16)
    (v : K → Tape) (bound : ∀ k, BoundedRow R L (v k))
    (ls : Circuit.Layout K) (ops : ∀ l ∈ ls, Allowed p L l.1) :
    Circuit.bounded R L x (Circuit.load ls v) := by
  induction ls generalizing x with
  | nil => trivial
  | cons item ls ih =>
    obtain ⟨o,k⟩ := item
    have ao : Allowed p L o := ops (o,k) List.mem_cons_self
    have hx := argBound hr hl x wire o.left ao.left
    have hy := argBound hr hl x wire o.right ao.right
    have ht := bound k
    change o.stage.controlled R L (Circuit.args o x) (v k) ∧
      Circuit.bounded R L (Circuit.extend ⟨o,v k⟩ x) (Circuit.load ls v)
    constructor
    · have ch := ao.challenge
      cases hs : o.stage with
      | unused => trivial
      | reduced => exact ⟨hx,hy⟩
      | challenged α =>
        rw [hs] at ch
        exact ⟨⟨hx,hy⟩,⟨ht.a,ht.b⟩,ch⟩
      | checked α d e =>
        rw [hs] at ch
        exact ⟨⟨hx,hy⟩,⟨ht.a,ht.b⟩,ch.1,(replySlack hl pl ch.2.1).2,(replySlack hl pl ch.2.2).2⟩
    · apply ih _ _ (fun l m => ops l (List.mem_cons_of_mem _ m))
      rintro (_|i)
      · exact Parameters.wire hr (by omega) (replySlack hl pl ao.reply).2 ht.u
      · exact wire i

end Walk

/-- Validity of a cut on the actual finite deck. All inequalities for
the shift follow from the singleton checks and the public parameters. -/
theorem cutOK {u : Setup d s t} {f : Frame γ} {ls : Layout γ d.n t}
    (uniq : (ls.map Prod.snd).Nodup) {a b : Circuit.Wires}
    (inputs : Assign u f a b) {w : Space γ Rest d}
    (arith : u.Arithmetic) (e : Exposed u f) (saved : Saved f (deck w))
    (values : Short d.R (level d) f)
    (ops : ∀ l ∈ ls, Allowed u.p (level d) l.1)
    (auth : Circuit.authenticated u.p (wires f u.p a (deck w)) (cells u f ls (deck w))) :
    (cut u f ls uniq a b inputs).OK w := by
  have cb : Circuit.bounded d.R (level d) (wires f u.p a (deck w)) (cells u f ls (deck w)) := by
    obtain ⟨hr,hl,pl,_⟩ := scales arith
    exact walk hr hl pl _ (initialBound arith values w inputs.before) _ (rowBound arith values w) ls ops
  rw [← wiresEq u f ls uniq a (deck w) saved, ← cellsEq u f ls (deck w) e] at cb auth
  refine ⟨⟨geometry arith e,arith.cop',u.nested,inputs.frozen,auth⟩,
      ⟨oldScale arith,newScale arith,norm arith,inputs.before,inputs.after,?_,cb⟩⟩
  intro j
  exact nomatch j


/-- Common arithmetic data for every disclosure. The bound on the
product is required only for sets of at most t parties. -/
structure Public (d : Sizes Empty) (s t : ℕ) where
  p : ℕ
  q : ℕ → ℕ
  positive : 2 ≤ d.n
  odd : p % 2 = 1
  pos : 0 < p
  length : d.B = Parameters.budgetBits d.n p s
  seed : d.n ≤ s
  valid : Checks.Valid q (range d.n)
  cap : ∀ T ⊆ range d.n, T.card ≤ t → Checks.modulus q T ≤ d.R
  cop : ∀ T ⊆ range d.n, IsCoprime (p:ℤ) ((Checks.modulus q T:ℤ) * (d.n-1).factorial)

namespace Public

/-- Realize the common data from a single family of distinct prime
bases and the advertised radius. -/
def powers {w c p : ℕ} {β : ℕ → ℕ} (hn : 2 ≤ d.n) (hp : p.Prime)
    (odd : p % 2 = 1) (larger : d.n-1 < p)
    (length : d.B = Parameters.budgetBits d.n p s) (seed : d.n ≤ s)
    (prime : ∀ i ∈ range d.n, (β i).Prime)
    (distinct : Set.InjOn β (range d.n)) (other : ∀ i ∈ range d.n, p ≠ β i)
    (upper : ∀ i ∈ range d.n, β i ≤ 2^c) (radius : 2^(t*w) ≤ d.R) :
    Public d s t where
  p := p
  q := Parameters.primePower β w
  positive := hn
  odd := odd
  pos := hp.pos
  length := length
  seed := seed
  valid := Parameters.validPowers prime distinct
  cap T hT ht := by
    have hu (i : ℕ) (hi : i ∈ T) := And.intro (prime i (hT hi)).one_lt (upper i (hT hi))
    exact (Parameters.modulusBounds (w := w) hu).1.trans
      ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ht)).trans radius)
  cop T hT := Parameters.availableLift hp larger (fun i hi => prime i (hT hi))
    (fun i hi => other i (hT hi))

variable (v : Public d s t)

def D (T : Finset ℕ) : ℤ := (Checks.modulus v.q T : ℤ) * (d.n-1).factorial

theorem chooseRows (T : Finset ℕ) (sub : T ⊆ range n) (small : T.card ≤ t) :
    ∃ S ⊆ range n \ T, S.card = n-t := by
  apply exists_subset_card_eq
  rw [card_sdiff_of_subset sub,card_range]
  omega

/-- The interpolation columns are chosen from the old set alone. -/
def setup (T U : Finset ℕ) (inside : U ⊆ range d.n) (later : T ⊆ U)
    (small : T.card ≤ t) : Setup d s t where
  p := v.p
  q := v.q
  old := T
  next := U
  S := (chooseRows T (later.trans inside) small).choose
  count := (chooseRows T (later.trans inside) small).choose_spec.2
  selected := (chooseRows T (later.trans inside) small).choose_spec.1
  prior := later.trans inside
  later := later
  inside := inside
  positive := v.positive

variable {T U : Finset ℕ} {inside : U ⊆ range d.n} {later : T ⊆ U} {small : T.card ≤ t}

theorem arithmetic (legal : U = range d.n ∨ U.card ≤ t) :
    (v.setup T U inside later small).Arithmetic := by
  let u := v.setup T U inside later small
  have hu : u.effective.card ≤ t := by
    change (if U = range d.n then T else U).card ≤ t
    split
    · exact small
    · exact legal.resolve_left (by assumption)
  exact ⟨v.odd,v.pos,v.length,v.seed,v.valid,v.cap T u.prior small,
    v.cap u.effective u.effective_sub hu,v.cop T u.prior,v.cop u.effective u.effective_sub⟩

theorem current (inside : U ⊆ range d.n) (later : T ⊆ U) (small : T.card ≤ t) :
    (v.setup T U inside later small).D = v.D T := rfl

theorem following (inside : U ⊆ range d.n) (later : T ⊆ U) (small : T.card ≤ t) :
    (v.setup T U inside later small).nextD =
      if U = range d.n then v.D T else v.D U := by
  change v.D (if U = range d.n then T else U) = _
  split <;> rfl

end Public


/-- Convert the finite party identifiers used by the interaction tree
to the natural indices of the CRT columns. -/
def roster (T : Finset (Fin n)) : Finset ℕ := T.image Fin.val

theorem roster_sub (T : Finset (Fin n)) : roster T ⊆ range n := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr j.isLt

theorem roster_mono {T U : Finset (Fin n)} (h : T ⊆ U) : roster T ⊆ roster U :=
  image_mono Fin.val h

@[simp] theorem mem_roster {T : Finset (Fin n)} {i : Fin n} :
    i.val ∈ roster T ↔ i ∈ T := by
  constructor
  · intro hi
    obtain ⟨j,hj,e⟩ := mem_image.mp hi
    exact (Fin.ext e : j = i) ▸ hj
  · exact mem_image_of_mem _

@[simp] theorem roster_card (T : Finset (Fin n)) : (roster T).card = T.card :=
  card_image_of_injective _ Fin.val_injective

@[simp] theorem roster_univ : roster (univ : Finset (Fin n)) = range n := by
  apply Subset.antisymm (roster_sub _)
  intro i hi
  exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩

@[simp] theorem roster_full {T : Finset (Fin n)} : roster T = range n ↔ T = univ := by
  constructor
  · intro h
    ext i
    simp [← mem_roster,h,i.isLt]
  · rintro rfl
    exact roster_univ

namespace Public
variable (v : Public d s t) (T U : Finset (Fin d.n)) (later : T ⊆ U) (small : T.card ≤ t)

def setupFin : Setup d s t :=
  v.setup (roster T) (roster U) (roster_sub _) (roster_mono later) (by simpa using small)

theorem arithmeticFin (legal : U.card ≤ t ∨ U = univ) :
    (v.setupFin T U later small).Arithmetic := by
  apply v.arithmetic
  simpa using legal.symm

theorem currentFin : (v.setupFin T U later small).D = v.D (roster T) := rfl

theorem followingFin : (v.setupFin T U later small).nextD =
    if U = univ then v.D (roster T) else v.D (roster U) := by
  unfold setupFin
  rw [following]
  simp only [roster_full]

end Public


/-! ## From frozen packet arrays to the canonical frame -/

open HybridCalls

/-- Malformed or inconsistent messages are allowed. The two wide
components are decoded only to obtain representatives agreeing with
the honest recipients. No test is made on their magnitude. -/
structure Packets (γ : Type) (n : ℕ) where
  prep : Frozen n
  inputs : Frozen n
  owner : ℕ → ℕ
  masks : γ → ℕ → ℕ → Tape
  msg : ℕ → Packet

namespace Packets
variable (r : Packets γ n) (q : ℕ → ℕ)

def rows (j : γ) : ShortRows where
  u i k := (r.masks j i k).u
  a i k := (r.masks j i k).a
  b i k := (r.masks j i k).b
  uAux i k := (r.masks j i k).uAux

def decoded (j : γ) (i : ℕ) : Tape :=
  let read := fun (z : Tape → ℤ) => Checks.decode q r.prep.honest (fun k => z (r.masks j i k))
  ⟨read Tape.u,read Tape.v,read Tape.a,read Tape.b,read Tape.uAux,read Tape.vAux⟩

def frame (I : ℕ) (z : Deck γ) : Frame γ where
  corrupt := r.prep.corrupt
  dealer := r.decoded q
  owner := r.owner
  replace := r.inputs.corrupt
  submitted i := if i < I then Checks.decode q r.inputs.honest (r.msg i) else 0
  saved := z.input

theorem saved (I : ℕ) (z : Deck γ) : Saved (r.frame q I z) z := fun _ _ => rfl

/-- The acceptance tests use the frozen honest roster from each
invocation, including when an input owner was corrupted after prep. -/
structure Accepted (I : ℕ) (R L : ℤ) : Prop where
  masks : ∀ j, ShortAccepted r.prep q R L (r.rows j)
  inputs : ∀ i < I, ∃ veto, (bounds r.inputs q (r.owner i) (R*L^7) (r.msg i)).answer veto = true

variable {q r} {I : ℕ} {R L : ℤ}

theorem short (h : r.Accepted q I R L) (hr : 1 ≤ R) (hl : 4 ≤ L) (z : Deck γ) :
    Short R L (r.frame q I z) := by
  have small (j : γ) := shortPassed (h.masks j)
  have inside (i : ℕ) (hi : i ∈ (r.frame q I z).corrupt) : i < n :=
    mem_range.mp (mem_sdiff.mp hi).1
  refine ⟨?_,fun j i hi => (small j).u i (inside i hi),
    fun j i hi => (small j).a i (inside i hi),fun j i hi => (small j).b i (inside i hi),
    fun j i hi => (small j).uAux i (inside i hi)⟩
  intro i _
  unfold frame
  dsimp only
  split
  · rename_i hi
    obtain ⟨_,hit⟩ := h.inputs i hi
    exact (singleton _ _).mpr (boundsPass.mp hit).1
  · apply acceptsSmall
    rw [abs_zero]
    positivity

/-- Actual private messages received at holder k. -/
def received (r : Packets γ n) (p : ℤ) (z : Deck γ) (j : γ) (i k : ℕ) : Tape :=
  if i ∈ r.prep.corrupt then r.masks j i k else distributions p (z.gate j) i

def receivedInput (r : Packets γ n) (p : ℤ) (z : Deck γ) (x : Circuit.Wires) (i k : ℕ) : ℤ :=
  if r.owner i ∈ r.inputs.corrupt then r.msg i k else x i + p*z.input i

theorem delivered (valid : Checks.Valid q (range n)) {k : ℕ} (hk : k ∈ r.prep.honest)
    (I : ℕ) (p : ℤ) (z : Deck γ) (j : γ) (i : ℕ) (c : Fin 6) :
    (Slots.point (sent (r.frame q I z) p z j i) c : ZMod (q k)) =
    (Slots.point (r.received p z j i k) c : ZMod (q k)) := by
  by_cases hi : i ∈ r.prep.corrupt
  · simp only [sent,frame,received,hi,ite_true]
    have h : Slots.point (r.decoded q j i) c =
        Checks.decode q r.prep.honest (fun a => Slots.point (r.masks j i a) c) := by
      fin_cases c <;> rfl
    rw [h]
    exact Checks.decodeAt (valid.mono r.prep.subset) _ hk
  · simp only [sent,frame,received,hi,ite_false]

theorem deliveredInput (valid : Checks.Valid q (range n)) {k : ℕ} (hk : k ∈ r.inputs.honest)
    (p : ℤ) (z : Deck γ) (x : Circuit.Wires) {i : ℕ} (hi : i < I) :
    (wires (r.frame q I z) p x z i : ZMod (q k)) =
    (r.receivedInput p z x i k : ZMod (q k)) := by
  simp only [wires,frame,receivedInput,ite_eq_left hi]
  split
  · exact Checks.decodeAt (valid.mono r.inputs.subset) _ hk
  · rfl

theorem deliveredRow (valid : Checks.Valid q (range n)) {k : ℕ} (hk : k ∈ r.prep.honest)
    (I : ℕ) (p : ℤ) (z : Deck γ) (j : Key γ n t) (c : Fin 6) :
    (Slots.point (table (r.frame q I z) n t p z j) c : ZMod (q k)) =
      (Masks.moment (range n) (fun i => Slots.point (r.received p z j.1 i k) c) j.2.val : ZMod (q k)) := by
  have point (A : ℕ → Tape) : Slots.point (moments (range n) A j.2.val) c =
      Masks.moment (range n) (fun i => Slots.point (A i) c) j.2.val := by
    fin_cases c <;> rfl
  rw [table,point]
  simp only [Masks.moment,Int.cast_sum,Int.cast_mul,delivered valid hk]

end Packets

end CRTActive.Concrete
