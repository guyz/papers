module
public import Adaptive.Progress
public import Adaptive.Retained

/-! A disclosure can occur after a release vector has been fixed.
At the final change of assignment the programmed vector coincides
with the actual vector even if the receiver later vetoes delivery. -/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Spec
open Finset Protocol Replay Signals Concrete Interaction

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ}
variable (c : Spec γ d t s) (x : Circuit.Wires)

theorem active {J : Type} (os : Code J) (z v : Row J) (u : Phase J) (m : J → Gates.Tape) :
    ∀ k ∈ Circuit.load (layout z v u os) m, k.op.stage ≠ .unused := by
  induction os generalizing u with
  | nil => simp [layout,Circuit.load]
  | cons o os ih =>
    rw [Signals.load_cons,List.forall_mem_cons]
    refine ⟨?_,ih _⟩
    cases u <;> simp [cell,stage]

theorem proper (T : Roster d) (small : T.card ≤ t) (_p : 2*t < d.n) : T ≠ univ := by
  rintro rfl
  simp at small
  omega

def targetD (T U : Roster d) :=
  if U = univ then c.pub.D (roster T) else c.pub.D (roster U)

theorem atReal (b : Batch γ d t) (a : ℕ) (de : Diff (K γ d t)) (w : Deck γ)
    (D : ℤ) (good : Circuit.correct c.pub.p (c.inputs x univ b w)
      (Circuit.load (layout b.z b.c (.release a de (c.ideal x b)) c.code) (c.masks b.mask w))) :
    c.released x b w univ = returned c.pub.p D (c.ideal x b) b.z
        (c.masks b.mask w) (c.inputs x univ b w) c.code ∧
      c.output x b w univ = c.ideal x b := by
  have eq := c.effective x univ b w
  rw [partialInput,Ideal.revealAll] at eq
  obtain ⟨real,ans⟩ := realOutputs D good eq (show c.ideal x b = _ from rfl)
  simp only [output,released,ite_true]
  exact ⟨real.symm,ans⟩

theorem targetResult (T U : Roster d) (b : Batch γ d t) (a : ℕ)
    (de : Diff (K γ d t)) (w : Deck γ)
    (good : Circuit.correct c.pub.p (c.inputs x U b w)
      (Circuit.load (layout b.z b.c (.release a de (c.ideal x b)) c.code) (c.masks b.mask w))) :
    c.released x b w U = returned c.pub.p (c.targetD T U) (c.ideal x b) b.z
        (c.masks b.mask w) (c.inputs x U b w) c.code ∧ c.output x b w U = c.ideal x b := by
  by_cases e : U = univ
  · subst U
    exact c.atReal x b a de w _ good
  · simp [output,released,targetD,e]

def Captured (T U : Roster d) (a : Coin.Bits s) (v w : Deck γ) (h : Clock γ d t) : Prop :=
  Circuit.openings c.pub.p (c.targetD T U) (c.inputs x U h.data v)
      (Circuit.load (c.plan x h a) (c.masks h.data.mask v)) =
    Circuit.openings c.pub.p (c.pub.D (roster T)) (c.inputs x T h.data w)
      (Circuit.load (c.plan x h a) (c.masks h.data.mask w))

def CorrectAt (U : Roster d) (a : Coin.Bits s) (v : Deck γ) (h : Clock γ d t) : Prop :=
  ∀ b de flag, h = .released b de flag →
    Circuit.correct c.pub.p (c.inputs x U b v) (Circuit.load (c.plan x h a) (c.masks b.mask v))

theorem visible (T U : Roster d) (a : Coin.Bits s) (v w : Deck γ) (h : Clock γ d t)
    (small : T.card ≤ t) (eq : c.Captured x T U a v w h) (sound : c.CorrectAt x U a v h) :
    c.trace x U v a h = c.trace x T w a h := by
  have aux := Signals.auxEq eq
  have main := Signals.mainEq eq
  cases h with
  | setup => rfl
  | aux => exact congrArg (fun l => (⟨l,[],none,[],[],[],none⟩ : Transcript s)) aux
  | gates b i =>
    dsimp only [Clock.data] at aux main
    rw [trace,trace,aux,main]
  | coin b =>
    have pre := Signals.pendingEq (a := Nat.ofBits a) rfl eq
    dsimp only [Clock.data] at aux main pre
    simp only [trace,preView,aux,main,pre]
  | test b de =>
    have pre := Signals.pendingEq (a := Nat.ofBits a) rfl eq
    have last := Signals.residualsEq (a := Nat.ofBits a) (de := de) rfl eq
    dsimp only [Clock.data] at aux main pre last
    simp only [trace,testView,preView,aux,main,pre,last]
  | released b de flag =>
    have pre := Signals.pendingEq (a := Nat.ofBits a) rfl eq
    have last := Signals.residualsEq (a := Nat.ofBits a) (de := de) rfl eq
    have sent := Signals.returnedEq (a := Nat.ofBits a) (de := de) (y := c.ideal x b) eq
    obtain ⟨out,answer⟩ := c.targetResult x T U b (Nat.ofBits a) de v (sound b de flag rfl)
    dsimp only [Clock.data] at aux main pre last sent
    have prior := proper T small c.majority
    rw [trace,trace,out,answer,sent]
    simp only [testView,preView,aux,main,pre,last,released,output,prior,ite_false]


variable [Fintype γ] [DecidableEq γ]

theorem translateTrace {T U : Roster d} {w : Coins γ d s} {h : Clock γ d t}
    {sub : T ⊆ U} {small : T.card ≤ t}
    (ok : (c.window x T U h w sub small).OK w)
    (v : c.Valid T h.data) (a : c.Tested x T w h)
    (sound : c.Sound x T w h) (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    c.trace x U (deck ((c.window x T U h w sub small).forward w)) w.1 h =
      c.trace x T (deck w) w.1 h := by
  apply c.visible x T U _ _ _ h small
  · rw [Captured,retainedInputs ok v.held v.mask.1 outside,retainedCells ok v.held v.mask.1 outside]
    rw [targetD,← c.pub.followingFin T U sub small]
    exact Circuit.openingsEq _ _ _ _ _ _ _
  · intro b de flag eq
    have data : b = h.data := by rw [eq]; rfl
    have good := sound b de flag eq
    rw [data] at good ⊢
    rw [retainedInputs ok v.held v.mask.1 outside,retainedCells ok v.held v.mask.1 outside]
    let u := c.pub.setupFin T U sub small
    have agree : Circuit.agrees u.D (c.inputs x T h.data (deck w))
        (planned c.pub.p u.D (c.partialInput x T) (c.partialInput x U)
          (c.inputs x T h.data (deck w))) := by
      intro i
      rw [planned,Int.modEq_iff_dvd,add_sub_cancel_left]
      exact Masks.liftDvd _ _ _
    exact Circuit.transfer ok.1.geom.cop ok.1.cop u.nested agree _
      (c.authentication x a) good (active _ _ _ _ _)

def edge (γ : Type) [DecidableEq γ] [Fintype γ] (d : Sizes Empty) (s : ℕ) :
    Finset (Coins γ d s) := Boxed.edge (rad d) (Coin.Bits s) d.B

theorem change (z : Driver γ d t s W) :
    (c.kernel x).Change z (c.failure x z) (edge γ d s) := by
  refine ⟨c.earlier x,?_⟩
  intro k hk T U w here limit good outside
  obtain ⟨v,a⟩ := c.prefixValid x T w z k
  rw [here] at v
  have small := ((c.kernel x).sliced T w z k).2.1
  rw [here] at small
  have ok := c.windowOK x v a limit.1 small limit.2
  exact retainedEndpoint ok v.held outside
    (c.translateTrace x ok v a (c.sacrifice x z T w k hk good) outside)

structure Budget (lam N : ℕ) : Prop where
  length : d.inputs + c.code.length ≤ N
  rows : Fintype.card γ ≤ c.code.length ⌈/⌉ (d.n-t)
  bits : s = lam + 2*d.n + 2*Nat.clog 2 (N+2) + 40

theorem single {lam N : ℕ} (par : c.Budget lam N) (z : Driver γ d t s W) :
    System.TV lam
      (fun w => z.run ((c.kernel x).step true) ((c.kernel x).start w))
      (fun w => z.run ((c.kernel x).step false) ((c.kernel x).start w)) := by
  have ht := c.majority
  have hb : 2*s+2*d.n ≤ d.B := by
    rw [c.pub.length,Parameters.budgetBits]
    exact parameterSlackPrime c.pub.positive c.large
  exact (c.kernel x).secure _ _ _ (c.change x z) (c.rate x z)
    (Boxed.edgeBound (Slots.radius_pos d.hr d.hl d.level)
      (Slots.radius_dvd _ _ _)
      (Slots.count_le par.rows (by simp) ht c.pub.seed par.length))
    (by omega) c.pub.positive (Nat.le_pow_clog (by decide : 1 < 2) (N+2)) par.bits.ge hb

end CRTActive.Hybrid.Spec
