module
public import Adaptive.History
public import Adaptive.SignalProof

/-! Causal acceptance of singleton bounds, preliminary differences,
and the final zero check. -/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Spec
open Finset Protocol Replay Signals Concrete Interaction

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ}
variable (c : Spec γ d t s) (x : Circuit.Wires)

def Auth (T : Roster d) (w : Coins γ d s) (b : Batch γ d t)
    (de : Diff (K γ d t)) : Prop :=
  c.Pair de ∧ prelim c.pub.p de c.code
    (pending (Nat.ofBits w.1) b.z (c.masks b.mask (deck w)) (c.inputs x T b (deck w)) c.code)

def Done (w : Coins γ d s) (b : Batch γ d t) (de : Diff (K γ d t)) : Prop :=
  passed c.pub.p (residuals de (Nat.ofBits w.1) b.z b.c (c.masks b.mask (deck w)) c.code)

def Tested (T : Roster d) (w : Coins γ d s) : Clock γ d t → Prop
| .test b de => c.Auth x T w b de
| .released b de _ => c.Auth x T w b de ∧ c.Done w b de
| _ => True

structure Valid (r : Roster d) (b : Batch γ d t) : Prop where
  mask : LegalMask r b.mask
  held : b.frozen ⊆ r
  inputs : c.Replace b.frozen b.replacements
  replies : c.Small b.z
  auxiliary : c.Small b.c

theorem zero : c.Small (fun _ => 0) := by
  intro k
  apply HybridCost.acceptsSmall
  simp

theorem first (r : Roster d) (m : Deal γ) (ok : LegalMask r m) :
    c.Valid r (beginning m) :=
  ⟨ok,empty_subset _,by intro i hi; contradiction,c.zero,c.zero⟩

theorem initial : c.Valid ∅ (Clock.setup : Clock γ d t).data :=
  c.first _ _ ⟨empty_subset _, by intro j i hi; contradiction⟩

theorem advance (T : Roster d) (w : Coins γ d s) (r : Roster d)
    (h : Clock γ d t) (q : Submission γ d t)
    (v : c.Valid r h.data) (a : c.Tested x T w h) :
    let y := c.tick r (c.trace x T (deck w) w.1 h) q h
    c.Valid r y.data ∧ c.Tested x T w y := by
  dsimp only
  cases h with
  | setup =>
    rw [tick]
    split
    · rename_i ok
      exact ⟨c.first _ _ ok,trivial⟩
    · exact ⟨v,a⟩
  | aux m =>
    rw [tick]
    split
    · rename_i ok
      exact ⟨⟨v.mask,Subset.rfl,ok.1,c.zero,ok.2⟩,trivial⟩
    · exact ⟨v,a⟩
  | gates b i =>
    rw [tick]
    split
    · split
      · rename_i ok
        exact ⟨⟨v.mask,v.held,v.inputs,ok.1,v.auxiliary⟩,trivial⟩
      · exact ⟨v,a⟩
    · exact ⟨v,trivial⟩
  | coin b =>
    rw [tick]
    split
    · rename_i yes
      exact ⟨v,yes⟩
    · exact ⟨v,a⟩
  | test b de =>
    rw [tick]
    split
    · rename_i yes
      exact ⟨v,a,yes⟩
    · exact ⟨v,a⟩
  | released b de flag =>
    cases flag <;> exact ⟨v,a⟩


theorem short {r : Roster d} {b : Batch γ d t} (v : c.Valid r b) (w : Deck γ) :
    Short d.R (level d) (c.frame b w) :=
  ⟨fun i h => v.inputs i (mem_roster.mp h),
    fun j i hi => (v.mask.2 j i hi).1,
    fun j i hi => (v.mask.2 j i hi).2.1,
    fun j i hi => (v.mask.2 j i hi).2.2.1,
    fun j i hi => (v.mask.2 j i hi).2.2.2⟩

include c in
theorem alpha (a : Coin.Bits s) : |(Nat.ofBits a:ℤ)| ≤ level d := by
  rw [abs_of_nonneg (by positivity)]
  exact le_trans (by exact_mod_cast (Nat.ofBits_lt_two_pow a).le) c.params.bits

variable [DecidableEq γ]

theorem through (T : Roster d) (w : Coins γ d s) (r : Roster d)
    (h : Clock γ d t) (r' : Roster d) (h' : Clock γ d t)
    (path : (c.kernel x).Path T w r h r' h')
    (v : c.Valid r h.data) (a : c.Tested x T w h) :
    c.Valid r' h'.data ∧ c.Tested x T w h' := by
  induction path with
  | same => exact ⟨v,a⟩
  | send r h q _ ih =>
    cases q with
    | none => exact ih v a
    | some q =>
      obtain ⟨v',a'⟩ := c.advance x T w r h q v a
      exact ih v' a'
  | expose r h i _ _ _ ih =>
    have sub := subset_insert i r
    exact ih ⟨⟨v.mask.1.trans (roster_mono sub),v.mask.2⟩,v.held.trans sub,
      v.inputs,v.replies,v.auxiliary⟩ a

theorem prefixValid (T : Roster d) (w : Coins γ d s)
    (z : Driver γ d t s W) (k : ℕ) :
    let a := (c.kernel x).slice T w z k
    c.Valid a.roster a.stage.data ∧ c.Tested x T w a.stage :=
  c.through x _ _ _ _ _ _ ((c.kernel x).sliced T w z k).1 c.initial trivial


omit [DecidableEq γ] in
def Permitted : Phase (K γ d t) → Prop
| .early => True
| .coin a => |(a:ℤ)| ≤ level d
| .test a de | .release a de _ => |(a:ℤ)| ≤ level d ∧ c.Pair de

omit [DecidableEq γ] in
theorem permitted {T : Roster d} {w : Coins γ d s} {h : Clock γ d t}
    (a : c.Tested x T w h) : c.Permitted (c.phase x w.1 h) := by
  cases h with
  | setup | aux | gates => trivial
  | coin => exact c.alpha w.1
  | test => exact ⟨c.alpha w.1,a.1⟩
  | released => exact ⟨c.alpha w.1,a.1.1⟩

omit [DecidableEq γ] in
theorem accepted (z v : Row (K γ d t)) (u : Phase (K γ d t))
    (os : Code (K γ d t)) (bound : c.Small z) (ready : c.Permitted u)
    (lit : ∀ o ∈ os, literal (level d) o.left ∧ literal (level d) o.right) :
    ∀ a ∈ layout z v u os, Allowed c.pub.p (level d) a.1 := by
  induction os generalizing u with
  | nil => simp [layout]
  | cons o os ih =>
    rw [layout,List.forall_mem_cons]
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp lit
    constructor
    · refine ⟨head.1,head.2,bound _,?_⟩
      cases u with
      | early => trivial
      | coin => exact ready
      | test | release => exact ⟨ready.1,ready.2 o.key⟩
    · apply ih _ _ rest
      cases u <;> exact ready

omit [DecidableEq γ] in
theorem authentication {T : Roster d} {w : Coins γ d s} {h : Clock γ d t}
    (a : c.Tested x T w h) :
    Circuit.authenticated c.pub.p (c.inputs x T h.data (deck w))
      (Circuit.load (c.plan x h w.1) (c.masks h.data.mask (deck w))) := by
  apply Signals.layoutAuthenticated
  cases h with
  | setup | aux | gates | coin => trivial
  | test => exact a.2
  | released => exact a.1.2

omit [DecidableEq γ] in
theorem windowOK {T U : Roster d} {w : Coins γ d s} {h : Clock γ d t}
    (v : c.Valid T h.data) (a : c.Tested x T w h) (sub : T ⊆ U)
    (small : T.card ≤ t) (legal : U.card ≤ t ∨ U = univ) :
    (c.window x T U h w sub small).OK w :=
  cutOK (c.distinct x h w.1) (c.assignment x _ _ T U sub small)
    (c.pub.arithmeticFin T U sub small legal) (c.exposed rfl v.mask.1 v.held _)
    (c.saved _ _) (c.short v _) (c.accepted _ _ _ _ v.replies (c.permitted x a) c.literals)
    (c.authentication x a)

variable [Fintype γ]

def failure (z : Driver γ d t s W) (T : Roster d) : Finset (Coins γ d s) :=
  (c.freeze x).bad z (c.rows x T) c.pub.p T

theorem rate (z : Driver γ d t s W) (T : Roster d) :
    2^s * (c.failure x z T).card ≤ Fintype.card (Coins γ d s) := by
  let _ : Fact c.pub.p.Prime := ⟨c.prime⟩
  exact (c.freeze x).rate z (c.rows x T) c.params T

def Sound (T : Roster d) (w : Coins γ d s) (h : Clock γ d t) : Prop :=
  ∀ b de flag, h = .released b de flag →
    Circuit.correct c.pub.p (c.inputs x T b (deck w))
      (Circuit.load (c.plan x h w.1) (c.masks b.mask (deck w)))

theorem sacrifice (z : Driver γ d t s W) (T : Roster d) (w : Coins γ d s)
    (k : ℕ) (hk : k ≤ t) (good : w ∉ c.failure x z T) :
    c.Sound x T w ((c.kernel x).slice T w z k).stage := by
  intro b de flag e
  have a := (c.prefixValid x T w z k).2
  rw [e,Tested] at a
  have committed : (c.freeze x).anchor ((c.kernel x).slice T w z k).stage = some b := by
    rw [e]; rfl
  rw [e]
  apply Signals.layoutCorrect
  exact (c.freeze x).correct z (c.rows x T) hk committed good
    (Signals.identities a.1.2 a.2)

end CRTActive.Hybrid.Spec
