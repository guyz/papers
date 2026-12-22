module
public import Adaptive.Starts
public import Adaptive.Veto

/-!
# Synchronization of the channel controller and the arithmetic clock

The controller can hold an offer while disclosures change its current
roster. The invariant records the frozen predecessor even for a failed
offer. For a successful offer it proves the actual list of orders will
install its advertised successor on every legal extension of the
roster. In the real machine the tape and registered input are fixed.
-/

@[expose] public section
noncomputable section

namespace CRTActive.Hybrid.Wire.Alignment
open Finset Protocol Network Signals
open Concrete (roster)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
  (x : Circuit.Wires) (w : Coins γ d s)

def view (r : Roster d) (h : Clock γ d t) := c.read x univ w r h

def raw (r : Roster d) (h : Clock γ d t) : Spec.RealState γ d t s :=
  (c.normalize x,⟨r,h,w⟩)

def Margins : Prop :=
  ∀ r : Roster d, r.card ≤ t → Adapter.Gap c (snapshot r)

structure Legal (r : Roster d) (h : Clock γ d t) : Prop where
  budget : r.card ≤ t
  valid : c.Valid r h.data
  tested : c.Tested x univ w h

variable {r r' : Roster d} {h : Clock γ d t} {b : Book γ d t s}

theorem Legal.later (old : Legal c x w r h) (sub : r ⊆ r') (small : r'.card ≤ t) :
    Legal c x w r' h := by
  have v := old.valid
  exact ⟨small,⟨⟨v.mask.1.trans (Concrete.roster_mono sub),v.mask.2⟩,
    v.held.trans sub,v.inputs,v.replies,v.auxiliary⟩,old.tested⟩

theorem Legal.install (old : Legal c x w r h) (orders : List (Submission γ d t)) :
    Legal c x w r (Adapter.install c x univ w r h orders) := by
  induction orders generalizing h with
  | nil => exact old
  | cons a os ih =>
    obtain ⟨ok,done⟩ := c.advance x univ w r h a old.valid old.tested
    exact ih ⟨old.budget,ok,done⟩

def jobAt (h : Clock γ d t) : Job γ d t → Prop
  | .auxiliary => ∃ m, h = .aux m
  | .layer i z => ∃ u, h = .gates u i ∧ u.z = z ∧ i < c.code.length
  | .differences => ∃ u, h = .coin u

def width : Job γ d t → ℕ
  | .auxiliary => c.code.length
  | .layer i _ => available c.code i - i
  | .differences => 2*c.code.length

def senders (r : Roster d) : Stage γ d t → Prop
  | .maskCall a | .inputCall _ a | .respond _ a _ | .reconstruct a _ | .ballot a _ => a ⊆ r
  | _ => True

/-- At the response step the entire saved vector is the one on the
matching clock. At the next step every corresponding reply is checked. -/
def phase (h : Clock γ d t) : Stage γ d t → Prop
  | .masks | .maskCall _ => h = .setup
  | .openToKing j => jobAt c h j
  | .respond j old zs => jobAt c h j ∧ zs = kingData c (view c x w old h) j
  | .replyCall j n _ => jobAt c h j ∧ n = width c j
  | .inputs aux | .inputCall aux _ => (∃ m, h = .aux m) ∧ c.Small aux
  | .challenge => ∃ u, h = .gates u c.code.length
  | .prelim de => (∃ u, h = .coin u) ∧ c.Pair de
  | .residual => ∃ u de, h = .test u de
  | .release => ∃ u de, h = .released u de none
  | .reconstruct _ zs => (∃ u de, h = .released u de none) ∧
      zs = Adapter.published c.code (c.trace x univ (deck w) w.1 h).released
  | .ballot _ _ => ∃ u de, h = .released u de none
  | .readDecision => ∃ u de, h = .released u de (some true)

def ready (r : Roster d) (h : Clock γ d t) (a : Stage γ d t) : Prop :=
  senders r a ∧ phase c x w h a

/-- The source clock is determined even while a refusal is pending. -/
def pendingAt (h : Clock γ d t) : Stage γ d t → Prop
  | .openToKing .auxiliary => h = .setup
  | .inputs _ => ∃ m, h = .aux m
  | .openToKing (.layer j _) =>
      (j = 0 ∧ ∃ m, h = .aux m) ∨
      (∃ u i, h = .gates u i ∧ i < c.code.length ∧ j = available c.code i)
  | .challenge =>
      (c.code.length = 0 ∧ ∃ m, h = .aux m) ∨
      (∃ u i, h = .gates u i ∧ i < c.code.length ∧ c.code.length = available c.code i)
  | .openToKing .differences | .prelim _ | .residual => ∃ u, h = .coin u
  | .release => ∃ u de, h = .test u de
  | .readDecision => ∃ u de, h = .released u de none
  | _ => False

def future (r : Roster d) (h : Clock γ d t) (a : Stage γ d t)
    (orders : Orders γ d t s) :=
  ∀ u : Roster d, r ⊆ u → u.card ≤ t →
    ready c x w u (Adapter.install c x univ w u h (orders u (view c x w u h))) a

def result (h : Clock γ d t) :=
  ((c.trace x univ (deck w) w.1 h).decision.getD none).map (Adapter.published c.code)

def aligned (r : Roster d) (h : Clock γ d t) : Status γ d t s → Prop
  | .ready a => ready c x w r h a
  | .awaiting ok a orders => pendingAt c h a ∧ (ok = true → future c x w r h a orders)
  | .stopped out => out = result c x w h

theorem readyLater {a : Stage γ d t} (old : ready c x w r h a) (sub : r ⊆ r') :
    ready c x w r' h a := by
  refine ⟨?_,old.2⟩
  have prev := old.1
  cases a <;> simp only [senders] at prev ⊢ <;> exact prev.trans sub

theorem alignedLater {a : Status γ d t s} (old : aligned c x w r h a) (sub : r ⊆ r') :
    aligned c x w r' h a := by
  cases a with
  | ready => exact readyLater c x w old sub
  | awaiting => exact ⟨old.1,fun ok u more => old.2 ok u (sub.trans more)⟩
  | stopped => exact old

theorem noPendingDecision {a : Stage γ d t} (old : pendingAt c h a) :
    result c x w h = none := by
  cases a with
  | inputs =>
    obtain ⟨_,rfl⟩ := old
    rfl
  | openToKing j =>
    cases j with
    | auxiliary => rw [show h = .setup from old]; rfl
    | differences => obtain ⟨_,rfl⟩ := old; rfl
    | layer => rcases old with ⟨_,_,rfl⟩ | ⟨_,_,rfl,_,_⟩ <;> rfl
  | challenge => rcases old with ⟨_,_,rfl⟩ | ⟨_,_,rfl,_,_⟩ <;> rfl
  | prelim | residual => obtain ⟨_,rfl⟩ := old; rfl
  | release | readDecision => obtain ⟨_,_,rfl⟩ := old; rfl
  | _ => contradiction

def Good (z : Book γ d t s × Spec.RealState γ d t s) : Prop :=
  ∃ h, z.2 = raw c x w z.1.r h ∧ Legal c x w z.1.r h ∧ aligned c x w z.1.r h z.1.status

def Runs (r : Roster d) (h : Clock γ d t) (e : Exchange c) : Prop :=
  let z := e.runState c.realStep (raw c x w r h)
  Good c x w (z.2.1,z.1)

theorem returns (old : Legal c x w r h) (ok : aligned c x w r h b.status)
    (same : b.r = r) (msg : Notice c) :
    Runs c x w r h (.stop (b,msg)) := by
  subst r
  exact ⟨h,rfl,old,ok⟩

theorem observeRuns (r : Roster d) (h : Clock γ d t) (f : View γ d s → Exchange c) :
    Runs c x w r h (observe c f) ↔ Runs c x w r h (f (view c x w r h)) := by
  unfold Runs
  rw [observe,Driver.runState,raw,Spec.realStep,c.realView_eq x]
  rfl

theorem ordersRun (r : Roster d) (h : Clock γ d t)
    (orders : List (Submission γ d t)) (rest : Exchange c) :
    Runs c x w r h (submit c orders rest) ↔
      Runs c x w r (Adapter.install c x univ w r h orders) rest := by
  induction orders generalizing h with
  | nil => rfl
  | cons q qs ih =>
    rw [show submit c (q :: qs) rest =
        .ask (.send (some q)) (fun _ => submit c qs rest) from rfl]
    have step : Runs c x w r h (.ask (.send (some q)) (fun _ => submit c qs rest)) ↔
        Runs c x w r (c.update r h (view c x w r h) (some q)) (submit c qs rest) := by
      unfold Runs
      rw [Driver.runState,raw,Spec.realStep,c.realView_eq x]
      rfl
    exact step.trans (ih _)


theorem acknowledge (old : Legal c x w b.r h) {a : Stage γ d t} {orders : Orders γ d t s}
    (go : future c x w b.r h a orders) :
    Runs c x w b.r h (continueWith c b a orders (view c x w b.r h)) := by
  unfold continueWith
  rw [ordersRun]
  let tick := Adapter.install c x univ w b.r h (orders b.r (view c x w b.r h))
  have safe : Legal c x w b.r tick := Legal.install c x w old _
  have ok : ready c x w b.r tick a := go b.r Subset.rfl old.budget
  cases a with
  | readDecision =>
    rw [revealAnswer,observeRuns]
    exact ⟨tick,rfl,safe,rfl⟩
  | _ => exact ⟨tick,rfl,safe,ok⟩

theorem nameLength {J : Type} (a : ℕ) (z : Row J) (v : J → Gates.Tape)
    (wires : Circuit.Wires) (os : Code J) :
    (Adapter.openings os (Signals.pending a z v wires os)).length = 2*os.length := by
  have sep (l : List ℤ) :
      (Adapter.concatenate l).length = l.length := by
    unfold Adapter.concatenate
    rw [List.length_append]
    induction l using Adapter.splitPairs.induct with
    | case1 => rfl
    | case2 => rfl
    | case3 a b l ih =>
      simp only [Adapter.splitPairs,List.length_cons]
      omega
  rw [Adapter.openings,sep]
  induction os generalizing wires with
  | nil => rfl
  | cons o os ih =>
    rw [Signals.pending,Adapter.differences,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem productLength {J : Type} (z : Row J) (v : J → Gates.Tape)
    (wires : Circuit.Wires) (os : Code J) :
    (Signals.main z v wires os).length = os.length := by
  induction os generalizing wires with
  | nil => rfl
  | cons o os ih => rw [Signals.main,List.length_cons,List.length_cons,ih]

theorem widthAt {j : Job γ d t} (now : jobAt c h j) (r : Roster d) :
    (kingData c (view c x w r h) j).length = width c j := by
  cases j with
  | auxiliary =>
    obtain ⟨m,rfl⟩ := now
    simp [kingData,width,view,Spec.read,Spec.trace,Signals.aux]
  | layer i prior =>
    obtain ⟨u,rfl,_,_⟩ := now
    simp only [kingData,width,view,Spec.read,Spec.trace,List.length_drop,
      List.length_take,productLength,min_eq_left (available_le c.code i)]
  | differences =>
    obtain ⟨u,rfl⟩ := now
    exact nameLength _ _ _ _ _

theorem eligibleReply {king : Fin d.n} {ms : Frames} {n : ℕ}
    (ok : eligible (kingCheck c r king ms n) = true)
    (os : Code (K γ d t)) (off : ℕ) (size : off+os.length ≤ n) :
    Adapter.approved c (replies r king ms os off) os := by
  intro o ho
  have occurs : o.key ∈ ids os := List.mem_map.mpr ⟨o,ho,rfl⟩
  have h := List.idxOf_lt_length_of_mem occurs
  rw [ids,List.length_map] at h
  have lt : off + (ids os).idxOf o.key < n := by unfold ids; omega
  have okAt := List.all_eq_true.mp ok _
    (List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩)
  exact (show (HybridCalls.bounds (snapshot r) c.pub.q king.val c.pub.p
    (ms (off + (ids os).idxOf o.key))).answer false = true by
    rw [HybridCalls.Offer.answer,okAt]
    rfl)

theorem nextReady {u : Batch γ d t} {i : ℕ} (hi : i ≤ c.code.length) :
    ready c x w r (.gates u i) (nextLayer c i u.z) := by
  rw [nextLayer]
  split
  · exact ⟨trivial,u,rfl,rfl,by assumption⟩
  · exact ⟨trivial,u,by rw [show i = c.code.length by omega]⟩

theorem onKing (old : Legal c x w b.r h)
    {job : Job γ d t} {king : Fin d.n} {n : ℕ} {ms : Frames}
    (atJob : jobAt c h job) (len : n = width c job) :
    let a := afterKing c b.r king ms job
    aligned c x w b.r h (.awaiting (eligible (kingCheck c b.r king ms n))
      a.1 (fun _ _ => a.2)) := by
  subst n
  cases job with
  | auxiliary =>
    refine ⟨atJob,?_⟩
    intro pass u _ _
    exact ⟨trivial,atJob,Adapter.rowSmall c
      (eligibleReply c pass c.code 0 (by simp [width]))⟩
  | layer i z =>
    obtain ⟨a,rfl,rfl,hi⟩ := atJob
    let j := available c.code i
    let os := (c.code.take j).drop i
    let M := replies b.r king ms os
    have lt := lt_available c.code hi
    have le : j ≤ c.code.length := available_le _ _
    constructor
    · change pendingAt c (.gates a i) (nextLayer c j (joinRows c a.z os M))
      rw [nextLayer]
      split
      · exact Or.inr ⟨a,i,rfl,hi,rfl⟩
      · exact Or.inr ⟨a,i,rfl,hi,by change c.code.length = j; omega⟩
    · intro pass u _ _
      have size : 0+os.length ≤ width c (.layer i a.z) := by
        simp only [os,List.length_drop,List.length_take,min_eq_left le,width,zero_add,j,le_refl]
      have yes : Adapter.approved c M os := eligibleReply c pass os 0 size
      let data := Adapter.merge c a.z os M
      change ready c x w u
        (Adapter.install c x univ w u (.gates a i)
          (List.replicate (j-i) {Adapter.blank with ordinary := data})) (nextLayer c j data)
      have eq := Adapter.installLayer c (x := x) (T := univ) (w := w) (r := u)
        a M hi old.valid.replies yes
      change Adapter.install c x univ w u (.gates a i)
          (List.replicate (j-i) {Adapter.blank with ordinary := data}) =
        .gates {a with z := data} j at eq
      rw [eq]
      exact nextReady c x w le
  | differences =>
    refine ⟨atJob,?_⟩
    intro pass u _ _
    exact ⟨trivial,atJob,Adapter.pairLegal c
      (eligibleReply c pass c.code 0 (by rw [width]; omega))
      (eligibleReply c pass c.code c.code.length (by rw [width]; omega))⟩


theorem onMasks (P : Adapter.Pack γ d) (roster : P.prep = snapshot r) (v : View γ d s) :
    aligned c x w r .setup (.awaiting
      (decide (∀ (j : γ) (i : Fin d.n) (k : Fin 4), (Adapter.maskOffer c P j i.val k v).eligible = true))
      (.openToKing .auxiliary) (fun _ _ => [Adapter.setup c P])) := by
  refine ⟨rfl,?_⟩
  intro yes u later _
  have good : Adapter.maskAccepted c P v (fun _ _ _ => false) := by
    intro j i hi k
    rw [HybridCalls.Offer.answer,of_decide_eq_true yes j ⟨i,hi⟩ k]
    rfl
  have prior : P.prep.corrupt ⊆ Concrete.roster u := by
    rw [roster,locked]
    exact Concrete.roster_mono later
  have allowed := Adapter.legalDeal c P prior good
  change ready c x w u
    (c.update u .setup (view c x w u .setup) (some (Adapter.setup c P)))
    (.openToKing .auxiliary)
  rw [Spec.update,Spec.tick,ite_eq_left]
  · exact ⟨trivial,Adapter.deal c P,rfl⟩
  · exact allowed

theorem inputOK (P : Adapter.Pack γ d) (v v' : View γ d s)
    (ok : eligible ((List.range d.inputs).map fun i => Adapter.inputOffer c P i v) = true) :
    Adapter.inputAccepted c P v' (fun _ => false) := by
  intro i hi
  have yes := List.all_eq_true.mp ok _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have fixed : (Adapter.inputOffer c P i v').eligible = (Adapter.inputOffer c P i v).eligible := by
    unfold Adapter.inputOffer Adapter.offer
    split <;> rfl
  rw [HybridCalls.Offer.answer,fixed,yes]
  rfl

theorem onInputs (P : Adapter.Pack γ d) (v : View γ d s) (aux : Row (K γ d t))
    (atInputs : ∃ m, h = .aux m) (bound : c.Small aux) :
    aligned c x w r h (.awaiting
      (eligible ((List.range d.inputs).map fun i => Adapter.inputOffer c P i v))
      (nextLayer c 0 (fun _ => 0))
      (fun _ here => [{Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}])) := by
  obtain ⟨m,rfl⟩ := atInputs
  constructor
  · rw [nextLayer]
    split
    · exact Or.inl ⟨rfl,m,rfl⟩
    · exact Or.inl ⟨by omega,m,rfl⟩
  · intro pass u _ _
    let here := view c x w u (.aux m)
    let b : Batch γ d t := ⟨m,u,Adapter.replacement c P here,fun _ => 0,aux⟩
    have ok := Adapter.replaceLegal c (r := u) (w := w) (x := x)
      (T := univ) (clock := .aux m) P (inputOK c P v here pass)
    change ready c x w u (c.update u (.aux m) here
        (some {Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}))
      (nextLayer c 0 (fun _ => 0))
    rw [Spec.update,Spec.tick,ite_eq_left]
    · exact nextReady c x w (u := b) (Nat.zero_le _)
    · exact ⟨ok,bound⟩

theorem zeroOK {zs : List ℤ} (gap : Adapter.Gap c (snapshot r)) (size : Adapter.fits d zs)
    (pass : eligible (zeroChecks c r zs) = true) : Signals.passed c.pub.p zs := by
  let U : Adapter.Tests d := ⟨fun _ => snapshot r,fun _ => false⟩
  have a : Adapter.accepted c U zs.length (fun _ => zs) := by
    intro k hk
    have ok := List.all_eq_true.mp pass _
      (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    rw [HybridCalls.Offer.answer]
    rw [Bool.and_eq_true_iff]
    exact ⟨ok,rfl⟩
  exact Adapter.testPassed c (fun _ _ _ _ => rfl) size (fun _ _ => gap) a

def earlyRows (a : Batch γ d t) (de : Diff (K γ d t)) :=
  Adapter.concatenate (Adapter.differences de c.code
    (c.trace x univ (deck w) w.1 (.coin a)).pre)

def lateRows (a : Batch γ d t) (de : Diff (K γ d t)) :=
  (c.trace x univ (deck w) w.1 (.test a de)).last

theorem checkSizes {a : Batch γ d t} (valid : c.Valid r a)
    {de : Diff (K γ d t)} (pair : c.Pair de) :
    Adapter.fits d (earlyRows c x w a de) ∧ Adapter.fits d (lateRows c x w a de) := by
  have size := Adapter.testSizes c c.literals (Adapter.boundedInputs c a valid.inputs x univ w)
    (Adapter.boundedMasks c valid.mask w) valid.replies valid.auxiliary pair
    (Nat.ofBits_lt_two_pow w.1)
  exact ⟨fun j m => size.1 j ((Adapter.memConcat _ _).mp m),size.2⟩

theorem onPrelim (margins : Margins c) (a : Batch γ d t) (old : Legal c x w r (.coin a))
    {de : Diff (K γ d t)} (pair : c.Pair de) :
    aligned c x w r (.coin a) (.awaiting (eligible (zeroChecks c r (earlyRows c x w a de)))
      .residual (fun _ _ => [{Adapter.blank with de := de}])) := by
  refine ⟨⟨a,rfl⟩,?_⟩
  intro ok u _ _
  have yes := zeroOK c (margins _ old.budget) (checkSizes c x w old.valid pair).1 ok
  have correct : prelim c.pub.p de c.code (c.trace x univ (deck w) w.1 (.coin a)).pre :=
    Adapter.authenticate (a := Nat.ofBits w.1) (v := c.masks a.mask (deck w))
      (z := a.z) (y := c.inputs x univ a (deck w))
      (fun y hy => yes y ((Adapter.memConcat _ _).mpr hy))
  change ready c x w u (c.update u (.coin a) (view c x w u (.coin a))
    (some {Adapter.blank with de := de})) .residual
  rw [Spec.update,Spec.tick,ite_eq_left]
  · exact ⟨trivial,a,de,rfl⟩
  · exact ⟨pair,correct⟩

theorem onResidual (margins : Margins c) (a : Batch γ d t) (de : Diff (K γ d t))
    (old : Legal c x w r (.test a de)) :
    aligned c x w r (.test a de) (.awaiting (eligible (zeroChecks c r (lateRows c x w a de)))
      .release (fun _ _ => [Adapter.blank])) := by
  refine ⟨⟨a,de,rfl⟩,?_⟩
  intro ok u _ _
  have tested : c.Auth x univ w a de := old.tested
  have yes := zeroOK c (margins _ old.budget) (checkSizes c x w old.valid tested.1).2 ok
  change ready c x w u (c.update u (.test a de) (view c x w u (.test a de))
    (some Adapter.blank)) .release
  rw [Spec.update,Spec.tick,ite_eq_left]
  · exact ⟨trivial,a,de,rfl⟩
  · exact yes


theorem askCoin {king : Fin d.n} {p : Payload γ} (a : Batch γ d t) (old : Legal c x w b.r (.gates a c.code.length)) :
    Runs c x w b.r (.gates a c.code.length)
      (perform c king b (view c x w b.r (.gates a c.code.length)) p .challenge) := by
  rw [perform,ordersRun]
  have install : Adapter.install c x univ w b.r (.gates a c.code.length) [Adapter.blank] =
      .coin a := by
    change c.update b.r (.gates a c.code.length) (view c x w b.r (.gates a c.code.length))
      (some Adapter.blank) = _
    rw [Spec.update,Spec.tick,ite_eq_right (Nat.lt_irrefl _)]
  have safe := Legal.install c x w old [Adapter.blank]
  rw [install] at safe ⊢
  rw [observeRuns]
  exact ⟨.coin a,rfl,safe,⟨a,rfl⟩,fun _ _ _ _ => ⟨trivial,a,rfl⟩⟩

/-- Every ready channel action has its advertised behavior on the real
arithmetic machine. Pending calls keep their frozen payloads. -/
theorem performSafe (margins : Margins c) (king : Fin d.n) (p : Payload γ)
    (old : Legal c x w b.r h) {a : Stage γ d t} (now : ready c x w b.r h a) :
    Runs c x w b.r h (perform c king b (view c x w b.r h) p a) := by
  obtain ⟨sent,matchH⟩ := now
  cases a with
  | masks =>
    exact ⟨h,rfl,old,Subset.rfl,matchH⟩
  | maskCall prior =>
    change h = .setup at matchH
    subst h
    exact ⟨.setup,rfl,old,onMasks c x w
      (pack c prior b.r (view c x w b.r .setup) p) rfl (view c x w b.r .setup)⟩
  | openToKing job =>
    exact ⟨h,rfl,old,Subset.rfl,matchH,rfl⟩
  | respond job prior zs =>
    have len : zs.length = width c job := by
      rw [matchH.2]
      exact widthAt c x w matchH.1 _
    exact ⟨h,rfl,old,trivial,matchH.1,len⟩
  | replyCall job n ms =>
    exact ⟨h,rfl,old,onKing c x w (king := king) (ms := ms) old matchH.1 matchH.2⟩
  | inputs aux =>
    exact ⟨h,rfl,old,Subset.rfl,matchH⟩
  | inputCall aux prior =>
    exact ⟨h,rfl,old,onInputs c x w (pack c prior b.r (view c x w b.r h) p)
      (view c x w b.r h) aux matchH.1 matchH.2⟩
  | challenge =>
    obtain ⟨u,rfl⟩ := matchH
    exact askCoin c x w _ old
  | prelim de =>
    obtain ⟨⟨u,rfl⟩,pair⟩ := matchH
    exact ⟨.coin u,rfl,old,onPrelim c x w margins u old pair⟩
  | residual =>
    obtain ⟨u,de,rfl⟩ := matchH
    rw [perform,view,residualIdentity]
    exact ⟨.test u de,rfl,old,onResidual c x w margins u de old⟩
  | release =>
    obtain ⟨u,de,rfl⟩ := matchH
    rw [perform,view,releaseIdentity]
    exact ⟨.released u de none,rfl,old,Subset.rfl,⟨u,de,rfl⟩,rfl⟩
  | reconstruct prior zs =>
    exact ⟨h,rfl,old,Subset.rfl,matchH.1⟩
  | ballot prior bit =>
    obtain ⟨u,de,rfl⟩ := matchH
    refine ⟨.released u de none,rfl,old,⟨u,de,rfl⟩,?_⟩
    intro _ a _ _
    exact ⟨trivial,u,de,rfl⟩
  | readDecision =>
    rw [perform,revealAnswer,observeRuns]
    exact ⟨h,rfl,old,rfl⟩


theorem notification (i : Fin d.n) (old : Legal c x w b.r h)
    (sync : aligned c x w b.r h b.status) :
    Runs c x w b.r h (notify c b i) := by
  rw [notify]
  split
  · rename_i good
    have room : (insert i b.r).card ≤ t := by rw [card_insert_of_notMem good.1]; exact good.2
    unfold Runs
    simp only [Driver.runState,raw,Spec.realStep,good.1,good.2,not_false_eq_true,and_self,ite_true]
    exact ⟨h,rfl,Legal.later c x w old (subset_insert i b.r) room,
      alignedLater c x w sync (subset_insert i b.r)⟩
  · exact ⟨h,rfl,old,sync⟩

theorem disclosure (i : Fin d.n) (old : Legal c x w b.r h)
    (sync : aligned c x w b.r h b.status) :
    Runs c x w b.r h (disclose c b i) := by
  rw [disclose]
  split
  · rw [observeRuns]
    split <;> exact ⟨h,rfl,old,sync⟩
  · exact ⟨h,rfl,old,sync⟩

theorem callSafe (margins : Margins c) (king : Fin d.n) (a : Action γ d)
    (old : Legal c x w b.r h) (sync : aligned c x w b.r h b.status) :
    Runs c x w b.r h (call c king b a) := by
  cases a with
  | notify i => exact notification c x w i old sync
  | state i => exact disclosure c x w i old sync
  | inspect =>
    rw [call]
    split <;> exact ⟨h,rfl,old,sync⟩
  | advance p =>
    unfold call
    cases e : b.status with
    | ready a =>
      rw [e] at sync
      exact (observeRuns c x w _ _ _).mpr (performSafe c x w margins king p old sync)
    | awaiting ok a orders =>
      rw [e] at sync
      exact ⟨h,rfl,old,(noPendingDecision c x w sync.1).symm⟩
    | stopped out => exact ⟨h,rfl,old,sync⟩
  | answer allow =>
    unfold call
    cases e : b.status with
    | ready => exact ⟨h,rfl,old,sync⟩
    | awaiting ok a orders =>
      have wait := sync
      rw [e] at wait
      simp only
      split
      · rename_i yes
        have yes' := (Bool.and_eq_true_iff.mp yes).1
        rw [observeRuns]
        exact acknowledge c x w old (wait.2 yes')
      · exact ⟨h,rfl,old,(noPendingDecision c x w wait.1).symm⟩
    | stopped => exact ⟨h,rfl,old,sync⟩

abbrev World (γ : Type) (d : Sizes Empty) (t s : ℕ) :=
  Book γ d t s × Spec.RealState γ d t s

theorem start (king : Fin d.n) :
    Good c x w ((real c king).start x w) :=
  ⟨.setup,rfl,⟨by simp [real,Client.wrap,protocol],c.initial,trivial⟩,trivial,rfl⟩

theorem step (margins : Margins c) (king : Fin d.n) (a : Action γ d)
    {z : World γ d t s} (good : Good c x w z) :
    Good c x w ((real c king).step z a).1 := by
  obtain ⟨b,u⟩ := z
  obtain ⟨h,eq,old,sync⟩ := good
  change u = raw c x w b.r h at eq
  subst u
  exact callSafe c x w margins king a old sync

/-- Induction on arbitrary outside actions covers every finite prefix.
The evidence also applies when the next action aborts an offer,
discloses another party or inspects a completed decision. -/
theorem everyPrefix (margins : Margins c) (king : Fin d.n)
    (as : List (Action γ d)) :
    Good c x w (as.foldl (fun z a => ((real c king).step z a).1) ((real c king).start x w)) := by
  suffices ∀ u, Good c x w u →
      Good c x w (as.foldl (fun z a => ((real c king).step z a).1) u) from
    this _ (start c x w king)
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih => exact fun _ h => ih _ (step c x w margins king a h)

theorem adaptive {W : Type} (margins : Margins c) (king : Fin d.n)
    (outside : Driver (Action γ d) (Notice c) W) :
    Good c x w (outside.runState (real c king).step ((real c king).start x w)).1 := by
  suffices ∀ u, Good c x w u →
      Good c x w (outside.runState (real c king).step u).1 from this _ (start c x w king)
  induction outside with
  | stop => exact fun _ h => h
  | ask a cont ih =>
    intro u good
    rw [Driver.runState]
    exact ih _ _ (step c x w margins king a good)

/-- No reachable real execution uses the zero replacement for a
mismatched public length, including at a failed verification. -/
theorem realSlots {W : Type} (margins : Margins c) (king : Fin d.n)
    (outside : Driver (Action γ d) (Notice c) W) :
    let z := (outside.runState (real c king).step ((real c king).start x w)).1
    let v := c.realView z.2.1 z.2.2
    (z.1.status = .ready .residual → slotArray c v.2.last = v.2.last) ∧
    (z.1.status = .ready .release → slotArray c v.2.released = v.2.released) := by
  intro z v
  have good : Good c x w z := adaptive c x w margins king outside
  obtain ⟨h,eq,_,sync⟩ := good
  have here : v = c.read x univ w z.1.r h := by
    unfold v
    rw [eq]
    exact c.realView_eq x _
  rw [here]
  constructor
  · intro atTick
    rw [atTick] at sync
    obtain ⟨a,de,rfl⟩ := sync.2
    exact residualIdentity c x w _ a de
  · intro atTick
    rw [atTick] at sync
    obtain ⟨a,de,rfl⟩ := sync.2
    exact releaseIdentity c x w _ a de

theorem description {lam : ℕ} (j : Description lam)
    (x : Circuit.Wires) (w : j.tape) (as : List j.command) :
    Good j.spec x w (as.foldl (fun z a => ((real j.spec j.king).step z a).1)
      ((real j.spec j.king).start x w)) :=
  everyPrefix j.spec x w j.frozenGap j.king as




/-! ## The decision and the delivered messages

The last three mailbox entries on a successful run are the completed
terminal delivery, the honest portion of the votes and the completed
vote rows. We identify the first of those entries by position, even
when its values coincide with earlier packets. -/

def receipt (r : Roster d) (inbox : List (Inbox d)) (out : List ℤ) : Prop :=
  ∃ (earlier : List (Inbox d)) (m posted completed : Inbox d),
    inbox = earlier ++ [m,posted,completed] ∧
    ∀ i : Fin d.n, i ∉ r →
      (reconstructed c out.length (m i)).map (· % (c.pub.p:ℤ)) = out

def transmitted (h : Clock γ d t) :=
  Adapter.published c.code (c.trace x univ (deck w) w.1 h).released

def mailing (r : Roster d) (h : Clock γ d t) (inbox : List (Inbox d)) :
    Status γ d t s → Prop
  | .ready (.ballot old bits) =>
      ∃ sent p earlier posted, sent ⊆ old ∧ bits = flag c sent (transmitted c x w h) p ∧
        inbox = earlier ++ [receive c sent (transmitted c x w h) p,posted]
  | .ready .readDecision => False
  | .awaiting true .readDecision orders =>
      ∀ u : Roster d, r ⊆ u → u.card ≤ t →
        ∃ out, result c x w (Adapter.install c x univ w u h (orders u (view c x w u h))) =
          some out ∧ receipt c u inbox out
  | .stopped (some out) => receipt c r inbox out
  | _ => True

theorem mailingLater {a : Status γ d t s} {inbox : List (Inbox d)}
    (ok : mailing c x w r h inbox a) (sub : r ⊆ r') : mailing c x w r' h inbox a := by
  cases a with
  | ready a => cases a <;> exact ok
  | awaiting good after orders =>
    cases good <;> cases after <;> try trivial
    exact fun u later => ok u (sub.trans later)
  | stopped out =>
    cases out with
    | none => trivial
    | some out =>
      obtain ⟨earlier,m,posted,completed,eq,read⟩ := ok
      exact ⟨earlier,m,posted,completed,eq,fun i hi => read i fun e => hi (sub e)⟩

def Recorded (z : World γ d t s) : Prop :=
  mailing c x w z.1.r z.2.2.stage z.1.inbox z.1.status

def Keeps (r : Roster d) (h : Clock γ d t) (e : Exchange c) : Prop :=
  let z := e.runState c.realStep (raw c x w r h)
  Recorded c x w (z.2.1,z.1)

theorem peekKeeps (r : Roster d) (h : Clock γ d t) (f : View γ d s → Exchange c) :
    Keeps c x w r h (observe c f) ↔ Keeps c x w r h (f (view c x w r h)) := by
  unfold Keeps
  rw [observe,Driver.runState,raw,Spec.realStep,c.realView_eq x]
  rfl

theorem ordersKeep (r : Roster d) (h : Clock γ d t)
    (orders : List (Submission γ d t)) (rest : Exchange c) :
    Keeps c x w r h (submit c orders rest) ↔
      Keeps c x w r (Adapter.install c x univ w r h orders) rest := by
  induction orders generalizing h with
  | nil => rfl
  | cons q qs ih =>
    rw [show submit c (q :: qs) rest =
        .ask (.send (some q)) (fun _ => submit c qs rest) from rfl]
    have step : Keeps c x w r h (.ask (.send (some q)) (fun _ => submit c qs rest)) ↔
        Keeps c x w r (c.update r h (view c x w r h) (some q)) (submit c qs rest) := by
      unfold Keeps
      rw [Driver.runState,raw,Spec.realStep,c.realView_eq x]
      rfl
    exact step.trans (ih _)

theorem voteKeeps (margins : Margins c) (king : Fin d.n) (p : Payload γ)
    (a : Batch γ d t) (de : Diff (K γ d t)) (prior : Roster d) (bit : ℕ → ℤ)
    (safe : Legal c x w b.r (.released a de none)) (enrolled : prior ⊆ b.r)
    (ok : mailing c x w b.r (.released a de none) b.inbox (.ready (.ballot prior bit))) :
    Keeps c x w b.r (.released a de none)
      (perform c king b
        (view c x w b.r (.released a de none)) p (.ballot prior bit)) := by
  obtain ⟨sent,q,earlier,posted,past,rfl,log⟩ := ok
  let ys := Adapter.published c.code (c.released x a (deck w) univ)
  let f := flag c sent ys q
  let completed := fun j : Fin d.n => coords c j.val (flagPackets prior f p j.val)
  change mailing c x w b.r (.released a de none) (b.inbox ++ [completed])
    (.awaiting (eligible (voteChecks c b.r prior f p)) .readDecision
      (fun _ _ => [{Adapter.blank with deliver := true}]))
  cases pass : eligible (voteChecks c b.r prior f p) with
  | false => trivial
  | true =>
    intro u sub _
    refine ⟨ys.map (· % (c.pub.p:ℤ)),?_,earlier,receive c sent ys q,posted,completed,?_,?_⟩
    · change some (Adapter.published c.code (c.output x a (deck w) univ)) = _
      simp only [ys,publishedMap,Spec.output,ite_true]
    · rw [log,List.append_assoc]
      rfl
    · intro i hi
      have fixed := commonRelease c past enrolled (margins _ safe.budget)
        (publishedSize c (b := a) safe.valid w x (.inr rfl)) pass i (fun e => hi (sub e))
      rw [List.length_map,show reconstructed c ys.length (receive c sent ys q i) = ys from fixed.2]


theorem nextLayerMail (r : Roster d) (h : Clock γ d t)
    (inbox : List (Inbox d)) (ok : Bool) (i : ℕ) (z : Row (K γ d t))
    (orders : Orders γ d t s) :
    mailing c x w r h inbox (.awaiting ok (nextLayer c i z) orders) := by
  rw [nextLayer]
  cases ok <;> split <;> trivial

theorem performKeeps (margins : Margins c) (king : Fin d.n) (p : Payload γ)
    (old : Legal c x w b.r h) {a : Stage γ d t} (now : ready c x w b.r h a)
    (ok : mailing c x w b.r h b.inbox (.ready a)) :
    Keeps c x w b.r h (perform c king b (view c x w b.r h) p a) := by
  cases a with
  | masks | openToKing | respond | inputs | release => exact True.intro
  | maskCall prior =>
    rw [perform]
    simp only [offer,Keeps,Driver.runState,Recorded]
    unfold mailing
    split <;> first | trivial | (rename_i e; simp at e)
  | replyCall job n ms =>
    cases job with
    | layer => exact nextLayerMail c x w b.r h b.inbox _ _ _ _
    | _ =>
      rw [perform]
      simp only [afterKing,offer,Keeps,Driver.runState,Recorded]
      cases eligible (kingCheck c b.r king ms n) <;> trivial
  | inputCall => exact nextLayerMail c x w b.r h b.inbox _ _ _ _
  | challenge =>
    obtain ⟨u,rfl⟩ := now.2
    rw [perform,ordersKeep]
    have install : Adapter.install c x univ w b.r (.gates u c.code.length) [Adapter.blank] =
        .coin u := by
      change c.update b.r (.gates u c.code.length) (view c x w b.r (.gates u c.code.length))
        (some Adapter.blank) = _
      rw [Spec.update,Spec.tick,ite_eq_right (Nat.lt_irrefl _)]
    rw [install,peekKeeps]
    exact True.intro
  | prelim | residual =>
    rw [perform]
    simp only [offer,Keeps,Driver.runState,Recorded]
    unfold mailing
    split <;> first | trivial | (rename_i e; simp at e)
  | reconstruct prior zs =>
    rw [now.2.2]
    exact ⟨prior,p,b.inbox,_,now.1,rfl,(List.append_assoc ..)⟩
  | ballot prior bit =>
    obtain ⟨u,de,rfl⟩ := now.2
    exact voteKeeps c x w margins king p u de prior bit old now.1 ok
  | readDecision => exact False.elim ok

theorem confirmKeeps {a : Stage γ d t} {orders : Orders γ d t s}
    (old : Legal c x w b.r h) (pending : pendingAt c h a)
    (ok : mailing c x w b.r h b.inbox (.awaiting true a orders)) :
    Keeps c x w b.r h (continueWith c b a orders (view c x w b.r h)) := by
  unfold continueWith
  rw [ordersKeep]
  cases a with
  | readDecision =>
    obtain ⟨out,eq,read⟩ := ok b.r Subset.rfl old.budget
    rw [revealAnswer,peekKeeps]
    let tick := Adapter.install c x univ w b.r h (orders b.r (view c x w b.r h))
    change mailing c x w b.r tick b.inbox (.stopped (result c x w tick))
    rw [show result c x w tick = some out from eq]
    exact read
  | ballot => contradiction
  | _ => exact True.intro


theorem callKeeps (margins : Margins c) (king : Fin d.n) (a : Action γ d)
    (old : Legal c x w b.r h) (sync : aligned c x w b.r h b.status)
    (ok : mailing c x w b.r h b.inbox b.status) :
    Keeps c x w b.r h (call c king b a) := by
  cases a with
  | notify i =>
    rw [call,notify]
    split
    · rename_i legal
      unfold Keeps
      simp only [Driver.runState,raw,Spec.realStep,legal.1,legal.2,not_false_eq_true,and_self,ite_true]
      exact mailingLater c x w ok (subset_insert i b.r)
    · exact ok
  | state i =>
    rw [call,disclose]
    split
    · rw [peekKeeps]
      split <;> exact ok
    · exact ok
  | inspect =>
    rw [call]
    split <;> exact ok
  | advance p =>
    unfold call
    cases e : b.status with
    | ready a =>
      rw [e] at sync ok
      exact (peekKeeps c x w _ _ _).mpr (performKeeps c x w margins king p old sync ok)
    | awaiting => exact True.intro
    | stopped => exact ok
  | answer allow =>
    unfold call
    cases e : b.status with
    | ready => exact ok
    | awaiting good a orders =>
      rw [e] at sync ok
      simp only
      split
      · rename_i yes
        rw [(Bool.and_eq_true_iff.mp yes).1] at ok
        rw [peekKeeps]
        exact confirmKeeps c x w old sync.1 ok
      · exact True.intro
    | stopped => exact ok

theorem recordStep (margins : Margins c) (king : Fin d.n) (a : Action γ d)
    {z : World γ d t s} (old : Good c x w z ∧ Recorded c x w z) :
    let v := ((real c king).step z a).1
    Good c x w v ∧ Recorded c x w v := by
  refine ⟨step c x w margins king a old.1,?_⟩
  obtain ⟨b,u⟩ := z
  obtain ⟨⟨h,eq,safe,sync⟩,ok⟩ := old
  change u = raw c x w b.r h at eq
  subst u
  exact callKeeps c x w margins king a safe sync ok

theorem logged {W : Type} (margins : Margins c) (king : Fin d.n)
    (outside : Driver (Action γ d) (Notice c) W) :
    let v := (outside.runState (real c king).step ((real c king).start x w)).1
    Good c x w v ∧ Recorded c x w v := by
  suffices ∀ u, Good c x w u ∧ Recorded c x w u →
      let v := (outside.runState (real c king).step u).1
      Good c x w v ∧ Recorded c x w v from
    this _ ⟨start c x w king,True.intro⟩
  induction outside with
  | stop => exact fun _ h => h
  | ask a cont ih =>
    intro u good
    rw [Driver.runState]
    exact ih _ _ (recordStep c x w margins king a good)

/-- Each honest observer recovers the public answer from its actual
terminal mailbox. This statement concerns agreement on the real
answer and holds on every tape, including exceptional challenges. -/
theorem delivery {W : Type} (margins : Margins c) (king : Fin d.n)
    (outside : Driver (Action γ d) (Notice c) W) (out : List ℤ) :
    let b := (outside.runState (real c king).step ((real c king).start x w)).1.1
    b.status = .stopped (some out) → receipt c b.r b.inbox out := by
  intro b done
  have ok := (logged c x w margins king outside).2
  unfold Recorded at ok
  dsimp only [b] at done
  rw [done] at ok
  exact ok

end CRTActive.Hybrid.Wire.Alignment
