module
public import Adaptive.LocalMail

/-!
# Induction from the round controller to the local arithmetic

At each live round we relate the received shares of every remaining
honest party to the corresponding arithmetic rows. While an answer is
pending the relation anticipates a successful installation on any
later legal roster. It uses the packets and replies already in the log.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Residues
open Finset Protocol Network Signals
open Concrete (roster)
open Alignment (view raw Legal Margins World)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
  (x : Circuit.Wires) (w : Coins γ d s)
  {r u : Roster d} {h : Clock γ d t} {i : Fin d.n} {l : Log γ d}
  {b : Book γ d t s}

def aligned (l : Log γ d) (i : Fin d.n) (r : Roster d) (h : Clock γ d t) :
    Status γ d t s → Prop
  | .ready a => ready c x w l i h a
  | .awaiting ok a orders => ok = true → ∀ r' : Roster d, r ⊆ r' → r'.card ≤ t →
      ready c x w l i (Adapter.install c x univ w r' h (orders r' (view c x w r' h))) a
  | .stopped _ => True

def Live (b : Book γ d t s) (h : Clock γ d t) : Prop :=
  ∀ i : Fin d.n, i ∉ b.r → aligned c x w (record b) i b.r h b.status

def Honest (z : World γ d t s) : Prop := Live c x w z.1 z.2.2.stage

def Runs (r : Roster d) (h : Clock γ d t) (e : Exchange c) : Prop :=
  let z := e.runState c.realStep (raw c x w r h)
  Live c x w z.2.1 z.1.2.stage

theorem later {a : Status γ d t s} (ok : aligned c x w l i r h a) (sub : r ⊆ u) :
    aligned c x w l i u h a := by
  cases a with
  | ready | stopped => exact ok
  | awaiting => exact fun yes r' more => ok yes r' (sub.trans more)

theorem maskCall (old : Roster d) (before : old ⊆ r) (p : Payload γ)
    (live : i ∉ r) (empty : l.mail = []) (recorded : l.mask = some (old,some p.masks)) :
    let v := view c x w r .setup
    let P := pack c old r v p
    aligned c x w l i r .setup (.awaiting
      (decide (∀ (j : γ) (a : Fin d.n) (k : Fin 4), (Adapter.maskOffer c P j a.val k v).eligible = true))
      (.openToKing .auxiliary) (fun _ _ => [Adapter.setup c P])) := by
  intro v P yes u more _
  have good : Adapter.maskAccepted c P v (fun _ _ _ => false) := by
    intro j a ha k
    rw [HybridCalls.Offer.answer,of_decide_eq_true yes j ⟨a,ha⟩ k]
    rfl
  have prior : P.prep.corrupt ⊆ roster u := by
    change (snapshot r).corrupt ⊆ roster u
    rw [locked]
    exact Concrete.roster_mono more
  change ready c x w l i (c.update u .setup (view c x w u .setup) (some (Adapter.setup c P)))
    (.openToKing .auxiliary)
  rw [Spec.update,Spec.tick,ite_eq_left]
  case hc => exact Adapter.legalDeal c P prior good
  refine ⟨maskRows c x w old before p live recorded .setup,?_⟩
  unfold stores
  rw [empty]
  exact ⟨.nil,rfl⟩

theorem inputCall (old : Roster d) (before : old ⊆ r) (p : Payload γ)
    (live : i ∉ r) (m : Deal γ) (aux : Row (K γ d t)) (small : c.Small aux)
    (recorded : l.input = some (old,some p.shares))
    (mask : maskOK c x w l i m) (prior : stores c l i (block c.code aux)) :
    let v := view c x w r (.aux m)
    let P := pack c old r v p
    aligned c x w l i r (.aux m) (.awaiting
      (eligible ((List.range d.inputs).map fun j => Adapter.inputOffer c P j v))
      (nextLayer c 0 (fun _ => 0))
      (fun _ here => [{Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}])) := by
  intro v P pass u more _
  let here := view c x w u (.aux m)
  let a : Batch γ d t := ⟨m,u,Adapter.replacement c P here,fun _ => 0,aux⟩
  have valid := Adapter.replaceLegal c (r := u) (w := w) (x := x) (T := univ) (clock := .aux m)
    P (Alignment.inputOK c P v here pass)
  change ready c x w l i (c.update u (.aux m) here
      (some {Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}))
    (nextLayer c 0 (fun _ => 0))
  rw [Spec.update,Spec.tick,ite_eq_left]
  case hc => exact ⟨valid,small⟩
  apply next c x w (a := a) (Nat.zero_le _)
  refine ⟨mask,inputRows c x w old before p live recorded more m aux,?_⟩
  simpa only [prefixRows,List.take_zero,block,List.map_nil,List.append_nil] using prior

theorem kingCall (king : Fin d.n) (ms : Frames) (safe : Legal c x w r h) (live : i ∉ r)
    (a : Job γ d t) (atJob : Alignment.jobAt c h a)
    (log : ready c x w l i h (.replyCall a (Alignment.width c a) ms)) :
    let act := afterKing c r king ms a
    aligned c x w l i r h (.awaiting (eligible (kingCheck c r king ms (Alignment.width c a)))
      act.1 (fun _ _ => act.2)) := by
  intro act pass u _ _
  obtain ⟨hist,sent,done,eq,old⟩ := log
  cases a with
  | auxiliary =>
    refine ⟨old.1,?_⟩
    exact addReply c (before := []) eq old.2 (oneBlock c king ms live c.code c.unique)
  | differences =>
    refine ⟨old.masks,old.inputs,?_⟩
    exact addReply c eq old.kings (twoBlocks c king ms live)
  | layer j z =>
    obtain ⟨a,rfl,rfl,hi⟩ := atJob
    let k := available c.code j
    let os := (c.code.take k).drop j
    let m := replies r king ms os
    let z := Adapter.merge c a.z os m
    have len : 0+os.length ≤ Alignment.width c (.layer j a.z) := by
      simp only [os,k,List.length_drop,List.length_take,min_eq_left (available_le _ _),
        Alignment.width,zero_add,le_refl]
    have good : Adapter.approved c m os := Alignment.eligibleReply c pass os 0 len
    change ready c x w l i (Adapter.install c x univ w u (.gates a j)
      (List.replicate (k-j) {Adapter.blank with ordinary := z})) (nextLayer c k z)
    have step := Adapter.installLayer c (x := x) (T := univ) (w := w) (r := u)
      a m hi safe.valid.replies good
    change Adapter.install c x univ w u (.gates a j)
      (List.replicate (k-j) {Adapter.blank with ordinary := z}) = .gates {a with z := z} k at step
    rw [step]
    exact next c x w (available_le _ _) (throughLayer c x w live king ms a hi eq old)


theorem testCall (margins : Margins c) (a : Batch γ d t) (safe : Legal c x w r (.coin a))
    {de : Diff (K γ d t)} (pair : c.Pair de) (prior : differences c x w l i a de) :
    aligned c x w l i r (.coin a) (.awaiting
      (eligible (zeroChecks c r (Alignment.earlyRows c x w a de)))
      .residual (fun _ _ => [{Adapter.blank with de := de}])) := by
  intro yes u more small
  have stage := ((Alignment.onPrelim c x w margins a safe pair).2 yes u more small).2
  simp only [Adapter.install,List.foldl_cons,List.foldl_nil,Spec.update,Spec.tick] at stage ⊢
  split
  · exact prior
  · rename_i no
    rw [ite_eq_right no] at stage
    obtain ⟨_,_,eq⟩ := stage
    contradiction

theorem residualCall (margins : Margins c) (a : Batch γ d t) (de : Diff (K γ d t))
    (safe : Legal c x w r (.test a de)) (prior : differences c x w l i a de) :
    aligned c x w l i r (.test a de) (.awaiting
      (eligible (zeroChecks c r (Alignment.lateRows c x w a de)))
      .release (fun _ _ => [Adapter.blank])) := by
  intro yes u more small
  have stage := ((Alignment.onResidual c x w margins a de safe).2 yes u more small).2
  simp only [Adapter.install,List.foldl_cons,List.foldl_nil,Spec.update,Spec.tick] at stage ⊢
  split
  · exact prior
  · rename_i no
    rw [ite_eq_right no] at stage
    obtain ⟨_,_,eq⟩ := stage
    contradiction

theorem peek (r : Roster d) (h : Clock γ d t) (f : View γ d s → Exchange c) :
    Runs c x w r h (observe c f) ↔ Runs c x w r h (f (view c x w r h)) := by
  unfold Runs
  rw [observe,Driver.runState,raw,Spec.realStep,c.realView_eq x]
  rfl

theorem ordered (r : Roster d) (h : Clock γ d t)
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

theorem send (margins : Margins c) (king : Fin d.n) (p : Payload γ) (old : Legal c x w b.r h)
    {a : Stage γ d t} (sync : Alignment.ready c x w b.r h a)
    (prior : ∀ i : Fin d.n, i ∉ b.r → ready c x w (record b) i h a) :
    Runs c x w b.r h (perform c king b (view c x w b.r h) p a) := by
  obtain ⟨sent,atStage⟩ := sync
  cases a with
  | masks => exact prior
  | maskCall earlier =>
    change h = .setup at atStage
    subst h
    intro i live
    exact maskCall c x w earlier sent p live (prior i live) rfl
  | openToKing j =>
    intro i live
    exact ⟨b.inbox,_,rfl,prior i live⟩
  | respond j r zs =>
    intro i live
    obtain ⟨hist,prev,eq,job⟩ := prior i live
    change b.inbox = hist ++ [prev] at eq
    let full := gather zs r p
    refine ⟨hist,prev,inKing c king zs.length full,?_,job⟩
    change (b.inbox ++ [_]) ++ [_] = _
    rw [eq,List.append_assoc]
    rfl
  | replyCall a n ms =>
    intro i live
    have size : n = Alignment.width c a := atStage.2
    subst n
    exact kingCall c x w king ms old live a atStage.1 (prior i live)
  | inputs => exact prior
  | inputCall aux earlier =>
    obtain ⟨⟨m,rfl⟩,small⟩ := atStage
    intro i live
    exact inputCall c x w earlier sent p live m aux small rfl (prior i live).1 (prior i live).2
  | challenge =>
    obtain ⟨a,rfl⟩ := atStage
    rw [perform,ordered]
    have eq : Adapter.install c x univ w b.r (.gates a c.code.length) [Adapter.blank] = .coin a := by
      change c.update b.r (.gates a c.code.length) (view c x w b.r (.gates a c.code.length))
        (some Adapter.blank) = _
      rw [Spec.update,Spec.tick,ite_eq_right (Nat.lt_irrefl _)]
    rw [eq,peek]
    exact fun i live _ _ _ _ => prior i live
  | prelim de =>
    obtain ⟨⟨a,rfl⟩,ok⟩ := atStage
    exact fun i live => testCall c x w margins a old ok (prior i live)
  | residual =>
    obtain ⟨a,de,rfl⟩ := atStage
    rw [perform,view,residualIdentity]
    exact fun i live => residualCall c x w margins a de old (prior i live)
  | release | reconstruct => exact fun _ _ => True.intro
  | ballot => exact fun _ _ _ _ _ _ => True.intro
  | readDecision =>
    rw [perform,revealAnswer,peek]
    exact fun _ _ => True.intro


theorem confirm {a : Stage γ d t} {orders : Orders γ d t s}
    (go : ∀ i : Fin d.n, i ∉ b.r → ready c x w (record b) i
      (Adapter.install c x univ w b.r h (orders b.r (view c x w b.r h))) a) :
    Runs c x w b.r h (continueWith c b a orders (view c x w b.r h)) := by
  unfold continueWith
  rw [ordered]
  cases a with
  | readDecision =>
    rw [revealAnswer,peek]
    exact fun _ _ => True.intro
  | _ => exact go

theorem onCall (margins : Margins c) (king : Fin d.n) (a : Action γ d)
    (old : Legal c x w b.r h) (sync : Alignment.aligned c x w b.r h b.status)
    (ok : Live c x w b h) :
    Runs c x w b.r h (call c king b a) := by
  cases a with
  | notify j =>
    rw [call,notify]
    split
    · rename_i legal
      unfold Runs
      simp only [Driver.runState,raw,Spec.realStep,legal.1,legal.2,not_false_eq_true,and_self,ite_true]
      exact fun i hi => later c x w (ok i (fun e => hi (mem_insert_of_mem e))) (subset_insert j b.r)
    · exact ok
  | state j =>
    rw [call,disclose]
    split
    · rw [peek]
      split <;> exact ok
    · exact ok
  | inspect =>
    rw [call]
    split <;> exact ok
  | advance p =>
    unfold call
    cases e : b.status with
    | ready a =>
      unfold Live at ok
      rw [e] at sync ok
      exact (peek c x w _ _ _).mpr (send c x w margins king p old sync ok)
    | awaiting => exact fun _ _ => True.intro
    | stopped => exact ok
  | answer allow =>
    unfold call
    cases e : b.status with
    | ready => exact ok
    | awaiting good a orders =>
      unfold Live at ok
      rw [e] at ok
      simp only
      split
      · rename_i yes
        rw [peek]
        apply confirm
        exact fun i hi => ok i hi (Bool.and_eq_true_iff.mp yes).1 b.r Subset.rfl old.budget
      · exact fun _ _ => True.intro
    | stopped => exact ok

theorem step (margins : Margins c) (king : Fin d.n) (a : Action γ d) {z : World γ d t s}
    (old : Alignment.Good c x w z ∧ Honest c x w z) :
    let v := ((real c king).step z a).1
    Alignment.Good c x w v ∧ Honest c x w v := by
  refine ⟨Alignment.step c x w margins king a old.1,?_⟩
  obtain ⟨b,u⟩ := z
  obtain ⟨⟨h,eq,safe,sync⟩,ok⟩ := old
  change u = raw c x w b.r h at eq
  subst u
  exact onCall c x w margins king a safe sync ok

theorem allHolders {W : Type} (margins : Margins c) (king : Fin d.n)
    (outside : Driver (Action γ d) (Notice c) W) :
    let v := (outside.runState (real c king).step ((real c king).start x w)).1
    Alignment.Good c x w v ∧ Honest c x w v := by
  suffices ∀ u, Alignment.Good c x w u ∧ Honest c x w u →
      let v := (outside.runState (real c king).step u).1
      Alignment.Good c x w v ∧ Honest c x w v from
    this _ ⟨Alignment.start c x w king,fun _ _ => rfl⟩
  induction outside with
  | stop => exact fun _ h => h
  | ask a cont ih =>
    intro u good
    rw [Driver.runState]
    exact ih _ _ (step c x w margins king a good)

end CRTActive.Hybrid.Wire.Residues
