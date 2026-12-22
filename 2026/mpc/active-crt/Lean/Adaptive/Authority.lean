module
public import Adaptive.Alignment
public import Adaptive.Mail

/-!
# Legality of the ideal interaction on every tape

The public controller sets the deadline, the earliest possible preview,
and the delivery tick. These requirements apply even if a translation
leaves a sampling interval. They do not rely on any good event. A
failed recheck on such a tape may leave the private clock behind. The
only successful outcome still comes from the private computation.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Authority
open Finset Protocol Network Signals
open Alignment (jobAt width eligibleReply)
open scoped Classical

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
  (x : Circuit.Wires)
variable {b : Book γ d t s} {h : Clock γ d t} {r : Roster d}

def working (h : Clock γ d t) (j : Job γ d t) :=
  jobAt c h j ∧ c.Small h.data.z

def checking : Clock γ d t → Prop
| .coin _ | .test .. => True
| _ => False

def releasing : Clock γ d t → Prop
| .coin _ | .test .. | .released _ _ none => True
| _ => False

def phase (h : Clock γ d t) : Stage γ d t → Prop
  | .masks | .maskCall _ => h = .setup
  | .openToKing j => working c h j
  | .respond j _ zs => working c h j ∧ zs.length = width c j
  | .replyCall j n _ => working c h j ∧ n = width c j
  | .inputs aux | .inputCall aux _ => (∃ m, h = .aux m) ∧ c.Small aux
  | .challenge => ∃ u, h = .gates u c.code.length ∧ c.Small u.z
  | .prelim _ => ∃ u, h = .coin u
  | .residual => checking h
  | .release | .reconstruct .. | .ballot .. => releasing h
  | .readDecision => True

def view (w : Coins γ d s) (r : Roster d) (h : Clock γ d t) := c.read x r w r h

def deferred (r : Roster d) (h : Clock γ d t) (next : Stage γ d t)
    (os : Orders γ d t s) :=
  ∀ u : Roster d, r ⊆ u → ∀ w : Coins γ d s,
    phase c (Adapter.install c x u w u h (os u (view c x w u h))) next

def answer (h : Clock γ d t) :=
  ((c.recordFor x h).delivery.getD none).map (Adapter.published c.code)

def isBallot : Stage γ d t → Bool
| .readDecision => true
| _ => false

def waiting (h : Clock γ d t) (a : Stage γ d t) :=
  (c.recordFor x h).delivery = none ∧
    ((c.recordFor x h).held ≠ none → isBallot a = true)

theorem awaitingVote {a : Stage γ d t} (ok : releasing h) (yes : isBallot a = true) :
    waiting c x h a := by
  refine ⟨?_,fun _ => yes⟩
  cases h with
  | released b de choice => cases choice <;> first | rfl | contradiction
  | _ => rfl

theorem awaitingCheck {a : Stage γ d t} (ok : checking h) : waiting c x h a := by
  cases h <;> first | exact ⟨rfl,fun e => False.elim (e rfl)⟩ | contradiction

def law (r : Roster d) (h : Clock γ d t) : Status γ d t s → Prop
  | .ready a => phase c h a
  | .awaiting ok k os => waiting c x h k ∧ (ok = true → deferred c x r h k os)
  | .stopped y => y = none ∨ y = answer c x h

theorem later {status : Status γ d t s} {u : Roster d} (ok : law c x r h status)
    (more : r ⊆ u) : law c x u h status := by
  cases status with
  | awaiting => exact ⟨ok.1,fun yes v sub => ok.2 yes v (more.trans sub)⟩
  | _ => exact ok

theorem shape {j : Job γ d t} (w : Coins γ d s) (r : Roster d) (now : jobAt c h j) :
    (kingData c (view c x w r h) j).length = width c j := by
  cases j with
  | auxiliary =>
    obtain ⟨m,rfl⟩ := now
    simp [kingData,width,view,Spec.read,Spec.trace,Signals.aux]
  | layer i prior =>
    obtain ⟨u,rfl,_,_⟩ := now
    simp only [kingData,width,view,Spec.read,Spec.trace,List.length_drop,
      List.length_take,Alignment.productLength,min_eq_left (available_le c.code i)]
  | differences =>
    obtain ⟨u,rfl⟩ := now
    exact Alignment.nameLength _ _ _ _ _

theorem layer {a : Batch γ d t} {i : ℕ} (le : i ≤ c.code.length) (small : c.Small a.z) :
    phase c (.gates a i) (nextLayer c i a.z) := by
  rw [nextLayer]
  split
  · exact ⟨⟨a,rfl,rfl,by assumption⟩,small⟩
  · exact ⟨a,by rw [show i = c.code.length by omega],small⟩

theorem submitted (P : Adapter.Pack γ d) (enroll : P.prep = snapshot r) (v : View γ d s) :
    law c x r .setup (.awaiting
      (decide (∀ (j : γ) (i : Fin d.n) (k : Fin 4), (Adapter.maskOffer c P j i.val k v).eligible = true))
      (.openToKing .auxiliary) (fun _ _ => [Adapter.setup c P])) := by
  refine ⟨⟨rfl,fun e => False.elim (e rfl)⟩,?_⟩
  intro yes u sub w
  have pass : Adapter.maskAccepted c P v (fun _ _ _ => false) := by
    intro j i hi k
    rw [HybridCalls.Offer.answer,of_decide_eq_true yes j ⟨i,hi⟩ k]
    rfl
  have prior : P.prep.corrupt ⊆ Concrete.roster u := by
    rw [enroll,locked]
    exact Concrete.roster_mono sub
  have allowed := Adapter.legalDeal c P prior pass
  change phase c (c.update u .setup (view c x w u .setup) (some (Adapter.setup c P)))
    (.openToKing .auxiliary)
  rw [Spec.update,Spec.tick,ite_eq_left]
  · exact ⟨⟨_,rfl⟩,c.zero⟩
  · exact allowed

theorem enrollment (P : Adapter.Pack γ d) (v : View γ d s) (aux : Row (K γ d t))
    (prior : ∃ m, h = .aux m) (sm : c.Small aux) :
    law c x r h (.awaiting
      (eligible ((List.range d.inputs).map fun i => Adapter.inputOffer c P i v))
      (nextLayer c 0 (fun _ => 0))
      (fun _ here => [{Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}])) := by
  obtain ⟨m,rfl⟩ := prior
  refine ⟨⟨rfl,fun e => False.elim (e rfl)⟩,?_⟩
  intro pass u _ w
  let here := view c x w u (.aux m)
  let a : Batch γ d t := ⟨m,u,Adapter.replacement c P here,fun _ => 0,aux⟩
  have ok := Adapter.replaceLegal c (r := u) (w := w) (x := x)
    (T := u) (clock := .aux m) P (Alignment.inputOK c P v here pass)
  change phase c (c.update u (.aux m) here
      (some {Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}))
    (nextLayer c 0 (fun _ => 0))
  rw [Spec.update,Spec.tick,ite_eq_left]
  · exact layer c (a := a) (Nat.zero_le _) c.zero
  · exact ⟨ok,sm⟩

theorem checked {job : Job γ d t} {king : Fin d.n} {n : ℕ} {ms : Frames}
    (now : working c h job) (len : n = width c job) :
    let a := afterKing c r king ms job
    law c x r h (.awaiting (eligible (kingCheck c r king ms n))
      a.1 (fun _ _ => a.2)) := by
  subst n
  obtain ⟨atJob,small⟩ := now
  cases job with
  | auxiliary =>
    obtain ⟨m,rfl⟩ := atJob
    intro a
    refine ⟨⟨rfl,fun e => False.elim (e rfl)⟩,?_⟩
    intro pass u _ w
    exact ⟨⟨m,rfl⟩,Adapter.rowSmall c
      (eligibleReply c pass c.code 0 (by simp [width]))⟩
  | layer i z =>
    obtain ⟨a,rfl,rfl,hi⟩ := atJob
    let j := available c.code i
    let os := (c.code.take j).drop i
    let M := replies r king ms os
    have le : j ≤ c.code.length := available_le _ _
    intro next
    refine ⟨⟨rfl,fun e => False.elim (e rfl)⟩,?_⟩
    intro pass u _ w
    have size : 0+os.length ≤ width c (.layer i a.z) := by
      simp only [os,List.length_drop,List.length_take,min_eq_left le,width,zero_add,j,le_refl]
    have yes : Adapter.approved c M os := eligibleReply c pass os 0 size
    let data := Adapter.merge c a.z os M
    change phase c
      (Adapter.install c x u w u (.gates a i)
        (List.replicate (j-i) {Adapter.blank with ordinary := data})) (nextLayer c j data)
    have eq := Adapter.installLayer c (x := x) (T := u) (w := w) (r := u) a M hi small yes
    change Adapter.install c x u w u (.gates a i)
        (List.replicate (j-i) {Adapter.blank with ordinary := data}) =
      .gates {a with z := data} j at eq
    rw [eq]
    exact layer c (a := {a with z := data}) le (Adapter.mergeSmall c small yes)
  | differences =>
    obtain ⟨b',rfl⟩ := atJob
    intro a
    refine ⟨⟨rfl,fun e => False.elim (e rfl)⟩,?_⟩
    intro _ u _ w
    exact ⟨b',rfl⟩


/-- No hypothesis about a translation during a pending check is needed. -/
theorem afterFirst (a : Batch γ d t) (q : Submission γ d t)
    (u : Roster d) (w : Coins γ d s) :
    checking (c.update u (.coin a) (view c x w u (.coin a)) (some q)) := by
  rw [Spec.update,Spec.tick]
  split <;> trivial

theorem afterSecond (pre : checking h) (q : Submission γ d t)
    (u : Roster d) (w : Coins γ d s) :
    releasing (c.update u h (view c x w u h) (some q)) := by
  cases h with
  | coin | test => rw [Spec.update,Spec.tick]; split <;> trivial
  | _ => contradiction

variable [DecidableEq γ]
abbrev World (γ : Type) (d : Sizes Empty) (t s : ℕ) := Book γ d t s × Spec.Joint γ d t s

def RightTime (z : World γ d t s) : Prop :=
  ∃ h w, z.2 = c.jointFor x ⟨z.1.r,h,w⟩ ∧ z.1.r.card ≤ t ∧ law c x z.1.r h z.1.status

def stepOK (r : Roster d) (h : Clock γ d t) (w : Coins γ d s) (e : Exchange c) :=
  let z := e.runState c.idealStep (c.jointFor x ⟨r,h,w⟩)
  RightTime c x (z.2.1,z.1) ∧ ∀ y, z.2.2 = .outcome y → z.2.1.status = .stopped y

variable {w : Coins γ d s}

theorem seen (sm : r.card ≤ t) (f : View γ d s → Exchange c) :
    stepOK c x r h w (observe c f) ↔ stepOK c x r h w (f (view c x w r h)) := by
  unfold stepOK
  rw [observe,Driver.runState,c.send_eq x _ _ sm]
  rfl

theorem executed (sm : r.card ≤ t) (qs : List (Submission γ d t)) (e : Exchange c) :
    stepOK c x r h w (submit c qs e) ↔
      stepOK c x r (Adapter.install c x r w r h qs) w e := by
  induction qs generalizing h with
  | nil => rfl
  | cons q qs ih =>
    change stepOK c x r h w (.ask (.send (some q)) fun _ => submit c qs e) ↔ _
    unfold stepOK
    rw [Driver.runState,c.send_eq x _ _ sm]
    exact ih

theorem publicResult (sm : b.r.card ≤ t) : stepOK c x b.r h w (revealAnswer c b) := by
  unfold stepOK
  rw [previewResult]
  exact ⟨⟨h,w,rfl,sm,Or.inr rfl⟩,by intro y e; cases e; rfl⟩

theorem respond (sm : b.r.card ≤ t) {k : Stage γ d t} {os : Orders γ d t s}
    (ok : deferred c x b.r h k os) :
    stepOK c x b.r h w (continueWith c b k os (view c x w b.r h)) := by
  unfold continueWith
  rw [executed c x sm]
  have next := ok b.r Subset.rfl w
  cases k with
  | readDecision => exact publicResult c x sm
  | _ => exact ⟨⟨_,w,rfl,sm,next⟩,by intro y e; cases e⟩


theorem allowed (sm : b.r.card ≤ t) (king : Fin d.n) (p : Payload γ)
    {a : Stage γ d t} (ok : phase c h a) :
    stepOK c x b.r h w (perform c king b (view c x w b.r h) p a) := by
  cases a with
  | masks => exact ⟨⟨h,w,rfl,sm,ok⟩,by intro y e; cases e⟩
  | maskCall old =>
    change h = .setup at ok
    subst h
    exact ⟨⟨.setup,w,rfl,sm,submitted c x (pack c old b.r (view c x w b.r .setup) p)
      rfl (view c x w b.r .setup)⟩,by intro y e; cases e⟩
  | openToKing j =>
    exact ⟨⟨h,w,rfl,sm,ok,shape c x w _ ok.1⟩,by intro y e; cases e⟩
  | respond => exact ⟨⟨h,w,rfl,sm,ok⟩,by intro y e; cases e⟩
  | replyCall job n ms =>
    exact ⟨⟨h,w,rfl,sm,checked c x (king := king) (ms := ms) ok.1 ok.2⟩,
      by intro y e; cases e⟩
  | inputs => exact ⟨⟨h,w,rfl,sm,ok⟩,by intro y e; cases e⟩
  | inputCall aux old =>
    exact ⟨⟨h,w,rfl,sm,enrollment c x (pack c old b.r (view c x w b.r h) p)
      (view c x w b.r h) aux ok.1 ok.2⟩,by intro y e; cases e⟩
  | challenge =>
    obtain ⟨a,rfl,small⟩ := ok
    rw [perform,executed c x sm]
    have move : Adapter.install c x b.r w b.r (.gates a c.code.length) [Adapter.blank] =
        .coin a := by
      change c.update b.r (.gates a c.code.length) (view c x w b.r (.gates a c.code.length))
        (some Adapter.blank) = _
      rw [Spec.update,Spec.tick,ite_eq_right (Nat.lt_irrefl _)]
    rw [move,seen c x sm]
    exact ⟨⟨.coin a,w,rfl,sm,⟨rfl,fun e => False.elim (e rfl)⟩,fun _ _ _ _ => ⟨⟨a,rfl⟩,small⟩⟩,by intro y e; cases e⟩
  | prelim de =>
    obtain ⟨a,rfl⟩ := ok
    exact ⟨⟨.coin a,w,rfl,sm,⟨rfl,fun e => False.elim (e rfl)⟩,fun _ u _ w' =>
      afterFirst c x a {Adapter.blank with de := de} u w'⟩,by intro y e; cases e⟩
  | residual =>
    exact ⟨⟨h,w,rfl,sm,awaitingCheck c x ok,fun _ u _ w' => afterSecond c x ok Adapter.blank u w'⟩,
      by intro y e; cases e⟩
  | release | reconstruct =>
    exact ⟨⟨h,w,rfl,sm,ok⟩,by intro y e; cases e⟩
  | ballot => exact ⟨⟨h,w,rfl,sm,awaitingVote c x ok rfl,fun _ _ _ _ => True.intro⟩,by intro y e; cases e⟩
  | readDecision => exact publicResult c x sm


theorem action (sm : b.r.card ≤ t) (ok : law c x b.r h b.status)
    (king : Fin d.n) (q : Action γ d) :
    stepOK c x b.r h w (call c king b q) := by
  have idle : stepOK c x b.r h w (.stop (b,.idle)) :=
    ⟨⟨h,w,rfl,sm,ok⟩,by intro y e; cases e⟩
  have halt : stepOK c x b.r h w (stop c b none) :=
    ⟨⟨h,w,rfl,sm,Or.inl rfl⟩,by intro y e; cases e; rfl⟩
  have again (y : Option (List ℤ)) (done : b.status = .stopped y) :
      stepOK c x b.r h w (.stop (b,.outcome y)) :=
    ⟨⟨h,w,rfl,sm,ok⟩,by intro y' e; cases e; exact done⟩
  cases q with
  | notify i =>
    rw [call,notify]
    split
    · rename_i legal
      unfold stepOK
      rw [Driver.runState,c.ask_eq]
      simp only [legal.1,legal.2,not_false_eq_true,and_self,ite_true,Driver.runState]
      exact ⟨⟨h,_,rfl,by change (insert i b.r).card ≤ t; rw [card_insert_of_notMem legal.1]; exact legal.2,
        later c x ok (subset_insert i b.r)⟩,by intro y e; cases e⟩
    · exact idle
  | state i =>
    rw [call,disclose]
    split
    · rw [seen c x sm]
      split <;> exact ⟨⟨h,w,rfl,sm,ok⟩,by intro y e; cases e⟩
    · exact idle
  | inspect =>
    unfold call
    cases e : b.status with
    | stopped y => exact again y e
    | _ => exact idle
  | advance p =>
    unfold call
    cases e : b.status with
    | ready k =>
      rw [e] at ok
      exact (seen c x sm _).mpr (allowed c x sm king p ok)
    | awaiting => exact halt
    | stopped y => exact again y e
  | answer allow =>
    unfold call
    cases e : b.status with
    | ready => exact idle
    | stopped y => exact again y e
    | awaiting go k os =>
      rw [e] at ok
      simp only
      split
      · rename_i yes
        rw [seen c x sm]
        exact respond c x sm (ok.2 (Bool.and_eq_true_iff.mp yes).1)
      · exact halt

theorem validStep (king : Fin d.n) {z : World γ d t s} (prev : RightTime c x z)
    (q : Action γ d) :
    let a := (ideal c king).step z q
    RightTime c x a.1 ∧ ∀ y, a.2 = .outcome y → a.1.1.status = .stopped y := by
  obtain ⟨b,u⟩ := z
  obtain ⟨h,w,eq,sm,ok⟩ := prev
  change u = c.jointFor x ⟨b.r,h,w⟩ at eq
  subst u
  exact action c x sm ok king q

theorem everyPrefix (king : Fin d.n) (w : Coins γ d s)
    (driver : Driver (Action γ d) (Notice c) W) :
    RightTime c x (driver.runState (ideal c king).step ((ideal c king).start x w)).1 := by
  suffices ∀ z, RightTime c x z →
      RightTime c x (driver.runState (ideal c king).step z).1 from
    this _ ⟨.setup,w,c.initial_eq x w,by exact Nat.zero_le _,rfl⟩
  induction driver with
  | stop => exact fun _ h => h
  | ask q next ih =>
    intro z h
    rw [Driver.runState]
    exact ih _ _ (validStep c x king h q).1

omit [DecidableEq γ] in
theorem granted {z : World γ d t s} (legal : RightTime c x z) {ys : List ℤ}
    (done : z.1.status = .stopped (some ys)) :
    ∃ a : Ideal.Deadline d.n,
      a.owner = c.owner ∧ z.2.1.record.lock = some a ∧
      let expected := clear c.pub.p (Ideal.effective a (c.normalize x)) c.code
      z.2.1.record.delivery = some (some expected) ∧
        ys = Adapter.published c.code expected := by
  obtain ⟨h,w,eq,_,ok⟩ := legal
  rw [done] at ok
  rcases ok with no | yes
  · contradiction
  rw [eq]
  cases h with
  | released a de choice =>
    cases choice with
    | none => contradiction
    | some flag =>
      cases flag
      · contradiction
      exact ⟨c.deadline a,rfl,rfl,rfl,Option.some.inj yes⟩
  | _ => contradiction

/-- Every ideal success is the evaluation on the immutable input
deadline. No exclusion of failed translations or challenges is used. -/
theorem delivery (king : Fin d.n) (w : Coins γ d s)
    (driver : Driver (Action γ d) (Notice c) W) (ys : List ℤ) :
    let z := (driver.runState (ideal c king).step ((ideal c king).start x w)).1
    z.1.status = .stopped (some ys) →
      ∃ a : Ideal.Deadline d.n, a.owner = c.owner ∧ z.2.1.record.lock = some a ∧
        let expected := clear c.pub.p (Ideal.effective a (c.normalize x)) c.code
        z.2.1.record.delivery = some (some expected) ∧
          ys = Adapter.published c.code expected :=
  granted c x (everyPrefix c x king w driver)


def releasePhase : Stage γ d t → Bool
  | .release | .reconstruct .. | .ballot .. | .readDecision => true
  | _ => false

def permitted : Status γ d t s → Bool
  | .ready a => releasePhase a
  | .awaiting _ a _ => isBallot a
  | .stopped _ => true

omit [DecidableEq γ] in
theorem beforeRelease {a : Stage γ d t} (ok : phase c h a)
    (early : releasePhase a = false) : (c.recordFor x h).held = none := by
  have base {j : Job γ d t} (now : working c h j) :
      (c.recordFor x h).held = none := by
    have job := now.1
    cases j with
    | layer => obtain ⟨_,rfl,_,_⟩ := job; rfl
    | _ => obtain ⟨_,rfl⟩ := job; rfl
  cases a with
  | masks | maskCall => rw [show h = .setup from ok]; rfl
  | openToKing => exact base ok
  | respond | replyCall => exact base ok.1
  | inputs | inputCall => obtain ⟨_,rfl⟩ := ok.1; rfl
  | challenge => obtain ⟨_,rfl,_⟩ := ok; rfl
  | prelim => obtain ⟨_,rfl⟩ := ok; rfl
  | residual => cases h <;> first | rfl | contradiction
  | _ => contradiction

/-- A pending residual test is still before release. A veto, a new
disclosure or even an exceptional tape cannot reveal the preview early. -/
theorem noEarlyPreview (king : Fin d.n) (w : Coins γ d s)
    (driver : Driver (Action γ d) (Notice c) W) :
    let z := (driver.runState (ideal c king).step ((ideal c king).start x w)).1
    permitted z.1.status = false → z.2.1.record.held = none := by
  intro z early
  have legal : RightTime c x z := everyPrefix c x king w driver
  obtain ⟨h,_,eq,_,ok⟩ := legal
  rw [eq]
  change (c.recordFor x h).held = none
  cases e : z.1.status <;> rw [e] at early ok
  · exact beforeRelease c x ok early
  · by_contra bad
    exact Bool.noConfusion ((ok.1.2 bad).symm.trans early)
  · contradiction

end CRTActive.Hybrid.Wire.Authority
