module
public import Adaptive.Honest

/-!
# Completion under the public all-honest schedule

A schedule contains ordinary activations and affirmative service
answers. Its length and order are functions of the public code alone.
The controller actually runs on the real machine. The projection used
in the induction retains the clock, status, roster, input and tape.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Honest
open Network Finset Protocol Signals
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ}
  (c : Spec γ d t s) (king : Fin d.n) (p : Payload γ)
  (x : Circuit.Wires) (w : Coins γ d s)

abbrev State (γ : Type) (d : Sizes Empty) (t s : ℕ) :=
  Book γ d t s × Spec.RealState γ d t s

def raw (h : Clock γ d t) : Spec.RealState γ d t s := (c.normalize x,⟨∅,h,w⟩)

def view (h : Clock γ d t) := c.read x univ w ∅ h

def At (h : Clock γ d t) (a : Status γ d t s) (u : State γ d t s) : Prop :=
  u.2 = raw c x w h ∧ u.1.r = ∅ ∧ u.1.status = a

inductive Step
  | advance
  | approve

def invoke : Step → Action γ d
  | .advance => .advance p
  | .approve => .answer true

def run (steps : List Step) (u : State γ d t s) :=
  steps.foldl (fun v a => ((real c king).step v (invoke p a)).1) u

def Moves (steps : List Step) (h : Clock γ d t) (a : Status γ d t s)
    (h' : Clock γ d t) (a' : Status γ d t s) : Prop :=
  ∀ u, At c x w h a u → At c x w h' a' (run c king p steps u)

variable {a a' a'' : Status γ d t s} {h h' h'' : Clock γ d t} {l l' : List Step}

theorem hold (h : Clock γ d t) (a : Status γ d t s) :
    Moves c king p x w [] h a h a := fun _ ok => ok

theorem Moves.thenMove {c : Spec γ d t s} {king : Fin d.n} {p : Payload γ}
    {x : Circuit.Wires} {w : Coins γ d s}
    (one : Moves c king p x w l h a h' a')
    (two : Moves c king p x w l' h' a' h'' a'') :
    Moves c king p x w (l++l') h a h'' a'' := by
  intro u ok
  rw [run,List.foldl_append]
  exact two _ (one _ ok)

def ends (h h' : Clock γ d t) (a' : Status γ d t s) (e : Exchange c) : Prop :=
  let z := e.runState c.realStep (raw c x w h)
  At c x w h' a' (z.2.1,z.1)

theorem observeState (h h' : Clock γ d t) (a' : Status γ d t s)
    (f : View γ d s → Exchange c) :
    ends c x w h h' a' (observe c f) ↔ ends c x w h h' a' (f (view c x w h)) := by
  unfold ends
  rw [observe,Driver.runState,raw,Spec.realStep,c.realView_eq x]
  rfl

theorem submitState (h h' : Clock γ d t) (a' : Status γ d t s)
    (orders : List (Submission γ d t)) (rest : Exchange c) :
    ends c x w h h' a' (submit c orders rest) ↔
      ends c x w (Adapter.install c x univ w ∅ h orders) h' a' rest := by
  induction orders generalizing h with
  | nil => rfl
  | cons q qs ih =>
    rw [show submit c (q :: qs) rest =
        .ask (.send (some q)) (fun _ => submit c qs rest) from rfl]
    have step : ends c x w h h' a' (.ask (.send (some q)) (fun _ => submit c qs rest)) ↔
        ends c x w (c.update ∅ h (view c x w h) (some q)) h' a' (submit c qs rest) := by
      unfold ends
      rw [Driver.runState,raw,Spec.realStep,c.realView_eq x]
      rfl
    exact step.trans (ih _)

theorem finish {b : Book γ d t s} {v : Notice c} (roster : b.r = ∅)
    (status : b.status = a') : ends c x w h h a' (.stop (b,v)) :=
  ⟨rfl,roster,status⟩

theorem advance {stage : Stage γ d t}
    (performing : ∀ b : Book γ d t s, b.r = ∅ →
      ends c x w h h' a' (perform c king b (view c x w h) p stage)) :
    Moves c king p x w [.advance] h (.ready stage) h' a' := by
  rintro ⟨b,u⟩ ⟨same,empty,ready⟩
  change u = _ at same
  subst u
  change b.status = _ at ready
  change ends c x w h h' a' (call c king b (.advance p))
  rw [call,ready,observeState]
  exact performing b empty

theorem approve {stage : Stage γ d t} {orders : Orders γ d t s}
    (install : Adapter.install c x univ w ∅ h (orders ∅ (view c x w h)) = h')
    (next : stage ≠ .readDecision) :
    Moves c king p x w [.approve] h (.awaiting true stage orders) h' (.ready stage) := by
  rintro ⟨b,u⟩ ⟨same,empty,ready⟩
  change u = _ at same
  subst u
  change b.status = _ at ready
  change b.r = _ at empty
  change ends c x w h h' _ (call c king b (.answer true))
  rw [call,ready]
  change ends _ _ _ _ _ _ (observe c (continueWith c b stage orders))
  rw [observeState,continueWith,submitState,empty,install]
  · exact ⟨rfl,rfl,rfl⟩
  · exact next

theorem cycle {stage next : Stage γ d t} (orders : Orders γ d t s)
    (performing : ∀ b : Book γ d t s, b.r = ∅ →
      ends c x w h h (.awaiting true next orders) (perform c king b (view c x w h) p stage))
    (install : Adapter.install c x univ w ∅ h (orders ∅ (view c x w h)) = h')
    (go : next ≠ .readDecision) :
    Moves c king p x w [.advance,.approve] h (.ready stage) h' (.ready next) :=
  (advance c king p x w performing).thenMove (approve c king p x w install go)

def opening : List Step := [.advance,.advance,.advance,.approve]

theorem kingMoves (job : Job γ d t) (xs : List ℤ)
    (next : Stage γ d t) (orders : List (Submission γ d t))
    (data : kingData c (view c x w h) job = xs)
    (transition : afterKing c ∅ king (answers c king p xs) job = (next,orders))
    (install : Adapter.install c x univ w ∅ h orders = h')
    (go : next ≠ .readDecision) :
    Moves c king p x w opening h (.ready (.openToKing job)) h' (.ready next) := by
  let ms := answers c king p xs
  have first : Moves c king p x w [.advance] h (.ready (.openToKing job))
      h (.ready (.respond job ∅ xs)) := by
    apply advance
    intro b empty
    rw [perform,data,empty,mail]
    exact finish _ _ _ empty rfl
  have second : Moves c king p x w [.advance] h (.ready (.respond job ∅ xs))
      h (.ready (.replyCall job xs.length ms)) := by
    apply advance
    intro b empty
    rw [perform,empty]
    exact ⟨rfl,rfl,rfl⟩
  have last : Moves c king p x w [.advance,.approve] h (.ready (.replyCall job xs.length ms))
      h' (.ready next) := by
    apply cycle c king p x w (fun _ _ => orders) _ install go
    intro b empty
    rw [perform,empty]
    simp only [ms,eligibleKing,transition]
    exact ⟨rfl,empty,rfl⟩
  exact (first.thenMove second).thenMove last

def preparation : List Step :=
  [.advance,.advance,.approve] ++ opening ++ [.advance,.advance,.approve]

theorem prepare :
    Moves c king p x w preparation .setup (.ready .masks)
      (.gates (batch c w (fun _ => 0)) 0) (.ready (nextLayer c 0 (fun _ => 0))) := by
  let m := blankDeal γ
  let aux := auxiliary c w
  let P := pack c ∅ ∅ (view c x w .setup) p
  let Q := pack c ∅ ∅ (view c x w (.aux m)) p
  have first : Moves c king p x w [.advance] .setup (.ready .masks)
      .setup (.ready (.maskCall ∅)) := by
    apply advance
    intro b empty
    rw [perform,empty]
    exact ⟨rfl,rfl,rfl⟩
  have second : Moves c king p x w [.advance,.approve] .setup (.ready (.maskCall ∅))
      (.aux m) (.ready (.openToKing .auxiliary)) := by
    apply cycle c king p x w (fun _ _ => [Adapter.setup c P])
    · intro b empty
      rw [perform,empty]
      have all : ∀ j (i : Fin d.n) k, (Adapter.maskOffer c P j i.val k
          (view c x w .setup)).eligible = true := maskEligible c p _
      change ends _ _ _ _ _ _ (offer _ _ _
        (decide (∀ j (i : Fin d.n) k, (Adapter.maskOffer c P j i.val k
          (view c x w .setup)).eligible = true)) _ _)
      rw [decide_eq_true all]
      exact ⟨rfl,rfl,rfl⟩
    · change c.update ∅ .setup (view c x w .setup) (some (Adapter.setup c P)) = .aux m
      simp only [Adapter.setup,P,cleanDeal,Spec.update,Spec.tick,ite_eq_left clean]
      rfl
    · intro e
      cases e
  have third : Moves c king p x w opening (.aux m) (.ready (.openToKing .auxiliary))
      (.aux m) (.ready (.inputs aux)) := by
    apply kingMoves c king p x w _ (Signals.aux (rows c w) c.code) _ [] rfl
    · rw [afterKing,auxRead]
    · rfl
    · intro e
      cases e
  have fourth : Moves c king p x w [.advance] (.aux m) (.ready (.inputs aux))
      (.aux m) (.ready (.inputCall aux ∅)) := by
    apply advance
    intro b empty
    rw [perform,empty]
    exact ⟨rfl,rfl,rfl⟩
  have last : Moves c king p x w [.advance,.approve] (.aux m) (.ready (.inputCall aux ∅))
      (.gates (batch c w (fun _ => 0)) 0) (.ready (nextLayer c 0 (fun _ => 0))) := by
    apply cycle c king p x w (fun _ v => [{Adapter.blank with
      inputs := Adapter.replacement c Q v, auxiliary := aux}])
    · intro b empty
      rw [perform,empty]
      simp only [inputEligible]
      exact ⟨rfl,rfl,rfl⟩
    · have initial : Adapter.replacement c Q (view c x w (.aux m)) = fun _ => 0 :=
        initialReplacement c w p _ _ _
      rw [initial]
      change c.update ∅ (.aux m) (view c x w (.aux m)) (some {Adapter.blank with
        inputs := fun _ => 0, auxiliary := aux}) = .gates (batch c w (fun _ => 0)) 0
      rw [Spec.update,Spec.tick,ite_eq_left]
      · rfl
      · exact ⟨by intro i hi; contradiction,auxiliarySmall _ _⟩
    · rw [nextLayer]
      split <;> intro e <;> cases e
  exact ((first.thenMove second).thenMove third).thenMove (fourth.thenMove last)

variable {z : Row (K γ d t)} {de : Diff (K γ d t)}

def atLayer (z : Row (K γ d t)) (i : ℕ) : Clock γ d t :=
  .gates (batch c w (restrictRow c z i)) i

def next (z : Row (K γ d t)) (i : ℕ) : Status γ d t s :=
  .ready (nextLayer c i (restrictRow c z i))

theorem layer (ok : Transcript c w x z de) {i : ℕ} (hi : i < c.code.length) :
    Moves c king p x w opening (atLayer c w z i) (next c z i)
      (atLayer c w z (available c.code i)) (next c z (available c.code i)) := by
  let j := available c.code i
  have lt : i < j := lt_available c.code hi
  have len : j ≤ c.code.length := available_le _ _
  have add : i+(j-i) = j := by omega
  let prior := batch c w (restrictRow c z i)
  let now := restrictRow c z j
  let orders := List.replicate (j-i) {Adapter.blank with ordinary := now}
  have applyOrders : Adapter.install c x univ w ∅ (atLayer c w z i) orders = atLayer c w z j := by
    have agree : c.PrefixOK prior i now := by
      intro o ho
      have more : o ∈ c.code.take j := by
        have hit : o ∈ (c.code.take j).take i := by simpa only [List.take_take,min_eq_left lt.le]
        exact (List.take_sublist _ _).subset hit
      exact (restrictAt c z j o more).trans (restrictAt c z i o ho).symm
    have write := (Adapter.installSame c (x := x) (T := univ) (w := w) (r := ∅)
      prior now (i := i) (m := j-i) (restrictSmall c ok.valid.replies j) agree
      (by omega)).resolve_right (by omega)
    rw [add] at write
    exact write
  rw [next, nextLayer,ite_eq_left hi,next]
  refine kingMoves c king p x w _ (layerList c w z (input c w x) i) _ orders rfl ?_ applyOrders ?_
  · have eq := layerRead c w king p ok.links hi
    simp only [afterKing,show (c.code.take (available c.code i)).drop i = layerCode c i from rfl]
    rw [eq]
  · rw [nextLayer]
    split <;> intro e <;> cases e

def layers : ℕ → ℕ → List Step
  | 0, _ => []
  | fuel+1, i =>
    if i < c.code.length then opening ++ layers fuel (available c.code i)
    else []

theorem evaluate (ok : Transcript c w x z de) (i fuel : ℕ) (lo : i ≤ c.code.length)
    (enough : c.code.length ≤ i+fuel) :
    Moves c king p x w (layers c fuel i) (atLayer c w z i) (next c z i)
      (.gates (batch c w z) c.code.length) (.ready .challenge) := by
  have endpoint (i : ℕ) (done : i = c.code.length) :
      Moves c king p x w [] (atLayer c w z i) (next c z i)
        (.gates (batch c w z) c.code.length) (.ready .challenge) := by
    subst i
    rw [atLayer,next,restrictEnd c (z := z) (fun k hk => (ok.unused k hk).1),
      nextLayer,ite_eq_right (lt_irrefl _)]
    exact hold _ _ _ _ _ _ _
  induction fuel generalizing i with
  | zero => exact endpoint i (by omega)
  | succ m ih =>
    rw [layers]
    split
    · rename_i go
      have := lt_available c.code go
      exact (layer c king p x w ok go).thenMove
        (ih _ (available_le _ _) (by omega))
    · exact endpoint i (by omega)

/-! ## The challenge, both lists of zero checks, and private delivery -/

def checking : List Step :=
  [.advance,.approve] ++ opening ++ [.advance,.approve,.advance,.approve]

theorem check (ok : Transcript c w x z de) :
    Moves c king p x w checking (.gates (batch c w z) c.code.length) (.ready .challenge)
      (.released (batch c w z) de none) (.ready .release) := by
  let m := batch c w z
  let endGates := Clock.gates m c.code.length
  have coin : Adapter.install c x univ w ∅ endGates [Adapter.blank] = .coin m := by
    change c.update ∅ endGates (view c x w endGates) (some Adapter.blank) = _
    dsimp only [endGates]
    rw [Spec.update,Spec.tick,ite_eq_right (lt_irrefl _)]
  have first : Moves c king p x w [.advance] endGates (.ready .challenge)
      (.coin m) (.awaiting true (.openToKing .differences) (fun _ _ => [])) := by
    apply advance
    intro b empty
    rw [perform,submitState,coin,observeState]
    exact ⟨rfl,empty,rfl⟩
  have second : Moves c king p x w [.approve] (.coin m)
      (.awaiting true (.openToKing .differences) (fun _ _ => []))
      (.coin m) (.ready (.openToKing .differences)) :=
    approve _ _ _ _ _ rfl (by intro e; cases e)
  have third : Moves c king p x w opening (.coin m) (.ready (.openToKing .differences))
      (.coin m) (.ready (.prelim de)) := by
    refine kingMoves c king p x w _ (Adapter.openings c.code
      (pending (Nat.ofBits w.1) z (rows c w) (input c w x) c.code)) _ [] rfl ?_ rfl ?_
    · rw [afterKing,pairRead c w king p ok.links (fun k hk => (ok.unused k hk).2)]
    · intro e
      cases e
  have tests : c.Auth x univ w m de ∧ c.Done w m de := ok.verified
  have fourth : Moves c king p x w [.advance,.approve] (.coin m) (.ready (.prelim de))
      (.test m de) (.ready .residual) := by
    apply cycle c king p x w (fun _ _ => [{Adapter.blank with de := de}])
    · intro b empty
      rw [perform,empty]
      change ends c x w _ _ _ (offer c b _
        (eligible (zeroChecks c ∅ (prelimRows c w x z de))) _ _)
      rw [ok.prelim]
      exact ⟨rfl,empty,rfl⟩
    · change c.update ∅ (.coin m) (view c x w (.coin m)) (some {Adapter.blank with de := de}) = _
      rw [Spec.update,Spec.tick,ite_eq_left]
      · exact tests.1
    · intro e
      cases e
  have last : Moves c king p x w [.advance,.approve] (.test m de) (.ready .residual)
      (.released m de none) (.ready .release) := by
    apply cycle c king p x w (fun _ _ => [Adapter.blank])
    · intro b empty
      rw [perform,empty,view,residualIdentity]
      change ends c x w _ _ _ (offer c b _
        (eligible (zeroChecks c ∅ (residualRows c w z de))) _ _)
      rw [ok.residual]
      exact ⟨rfl,empty,rfl⟩
    · change c.update ∅ (.test m de) (view c x w (.test m de)) (some Adapter.blank) = _
      rw [Spec.update,Spec.tick,ite_eq_left]
      · exact tests.2
    · intro e
      cases e
  exact ((first.thenMove second).thenMove third).thenMove (fourth.thenMove last)

def grant : Orders γ d t s := fun _ _ => [{Adapter.blank with deliver := true}]

theorem delivery (ok : Transcript c w x z de) :
    Moves c king p x w [.advance,.advance,.advance,.approve]
      (.released (batch c w z) de none) (.ready .release)
      (.released (batch c w z) de (some true)) (.stopped (some (published c x))) := by
  let m := batch c w z
  let now := Clock.released m de none
  let final := Clock.released m de (some true)
  let xs := sent c w x z
  let bit := flag c ∅ xs p
  have first : Moves c king p x w [.advance] now (.ready .release)
      now (.ready (.reconstruct ∅ xs)) := by
    apply advance
    intro b empty
    rw [perform,empty,view,releaseIdentity]
    exact ⟨rfl,empty,rfl⟩
  have second : Moves c king p x w [.advance] now (.ready (.reconstruct ∅ xs))
      now (.ready (.ballot ∅ bit)) := by
    apply advance
    intro b empty
    rw [perform,empty]
    exact ⟨rfl,rfl,rfl⟩
  have third : Moves c king p x w [.advance] now (.ready (.ballot ∅ bit))
      now (.awaiting true .readDecision grant) := by
    apply advance
    intro b empty
    rw [perform,empty]
    rw [show eligible (voteChecks c ∅ ∅ bit p) = true from ok.votes p p]
    exact ⟨rfl,rfl,rfl⟩
  have last : Moves c king p x w [.approve] now (.awaiting true .readDecision grant)
      final (.stopped (some (published c x))) := by
    rintro ⟨b,u⟩ ⟨same,empty,ready⟩
    change u = _ at same
    subst u
    change b.status = _ at ready
    change b.r = _ at empty
    change ends c x w now final _ (call c king b (.answer true))
    rw [call,ready]
    change ends c x w _ _ _ (observe c (continueWith c b .readDecision grant))
    rw [observeState,continueWith,submitState,revealAnswer,observeState]
    have val := congrArg (Adapter.published c.code) ok.result
    exact ⟨rfl,empty,congrArg (fun u => Status.stopped (some u)) val⟩
  exact ((first.thenMove second).thenMove third).thenMove last

/-! ## Execution at the public interface -/

def schedule : List Step :=
  preparation ++ layers c c.code.length 0 ++ checking ++ [.advance,.advance,.advance,.approve]

theorem live (ok : Transcript c w x z de) :
    At c x w (.released (batch c w z) de (some true)) (.stopped (some (published c x)))
      (run c king p (schedule c) ((real c king).start x w)) := by
  have main := evaluate c king p x w ok 0 c.code.length (Nat.zero_le _) (by omega)
  rw [atLayer,next,restrictStart] at main
  have all := (((prepare c king p x w).thenMove main).thenMove
    (check c king p x w ok)).thenMove (delivery c king p x w ok)
  exact all _ ⟨rfl,rfl,rfl⟩

def driver : List Step → Driver (Action γ d) (Notice c) (Notice c)
  | [] => .ask .inspect fun msg => .stop msg
  | a::as => .ask (invoke p a) fun _ => driver as

theorem inspectRun (as : List Step) (u : State γ d t s) :
    (driver c p as).run (real c king).step u =
      ((real c king).step (run c king p as u) .inspect).2 := by
  induction as generalizing u with
  | nil => rfl
  | cons a as ih => exact ih _

theorem realComplete (wide : Full c) :
    (real c king).execute x (driver c p (schedule c)) w = .outcome (some (published c x)) := by
  obtain ⟨z,de,ok⟩ := complete c w x wide
  have final := (live c king p x w ok).2.2
  rw [Machine.execute,inspectRun]
  let u := run c king p (schedule c) ((real c king).start x w)
  change ((call c king u.1 .inspect).runState c.realStep u.2).2.2 = _
  rw [call,show u.1.status = _ from final]
  rfl

def paddedDriver (lam : ℕ) :
    List Step → Driver (Action γ d) (Notice c × Option (Blocks lam s)) (Notice c)
  | [] => .ask .inspect fun msg => .stop msg.1
  | a::as => .ask (invoke p a) fun _ => paddedDriver lam as

theorem erased (lam : ℕ) (spare : Spare lam s) (as : List Step) :
    fixExtra (allCoins c lam) spare (paddedDriver c p lam as) = driver c p as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [paddedDriver,fixExtra,ih,driver]

theorem paddedComplete (wide : Full c) (lam : ℕ) (spare : Spare lam s) :
    (extend (allCoins c lam) (real c king)).execute x
      (paddedDriver c p lam (schedule c)) (spare,w) = .outcome (some (published c x)) := by
  rw [Machine.execute]
  change Driver.run _ _ (spare,(real c king).start x w) = _
  rw [runExtra,erased]
  exact realComplete c king p x w wide

theorem designLive {lam} [Fintype γ] (a : Design γ lam) (ω : Coins γ a.sizes a.s)
    (spare : Spare lam a.s) (x : Circuit.Wires) (p : Payload γ) :
    (extend (allCoins a.protocol lam) (real a.protocol a.king)).execute x
      (paddedDriver a.protocol p lam (schedule a.protocol)) (spare,ω) =
      .outcome (some (Adapter.published a.code
        (Signals.clear a.p (a.protocol.normalize x) a.code))) :=
  paddedComplete a.protocol a.king p x ω (full a) lam spare

end CRTActive.Hybrid.Wire.Honest
