module
public import Adaptive.Authority

/-!
# Exact preview time

At the public release boundary the ideal relay either already holds
the result from the closing verification tick or obtains it once.
In the second case the result waits in a private buffer. All later
preview commands are answered locally. This changes no continuation,
including after a failed recheck or a disclosure during a vote.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Cache
open Protocol Network Spec

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

abbrev Stored (d : Sizes Empty) := Vault d × Option (List ℤ)
abbrev Buffered (γ : Type) (d : Sizes Empty) (t s : ℕ) := Stored d × Memory γ d t s

/-- The choice of whether to fetch uses only the simulator's memory. -/
def launch (z : Joint γ d t s) : Buffered γ d t s :=
  if z.2.held.isSome then ((z.1,none),z.2)
  else (c.service z.1 .preview,z.2)

def prepared (v : Vault d) : Stored d :=
  match v.record with
  | .enrolled _ => c.service v .preview
  | _ => (v,none)

def embed (z : Joint γ d t s) : Buffered γ d t s := (prepared c z.1,z.2)

/-- The simulator passes only a final decision to the functionality.
The result of the unique preview goes to its private continuation. -/
def relay (u : Stored d) : Command → Stored d × Option (List ℤ)
  | .preview => ((u.1,none),u.2)
  | .decide y =>
    if u.2.isSome then (u,none)
    else (((c.service u.1 (.decide y)).1,none),none)
  | .idle | .enroll _ => (u,none)

theorem relay_eq (v : Vault d) (locked : v.record.lock ≠ none) (q : Command) :
    relay c (prepared c v) q =
      (prepared c (c.service v q).1,(c.service v q).2) := by
  obtain ⟨x,r,rec⟩ := v
  cases rec with
  | waiting => exact False.elim (locked rfl)
  | enrolled => cases q <;> rfl
  | granted a y dec => cases dec <;> cases q <;> rfl

def read (u : Stored d) (j : Fin d.n) : Stored d × Option (c.Reply j) :=
  let y := c.reveal u.1 j
  ((y.1,u.2),y.2)

theorem read_eq (v : Vault d) (j : Fin d.n) :
    read c (prepared c v) j = (prepared c (c.reveal v j).1,(c.reveal v j).2) := by
  obtain ⟨x,r,rec⟩ := v
  cases rec <;> by_cases ok : j ∉ r ∧ r.card < t <;>
    simp [read,prepared,service,reveal,ok]

def resume (u : Stored d) : Effect c → Buffered γ d t s × Option (View γ d s)
  | .post q a k =>
    let y := relay c u q
    ((y.1,k y.2),some a)
  | .ask j k =>
    let y := read c u j
    ((y.1,k y.2),none)

theorem resume_eq (v : Vault d) (locked : v.record.lock ≠ none) (e : Effect c) :
    resume c (prepared c v) e =
      (embed c (c.interpret v e).1,(c.interpret v e).2) := by
  cases e with
  | post q a k => rw [resume,relay_eq c v locked]; rfl
  | ask j k => rw [resume,read_eq c v]; rfl

variable [DecidableEq γ]
def step (z : Buffered γ d t s) (q : Request γ d t) := resume c z.1 (c.simulator z.2 q)

theorem future (z : Joint γ d t s) (locked : z.1.record.lock ≠ none)
    (driver : Driver γ d t s W) :
    driver.run (step c) (embed c z) = driver.run c.idealStep z := by
  induction driver generalizing z with
  | stop => rfl
  | ask q k ih =>
    rw [Network.Driver.run,Network.Driver.run]
    have same : step c (embed c z) q = (embed c (c.idealStep z q).1,(c.idealStep z q).2) :=
      resume_eq c z.1 locked _
    rw [same]
    exact ih _ _ (by rw [(c.persistentStep z q).2.1 locked]; exact locked)


def buffered : Spec.Session γ d t s (Buffered γ d t s) where
  start x w := launch c (c.idealMachine.start x w)
  step := step c

omit [DecidableEq γ] in
theorem atRelease {x : Circuit.Wires} {z : Authority.World γ d t s}
    (legal : Authority.RightTime c x z) (go : z.1.status = .ready .release) :
    z.2.1.record.lock ≠ none ∧
    launch c z.2 = embed c z.2 ∧ (launch c z.2).1.1.record.held ≠ none := by
  obtain ⟨h,w,eq,_,ok⟩ := legal
  rw [go] at ok
  change Authority.releasing h at ok
  rw [eq]
  cases h with
  | coin | test => exact ⟨(by intro e; cases e),rfl,(by intro e; cases e)⟩
  | released b de f =>
    cases f
    · exact ⟨(by intro e; cases e),rfl,(by intro e; cases e)⟩
    · contradiction
  | _ => contradiction

theorem afterRelease {x : Circuit.Wires} {z : Authority.World γ d t s}
    (legal : Authority.RightTime c x z) (go : z.1.status = .ready .release)
    (king : Fin d.n) (driver : Network.Driver (Action γ d) (Notice c) W) :
    driver.run ((protocol c king).wrap (buffered c)).step (z.1,launch c z.2) =
      driver.run (ideal c king).step z := by
  have info := atRelease c legal go
  obtain ⟨b,u⟩ := z
  rw [info.2.1,Client.forward,ideal,Client.forward]
  exact future c _ info.1 _

abbrev State (γ : Type) (d : Sizes Empty) (t s : ℕ) :=
  Book γ d t s × (Joint γ d t s ⊕ Buffered γ d t s)

def enter (z : Authority.World γ d t s) : State γ d t s :=
  (z.1,match z.1.status with
    | .ready .release => .inr (launch c z.2)
    | _ => .inl z.2)

def live (king : Fin d.n) : Machine Circuit.Wires (Coins γ d s)
    (Action γ d) (Notice c) (State γ d t s) where
  start x w := ({},.inl (c.idealMachine.start x w))
  step z q := match z.2 with
    | .inl u =>
      let y := (ideal c king).step (z.1,u) q
      (enter c y.1,y.2)
    | .inr v =>
      let y := ((protocol c king).wrap (buffered c)).step (z.1,v) q
      ((y.1.1,.inr y.1.2),y.2)

theorem running (king : Fin d.n) (driver : Network.Driver (Action γ d) (Notice c) W)
    (v : Book γ d t s × Buffered γ d t s) :
    driver.run (live c king).step (v.1,.inr v.2) =
      driver.run ((protocol c king).wrap (buffered c)).step v := by
  induction driver generalizing v with
  | stop => rfl
  | ask q f ih => exact ih _ _

omit [DecidableEq γ] in
theorem launchAt (z : Authority.World γ d t s) (go : z.1.status = .ready .release) :
    enter c z = (z.1,.inr (launch c z.2)) := by rw [enter,go]

omit [DecidableEq γ] in
theorem waitUntil (z : Authority.World γ d t s) (hold : z.1.status ≠ .ready .release) :
    enter c z = (z.1,.inl z.2) := by
  unfold enter
  cases e : z.1.status with
  | ready a => cases a <;> first | rfl | contradiction
  | _ => rfl


theorem before {x : Circuit.Wires} (king : Fin d.n) (driver : Network.Driver (Action γ d) (Notice c) W)
    {z : Authority.World γ d t s} (legal : Authority.RightTime c x z) :
    driver.run (live c king).step (z.1,.inl z.2) = driver.run (ideal c king).step z := by
  classical
  induction driver generalizing z with
  | stop => rfl
  | ask q f ih =>
    let a := (ideal c king).step z q
    have ok : Authority.RightTime c x a.1 := (Authority.validStep c x king legal q).1
    change (f a.2).run (live c king).step (enter c a.1) = (f a.2).run (ideal c king).step a.1
    by_cases go : a.1.1.status = .ready .release
    · rw [launchAt c _ go]
      exact (running c king _ (a.1.1,launch c a.1.2)).trans (afterRelease c ok go king _)
    · rw [waitUntil c _ go]
      exact ih _ ok

theorem sameRun (king : Fin d.n) (x : Circuit.Wires)
    (driver : Network.Driver (Action γ d) (Notice c) W) :
    (live c king).execute x driver = (ideal c king).execute x driver := by
  funext w
  exact before c (x := x) king driver (z := (ideal c king).start x w)
    ⟨.setup,w,c.initial_eq x w,by exact Nat.zero_le _,rfl⟩

theorem fixedTime [Fintype γ] {lam N : ℕ} (king : Fin d.n) (budget : c.Budget lam N) :
    Local lam W (real c king) (live c king) := by
  intro x drv
  rw [sameRun]
  exact Wire.adaptive c king budget x drv


/-! ## Public lengths on arbitrary simulator tapes

The two potentially delayed private phases have fixed public widths.
These statements concern the actual transitions, including a read
from the private preview buffer. They do not assume successful
translation, a good challenge, or even a reachable private state. -/

theorem residualSlots (king : Fin d.n) (z : State γ d t s) (p : Payload γ)
    (atTick : z.1.status = .ready .residual) :
    ∃ calls, ((live c king).step z (.advance p)).2 = .zero calls ∧
      calls.length = Adapter.blocks t c.code.length d := by
  rcases z with ⟨b,u|u⟩ <;> change b.status = .ready .residual at atTick
  · refine ⟨_,?_,residualWidth c b.r (c.simulatedView u.2)⟩
    change ((call c king b (.advance p)).runState c.idealStep u).2.2 = _
    rw [call,atTick]
    rfl
  · refine ⟨_,?_,residualWidth c b.r (c.simulatedView u.2)⟩
    change ((call c king b (.advance p)).runState (step c) u).2.2 = _
    rw [call,atTick]
    rfl

theorem releaseSlots (king : Fin d.n) (z : State γ d t s) (p : Payload γ)
    (atTick : z.1.status = .ready .release) :
    let y := (live c king).step z (.advance p)
    let len := (c.code.filter Signals.Instruction.publish).length
    ∃ xs packets, xs.length = len ∧
      (y.1.1,y.2) =
        ({z.1 with status := .ready (.reconstruct z.1.r xs), inbox := z.1.inbox ++ [packets]},
          Notice.privateMail (select z.1.r packets)) ∧
      ∀ i : Fin d.n, (packets i).length = len*d.n := by
  have width (b : Book γ d t s) (v : View γ d s) :
      ∀ i, (receive c b.r (Adapter.published c.code (slotArray c v.2.released))
        {p with terminal := fun _ _ _ => 0} i).length =
        (c.code.filter Signals.Instruction.publish).length*d.n := by
    intro i
    rw [receiveLength,releaseWidth]
  rcases z with ⟨b,u|u⟩ <;> change b.status = .ready .release at atTick
  · refine ⟨_,_,releaseWidth c (c.simulatedView u.2),?_,width b (c.simulatedView u.2)⟩
    change ((call c king b (.advance p)).runState c.idealStep u).2 = _
    rw [call,atTick]
    rfl
  · refine ⟨_,_,releaseWidth c (c.simulatedView u.2),?_,width b (c.simulatedView u.2)⟩
    change ((call c king b (.advance p)).runState (step c) u).2 = _
    rw [call,atTick]
    rfl

end CRTActive.Hybrid.Wire.Cache
