module
public import Adaptive.ParametersUC
public import Adaptive.RelayNetwork

/-!
# Agreement when all security parameters coincide

The registry uses a type independent of the exponent. Here we verify
that on a common menu the correspondence preserves every external
action, including notification of the global set and post-decision reads.
This gives the expected-start bound for the original experiment.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Source.Varying
open Network Population CRTActive.Composition

variable {k n l m : ℕ} {W : Type} (a : Fin k → Program l)
  (names : Names (descriptions a) n)

abbrev rosterIndex := entries (level := fun _ => l) a

def relabel : Event (descriptions a) n → Event (rosterIndex a) n
| .enroll i j => .enroll i j
| .supply i j p x => .supply i j p x
| .ready i p => .ready i p
| .start i => .start i
| .act i j q => .act i j q
| .disclose p => .disclose p

theorem initial_eq {V : Type} (i : Fin n) (j : Fin k)
    (as : List (Fin (a j).n))
    (rest : Procedure n k (Command (descriptions a)) (Answer (descriptions a)) V) :
    Population.initial (menu := rosterIndex a) (ports (level := fun _ => l) a) i j as rest =
    Population.initial (wirePorts (descriptions a)) i j as rest := by
  induction as with
  | nil => rfl
  | cons u us ih =>
    exact congrArg (fun t => Scheduler.send i ((wirePorts (descriptions a)).notify j u)
      (fun _ => t)) ih

theorem event_eq (g : Registry n k) (e : Event (descriptions a) n) :
    Population.perform (menu := rosterIndex a) (A := Answer (descriptions a))
        names (ports (level := fun _ => l) a) g (relabel a e) =
      Population.perform (A := Answer (descriptions a)) names (wirePorts (descriptions a)) g e := by
  cases e with
  | start i =>
    erw [relabel,Population.perform,Population.perform]
    split
    · rfl
    · cases h : g.choice i with
      | none => rfl
      | some j =>
        apply congrArg (Scheduler.start _ _)
        funext ok
        cases ok with
        | false => rfl
        | true => exact initial_eq a i j _ _
  | _ => rfl

def translate : Outside (descriptions a) n (Answer (descriptions a)) W →
    Outside (rosterIndex a) n (Answer (descriptions a)) W
| .stop w => .stop w
| .ask e next => .ask (relabel a e) (fun z => translate (next z))

theorem plan_eq (d : Outside (descriptions a) n (Answer (descriptions a)) W)
    (g : Registry n k) :
    compile (menu := rosterIndex a) names (ports (level := fun _ => l) a)
        (translate a d) g =
      compile names (wirePorts (descriptions a)) d g := by
  induction d generalizing g with
  | stop => rfl
  | ask e next ih =>
    erw [translate,compile,event_eq,compile]
    exact congrArg (fun f => chain f _) (funext fun z => ih z.2 z.1)

variable (ρ : Lottery)
  (driver : ρ.Sample → Outside (descriptions a) n (Answer (descriptions a)) W)

theorem dispatch_eq (m : ℕ) (u : ρ.Sample) :
    dispatch (level := fun _ => l) a names ρ (fun r => translate a (driver r)) m u =
      Allocation.route (environment names (driver u)) Allocation.empty := by
  unfold dispatch schedule
  erw [plan_eq,commonRoute]
  rfl

theorem probability_eq (m : ℕ) (side : Side) (test : W → Prop) [DecidablePred test] :
    probability (level := fun _ => l) a names ρ (fun r => translate a (driver r)) m side test =
    Source.probability a names ρ driver m side test := by
  unfold probability Source.probability
  erw [funext (dispatch_eq a names ρ driver m)]
  rfl

/-- Each summand is zero on branches where its start is never accepted. -/
theorem realizedStarts (m : ℕ) (test : W → Prop) [DecidablePred test] :
    |Source.probability a names ρ driver m .real test -
      Source.probability a names ρ driver m .ideal test| ≤
    ∑ i, expected (level := fun _ => l) a names ρ (fun r => translate a (driver r)) m i := by
  rw [← probability_eq,← probability_eq]
  exact statisticalUC _ _ _ _ m test

end CRTActive.Hybrid.Wire.Source.Varying
