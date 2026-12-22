module
public import Adaptive.Theorem

/-!
# The fixed-time relay throughout the network

If each pair of machines gives the same answers on the same tape for
every local driver, replacing all of them at once preserves the outside
observation pointwise. The proof applies to simultaneous dispatch, so
it includes the joint disclosure used by the registry.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open CRTActive.Composition

namespace Bank
variable {m : ℕ} {X Q A W : Type} {Ω S T U V : Fin m → Type}
    (b : Bank m X Q A Ω S T) (c : Bank m X Q A Ω U V)

def paired (i : Fin m) : Option (S i ⊕ T i) → Option (U i ⊕ V i) → Prop
| none, none => True
| some u, some v => ∀ d : Driver Q A A, d.run (b.step i) u = d.run (c.step i) v
| some _, none => False
| none, some _ => False

theorem pairStep (i : Fin m) (s : Option (S i ⊕ T i)) (t : Option (U i ⊕ V i))
    (h : paired b c i s t) (q : Option Q) :
    paired b c i (b.route i s q).1 (c.route i t q).1 ∧
      (b.route i s q).2 = (c.route i t q).2 := by
  cases s with
  | none => cases t with
    | none => exact ⟨trivial,rfl⟩
    | some => exact False.elim h
  | some u =>
    cases t with
    | none => exact False.elim h
    | some v =>
      cases q with
      | none => exact ⟨h,rfl⟩
      | some q =>
        rw [paired] at h
        exact ⟨fun d => h (.ask q fun _ => d),congrArg some
          (show (b.step i u q).2 = (c.step i v q).2 from h (.ask q .stop))⟩

def Equivalent (mode : Fin m → Side) : Prop :=
  ∀ i x w (d : Driver Q A A),
    (b.cell i (mode i)).execute x d w = (c.cell i (mode i)).execute x d w

theorem equalRun (mode : Fin m → Side) (same : Equivalent b c mode)
    (w : Tapes Ω) (d : Scheduler m X Q A W) (s : Store S T) (t : Store U V)
    (h : ∀ i, paired b c i (s i) (t i)) :
    b.run mode w d s = c.run mode w d t := by
  induction d generalizing s t with
  | stop => rfl
  | start i x next ih =>
    have hi := h i
    rw [run,run]
    cases a : s i <;> cases e : t i <;> rw [a,e,paired] at hi
    · apply ih true
      intro j
      by_cases he : j = i
      · subst j
        rw [Function.update_self,Function.update_self,paired]
        exact same i x (w i)
      · rw [Function.update_of_ne he,Function.update_of_ne he]
        exact h j
    · contradiction
    · contradiction
    · exact ih false _ _ h
  | dispatch q next ih =>
    have rel (i : Fin m) := pairStep b c i _ _ (h i) (q i)
    have answers : (b.tick s q).2 = (c.tick t q).2 := funext fun i => (rel i).2
    simp only [run,answers]
    exact ih _ _ _ (fun i => (rel i).1)

theorem equalExecute (mode : Fin m → Side) (same : Equivalent b c mode)
    (d : Scheduler m X Q A W) (w : Tapes Ω) :
    b.execute mode d w = c.execute mode d w :=
  equalRun b c mode same w d _ _ (fun _ => trivial)
end Bank

theorem extraExecution {X I Ω Q A B S W : Type} (showTo : I → A → B) (g : Machine X Ω Q A S)
    (x : X) (d : Driver Q B W) (w : I × Ω) :
    (extend showTo g).execute x d w = g.execute x (fixExtra showTo w.1 d) w.2 :=
  runExtra showTo g w.1 d (g.start x w.2)
end CRTActive.Network

namespace CRTActive.Hybrid.Wire.Source
open Network Population CRTActive.Composition
attribute [local instance] Description.finite Description.dec
variable {m k n lam : ℕ} {W : Type} (menu : Fin k → Description lam)

theorem equivalentRelay (mode : Fin m → Side) :
    Bank.Equivalent (services menu m) (worlds menu m) mode := by
  intro i x w d
  cases mode i with
  | real =>
    exact ((services menu m).left i d _).trans ((worlds menu m).left i d _).symm
  | ideal =>
    refine ((services menu m).right i d _).trans
      (Eq.trans ?_ ((worlds menu m).right i d _).symm)
    change ((services menu m).ideal i).execute x d w =
      ((worlds menu m).ideal i).execute x d w
    simp only [services,worlds,selectedRun,Family.executeTagged]
    simp only [extraExecution,Cache.sameRun]

/-- Direct execution at the original identifiers includes registration,
joint corruption and the actual allocation limit. It agrees tape by tape
with the machine in the main theorem, in every hybrid. -/
theorem bufferedExecution (labels : Names menu n) (mode : Fin m → Side)
    (w : Allocation.Tapes menu m) (d : Outside menu n (Answer menu) W) :
    (services menu m).execute mode
      (Allocation.route (environment labels d) Allocation.empty) w =
    Allocation.direct mode w (environment labels d) Allocation.empty (fun _ => none) :=
  (Bank.equalExecute _ _ mode (equivalentRelay menu mode) _ w).trans
    (Allocation.execute_eq mode w (environment labels d))

end CRTActive.Hybrid.Wire.Source
