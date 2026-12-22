module
public import Adaptive.Scale
public import Adaptive.Cache
public import Adaptive.Residues

/-!
# Adaptive UC in the synchronous three-service hybrid

The ideal side uses the fixed release tick, even on an exceptional
tape. Registration and startup are separate. Independent tapes are
allocated in order of actual starts. The result quantifies over
all outside choices and all final tests.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Source
open Network Population CRTActive.Composition
attribute [local instance] Description.finite Description.dec
variable {m k lam : ℕ} {W : Type}

def services (menu : Fin k → Description lam) (m : ℕ) : Bank m (Fin k × Circuit.Wires)
    (Σ j, (menu j).command) (Option (Σ j, (menu j).result))
    (fun _ => ∀ j, (menu j).paddedTape)
    (fun _ => Σ j, (menu j).state)
    (fun _ => Σ j, Spare lam (menu j).s ×
      Cache.State (menu j).γ (menu j).d (menu j).t (menu j).s) where
  real _ := activate fun j =>
    extend (allCoins (menu j).spec lam) (real (menu j).spec (menu j).king)
  ideal _ := activate fun j =>
    extend (allCoins (menu j).spec lam) (Cache.live (menu j).spec (menu j).king)

theorem fixedUC (menu : Fin k → Description lam)
    (ρ : Lottery) (driver : ρ.Sample → Environment menu m W)
    (test : W → Prop) [DecidablePred test] :
    |@Bank.probability _ _ _ _ _ _ _ _ (services menu m) (fun _ => inferInstance)
        ρ driver (fun _ => .real) test _ -
      @Bank.probability _ _ _ _ _ _ _ _ (services menu m) (fun _ => inferInstance)
        ρ driver (fun _ => .ideal) test _| ≤ (m:ℝ) * (1 / (2:ℝ)^lam) := by
  exact @Bank.composition _ _ _ _ lam _ _ _ _ (services menu m)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => Network.choose (fun j => extendSecure (allCoins (menu j).spec lam)
      (Cache.fixedTime (menu j).spec (menu j).king (menu j).budget)))
    ρ driver test _

variable (menu : Fin k → Program lam) (names : Names (descriptions menu) m)
  (ρ : Lottery) (env : ρ.Sample →
      Outside (descriptions menu) m (Answer (descriptions menu)) W)

def probability (limit : ℕ) (side : Side) (test : W → Prop) [DecidablePred test] :=
  @Bank.probability _ _ _ _ _ _ _ _ (services (descriptions menu) limit)
    (fun _ => inferInstance) ρ (fun u => Allocation.route (environment names (env u))
       Allocation.empty) (fun _ => side) test _

/-- The distinguishing advantage is at most the number of starts
allowed times the per-session error, regardless of the number of
descriptions, registrations, adaptive disclosures and interleavings. -/
theorem statisticalUC (limit : ℕ) (test : W → Prop) [DecidablePred test] :
    |probability menu names ρ env limit .real test -
     probability menu names ρ env limit .ideal test| ≤
      (limit:ℝ) * (1 / (2:ℝ)^lam) :=
  fixedUC (m := limit) (descriptions menu) ρ
    (fun u => Allocation.route (environment names (env u)) Allocation.empty) test

end CRTActive.Hybrid.Wire.Source
