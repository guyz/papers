module
public import Adaptive.Padding

/-!
# Public parameters chosen at activation

Allocate a product of independent tapes for the possible descriptions
of one fresh session. Only the selected coordinate is ever read. Thus
the number of descriptions need not enter the hybrid error. The menu
may be any finite family of circuits, owners, thresholds and widths.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open Replay Finset
variable {X W V Y : Type} {lam m k : ℕ} {Ω Q A S T : Fin k → Type}

theorem multiplied [Fintype V] [Fintype Y] {I : Type} [Fintype I]
    (e : V ≃ Y × I) {f h : Y → W} (good : System.TV lam f h) :
    System.TV lam (fun v => f (e v).1) (fun v => h (e v).1) := by
  intro test inst
  have many (g : Y → W) :
      (univ.filter fun v => test (g (e v).1)).card =
      (univ.filter fun y => test (g y)).card * Fintype.card I := by
    rw [← card_univ,← card_product]
    apply card_bij' (fun v _ => e v) (fun q _ => e.symm q)
    · intro v hv
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,mem_univ _⟩
    · intro q hq
      rw [mem_filter,e.apply_symm_apply]
      exact ⟨mem_univ _,(mem_filter.mp (mem_product.mp hq).1).2⟩
    · exact fun v _ => e.symm_apply_apply v
    · exact fun q _ => e.apply_symm_apply q
  dsimp only
  rw [many,many,Fintype.card_congr e,Fintype.card_prod,
    ← Nat.sub_mul,← Nat.sub_mul,← Nat.add_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (good test)

def activate (g : ∀ i, Machine X (Ω i) (Q i) (A i) (S i)) :
    Machine (Fin k × X) (∀ i, Ω i) (Sigma Q) (Option (Sigma A)) (Sigma S) where
  start x w := ⟨x.1,(g x.1).start x.2 (w x.1)⟩
  step v q :=
    let z := (Family.tagged v.1 (g v.1)).step v.2 q
    (⟨v.1,z.1⟩,z.2)

theorem selected (g : ∀ i, Machine X (Ω i) (Q i) (A i) (S i))
    (i : Fin k) (d : Driver (Sigma Q) (Option (Sigma A)) W) (v : S i) :
    d.run (activate g).step ⟨i,v⟩ = d.run (Family.tagged i (g i)).step v := by
  induction d generalizing v with
  | stop => rfl
  | ask q f ih => exact ih _ _

theorem selectedRun (g : ∀ i, Machine X (Ω i) (Q i) (A i) (S i))
    (x : Fin k × X) (d : Driver (Sigma Q) (Option (Sigma A)) W) :
    (activate g).execute x d =
      fun w => (Family.tagged x.1 (g x.1)).execute x.2 d (w x.1) :=
  funext fun w => selected g _ d ((g x.1).start x.2 (w x.1))

theorem choose [∀ i, Fintype (Ω i)]
    {r : ∀ i, Machine X (Ω i) (Q i) (A i) (S i)}
    {u : ∀ i, Machine X (Ω i) (Q i) (A i) (T i)}
    (good : ∀ i, Local lam W (r i) (u i)) : Local lam W (activate r) (activate u) := by
  intro x d
  rw [selectedRun,selectedRun]
  exact multiplied (Equiv.piSplitAt x.1 Ω) (Family.taggedLocal x.1 (good x.1) x.2 d)

end CRTActive.Network

namespace CRTActive.Hybrid.Wire
open Network Protocol CRTActive.Composition
variable {m k lam : ℕ} {W : Type}

structure Description (lam : ℕ) where
  γ : Type
  [finite : Fintype γ]
  [dec : DecidableEq γ]
  d : Sizes Empty
  t : ℕ
  s : ℕ
  N : ℕ
  spec : Spec γ d t s
  budget : spec.Budget lam N
  king : Fin d.n
  gaps : ∀ h ⊆ Finset.range d.n, d.n-t ≤ h.card →
    (d.R : ℤ)*Concrete.level d^128 < (Checks.modulus spec.pub.q h : ℤ)

attribute [local instance] Description.finite Description.dec

namespace Description
variable (j : Description lam)
abbrev tape := Coins j.γ j.d j.s
abbrev command := Action j.γ j.d
abbrev result := Notice j.spec × Option (Blocks lam j.s)
abbrev paddedTape := Spare lam j.s × j.tape
abbrev state := Spare lam j.s × Book j.γ j.d j.t j.s × Spec.RealState j.γ j.d j.t j.s
abbrev simulated := Spare lam j.s × Book j.γ j.d j.t j.s × Spec.Joint j.γ j.d j.t j.s

theorem frozenGap (r : Roster j.d) (hr : r.card ≤ j.t) :
    Adapter.Gap j.spec (snapshot r) := by
  apply j.gaps _ (snapshot r).subset
  rw [snapshot,Finset.card_sdiff_of_subset (Concrete.roster_sub r),Finset.card_range,
    Concrete.roster_card]
  omega

end Description

variable (menu : Fin k → Description lam)

def worlds (m : ℕ) : Bank m (Fin k × Circuit.Wires)
    (Σ j, (menu j).command) (Option (Σ j, (menu j).result))
    (fun _ => ∀ j, (menu j).paddedTape)
    (fun _ => Σ j, (menu j).state)
    (fun _ => Σ j, (menu j).simulated) where
  real _ := activate fun j => extend (allCoins (menu j).spec lam) (real (menu j).spec (menu j).king)
  ideal _ := activate fun j => extend (allCoins (menu j).spec lam) (ideal (menu j).spec (menu j).king)

abbrev Environment (m : ℕ) (W : Type) :=
  Scheduler m (Fin k × Circuit.Wires)
    (Σ j, (menu j).command) (Option (Σ j, (menu j).result)) W

/-- The error counts possible session activations, independent of how
many circuit descriptions are available to the environment. No message
record, isolation equation or statistical hypothesis is an input. -/
theorem adaptiveUC (ρ : Lottery) (env : ρ.Sample → Environment menu m W)
    (test : W → Prop) [DecidablePred test] :
    |@Bank.probability _ _ _ _ _ _ _ _ (worlds menu m) (fun _ => inferInstance) ρ env (fun _ => .real) test _ -
      @Bank.probability _ _ _ _ _ _ _ _ (worlds menu m) (fun _ => inferInstance) ρ env (fun _ => .ideal) test _| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) := by
  exact @Bank.composition _ _ _ _ lam _ _ _ _ (worlds menu m)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => Network.choose (fun j => extendSecure (allCoins (menu j).spec lam)
      (adaptive (menu j).spec (menu j).king (menu j).budget)))
    ρ env test _

end CRTActive.Hybrid.Wire
