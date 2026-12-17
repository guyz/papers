module
public import Strong23.Ordinary
public import Strong23.Model

/-! The pushforward of uniform finite coins is perfectly private on every
unauthorized set, with reconstruction on every sample in the support. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical ENNReal

def flat (X : Type) [Fintype X] [Nonempty X] : PMF X :=
  PMF.ofFintype (fun _ => (card X : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp))

theorem uniformPerm {X Y : Type} [Fintype X] [Nonempty X]
    (e : Equiv.Perm X) (f g : X → Y) (h : ∀ x, f x = g (e x)) :
    (flat X).map f = (flat X).map g := by
  ext y
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  exact Fintype.sum_equiv e _ _ fun x => by rw [h x]; rfl

namespace Ordinary
variable {K P : Type} [Field K] [Fintype K] {q : Set P → Prop} (d : Ordinary P K q)

def dist : Distribution Unit K d.I :=
  fun a => (flat (d.Coins → K)).map (fun r => d.give (a (),r))

theorem privateLaw : Private (fun E => ¬q E) d.dist := by
  intro E h a b
  obtain ⟨e,he⟩ := d.privacy E h (a ()) (b ())
  unfold dist
  rw [PMF.map_comp, PMF.map_comp]
  apply uniformPerm e
  intro r
  funext p
  exact he r p.1 p.2

theorem recovery : Recovers (fun E => ¬q E) d.dist := by
  intro E h
  obtain ⟨R,hR⟩ := d.recon E (not_not.mp h)
  refine ⟨fun v _ => R v, fun a u hu => ?_⟩
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  funext i
  cases i
  exact hR _ _

theorem sample (a : Unit → K) (u : Vector K d.I) (hu : u ∈ (d.dist a).support) :
    ∃ r, d.give (a (),r) = u := by
  obtain ⟨r,_,e⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  exact ⟨r, e⟩

end Ordinary
end Strong23
