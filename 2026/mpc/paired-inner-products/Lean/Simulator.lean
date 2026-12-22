import Adaptive

/-! A finite online simulator. Only the new exposure set is used to complete
    the ideal data at a step. No computational bound is imposed on sampling. -/
noncomputable section
namespace VariablePacking.Adaptive
open Classical Finset

variable {E V T R J Ω X : Type}

namespace Game
variable (g : Game E V T R J Ω X)

def Private (allowed : Set E → X → X → Prop) : Prop :=
  ∀ s x y, allowed s x y → ∃ π : Equiv.Perm Ω, ∀ w, g.Agree x w y (π w) s

def Local (p : X → Ω → Prop) (s : Set E) : Prop :=
  ∀ x w y z, g.Agree x w y z s → (p x w ↔ p y z)

theorem Agree.restrict {g : Game E V T R J Ω X} {x y : X} {w z : Ω} {s u : Set E}
    (h : g.Agree x w y z u) (le : s ⊆ u) : g.Agree x w y z s :=
  ⟨fun e he => h.1 e (le he), fun a ha => h.2 a (ha.trans le)⟩

variable [Fintype Ω]

def mass (x : X) (p : X → Ω → Prop) : ℚ :=
  ∑ w : Ω, if p x w then 1 else 0

theorem mass_eq {allowed : Set E → X → X → Prop}
    (priv : g.Private allowed) {s : Set E} {x y : X} (ok : allowed s x y)
    {p : X → Ω → Prop} (hp : g.Local p s) : mass x p = mass y p := by
  obtain ⟨π,hπ⟩ := priv s x y ok
  unfold mass
  exact Fintype.sum_equiv π _ _ fun w => by simp only [hp x w y _ (hπ w)]

def extend {U : Type} (p : X → Ω → Prop) (obs : X → Ω → U) (v : U) (x : X) (w : Ω) :=
  p x w ∧ obs x w = v

theorem split_mass {U : Type} [Fintype U] (x : X) (p : X → Ω → Prop)
    (obs : X → Ω → U) (event : U → X → Ω → Prop) :
    (∑ v, mass x (fun y w => extend p obs v y w ∧ event v y w)) =
      mass x (fun y w => p y w ∧ event (obs y w) y w) := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single (obs x w)]
  · simp [extend]
  · intro v _ hv
    simp [extend, Ne.symm hv]
  · simp

theorem empty_event (x : X) (p : X → Ω → Prop) (event : X → Ω → Prop)
    (zero : mass x p = 0) :
    mass x (fun y w => p y w ∧ event y w) = 0 := by
  have he : ∀ w, ¬ p x w := by
    intro w hw
    have hw' := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (univ : Finset Ω)) =>
        show (0 : ℚ) ≤ if p x i then 1 else 0 by split <;> norm_num)).mp zero w (mem_univ w)
    simp [hw] at hw'
  simp [mass,he]

variable [Fintype V] [Fintype R]

/-- At an exposure, first obtain the ideal data of the newly exposed endpoint.
    Resample a tape conditional on past observations using any completion. -/
def simulate (finish : Set E → X) : Test E V T R J → Set E → (X → Ω → Prop) → ℚ
  | .done b, _, _ => if b then 1 else 0
  | .see e f, s, p =>
    let u := insert e s
    let obs := fun y z => g.view y z e
    (∑ v, mass (finish u) (extend p obs v) * simulate finish (f v) u (extend p obs v)) /
      mass (finish u) p
  | .ask t k f, s, p =>
    let obs := fun y z => g.reply false y z s t k
    (∑ v, mass (finish s) (extend p obs v) * simulate finish (f v) s (extend p obs v)) /
      mass (finish s) p

theorem exact_simulation {allowed : Set E → X → X → Prop}
    (priv : g.Private allowed) (x : X) (finish : Set E → X)
    (ok : ∀ u, allowed u x (finish u))
    (a : Test E V T R J) (s : Set E) (p : X → Ω → Prop) (hp : g.Local p s) :
    mass x p * g.simulate finish a s p =
      mass x (fun y z => p y z ∧ g.run false y z a s = true) := by
  induction a generalizing s p with
  | done b =>
    cases b <;> simp [simulate,run,mass]
  | see e f ih =>
    by_cases hz : mass x p = 0
    · rw [empty_event x p _ hz, hz, zero_mul]
    let u := insert e s
    let obs := fun y z => g.view y z e
    have hlu : g.Local p u := fun y w y' z h => hp y w y' z (h.restrict (Set.subset_insert _ _))
    have hl (v : V) : g.Local (extend p obs v) u := by
      intro y w y' z h
      simp only [extend,obs,hlu _ _ _ _ h,h.1 e (Set.mem_insert _ _)]
    rw [simulate]
    rw [← g.mass_eq priv (ok u) hlu, mul_div_cancel₀ _ hz]
    refine Eq.trans ?_ (split_mass x p obs (fun v y z => g.run false y z (f v) u = true))
    apply sum_congr rfl
    intro v _
    exact (congrArg (fun c => c * g.simulate finish (f v) u (extend p obs v))
      (g.mass_eq priv (ok u) (hl v)).symm).trans (ih v u _ (hl v))
  | ask t k f ih =>
    by_cases hz : mass x p = 0
    · rw [empty_event x p _ hz, hz, zero_mul]
    let obs := fun y z => g.reply false y z s t k
    have hl (v : R) : g.Local (extend p obs v) s := by
      intro y w y' z h
      simp only [extend,obs,hp _ _ _ _ h,h.2 s (Set.Subset.refl _) t k]
    rw [simulate]
    rw [← g.mass_eq priv (ok s) hp, mul_div_cancel₀ _ hz]
    refine Eq.trans ?_ (split_mass x p obs (fun v y z => g.run false y z (f v) s = true))
    apply sum_congr rfl
    intro v _
    exact (congrArg (fun c => c * g.simulate finish (f v) s (extend p obs v))
      (g.mass_eq priv (ok s) (hl v)).symm).trans (ih v s _ (hl v))

theorem simulator_bound [Fintype J] {allowed : Set E → X → X → Prop}
    {change : X → Set E → T → (J → B) → Ω → Ω}
    (ed : g.Edits change) (priv : g.Private allowed)
    (x : X) (finish : Set E → X) (ok : ∀ u, allowed u x (finish u))
    (a : Test E V T R J) (q : ℕ) (b : Budget a q) :
    |mass x (fun y w => g.run true y w a ∅ = true) -
      Fintype.card Ω * g.simulate finish a ∅ (fun _ _ => True)| * (2 : ℚ) ^ Fintype.card J ≤
        q * (Fintype.card Ω : ℚ) := by
  have h0 := g.exact_simulation priv x finish ok a ∅ (fun _ _ => True)
    (fun _ _ _ _ _ => Iff.rfl)
  have ht : mass x (fun _ (_ : Ω) => True) = (Fintype.card Ω : ℚ) := by simp [mass]
  rw [← ht,h0]
  simp only [true_and,mass,← sum_sub_distrib]
  let diff (w : Ω) := g.run true x w a ∅ ≠ g.run false x w a ∅
  have hc : (∑ w, if diff w then (1 : ℚ) else 0) = (Nat.card {w // diff w} : ℚ) := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  refine (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (c := ∑ w, if diff w then (1 : ℚ) else 0) ?_)
    (by positivity : (0 : ℚ) ≤ 2 ^ Fintype.card J)).trans ?_
  · exact sum_le_sum (fun w _ => by
      unfold diff
      rcases Bool.eq_false_or_eq_true (g.run true x w a ∅) with h₁|h₁ <;>
        rcases Bool.eq_false_or_eq_true (g.run false x w a ∅) with h₂|h₂ <;> norm_num [h₁,h₂])
  · simp only [hc,ite_true, sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast g.adaptive_bound ed x a q b

end Game
end VariablePacking.Adaptive
#print axioms VariablePacking.Adaptive.Game.mass_eq
#print axioms VariablePacking.Adaptive.Game.exact_simulation
#print axioms VariablePacking.Adaptive.Game.simulator_bound
