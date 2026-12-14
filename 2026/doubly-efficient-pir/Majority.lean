import Std
/-!
The one-bit block of Lemma 2.2 as an actual response to masks.
The incoming bit u and masked bit v replace the constant 1 and X in
the affine decomposition f = f(0) + X(f(0)+f(1)). The coefficient
function below reads only evaluations on Boolean inputs.
-/
namespace Majority

abbrev Fn := List Bool → Bool
abbrev Sites := List (Bool × Bool) -- omitted?, pad

def liftBit (u v : Bool) (f : Fn) : Fn :=
  fun x => (u && f (false :: x)) ^^ (v && (f (false :: x) ^^ f (true :: x)))

def response : List (Bool × Bool) → Fn → Bool
  | [], f => f []
  | (u,v)::l, f => response l (liftBit u v f)

def mask (g : Bool) (site : Bool × Bool) (u : Bool) := (u, site.2 ^^ (u && g))

def coefficient : Sites → Fn → Bool
  | [], F => F []
  | s::l, F =>
      if s.1 then coefficient l (fun t => F (false::t))
      else coefficient l (fun t => F (false::t)) ^^ coefficient l (fun t => F (true::t))

def inputs (g : Bool) : Sites → List Bool → List (Bool × Bool)
  | s::l, u::t => mask g s u :: inputs g l t
  | _, _ => []

def coeff (g : Bool) (l : Sites) (f : Fn) :=
  coefficient l fun t => response (inputs g l t) f

theorem sumLift (u v : Bool) (f h : Fn) :
    liftBit u v (fun x => f x ^^ h x) = fun x => liftBit u v f x ^^ liftBit u v h x := by
  funext x
  simp only [liftBit]
  cases u <;> cases v <;> cases f (false::x) <;> cases h (false::x) <;>
    cases f (true::x) <;> cases h (true::x) <;> rfl

theorem sumResponse (l : List (Bool × Bool)) (f h : Fn) :
    response l (fun x => f x ^^ h x) = (response l f ^^ response l h) := by
  induction l generalizing f h with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨u,v⟩ := p
    rw [response, sumLift, ih, response, response]

theorem sumCoefficient (l : Sites) (f h : Fn) :
    coefficient l (fun x => f x ^^ h x) = (coefficient l f ^^ coefficient l h) := by
  induction l generalizing f h with
  | nil => rfl
  | cons p l ih =>
    cases p with
    | mk absent b =>
      cases absent
      · simp only [coefficient, Bool.false_eq_true, ↓reduceIte]
        rw [ih (fun t => f (false::t)) (fun t => h (false::t)),
            ih (fun t => f (true::t)) (fun t => h (true::t))]
        simp only [Bool.xor_assoc]
        rw [Bool.xor_left_comm (coefficient l (fun t => h (false::t)))]
      · exact ih (fun t => f (false::t)) (fun t => h (false::t))

theorem sumCoeff (g : Bool) (l : Sites) (f h : Fn) :
    coeff g l (fun x => f x ^^ h x) = (coeff g l f ^^ coeff g l h) := by
  unfold coeff
  simp only [sumResponse]
  exact sumCoefficient _ _ _

theorem zeroCoeff (g : Bool) (l : Sites) : coeff g l (fun _ => false) = false := by
  have hh := sumCoeff g l (fun _ => false) (fun _ => false)
  simpa using hh

theorem included (g b : Bool) (l : Sites) (f : Fn) :
    coeff g ((false,b)::l) f = coeff g l (fun x => f (g::x)) := by
  simp only [coeff, coefficient, inputs, mask, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, response]
  change (coeff g l (liftBit false b f) ^^ coeff g l (liftBit true (b ^^ g) f)) = _
  rw [← sumCoeff]
  congr 1
  funext x
  simp only [liftBit]
  cases g <;> cases b <;> cases f (false::x) <;> cases f (true::x) <;> rfl

theorem missing (g b : Bool) (l : Sites) (f : Fn) :
    coeff g ((true,b)::l) f =
      (b && (coeff g l (fun x => f (false::x)) ^^ coeff g l (fun x => f (true::x)))) := by
  simp only [coeff, coefficient, inputs, mask, Bool.false_and, Bool.xor_false, ↓reduceIte, response]
  change coeff g l (liftBit false b f) = _
  unfold liftBit
  cases b
  · simpa using zeroCoeff g l
  · simpa [coeff] using sumCoeff g l (fun x => f (false::x)) (fun x => f (true::x))

def errors (g : Bool) (xs : List Bool) := (xs.filter (fun x => x != g)).length
def gaps (l : Sites) := (l.filter Prod.fst).length

theorem constantBall (g y : Bool) (l : Sites) (f : Fn)
    (agree : ∀ xs, xs.length = l.length → errors g xs ≤ gaps l → f xs = y) :
    coeff g l f = if gaps l = 0 then y else false := by
  induction l generalizing f with
  | nil => exact agree [] rfl (by simp [errors, gaps])
  | cons p l ih =>
    obtain ⟨absent,b⟩ := p
    cases absent
    · rw [included]
      have eq : gaps ((false,b)::l) = gaps l := by simp [gaps]
      rw [eq]
      apply ih
      intro xs len he
      apply agree _ (by simp [len])
      simpa [eq,errors] using he
    · rw [missing]
      have eq : gaps ((true,b)::l) = gaps l + 1 := by simp [gaps]
      have branch (a : Bool) :
          coeff g l (fun x => f (a::x)) = if gaps l = 0 then y else false := by
        apply ih
        intro xs len he
        apply agree _ (by simp [len])
        rw [eq]
        have h : errors g (a::xs) ≤ errors g xs + 1 := by
          simp only [errors, List.filter_cons]
          split <;> simp
        omega
      rw [branch false, branch true, eq]
      simp

def vote (k : Nat) (xs : List Bool) := decide (k ≤ (xs.filter id).length)

theorem countBoth (xs : List Bool) :
    errors true xs + (xs.filter id).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [errors] at * <;> omega

theorem accuracy (k : Nat) (g : Bool) (l : Sites) (len : l.length = 2*k-1)
    (few : gaps l < k) :
    coeff g l (vote k) = if gaps l = 0 then g else false := by
  apply constantBall
  intro xs sz he
  unfold vote
  cases g
  · have hh : errors false xs = (xs.filter id).length := by simp [errors]; rfl
    exact decide_eq_false (by omega)
  · have hh := countBoth xs
    exact decide_eq_true (by omega)

#print axioms Majority.accuracy
end Majority
