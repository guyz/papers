module

public import Adaptive.Masks

/-!
# Translating a gate at a fixed prefix

Each stage is determined by the messages already sent. The king's replies
can be arbitrary integers. Before the preliminary checks pass there is no
need for the two reductions d and e to represent the expected values.
-/
@[expose] public section
namespace CRTActive.Gates
open Finset Masks
noncomputable section

inductive Stage where
  | unused
  | reduced
  | challenged (α : ℤ)
  | checked (α d e : ℤ)

@[ext] structure Factors where
  x : ℤ
  y : ℤ

/-- Two mask pairs and the factors of the auxiliary multiplication. -/
@[ext] structure Tape where
  u : ℤ
  v : ℤ
  a : ℤ
  b : ℤ
  uAux : ℤ
  vAux : ℤ

instance : Add Tape where
  add t r := ⟨t.u+r.u, t.v+r.v, t.a+r.a, t.b+r.b, t.uAux+r.uAux, t.vAux+r.vAux⟩
instance : Neg Tape where
  neg t := ⟨-t.u,-t.v,-t.a,-t.b,-t.uAux,-t.vAux⟩

def product (x : Factors) := x.x * x.y
def output (reply : ℤ) (t : Tape) := reply - t.u
def auxOutput (reply : ℤ) (t : Tape) := reply - t.uAux
def regularMove (p D : ℤ) (old new : Factors) :=
  signedLift p D (product new - product old)

def mainMessage (x : Factors) (t : Tape) := product x + t.v
def auxMessage (t : Tape) := t.a * t.b + t.vAux
def sx (α : ℤ) (x : Factors) (t : Tape) := α * x.x - t.a
def sy (x : Factors) (t : Tape) := x.y - t.b
def verification (α d e reply auxReply : ℤ) (t : Tape) :=
  check d e t.a t.b (auxOutput auxReply t) (output reply t) α

def moveZ (s : Stage) (dz : ℤ) := match s with
  | .unused => 0
  | _ => dz

def moveProduct (s : Stage) (old new : Factors) := match s with
  | .unused => 0
  | _ => product new - product old

def moveA (s : Stage) (old new : Factors) := match s with
  | .challenged α | .checked α _ _ => α * (new.x - old.x)
  | _ => 0

def moveB (s : Stage) (old new : Factors) := match s with
  | .challenged _ | .checked _ _ _ => new.y - old.y
  | _ => 0

def moveAux (s : Stage) (old new : Factors) (t : Tape) :=
  (t.a + moveA s old new) * (t.b + moveB s old new) - t.a * t.b

def moveC (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ) (t : Tape) := match s with
  | .checked α d e => α * dz - d * moveB s old new - e * moveA s old new
  | .challenged _ => signedLift p D (moveAux s old new t)
  | _ => 0

def requested (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ) (t : Tape) : Tape :=
  ⟨-moveZ s dz, -moveProduct s old new, moveA s old new, moveB s old new,
    -moveC p D s old new dz t, -moveAux s old new t⟩

def translate (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ) (t : Tape) : Tape :=
  t + requested p D s old new dz t

section Local
variable {p D : ℤ} {s : Stage} {old new : Factors} {dz : ℤ} {t : Tape}

theorem regularReverse (hp : 0 < p) (odd : p % 2 = 1) (D : ℤ) (old new : Factors) :
    regularMove p D new old = -regularMove p D old new := by
  rw [regularMove, regularMove, ← liftNeg hp odd, neg_sub]

theorem backA (s : Stage) (old new : Factors) :
    moveA s new old = -moveA s old new := by
  cases s <;> simp [moveA, ← mul_neg]

theorem backB (s : Stage) (old new : Factors) :
    moveB s new old = -moveB s old new := by
  cases s <;> simp [moveB]

theorem backAux (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ) (t : Tape) :
    moveAux s new old (translate p D s old new dz t) = -moveAux s old new t := by
  unfold moveAux
  rw [backA, backB]
  change (t.a + moveA s old new + _) * (t.b + moveB s old new + _) -
    (t.a + moveA s old new) * (t.b + moveB s old new) = _
  ring

theorem backC (hp : 0 < p) (odd : p % 2 = 1) (D : ℤ) (s : Stage) (old new : Factors)
    (dz : ℤ) (t : Tape) :
    moveC p D s new old (-dz) (translate p D s old new dz t) = -moveC p D s old new dz t := by
  cases s with
  | unused | reduced => simp [moveC]
  | challenged α => simp only [moveC,backAux,liftNeg hp odd]
  | checked α d e => simp only [moveC,moveA,moveB]; ring

theorem backRequest (hp : 0 < p) (odd : p % 2 = 1) (D : ℤ) (s : Stage) (old new : Factors)
    (dz : ℤ) (t : Tape) :
    requested p D s new old (-dz) (translate p D s old new dz t) =
      -requested p D s old new dz t := by
  have vz : moveZ s (-dz) = -moveZ s dz := by cases s <;> simp [moveZ]
  have vp : moveProduct s new old = -moveProduct s old new := by
    cases s <;> simp [moveProduct]
  unfold requested
  rw [vz, vp, backA, backB, backAux, backC hp odd]
  rfl

theorem replay (hp : 0 < p) (odd : p % 2 = 1) (D : ℤ) (s : Stage) (old new : Factors)
    (dz : ℤ) (t : Tape) :
    translate p D s new old (-dz) (translate p D s old new dz t) = t := by
  change _ + requested _ _ _ _ _ _ _ = _
  rw [backRequest hp odd]
  generalize h : requested p D s old new dz t = r
  unfold translate
  rw [h]
  ext <;> exact add_neg_cancel_right _ _

theorem unusedExact (p D : ℤ) (old new : Factors) (dz : ℤ) (t : Tape) :
    translate p D .unused old new dz t = t := by
  have h : requested p D .unused old new dz t = ⟨0,0,0,0,0,0⟩ := by
    simp [requested, moveZ, moveProduct, moveA, moveB, moveAux, moveC]
  unfold translate
  rw [h]
  ext <;> exact add_zero _

theorem mainVisible (p D : ℤ) (old new : Factors) (dz : ℤ) (t : Tape)
    (active : s ≠ .unused) :
    mainMessage new (translate p D s old new dz t) = mainMessage old t := by
  change product new + (t.v + -moveProduct s old new) = product old + t.v
  cases s <;> first | contradiction | (unfold moveProduct; ring)

theorem auxVisible (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ) (t : Tape) :
    auxMessage (translate p D s old new dz t) = auxMessage t := by
  change (t.a + moveA s old new) * (t.b + moveB s old new) + (t.vAux + -moveAux s old new t)
    = t.a * t.b + t.vAux
  unfold moveAux
  ring

theorem outputExact (p D : ℤ) (old new : Factors) (dz : ℤ) (t : Tape)
    (active : s ≠ .unused) (reply : ℤ) :
    output reply (translate p D s old new dz t) = output reply t + dz := by
  change reply - (t.u + -moveZ s dz) = reply - t.u + dz
  cases s <;> first | contradiction | (unfold moveZ; ring)

theorem auxOutputExact (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ)
    (t : Tape) (auxReply : ℤ) :
    auxOutput auxReply (translate p D s old new dz t) =
      auxOutput auxReply t + moveC p D s old new dz t := by
  change auxReply - (t.uAux + -moveC p D s old new dz t) = auxReply - t.uAux + _
  ring

def Stage.hasChallenge (s : Stage) (α : ℤ) : Prop :=
  s = .challenged α ∨ ∃ d e, s = .checked α d e

theorem preliminaryVisible (p D : ℤ) (old new : Factors) (dz : ℤ) (t : Tape)
    {α : ℤ} (h : s.hasChallenge α) :
    sx α new (translate p D s old new dz t) = sx α old t ∧
      sy new (translate p D s old new dz t) = sy old t := by
  change α * new.x - (t.a + moveA s old new) = α * old.x - t.a ∧
    new.y - (t.b + moveB s old new) = old.y - t.b
  rcases h with rfl | ⟨_,_,rfl⟩ <;> constructor <;> simp only [moveA,moveB] <;> ring

theorem verificationVisible (p D : ℤ) (old new : Factors) (dz : ℤ) (t : Tape)
    (α d e reply auxReply : ℤ) :
    verification α d e reply auxReply (translate p D (.checked α d e) old new dz t) =
    verification α d e reply auxReply t := by
  unfold verification
  rw [outputExact _ _ _ _ _ _ (by simp), auxOutputExact]
  exact preserve d e t.a t.b (auxOutput auxReply t) (output reply t) α
    (new.x-old.x) (new.y-old.y) dz


end Local
end
end CRTActive.Gates
