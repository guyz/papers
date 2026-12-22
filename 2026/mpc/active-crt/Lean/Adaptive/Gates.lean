module

public import Adaptive.GateDef

/-!
# Admissibility and implementation of the gate changes

The signed lift is used on ordinary gates. Once output broadcasting begins,
terminal gates may instead take the difference of two output corrections.
The dealer changes below act on all six random integers in a group.
-/
@[expose] public section
namespace CRTActive.Gates
open Finset Masks
noncomputable section

/-- The preliminary field equations constrain the sent reductions only
after the preliminary checks pass. -/
def Authenticated (p : ℤ) (s : Stage) (old : Factors) (t : Tape) : Prop :=
  match s with
  | .checked α d e => d ≡ sx α old t [ZMOD p] ∧ e ≡ sy old t [ZMOD p]
  | _ => True

structure Valid (p D : ℤ) (s : Stage) (old new : Factors) (dz : ℤ) (t : Tape) : Prop where
  dx : D ∣ new.x - old.x
  dy : D ∣ new.y - old.y
  z : D ∣ dz
  correct : dz ≡ product new - product old [ZMOD p]
  auth : Authenticated p s old t

structure Admissible (p D : ℤ) (r : Tape) : Prop where
  u : D ∣ r.u
  v : D ∣ r.v
  a : D ∣ r.a
  b : D ∣ r.b
  uAux : D ∣ r.uAux
  vAux : D ∣ r.vAux
  main : r.u ≡ r.v [ZMOD p]
  aux : r.uAux ≡ r.vAux [ZMOD p]

section One
variable {p D : ℤ} {s : Stage} {old new : Factors} {dz : ℤ} {t : Tape}

theorem regularValid (cop : IsCoprime p D)
    (dx : D ∣ new.x - old.x) (dy : D ∣ new.y - old.y)
    (auth : Authenticated p s old t) :
    Valid p D s old new (regularMove p D old new) t :=
  ⟨dx, dy, liftDvd _ _ _, liftMod cop _, auth⟩

theorem terminalValid {D' : ℤ} (cop : IsCoprime p D) (cop' : IsCoprime p D') (nested : D ∣ D')
    (dx : D ∣ new.x - old.x) (dy : D ∣ new.y - old.y)
    (auth : Authenticated p s old t) {before after : ℤ}
    (hb : before ≡ product old [ZMOD p]) (ha : after ≡ product new [ZMOD p]) (y : ℤ) :
    Valid p D s old new (terminalMove p D D' y before after) t :=
  ⟨dx, dy, terminalDvd nested _ _ _ _, (terminalMod cop cop' y before after).trans (ha.sub hb), auth⟩

theorem terminalOpening (p D D' y before after reply : ℤ) (old new : Factors) (t : Tape)
    (active : s ≠ .unused) :
    output reply (translate p D s old new (terminalMove p D D' y before after) t) +
      signedLift p D' (y-after) = output reply t + signedLift p D (y-before) := by
  rw [outputExact p D _ _ _ _ active]
  exact terminalVisible _ _ _ _ _ _ _

theorem productDvd (dx : D ∣ new.x - old.x) (dy : D ∣ new.y - old.y) :
    D ∣ product new - product old := by
  have ex := Int.modEq_iff_dvd.mpr dx
  have ey := Int.modEq_iff_dvd.mpr dy
  exact (ex.mul ey).dvd

theorem auxiliaryMod (cop : IsCoprime p D) (h : Valid p D s old new dz t) :
    moveC p D s old new dz t ≡ moveAux s old new t [ZMOD p] := by
  cases s with
  | unused | reduced => simp [moveC,moveAux,moveA,moveB]
  | challenged α => exact liftMod cop _
  | checked α d e =>
    obtain ⟨hd, he⟩ := h.auth
    have eq := compatible old.x old.y t.a t.b α (new.x-old.x) (new.y-old.y)
      (product new - product old) (by simp [product])
    refine (((h.correct.mul_left α).sub (hd.mul_right (new.y-old.y))).sub
      (he.mul_right (α * (new.x-old.x)))).trans ?_
    unfold sx sy
    rw [eq]
    exact Int.ModEq.refl _

theorem admissible (cop : IsCoprime p D) (h : Valid p D s old new dz t) :
    Admissible p D (requested p D s old new dz t) := by
  have a : D ∣ moveA s old new := by
    cases s <;> first | exact dvd_zero _ | exact dvd_mul_of_dvd_right h.dx _
  have b : D ∣ moveB s old new := by
    cases s <;> first | exact dvd_zero _ | exact h.dy
  have z : D ∣ moveZ s dz := by
    cases s <;> first | exact dvd_zero _ | exact h.z
  have v : D ∣ moveProduct s old new := by
    cases s <;> first | exact dvd_zero _ | exact productDvd h.dx h.dy
  have q : D ∣ moveAux s old new t := by
    rw [moveAux, add_mul, mul_add, add_right_comm, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right b _)
  have c : D ∣ moveC p D s old new dz t := by
    cases s with
    | unused | reduced => exact dvd_zero _
    | challenged _ => exact liftDvd _ _ _
    | checked α d e =>
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h.z α) (dvd_mul_of_dvd_right b d))
        (dvd_mul_of_dvd_right a e)
  have u : moveZ s dz ≡ moveProduct s old new [ZMOD p] := by
    cases s <;> first | exact Int.ModEq.refl _ | exact h.correct
  exact ⟨dvd_neg.mpr z, dvd_neg.mpr v, a, b, dvd_neg.mpr c, dvd_neg.mpr q, u.neg,
    (auxiliaryMod cop h).neg⟩

end One


/-- A group of dealer tapes. The pair components store u and w, while the
two single components store the contributions to the auxiliary factors. -/
@[ext] structure Dealers where
  main : PairTape
  aux : PairTape
  a : ℕ → ℤ
  b : ℕ → ℤ

/-- The six actual integers sent by dealer i. -/
def distributions (p : ℤ) (t : Dealers) (i : ℕ) : Tape :=
  ⟨t.main.1 i, sent p t.main i, t.a i, t.b i, t.aux.1 i, sent p t.aux i⟩

/-- The fixed offset can include arbitrary contributions by unselected
dealers. No congruences between its different components are required. -/
def aggregate (p : ℤ) (A : Finset ℕ) (offset : ℕ → Tape) (t : Dealers) (k : ℕ) : Tape :=
  offset k + ⟨moment A t.main.1 k, moment A (sent p t.main) k,
    moment A t.a k, moment A t.b k, moment A t.aux.1 k, moment A (sent p t.aux) k⟩

def distribute (m : ℕ) (S : Finset ℕ) (p P : ℤ) (r : ℕ → Tape) (t : Dealers) : Dealers :=
  ⟨translatePair m S p P (fun k => (r k).u) (fun k => (r k).v) t.main,
    translatePair m S p P (fun k => (r k).uAux) (fun k => (r k).vAux) t.aux,
    t.a + solve m S P (fun k => (r k).a),
    t.b + solve m S P (fun k => (r k).b)⟩

def Rows (m : ℕ) (S : Finset ℕ) (p P : ℤ) (r : ℕ → Tape) : Prop :=
  ∀ k < S.card, Admissible p (P * m.factorial) (r k)

def SameResidues (q : ℤ) (t w : Tape) : Prop :=
  t.u ≡ w.u [ZMOD q] ∧ t.v ≡ w.v [ZMOD q] ∧
  t.a ≡ w.a [ZMOD q] ∧ t.b ≡ w.b [ZMOD q] ∧
  t.uAux ≡ w.uAux [ZMOD q] ∧ t.vAux ≡ w.vAux [ZMOD q]

section Group
variable {p P : ℤ} {m : ℕ} {A S : Finset ℕ} {r : ℕ → Tape}

theorem Rows.main (h : Rows m S p P r) :
    Feasible m S p P (fun k => (r k).u) (fun k => (r k).v) :=
  ⟨fun k hk => (h k hk).u, fun k hk => (h k hk).v, fun k hk => (h k hk).main⟩

theorem Rows.aux (h : Rows m S p P r) :
    Feasible m S p P (fun k => (r k).uAux) (fun k => (r k).vAux) :=
  ⟨fun k hk => (h k hk).uAux, fun k hk => (h k hk).vAux, fun k hk => (h k hk).aux⟩

theorem Rows.a (h : Rows m S p P r) :
    multiple m S P (fun k => (r k).a) := fun k hk => (h k hk).a

theorem Rows.b (h : Rows m S p P r) :
    multiple m S P (fun k => (r k).b) := fun k hk => (h k hk).b

theorem replayDealers (cop : IsCoprime p (P * m.factorial))
    (h : Rows m S p P r) (t : Dealers) :
    distribute m S p P (-r) (distribute m S p P r t) = t :=
  Dealers.ext (replayPair cop h.main t.main) (replayPair cop h.aux t.aux)
    (replaySingle h.a t.a) (replaySingle h.b t.b)

theorem dealersInvisible {q : ℤ} (hq : q ∣ P) (cop : IsCoprime p (P * m.factorial))
    (h : Rows m S p P r) (t : Dealers) (i : ℕ) :
    SameResidues q (distributions p t i) (distributions p (distribute m S p P r t) i) :=
  ⟨(pairInvisible hq cop h.main t.main i).1, (pairInvisible hq cop h.main t.main i).2,
    singleInvisible hq _ _, singleInvisible hq _ _, pairInvisible hq cop h.aux t.aux i⟩

theorem dealersOutside (m : ℕ) (p P : ℤ) (r : ℕ → Tape) (t : Dealers)
    {i : ℕ} (hi : i ∉ S) :
    let w := distribute m S p P r t
    w.main.1 i = t.main.1 i ∧ w.main.2 i = t.main.2 i ∧
    w.aux.1 i = t.aux.1 i ∧ w.aux.2 i = t.aux.2 i ∧
    w.a i = t.a i ∧ w.b i = t.b i := by
  simp [distribute,translatePair,solveOutside hi]

theorem aggregateExact (hs : S ⊆ range (m+1)) (ha : S ⊆ A)
    (cop : IsCoprime p (P * m.factorial)) (h : Rows m S p P r)
    (offset : ℕ → Tape) (t : Dealers) (k : ℕ) (hk : k < S.card) :
    aggregate p A offset (distribute m S p P r t) k = aggregate p A offset t k + r k := by
  obtain ⟨hu,hv⟩ := pairExact hs ha cop h.main t.main k hk
  obtain ⟨hua,hva⟩ := pairExact hs ha cop h.aux t.aux k hk
  unfold aggregate distribute
  dsimp only
  rw [hu,hv,hua,hva,singleExact hs ha h.a t.a k hk,singleExact hs ha h.b t.b k hk]
  ext <;> exact (add_assoc _ _ _).symm

/-- Gate parameters at a checkpoint. An unused row gets Stage.unused. -/
structure Plan where
  stage : ℕ → Stage
  old : ℕ → Factors
  new : ℕ → Factors
  dz : ℕ → ℤ

def Plan.reverse (g : Plan) : Plan := ⟨g.stage, g.new, g.old, -g.dz⟩

def Plan.rows (g : Plan) (m : ℕ) (A S : Finset ℕ) (p P : ℤ)
    (offset : ℕ → Tape) (t : Dealers) (k : ℕ) : Tape :=
  if k < S.card then requested p (P * m.factorial) (g.stage k) (g.old k) (g.new k) (g.dz k)
    (aggregate p A offset t k) else ⟨0,0,0,0,0,0⟩

def Plan.good (g : Plan) (m : ℕ) (A S : Finset ℕ) (p P : ℤ)
    (offset : ℕ → Tape) (t : Dealers) : Prop :=
  ∀ k < S.card, Valid p (P * m.factorial) (g.stage k) (g.old k) (g.new k) (g.dz k)
    (aggregate p A offset t k)

def Plan.run (g : Plan) (m : ℕ) (A S : Finset ℕ) (p P : ℤ)
    (offset : ℕ → Tape) (t : Dealers) : Dealers :=
  distribute m S p P (g.rows m A S p P offset t) t

variable {g : Plan} {offset : ℕ → Tape} {t : Dealers}

theorem Plan.legal (cop : IsCoprime p (P * m.factorial)) (good : g.good m A S p P offset t) :
    Rows m S p P (g.rows m A S p P offset t) := by
  intro k hk
  rw [Plan.rows, ite_eq_left hk]
  exact admissible cop (good k hk)

theorem Plan.exact (hs : S ⊆ range (m+1)) (ha : S ⊆ A)
    (cop : IsCoprime p (P * m.factorial)) (good : g.good m A S p P offset t)
    (k : ℕ) (hk : k < S.card) :
    aggregate p A offset (g.run m A S p P offset t) k =
    translate p (P*m.factorial) (g.stage k) (g.old k) (g.new k) (g.dz k)
      (aggregate p A offset t k) := by
  rw [Plan.run, aggregateExact hs ha cop (Plan.legal cop good) offset t k hk,
      Plan.rows, ite_eq_left hk]
  rfl

/-- The inverse recomputes the auxiliary product from the changed dealer
tapes. In particular, it need not save the old auxiliary product. -/
theorem replayBatch (hp : 0 < p) (odd : p % 2 = 1) (hs : S ⊆ range (m+1)) (ha : S ⊆ A)
    (cop : IsCoprime p (P * m.factorial)) (good : g.good m A S p P offset t) :
    g.reverse.run m A S p P offset (g.run m A S p P offset t) = t := by
  have back :
      g.reverse.rows m A S p P offset (g.run m A S p P offset t) = -g.rows m A S p P offset t := by
    funext k
    simp only [Plan.rows, Plan.reverse, Pi.neg_apply]
    by_cases hk : k < S.card
    · rw [ite_eq_left hk, ite_eq_left hk, Plan.exact hs ha cop good k hk, backRequest hp odd]
    · simp only [hk, ↓reduceIte]
      ext <;> exact neg_zero.symm
  rw [Plan.run, back]
  exact replayDealers cop (Plan.legal cop good) t

end Group


section Bounds

/-- Bounds for the small parameters of one translation. -/
structure Scale (p D R L : ℤ) : Prop where
  hp : 0 < p
  odd : p % 2 = 1
  hd : 0 < D
  hr : 1 ≤ R
  hl : 2 ≤ L
  size : D * p ≤ R * L

variable {p D R L : ℤ}

/-- The product factors and auxiliary factors are bounded only when
they have been used. Unchecked mask values may otherwise be arbitrary. -/
def Stage.controlled (s : Stage) (R L : ℤ) (old : Factors) (t : Tape) : Prop :=
  let factors := |old.x| ≤ R * L^18 ∧ |old.y| ≤ R * L^18
  let aux := |t.a| ≤ R * L^24 ∧ |t.b| ≤ R * L^24
  match s with
  | .unused => True
  | .reduced => factors
  | .challenged α => factors ∧ aux ∧ |α| ≤ L
  | .checked α d e => factors ∧ aux ∧ |α| ≤ L ∧ |d| ≤ L^4 ∧ |e| ≤ L^4

structure RequestBounds (R L : ℤ) (r : Tape) : Prop where
  u : |r.u| ≤ R * L
  v : |r.v| ≤ 2 * (R^2 * L^50)
  a : |r.a| ≤ R * L^3
  b : |r.b| ≤ R * L^3
  uAux : |r.uAux| ≤ R * L^9
  vAux : |r.vAux| ≤ 2 * (R^2 * L^50)

private theorem twicePow (hr : 0 ≤ R) (hl : 2 ≤ L) (a : ℕ) :
    2 * (R * L^a) ≤ R * L^(a+1) := by
  rw [pow_succ, ← mul_assoc R, mul_comm _ L]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

private theorem grow (hr : 0 ≤ R) (hl : 2 ≤ L) {a b : ℕ} (h : a ≤ b) :
    R * L^a ≤ R * L^b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) h) hr

private theorem fourPow (hr : 0 ≤ R) (hl : 2 ≤ L) (a : ℕ) :
    4 * (R * L^a) ≤ R * L^(a+2) := by
  linarith only [twicePow hr hl a, twicePow hr hl (a+1)]

private theorem absProduct {x y X Y : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem twiceWire (hr : 0 ≤ R) (hl : 2 ≤ L) : 2 * R * L ≤ R * L^2 := by
  simpa [mul_assoc] using twicePow hr hl 1

private theorem productChange (hr : 0 ≤ R) (hl : 2 ≤ L)
    {x y x' y' : ℤ} (hx : |x| ≤ R * L^24) (hy : |y| ≤ R * L^24)
    (dx : |x'-x| ≤ R * L^3) (dy : |y'-y| ≤ R * L^3) :
    |x'*y' - x*y| ≤ 2 * (R^2 * L^50) := by
  have hz {a a' : ℤ} (ha : |a| ≤ R * L^24) (da : |a'-a| ≤ R * L^3) : |a'| ≤ R * L^25 := by
    have tri := abs_add_le a (a'-a)
    rw [add_sub_cancel] at tri
    linarith only [tri,ha,da, grow hr hl (show 3 ≤ 24 by decide),
      show 2 * (R * L^24) ≤ R * L^25 from twicePow hr hl 24]
  have hu := grow hr hl (show 24 ≤ 25 by decide)
  have hv := absProduct (hz hx dx) (hz hy dy)
  have hw := absProduct (hx.trans hu) (hy.trans hu)
  have eq : R * L^25 * (R * L^25) = R^2 * L^50 := by ring
  rw [eq] at hv hw
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add hv hw)

theorem Scale.lift (h : Scale p D R L) (x : ℤ) : |signedLift p D x| ≤ R * L := by
  have := liftBound h.hp h.odd h.hd x
  have := h.size
  have := abs_nonneg (signedLift p D x)
  omega

theorem Scale.input (h : Scale p D R L) {x y : ℤ} (hx : 2 * |x| < p)
    (hy : 2 * |y| < p) (ξ : ℤ) :
    |translateInput p D x y ξ - ξ| ≤ R * L^3 := by
  have hr : 0 ≤ R := le_trans (by decide) h.hr
  have hp : p ≤ D*p := le_mul_of_one_le_left h.hp.le (by have := h.hd; omega)
  apply le_trans (inputBound h.hp h.odd h.hd hx hy ξ)
  linarith only [h.size,hp,twiceWire hr h.hl,grow hr h.hl (show 2 ≤ 3 by decide)]

theorem Scale.terminal (h : Scale p D R L) {D' : ℤ} (h' : Scale p D' R L)
    (y before after : ℤ) : |terminalMove p D D' y before after| ≤ R * L :=
  terminalBound h.hp h.odd h.hd h'.hd h.size h'.size y before after

variable {old new : Factors} {s : Stage} {t : Tape} {dz : ℤ}

theorem requestBounds (h : Scale p D R L)
    (bound : s.controlled R L old t)
    (dx : |new.x - old.x| ≤ 2 * R * L) (dy : |new.y - old.y| ≤ 2 * R * L)
    (hz : |dz| ≤ R * L) :
    RequestBounds R L (requested p D s old new dz t) := by
  have hr : 0 ≤ R := le_trans (by decide) h.hr
  have hl := h.hl
  have sh : 0 ≤ R^2 * L^50 := by positivity
  have ha : |moveA s old new| ≤ R * L^3 := by
    have lemmaA {α : ℤ} (ha : |α| ≤ L) : |α * (new.x - old.x)| ≤ R * L^3 :=
      (absProduct ha (dx.trans (twiceWire hr hl))).trans_eq (by ring)
    cases s with
    | unused | reduced => simp [moveA]; positivity
    | challenged α => exact lemmaA bound.2.2
    | checked α d e => exact lemmaA bound.2.2.1
  have hb : |moveB s old new| ≤ R * L^3 := by
    cases s with
    | unused | reduced => simp [moveB]; positivity
    | challenged _ | checked _ _ _ =>
      exact dy.trans ((twiceWire hr hl).trans (grow hr hl (by decide)))
  refine ⟨?_,?_,ha,hb,?_,?_⟩
  · simp only [requested,abs_neg]
    cases s with
    | unused => simp [moveZ]; positivity
    | _ => exact hz
  · simp only [requested,abs_neg]
    have u (f : |old.x| ≤ R * L^18 ∧ |old.y| ≤ R * L^18) :
        |product new - product old| ≤ 2 * (R^2 * L^50) := by
      have g := grow hr hl (show 18 ≤ 24 by decide)
      have w := (twiceWire hr hl).trans (grow hr hl (show 2 ≤ 3 by decide))
      exact productChange hr hl (f.1.trans g) (f.2.trans g) (dx.trans w) (dy.trans w)
    cases s with
    | unused => simp [moveProduct]; positivity
    | reduced => exact u bound
    | _ => exact u bound.1
  · simp only [requested,abs_neg]
    cases s with
    | unused | reduced => simp [moveC]; positivity
    | challenged α =>
      rw [moveC]
      exact (h.lift (moveAux (.challenged α) old new t)).trans
        (by simpa using grow hr hl (show 1 ≤ 9 by decide))
    | checked α d e =>
      have f := absProduct bound.2.2.1 hz
      have u := absProduct bound.2.2.2.1 hb
      have v := absProduct bound.2.2.2.2 ha
      rw [show L * (R*L) = R * L^2 by ring] at f
      rw [show L^4 * (R*L^3) = R * L^7 by ring] at u v
      rw [moveC]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add f u)) v |>.trans ?_)
      linarith only [grow hr hl (show 2 ≤ 7 by decide),
        show 4 * (R * L^7) ≤ R * L^9 from fourPow hr hl 7,
        show 0 ≤ R * L^7 by positivity]
  · simp only [requested,abs_neg]
    have q (f : |t.a| ≤ R * L^24 ∧ |t.b| ≤ R * L^24) :
        |moveAux s old new t| ≤ 2 * (R^2 * L^50) :=
      productChange hr hl f.1 f.2 (by simpa using ha) (by simpa using hb)
    cases s with
    | unused | reduced => simp [moveAux,moveA,moveB]; positivity
    | _ => exact q bound.2.1


variable {m : ℕ} {S : Finset ℕ} {P : ℤ}

structure DealerBounds (R L : ℤ) (u v : Dealers) (i : ℕ) : Prop where
  main : |v.main.1 i - u.main.1 i| ≤ R * L^3
  mainQuotient : |v.main.2 i - u.main.2 i| ≤ R^2 * L^54
  aux : |v.aux.1 i - u.aux.1 i| ≤ R * L^11
  auxQuotient : |v.aux.2 i - u.aux.2 i| ≤ R^2 * L^54
  a : |v.a i - u.a i| ≤ R * L^11
  b : |v.b i - u.b i| ≤ R * L^11

private theorem lowBound (norm : rowNorm m S ≤ L^2) (hr : 0 ≤ R) (hl : 2 ≤ L) (a : ℕ) :
    rowNorm m S * (R * L^a) ≤ R * L^(a+2) := by
  refine (mul_le_mul_of_nonneg_right norm (show 0 ≤ R * L^a by positivity)).trans_eq ?_
  rw [pow_add]
  ring

private theorem highBound (norm : rowNorm m S ≤ L^2) (hr : 1 ≤ R) (hl : 2 ≤ L)
    {a : ℕ} (ha : a ≤ 50) :
    rowNorm m S * (2 * (R^2 * L^50) + R * L^a) ≤ R^2 * L^54 := by
  have hp : R * L^a ≤ R^2 * L^50 := by
    refine (grow (show 0 ≤ R by omega) hl ha).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact le_mul_of_one_le_right (by omega) hr
  have u : 2 * (R^2 * L^50) + R * L^a ≤ R^2 * L^52 := by
    linarith only [hp,show 0 ≤ R^2 * L^50 by positivity,
      show 4 * (R^2 * L^50) ≤ R^2 * L^52 from fourPow (by positivity) hl 50]
  exact (mul_le_mul_of_nonneg_left u (by unfold rowNorm; positivity)).trans
    (lowBound norm (by positivity) hl 52)

/-- From row shifts to all six independent dealer displacements in the
size table. The factor L² bounds the row sum of the integer lift. -/
theorem dealerBounds (hs : S ⊆ range (m+1)) (norm : rowNorm m S ≤ L^2)
    (hr : 1 ≤ R) (hl : 2 ≤ L) {r : ℕ → Tape}
    (h : Rows m S p P r) (b : ∀ k < S.card, RequestBounds R L (r k))
    (t : Dealers) (i : ℕ) :
    DealerBounds R L t (distribute m S p P r t) i := by
  have hr' : 0 ≤ R := by omega
  have bu (k : ℕ) (hk : k < S.card) : |(r k).u| ≤ R * L^1 := by
    simpa using (b k hk).u
  obtain ⟨mu,mw⟩ := pairBound hs h.main (by positivity) (by positivity)
    bu (fun k hk => (b k hk).v) t.main i
  obtain ⟨au,aw⟩ := pairBound hs h.aux (by positivity) (by positivity)
    (fun k hk => (b k hk).uAux) (fun k hk => (b k hk).vAux) t.aux i
  have low : rowNorm m S * (R * L^3) ≤ R * L^11 := by
    exact (lowBound norm hr' hl 3).trans (grow hr' hl (by decide))
  have a := solveBound hs h.a (by positivity) (fun k hk => (b k hk).a) i
  have c := solveBound hs h.b (by positivity) (fun k hk => (b k hk).b) i
  rw [← mul_assoc] at a c
  refine ⟨mu.trans (lowBound norm hr' hl 1), mw.trans (highBound norm hr hl (by decide)),
    au.trans (lowBound norm hr' hl 9), aw.trans (highBound norm hr hl (by decide)), ?_, ?_⟩
  · simp only [distribute, Pi.add_apply, add_sub_cancel_left]
    exact a.trans low
  · simp only [distribute, Pi.add_apply, add_sub_cancel_left]
    exact c.trans low

/-- A private test with block length b changes each tested item at
scale R L^a. Its fresh pad is generated at scale R L^(a+4). -/
theorem privatePadBound (hs : S ⊆ range (m+1)) (norm : rowNorm m S ≤ L^2)
    (hr : 1 ≤ R) (hl : 2 ≤ L) {a b : ℕ} (hb : (b : ℤ) ≤ L)
    {dx : ℕ → ℤ} (d : ∀ j < b, P * m.factorial ∣ dx j)
    (bound : ∀ j < b, |dx j| ≤ R * L^a) (c : Finset ℕ) (label : ℕ → Option ℕ)
    (z : ℕ → ℤ) (i : ℕ) :
    |(z + solve m S P (batch label (padMove b c dx))) i - z i| ≤ R * L^(a+3) := by
  have u (k : ℕ) : |padMove b c dx k| ≤ R * L^(a+1) := by
    apply le_trans (padBound (by positivity) bound c k)
    rw [pow_succ, ← mul_assoc R, mul_comm _ L]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have q := solveBound hs (batchMultiple (padDvd d c) label) (by positivity)
    (fun k _ => batchBound (by positivity) u label k) i
  rw [← mul_assoc] at q
  rw [Pi.add_apply, add_sub_cancel_left]
  exact q.trans (lowBound norm (by omega) hl (a+1))

end Bounds
end
end CRTActive.Gates
