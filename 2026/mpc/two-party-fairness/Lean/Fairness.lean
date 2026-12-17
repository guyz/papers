import Mathlib

/-! ## Fairness8 -/
/-! The simultaneous backup certificate for a fixed rational two-party table. -/
noncomputable section
namespace Fairness8
open Matrix
variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

/-- A generalized inverse. No rank condition on the marginal table. -/
theorem inner (M : Matrix A Y ℚ) : ∃ U : Matrix Y A ℚ, M * U * M = M := by
  classical
  let f := M.toLin'
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨h,hh⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' h, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  have eq : h (f v) = g (f.rangeRestrict v) := by
    exact LinearMap.congr_fun hh (f.rangeRestrict v)
  change f (h (f v)) = f v
  rw [eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict v))

/-- C and D are respectively the stacked Alice columns and Bob rows.
The right marginal is written in row orientation throughout. -/
def Passes (C : Matrix A Y ℚ) (D : Matrix X B ℚ) (N : Matrix A B ℚ) : Prop :=
  ∀ k : Matrix Unit A ℚ, ∀ h : Matrix B Unit ℚ,
    k * C = 0 → D * h = 0 → k * N * h = 0

theorem scores_iff (C : Matrix A Y ℚ) (D : Matrix X B ℚ) (N : Matrix A B ℚ) :
    Passes C D N ↔ ∃ S : Matrix Y B ℚ, ∃ R : Matrix A X ℚ, N = C * S + R * D := by
  classical
  constructor
  · intro ok
    obtain ⟨U,hu⟩ := inner C
    obtain ⟨V,hv⟩ := inner D
    let M : Matrix A A ℚ := 1 - C * U
    let P : Matrix B B ℚ := 1 - V * D
    have mc : M * C = 0 := by rw [show M = _ from rfl, Matrix.sub_mul, Matrix.one_mul, hu, sub_self]
    have dp : D * P = 0 := by
      dsimp [P]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hv, sub_self]
    have mp : M * N * P = 0 := by
      ext a b
      let k := Matrix.of fun (_ : Unit) (i : A) => M a i
      let h := Matrix.of fun (j : B) (_ : Unit) => P j b
      have hc : k * C = 0 := by
        ext _ y
        exact congrArg (fun L => L a y) mc
      have hd : D * h = 0 := by
        ext x _
        exact congrArg (fun L => L x b) dp
      exact congrArg (fun L => L () ()) (ok k h hc hd)
    refine ⟨U * N, M * N * V, ?_⟩
    dsimp [P] at mp
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at mp
    rw [← mp, ← Matrix.mul_assoc]
    dsimp [M]
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  · rintro ⟨S,R,e⟩ k h kc dh
    rw [e,Matrix.mul_add, ← Matrix.mul_assoc, kc, Matrix.zero_mul, zero_add,
      Matrix.mul_assoc, Matrix.mul_assoc, dh, Matrix.mul_zero, Matrix.mul_zero]

/-- Blocks are indexed by the two inputs. L sums Alice labels inside each block.
W sums Bob labels. e is an all-ones column and f an all-ones row.
u and v are reference input laws. Q reinserts the Bob baseline law in its block. -/
structure Blocks (C : Matrix A Y ℚ) (D : Matrix X B ℚ) (N : Matrix A B ℚ) where
  L : Matrix X A ℚ
  W : Matrix B Y ℚ
  e : Matrix X Unit ℚ
  f : Matrix Unit Y ℚ
  u : Matrix Unit X ℚ
  v : Matrix Y Unit ℚ
  Q : Matrix Y B ℚ
  left : L * N = D
  right : N * W = C
  row : L * C = e * f
  col : D * W = e * f
  meanX : u * e = 1
  meanY : f * v = 1
  within : f * Q = u * D
  mass : ∀ _ : DecidableEq Y, Q * W = 1
  positiveA : ∀ i j, 0 < (v * (u * D)) i j
  positiveB : ∀ i j, 0 < (C * v * u) i j

theorem center {C : Matrix A Y ℚ} {D : Matrix X B ℚ} {N : Matrix A B ℚ}
    (b : Blocks C D N) (ok : Passes C D N) :
    ∃ G : Matrix Y B ℚ, ∃ K : Matrix A X ℚ,
      b.f * G = 0 ∧ G * b.W = 0 ∧ K * b.e = 0 ∧ N - C * b.Q = C * G + K * D := by
  classical
  obtain ⟨S,R,eq⟩ := (scores_iff C D N).mp ok
  let T := S - S * b.W * b.Q
  let Z := R - R * b.e * b.u
  have tw : T * b.W = 0 := by
    dsimp [T]
    rw [Matrix.sub_mul, Matrix.mul_assoc (S * b.W), b.mass, Matrix.mul_one, sub_self]
  have ze : Z * b.e = 0 := by
    dsimp [Z]
    rw [Matrix.sub_mul, Matrix.mul_assoc (R * b.e), b.meanX, Matrix.mul_one, sub_self]
  have eq' : N - C * b.Q = C * T + Z * D := by
    calc
      _ = N - N * b.W * b.Q := by rw [b.right]
      _ = C * S + R * D - (C * S + R * D) * b.W * b.Q :=
            congrArg (fun M => M - M * b.W * b.Q) eq
      _ = _ := by
        dsimp [T,Z]
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc R D b.W, b.col,
            Matrix.mul_assoc R (b.e * b.f), Matrix.mul_assoc b.e b.f, b.within]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
  have d : b.f * T + b.u * b.L * Z * D = 0 := by
    have h := congrArg (fun M => b.u * (b.L * M)) eq'
    rw [Matrix.mul_sub, b.left, ← Matrix.mul_assoc b.L, b.row,
      Matrix.mul_assoc b.e, b.within, Matrix.mul_sub,
      ← Matrix.mul_assoc b.u b.e, b.meanX, Matrix.one_mul, sub_self,
      Matrix.mul_add, ← Matrix.mul_assoc b.L, b.row,
      Matrix.mul_add, ← Matrix.mul_assoc b.u (b.e * b.f), ← Matrix.mul_assoc b.u b.e,
      b.meanX, Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc] using h.symm
  refine ⟨T - b.v * (b.f * T), Z - C * b.v * (b.u * b.L * Z), ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, b.meanY, Matrix.one_mul, sub_self]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, tw,
      Matrix.mul_zero, Matrix.mul_zero, sub_self]
  · rw [Matrix.sub_mul, Matrix.mul_assoc (C * b.v), Matrix.mul_assoc (b.u * b.L), ze,
      Matrix.mul_zero, Matrix.mul_zero, sub_self]
  · rw [eq', Matrix.mul_sub C T, Matrix.sub_mul Z,
      ← Matrix.mul_assoc C b.v, Matrix.mul_assoc (C * b.v)]
    rw [sub_add_sub_comm, ← Matrix.mul_add, d, Matrix.mul_zero, sub_zero]

omit [Fintype A] [Fintype B] in
theorem bound (M N : Matrix A B ℚ) (h : ∀ i j, 0 < M i j) (i : A) (j : B) :
    ∃ c : ℚ, 0 < c ∧ ∀ r : ℚ, 0 < r → r ≤ c → 0 < (M + r • N) i j := by
  by_cases hn : N i j < 0
  · have t := h i j
    have g : 0 < -N i j := neg_pos.mpr hn
    have e := div_pos t g
    refine ⟨M i j / (-N i j) / 2, by linarith, ?_⟩
    intro r _ hr
    have lt := (lt_div_iff₀ g).mp (show r < M i j / (-N i j) by linarith)
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro r hr _
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (h i j) (mul_nonneg hr.le (le_of_not_gt hn))

theorem small (M N : Matrix A B ℚ) (h : ∀ i j, 0 < M i j) :
    ∃ c : ℚ, 0 < c ∧ ∀ r : ℚ, 0 < r → r ≤ c → ∀ i j, 0 < (M + r • N) i j := by
  classical
  choose w hw using bound M N h
  by_cases hn : (Finset.univ : Finset (A × B)).Nonempty
  · obtain ⟨⟨i,j⟩,_,le⟩ := Finset.exists_min_image Finset.univ (fun a => w a.1 a.2) hn
    exact ⟨w i j,(hw i j).1,fun r hr rc a b =>
      (hw a b).2 r hr (rc.trans (le (a,b) (Finset.mem_univ _)))⟩
  · exact ⟨1,one_pos,fun _ _ _ i j => absurd ⟨(i,j),Finset.mem_univ _⟩ hn⟩

/-- A0 is the mass of a Bob observation times the law of the substituted column.
B0 is the analogous Alice mass times the law of the substituted row.
C * A0 is the joint law of adjacent dummy backups. The hazard is r/(1+r).
The final equation is the equality of stopping masses before division by 1+r. -/
def Release {C : Matrix A Y ℚ} {D : Matrix X B ℚ} {N : Matrix A B ℚ}
    (b : Blocks C D N) (r : ℚ) (A0 : Matrix Y B ℚ) (B0 : Matrix A X ℚ) : Prop :=
  0 < r ∧ (∀ i j, 0 < A0 i j) ∧ (∀ i j, 0 < B0 i j) ∧
  b.f * A0 = b.u * D ∧ B0 * b.e = C * b.v ∧
  b.L * (C * A0) = b.e * (b.u * D) ∧ (C * A0) * b.W = C * b.v * b.f ∧
  r • N + B0 * D = r • (C * b.Q) + C * A0

/-- Exact feasibility equivalence for every finite block system with positive
baselines. Neither law is promised in advance. The proof constructs both
correction matrices and selects a single positive rational hazard. -/
theorem release_iff {C : Matrix A Y ℚ} {D : Matrix X B ℚ} {N : Matrix A B ℚ}
    (b : Blocks C D N) :
    Passes C D N ↔ ∃ r A0 B0, Release b r A0 B0 := by
  constructor
  · intro ok
    obtain ⟨G,K,fg,gw,ke,e⟩ := center b ok
    obtain ⟨c,hc,a⟩ := small _ G b.positiveA
    obtain ⟨t,ht,d⟩ := small _ (-K) b.positiveB
    let r := min c t
    have hr : 0 < r := lt_min hc ht
    let H := b.v * (b.u * D) + r • G
    let J := C * b.v * b.u + r • (-K)
    have fh : b.f * H = b.u * D := by
      dsimp [H]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, b.meanY, Matrix.one_mul,
        Matrix.mul_smul, fg, smul_zero, add_zero]
    refine ⟨r,H,J,hr,a r hr (min_le_left _ _),d r hr (min_le_right _ _),fh,?_,?_,?_,?_⟩
    · dsimp [J]
      rw [Matrix.add_mul, Matrix.mul_assoc (C * b.v), b.meanX, Matrix.mul_one,
        Matrix.smul_mul, Matrix.neg_mul, ke, neg_zero, smul_zero, add_zero]
    · rw [← Matrix.mul_assoc, b.row, Matrix.mul_assoc, fh]
    · have uv : b.u * D * b.W = b.f := by
        rw [Matrix.mul_assoc, b.col, ← Matrix.mul_assoc, b.meanX, Matrix.one_mul]
      dsimp [H]
      rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_assoc, uv,
        Matrix.smul_mul, gw, smul_zero, add_zero, ← Matrix.mul_assoc]
    · have eq := congrArg (fun M => r • M) e
      change r • (N - C * b.Q) = r • (C * G + K * D) at eq
      rw [smul_sub, smul_add] at eq
      have n := sub_eq_iff_eq_add.mp eq
      dsimp [H,J]
      rw [n,Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.neg_mul, smul_neg,
        Matrix.mul_smul, Matrix.mul_assoc (C * b.v), Matrix.mul_assoc C b.v]
      abel
  · rintro ⟨r,H,J,hr,_,_,_,_,_,_,e⟩ k h kc dh
    have v := congrArg (fun M => k * M * h) e
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, dh, Matrix.mul_zero, add_zero] at v
    rw [← Matrix.mul_assoc k C, kc, Matrix.zero_mul, smul_zero,
        ← Matrix.mul_assoc k C, kc, Matrix.zero_mul, zero_add] at v
    rw [Matrix.mul_assoc]
    exact (smul_eq_zero.mp v).resolve_left hr.ne'


section Table
variable {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    [Nonempty X] [Nonempty Y]

/-- A finite stochastic table with local label sets restricted to the attainable
labels. For a deterministic table, c and d are point masses and n is their product. -/
structure Table (I : X → Type) (J : Y → Type)
    [∀ x, Fintype (I x)] [∀ y, Fintype (J y)] where
  c : ∀ x (_ : Y), I x → ℚ
  d : ∀ (_ : X) y, J y → ℚ
  n : ∀ x y, I x → J y → ℚ
  nonnegative : ∀ x y i j, 0 ≤ n x y i j
  sumC : ∀ x y, ∑ i, c x y i = 1
  sumD : ∀ x y, ∑ j, d x y j = 1
  left : ∀ x y j, ∑ i, n x y i j = d x y j
  right : ∀ x y i, ∑ j, n x y i j = c x y i
  attC : ∀ x i, ∃ y, 0 < c x y i
  attD : ∀ y j, ∃ x, 0 < d x y j

namespace Table
variable (t : Table I J)
def C : Matrix (Σ x, I x) Y ℚ := Matrix.of fun i y => t.c i.1 y i.2
def D : Matrix X (Σ y, J y) ℚ := Matrix.of fun x j => t.d x j.1 j.2
def N : Matrix (Σ x, I x) (Σ y, J y) ℚ :=
  Matrix.of fun i j => t.n i.1 j.1 i.2 j.2
def uniform (T : Type) [Fintype T] : ℚ := (Fintype.card T : ℚ)⁻¹

theorem unifPos (T : Type) [Fintype T] [Nonempty T] : 0 < uniform T :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
theorem unifSum (T : Type) [Fintype T] [Nonempty T] : ∑ _ : T, uniform T = 1 := by
  have h : (Fintype.card T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniform,nsmul_eq_mul,h]

/-- Every such probability table has the block equations and strict baseline
positivity used in release_iff. -/
def blocks : Blocks t.C t.D t.N := by
  classical
  let L := Matrix.of fun (x : X) (i : Σ x, I x) => if x = i.1 then (1:ℚ) else 0
  let W := Matrix.of fun (j : Σ y, J y) (y : Y) => if y = j.1 then (1:ℚ) else 0
  let e := Matrix.of fun (_ : X) (_ : Unit) => (1:ℚ)
  let f := Matrix.of fun (_ : Unit) (_ : Y) => (1:ℚ)
  let u := Matrix.of fun (_ : Unit) (_ : X) => uniform X
  let v := Matrix.of fun (_ : Y) (_ : Unit) => uniform Y
  let Q := Matrix.of fun (y : Y) (j : Σ y, J y) => if y = j.1 then (u * t.D) () j else 0
  have lw : L * t.C = e * f := by
    ext x y
    simp [L,C,e,f,Matrix.mul_apply,Fintype.sum_sigma,ite_mul,Finset.sum_ite_irrel,t.sumC]
  have dw : t.D * W = e * f := by
    ext x y
    simp [W,D,e,f,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,Finset.sum_ite_irrel,t.sumD]
  have ue : u * e = 1 := by ext; simpa [u,e,Matrix.mul_apply] using unifSum X
  have fv : f * v = 1 := by ext; simpa [f,v,Matrix.mul_apply] using unifSum Y
  refine ⟨L,W,e,f,u,v,Q,?_,?_,lw,dw,ue,fv,?_,?_,?_,?_⟩
  · ext x j
    simp [L,N,D,Matrix.mul_apply,Fintype.sum_sigma,ite_mul,Finset.sum_ite_irrel,t.left]
  · ext i y
    simp [W,N,C,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,Finset.sum_ite_irrel,t.right]
  · ext i j
    simp [f,Q,Matrix.mul_apply]
  · intro inst
    have mw : u * t.D * W = f := by
      rw [Matrix.mul_assoc, dw, ← Matrix.mul_assoc, ue, Matrix.one_mul]
    ext y z
    have one : ∑ j : J z, (u * t.D) () ⟨z,j⟩ = 1 := by
      have h := congrArg (fun H => H () z) mw
      change (u * t.D * W) () z = 1 at h
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single z] at h
      · simpa [W] using h
      · intro y _ hy
        simp [W,Ne.symm hy]
      · simp
    by_cases eq : y = z
    · subst y
      simpa [Q,W,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,Finset.sum_ite_irrel] using one
    · simp [Q,W,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,Finset.sum_ite_irrel,eq]
  · intro i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    refine mul_pos (unifPos Y) ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun x _ => mul_nonneg (unifPos X).le ?_) ?_
    · dsimp [D]
      rw [← t.left]
      exact Finset.sum_nonneg fun _ _ => t.nonnegative _ _ _ _
    · obtain ⟨x,hx⟩ := t.attD j.1 j.2
      exact ⟨x,Finset.mem_univ _,mul_pos (unifPos X) hx⟩
  · intro i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    refine mul_pos ?_ (unifPos X)
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun y _ => mul_nonneg ?_ (unifPos Y).le) ?_
    · dsimp [C]
      rw [← t.right]
      exact Finset.sum_nonneg fun _ _ => t.nonnegative _ _ _ _
    · obtain ⟨y,hy⟩ := t.attC i.1 i.2
      exact ⟨y,Finset.mem_univ _,mul_pos hy (unifPos Y)⟩

theorem certificate : Passes t.C t.D t.N ↔ ∃ r H K, Release t.blocks r H K :=
  release_iff t.blocks

/-- Deterministic tables are a direct special case. -/
def point (a : ∀ x, Y → I x) (b : ∀ y, X → J y)
    (ha : ∀ x, Function.Surjective (a x)) (hb : ∀ y, Function.Surjective (b y)) :
    Table I J := by
  classical
  refine ⟨fun x y i => if a x y = i then 1 else 0,
    fun x y j => if b y x = j then 1 else 0,
    fun x y i j => (if a x y = i then 1 else 0) * (if b y x = j then 1 else 0),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y i j
    split <;> split <;> simp
  · intro x y; simp
  · intro x y; simp
  · intro x y j; rw [← Finset.sum_mul]; simp
  · intro x y i; rw [← Finset.mul_sum]; simp
  · intro x i
    obtain ⟨y,hy⟩ := ha x i
    exact ⟨y,by simp [hy]⟩
  · intro y j
    obtain ⟨x,hx⟩ := hb y j
    exact ⟨x,by simp [hx]⟩

variable {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

def p (x : X) (i : I x) : ℚ := (t.C * t.blocks.v) ⟨x,i⟩ ()
def q (y : Y) (j : J y) : ℚ := (t.blocks.u * t.D) () ⟨y,j⟩
def alpha (H : Matrix Y (Σ y, J y) ℚ) (y : Y) (j : J y) (w : Y) : ℚ :=
  H w ⟨y,j⟩ / t.q y j
def beta (K : Matrix (Σ x, I x) X ℚ) (x : X) (i : I x) (z : X) : ℚ :=
  K ⟨x,i⟩ z / t.p x i
def joint (H : Matrix Y (Σ y, J y) ℚ) (x : X) (y : Y) (i : I x) (j : J y) : ℚ :=
  (t.C * H) ⟨x,i⟩ ⟨y,j⟩

theorem p_pos (x : X) (i : I x) : 0 < t.p x i := by
  obtain ⟨z⟩ := ‹Nonempty X›
  have h := t.blocks.positiveB ⟨x,i⟩ z
  rw [Matrix.mul_apply, Fintype.sum_unique] at h
  exact pos_of_mul_pos_left h (unifPos X).le

theorem q_pos (y : Y) (j : J y) : 0 < t.q y j := by
  obtain ⟨w⟩ := ‹Nonempty Y›
  have h := t.blocks.positiveA w ⟨y,j⟩
  rw [Matrix.mul_apply, Fintype.sum_unique] at h
  exact pos_of_mul_pos_right h (unifPos Y).le

theorem legal (rel : Release t.blocks r H K) :
    (∀ y j, (∀ w, 0 < t.alpha H y j w) ∧ ∑ w, t.alpha H y j w = 1) ∧
    (∀ x i, (∀ z, 0 < t.beta K x i z) ∧ ∑ z, t.beta K x i z = 1) := by
  obtain ⟨_,hh,hk,fh,ke,_⟩ := rel
  constructor
  · intro y j
    refine ⟨fun w => div_pos (hh w _) (t.q_pos y j), ?_⟩
    simp only [alpha, ← Finset.sum_div]
    have h := congrArg (fun M => M () ⟨y,j⟩) fh
    change (∑ w, (1:ℚ) * H w ⟨y,j⟩) = t.q y j at h
    simp only [one_mul] at h
    rw [h, div_self (t.q_pos y j).ne']
  · intro x i
    refine ⟨fun z => div_pos (hk _ z) (t.p_pos x i), ?_⟩
    simp only [beta, ← Finset.sum_div]
    have h := congrArg (fun M => M ⟨x,i⟩ ()) ke
    change (∑ z, K ⟨x,i⟩ z * (1:ℚ)) = t.p x i at h
    simp only [mul_one] at h
    rw [h, div_self (t.p_pos x i).ne']

theorem marginals (rel : Release t.blocks r H K) (x : X) (y : Y) :
    (∀ i j, 0 ≤ t.joint H x y i j) ∧
    (∀ j, (∑ i, t.joint H x y i j) = t.q y j) ∧
    (∀ i, (∑ j, t.joint H x y i j) = t.p x i) := by
  classical
  obtain ⟨_,hh,_,_,_,hL,hW,_⟩ := rel
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [joint, Matrix.mul_apply]
    refine Finset.sum_nonneg fun w _ => mul_nonneg ?_ (hh _ _).le
    change 0 ≤ t.c x w i
    rw [← t.right]
    exact Finset.sum_nonneg fun _ _ => t.nonnegative _ _ _ _
  · intro j
    have h := congrArg (fun M => M x ⟨y,j⟩) hL
    change (t.blocks.L * (t.C * H)) x ⟨y,j⟩ = (t.blocks.e * (t.blocks.u * t.D)) x ⟨y,j⟩ at h
    rw [Matrix.mul_apply (M := t.blocks.e), Fintype.sum_unique,
        Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x] at h
    · change (∑ i : I x, (if x = x then (1:ℚ) else 0) * t.joint H x y i j) =
        1 * t.q y j at h
      simpa using h
    · intro z _ hz
      change (∑ i : I z, (if x = z then (1:ℚ) else 0) * t.joint H z y i j) = 0
      simp [Ne.symm hz]
    · simp
  · intro i
    have h := congrArg (fun M => M ⟨x,i⟩ y) hW
    change (t.C * H * t.blocks.W) ⟨x,i⟩ y = (t.C * t.blocks.v * t.blocks.f) ⟨x,i⟩ y at h
    rw [Matrix.mul_apply (M := t.C * t.blocks.v), Fintype.sum_unique,
        Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single y] at h
    · change (∑ j : J y, t.joint H x y i j * (if y = y then (1:ℚ) else 0)) =
        t.p x i * 1 at h
      simpa using h
    · intro w _ hw
      change (∑ j : J w, t.joint H x w i j * (if y = w then (1:ℚ) else 0)) = 0
      simp [Ne.symm hw]
    · simp

theorem bob_stop (x : X) (y : Y) (i : I x) (j : J y) :
    t.joint H x y i j / t.q y j = ∑ w, t.c x w i * t.alpha H y j w := by
  simp only [alpha, ← mul_div_assoc, ← Finset.sum_div]
  rfl

theorem alice_stop (rel : Release t.blocks r H K) (x : X) (y : Y) (i : I x) (j : J y) :
    r * t.c x y i * t.q y j + t.joint H x y i j =
    r * t.n x y i j + t.p x i * ∑ z, t.beta K x i z * t.d z y j := by
  classical
  obtain ⟨_,_,_,_,_,_,_,h⟩ := rel
  have eq := congrArg (fun M => M ⟨x,i⟩ ⟨y,j⟩) h
  have cq : (t.C * t.blocks.Q) ⟨x,i⟩ ⟨y,j⟩ = t.c x y i * t.q y j := by
    change (∑ w, t.c x w i * (if w = y then t.q y j else 0)) = _
    simp
  have kd : t.p x i * (∑ z, t.beta K x i z * t.d z y j) =
      (K * t.D) ⟨x,i⟩ ⟨y,j⟩ := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [beta, ← mul_assoc, mul_div_cancel₀ _ (t.p_pos x i).ne']
    rfl
  rw [kd, mul_assoc, ← cq]
  exact eq.symm


/-- Fix the corrupt tape and auxiliary state. History is newest first.
The payoff on a correct special release can include all later decisions
and interactions. It sees both the corrupt view and the honest answer. -/
structure Alice (U V : Type) where
  send : List U → U → Bool
  refused : List U → U → V → ℚ
  crossed : List U → U → V → ℚ
  exhausted : List U → V → ℚ

structure Bob (U V : Type) where
  send : List V → V → Bool
  done : List V → V → U → ℚ
  crossed : List V → V → U → V → ℚ

variable (x : X) (y : Y)

/-- Having observed the current Alice label, refusal keeps the previous
Bob backup. That backup is independent only on the special branch. -/
def realA (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (a : Alice (I x) (J y)) :
    ℕ → List (I x) → ℚ
  | 0, h => ∑ j, t.q y j * a.exhausted h j
  | n+1, h =>
    (∑ i, if a.send h i then
      (∑ j, r * t.n x y i j * a.crossed h i j) + t.p x i * realA r H a n (i :: h)
    else
      ∑ j, (r * t.c x y i * t.q y j + t.joint H x y i j) * a.refused h i j) / (1+r)

/-- On failure the ideal game submits truth on the special branch and
samples the local substitute on the dummy branch. -/
def simA (r : ℚ) (K : Matrix (Σ x, I x) X ℚ) (a : Alice (I x) (J y)) :
    ℕ → List (I x) → ℚ
  | 0, h => ∑ j, (∑ z, uniform X * t.d z y j) * a.exhausted h j
  | n+1, h =>
    (∑ i, if a.send h i then
      (∑ j, r * t.n x y i j * a.crossed h i j) + t.p x i * simA r K a n (i :: h)
    else
      ∑ j, (r * t.n x y i j + t.p x i * ∑ z, t.beta K x i z * t.d z y j) *
        a.refused h i j) / (1+r)

theorem alice_tree (rel : Release t.blocks r H K) (a : Alice (I x) (J y)) (n : ℕ)
    (h : List (I x)) : t.realA x y r H a n h = t.simA x y r K a n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [realA,simA]
    simp only [t.alice_stop rel,ih]

/-- Before the pending send Bob sees the current j. The label coupled to
the previous Alice backup is the preceding observation, if any. -/
def prior (H : Matrix Y (Σ y, J y) ℚ) (h : List (J y)) (i : I x) : ℚ :=
  match h with
  | [] => t.p x i
  | j :: _ => t.joint H x y i j / t.q y j

def substitute (H : Matrix Y (Σ y, J y) ℚ) (h : List (J y)) (i : I x) : ℚ :=
  match h with
  | [] => ∑ w, t.c x w i * uniform Y
  | j :: _ => ∑ w, t.c x w i * t.alpha H y j w

theorem bob_prior (h : List (J y)) (i : I x) :
    t.prior x y H h i = t.substitute x y H h i := by
  cases h with
  | nil => rfl
  | cons j _ => exact t.bob_stop x y i j

def realB (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (b : Bob (I x) (J y)) :
    ℕ → List (J y) → J y → ℚ
  | 0, h, j => ∑ i, t.prior x y H h i * b.done h j i
  | n+1, h, j =>
    if b.send h j then
      ((∑ i, ∑ l, r * t.n x y i l * b.crossed h j i l) +
        ∑ l, t.q y l * realB r H b n (j :: h) l) / (1+r)
    else ∑ i, t.prior x y H h i * b.done h j i

def simB (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (b : Bob (I x) (J y)) :
    ℕ → List (J y) → J y → ℚ
  | 0, h, j => ∑ i, t.substitute x y H h i * b.done h j i
  | n+1, h, j =>
    if b.send h j then
      ((∑ i, ∑ l, r * t.n x y i l * b.crossed h j i l) +
        ∑ l, t.q y l * simB r H b n (j :: h) l) / (1+r)
    else ∑ i, t.substitute x y H h i * b.done h j i

theorem bob_tree (b : Bob (I x) (J y)) (n : ℕ) (h : List (J y)) (j : J y) :
    t.realB x y r H b n h j = t.simB x y r H b n h j := by
  induction n generalizing h j with
  | zero => simp only [realB,simB,t.bob_prior]
  | succ n ih => simp only [realB,simB,ih,t.bob_prior]

/-- The same hazard and substitute laws work for every horizon and decision
tree at every pair of inputs. Initialization, cryptographic composition,
forgery and sampling error remain separate mathematical arguments. -/
theorem games (ok : Passes t.C t.D t.N) :
    ∃ r H K, Release t.blocks r H K ∧
      (∀ y j, (∀ w, 0 < t.alpha H y j w) ∧ ∑ w, t.alpha H y j w = 1) ∧
      (∀ x i, (∀ z, 0 < t.beta K x i z) ∧ ∑ z, t.beta K x i z = 1) ∧
      (∀ x y, (∀ i j, 0 ≤ t.joint H x y i j) ∧
        (∀ j, (∑ i, t.joint H x y i j) = t.q y j) ∧
        (∀ i, (∑ j, t.joint H x y i j) = t.p x i)) ∧
      (∀ x y a n h, t.realA x y r H a n h = t.simA x y r K a n h) ∧
      (∀ x y b n h j, t.realB x y r H b n h j = t.simB x y r H b n h j) := by
  obtain ⟨r,H,K,rel⟩ := t.certificate.mp ok
  exact ⟨r,H,K,rel,(t.legal rel).1,(t.legal rel).2,t.marginals rel,
    fun x y => t.alice_tree x y rel, fun x y => t.bob_tree x y⟩

end Table
end Table
namespace Necessity

/-- Honest receiver's score if sender with silence score a sends the pending
message at probability (1+a)/2 and then stops. -/
def signed (a b b' : ℚ) : ℚ := (1+a)/2 * b' + (1-a)/2 * b
def fair (b b' : ℚ) : ℚ := (b+b')/2

theorem step (a b a' b' : ℚ) (slot : a = a' ∨ b = b') :
    a' * b' - a * b =
      2 * (signed a b b' - fair b b' + signed b a a' - fair a a') := by
  rcases slot with rfl|rfl <;> unfold signed fair <;> ring

variable {Ω : Type} [Fintype Ω]

def charge (w : Ω → ℚ) (m : ℕ) (pay : ℕ → Ω → ℚ) : ℚ :=
  ∑ t ∈ Finset.range m, ∑ ω, w ω * pay t ω

def terminal (w : Ω → ℚ) (a b : ℕ → Ω → ℚ) (m : ℕ) : ℚ :=
  ∑ ω, w ω * (a m ω * b m ω)

def attack (a b : ℕ → Ω → ℚ) (t : ℕ) (ω : Ω) : ℚ :=
  signed (a t ω) (b t ω) (b (t+1) ω)

def control (b : ℕ → Ω → ℚ) (t : ℕ) (ω : Ω) : ℚ :=
  fair (b t ω) (b (t+1) ω)

theorem telescope (w : Ω → ℚ) (m : ℕ) (a b : ℕ → Ω → ℚ)
    (slots : ∀ t < m, ∀ ω, a t ω = a (t+1) ω ∨ b t ω = b (t+1) ω) :
    terminal w a b m - terminal w a b 0 =
      2 * (charge w m (attack a b) - charge w m (control b) +
           charge w m (attack b a) - charge w m (control a)) := by
  calc
    _ = ∑ t ∈ Finset.range m, (terminal w a b (t+1) - terminal w a b t) :=
      (Finset.sum_range_sub (terminal w a b) m).symm
    _ = _ := by
      unfold charge terminal
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ω _ => ?_
      have e := step _ _ _ _ (slots t (Finset.mem_range.mp ht) ω)
      unfold attack control
      rw [← mul_sub, e]
      ring

/-- The four charges are m times the signed expected scores for a uniform
slot. The case m=0 does not require division by m. -/
theorem lower (w : Ω → ℚ) (m : ℕ) (a b : ℕ → Ω → ℚ) (err : ℚ)
    (slots : ∀ t < m, ∀ ω, a t ω = a (t+1) ω ∨ b t ω = b (t+1) ω)
    (h₁ : |charge w m (attack a b)| ≤ m * err)
    (h₂ : |charge w m (control b)| ≤ m * err)
    (h₃ : |charge w m (attack b a)| ≤ m * err)
    (h₄ : |charge w m (control a)| ≤ m * err) :
    |terminal w a b m - terminal w a b 0| ≤ 8 * m * err := by
  rw [telescope w m a b slots]
  rw [abs_le] at *
  constructor <;> linarith

end Necessity
end Fairness8
end

/-! ## Sampling -/
/-! Finite randomized programs with rational choices, written in terms of
the expectations of arbitrary rational test functions. The inductive proof
of samplability is generated only by a return, a finite draw, or a coin. -/
noncomputable section
namespace Fairness8
open Finset

def Prob {D : Type} [Fintype D] (w : D → ℚ) : Prop :=
  (∀ d, 0 ≤ w d) ∧ ∑ d, w d = 1

abbrev Draw (E : Type) := (E → ℚ) → ℚ

inductive Sample {E : Type} : Draw E → Prop
  | pure (e : E) : Sample (fun f => f e)
  | choose {D : Type} [Fintype D] (w : D → ℚ) (hw : Prob w) (l : D → Draw E)
      (h : ∀ d, Sample (l d)) : Sample (fun f => ∑ d, w d * l d f)
  | coin (r : ℚ) (hr : 0 < r) (l k : Draw E) (hl : Sample l) (hk : Sample k) :
      Sample (fun f => (r * l f + k f) / (1 + r))

namespace Sample
variable {E V D : Type} {l : Draw E}

theorem const (h : Sample l) (c : ℚ) : l (fun _ => c) = c := by
  induction h with
  | pure => rfl
  | choose w hw _ _ ih => simp only [ih,←sum_mul,hw.2,one_mul]
  | coin r hr _ _ _ _ ih ik =>
    dsimp only
    rw [ih,ik,div_eq_iff (by linarith : 1+r ≠ 0)]
    ring

theorem mono (h : Sample l) {f g : E → ℚ} (hle : ∀ e, f e ≤ g e) : l f ≤ l g := by
  induction h with
  | pure => exact hle _
  | choose w hw _ _ ih => exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw.1 i)
  | coin r hr _ _ _ _ ih ik =>
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ih hr.le) ik)
      (by linarith)

theorem interval (h : Sample l) {f : E → ℚ} {a b : ℚ} (hf : ∀ e, a ≤ f e ∧ f e ≤ b) :
    a ≤ l f ∧ l f ≤ b :=
  ⟨(h.const a).symm.le.trans (h.mono fun e => (hf e).1),
    (h.mono fun e => (hf e).2).trans_eq (h.const b)⟩

theorem smul (h : Sample l) (c : ℚ) (f : E → ℚ) :
    l (fun e => c * f e) = c * l f := by
  induction h with
  | pure => rfl
  | choose w hw _ _ ih =>
    simp only [ih,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  | coin r hr _ _ _ _ ih ik => dsimp only; rw [ih,ik]; ring

theorem sum [Fintype D] (h : Sample l) (f : D → E → ℚ) :
    l (fun e => ∑ i, f i e) = ∑ i, l (f i) := by
  induction h with
  | pure => rfl
  | choose w hw _ _ ih => simp only [ih,mul_sum]; exact sum_comm
  | coin r hr _ _ _ _ ih ik =>
    simp only [ih,ik,mul_sum,←sum_add_distrib,sum_div]

theorem bind (h : Sample l) (k : E → Draw V) (hk : ∀ e, Sample (k e)) :
    Sample (fun f => l (fun e => k e f)) := by
  induction h with
  | pure e => exact hk e
  | choose w hw ds _ ih =>
    exact Sample.choose w hw (fun i f => ds i (fun e => k e f)) ih
  | coin r hr p q _ _ ih ik =>
    exact Sample.coin r hr (fun f => p (fun e => k e f)) (fun f => q (fun e => k e f)) ih ik

theorem map (h : Sample l) (g : E → V) : Sample (fun f => l (fun e => f (g e))) :=
  h.bind (fun e f => f (g e)) (fun _ => Sample.pure _)

theorem average [Fintype E] {w : E → ℚ} (hw : Prob w) : Sample (fun f => ∑ e, w e * f e) :=
  Sample.choose w hw (fun e f => f e) (fun _ => Sample.pure _)

end Sample

namespace Table
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

theorem unif_prob (D : Type) [Fintype D] [Nonempty D] :
    Prob (fun _ : D => uniform D) := ⟨fun _ => (unifPos D).le,unifSum D⟩

theorem p_prob (x : X) : Prob (t.p x) := by
  refine ⟨fun i => (t.p_pos _ _).le,?_⟩
  change ∑ i, (∑ y, t.c x y i * uniform Y) = 1
  rw [sum_comm]
  simp only [←sum_mul,t.sumC,one_mul,unifSum]

theorem q_prob (y : Y) : Prob (t.q y) := by
  refine ⟨fun i => (t.q_pos _ _).le,?_⟩
  change ∑ j, (∑ x, uniform X * t.d x y j) = 1
  rw [sum_comm]
  simp only [←mul_sum,t.sumD,mul_one,unifSum]

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem c_prob (x : X) (y : Y) : Prob (t.c x y) :=
  ⟨fun i => by rw [←t.right]; exact sum_nonneg fun j _ => t.nonnegative _ _ _ _, t.sumC x y⟩

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem d_prob (x : X) (y : Y) : Prob (t.d x y) :=
  ⟨fun j => by rw [←t.left]; exact sum_nonneg fun i _ => t.nonnegative _ _ _ _, t.sumD x y⟩

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem pair_draw (x : X) (y : Y) : Sample (E:=I x × J y)
    (fun f => ∑ i, ∑ j, t.n x y i j * f (i,j)) := by
  have hh : Prob (fun p : I x × J y => t.n x y p.1 p.2) :=
    ⟨fun p => t.nonnegative _ _ _ _, by rw [Fintype.sum_prod_type]; simp only [t.right,t.sumC]⟩
  simpa only [Fintype.sum_prod_type] using Sample.average hh

theorem dummy_draw (rel : Release t.blocks r H K) (x : X) (y : Y) :
    Sample (E:=I x × J y) (fun f => ∑ i, ∑ j, t.joint H x y i j * f (i,j)) := by
  obtain ⟨hn,_,hp⟩ := t.marginals rel x y
  have hh : Prob (fun p : I x × J y => t.joint H x y p.1 p.2) :=
    ⟨fun p => hn _ _,by rw [Fintype.sum_prod_type]; simp only [hp,(t.p_prob x).2]⟩
  simpa only [Fintype.sum_prod_type] using Sample.average hh

theorem alpha_prob (rel : Release t.blocks r H K) (y : Y) (j : J y) : Prob (t.alpha H y j) :=
  ⟨fun w => ((t.legal rel).1 y j).1 w |>.le, ((t.legal rel).1 y j).2⟩

theorem beta_prob (rel : Release t.blocks r H K) (x : X) (i : I x) : Prob (t.beta K x i) :=
  ⟨fun z => ((t.legal rel).2 x i).1 z |>.le, ((t.legal rel).2 x i).2⟩

end Table
end Fairness8
end

/-! ## Schedule -/
/-! One secret preparation and the ordered release schedule. The list stores
(A_i,B_{i-1}) in chronological order. Its extra final coordinate is B_d.
The independent A_0 is supplied to the run separately. -/
noncomputable section
namespace Fairness8
open Finset

abbrev Plan (U V : Type) := List (U × V) × V
abbrev Policy (U : Type) := List U → U → Bool

/-- The final history is newest first. Both traces retain every incoming
label, including the pending one when a release is withheld. -/
inductive Trace (U : Type)
  | refused (h : List U) (i : U)
  | completed (h : List U)
  | blocked

/-- A simulator makes one irrevocable ideal call on an input it chooses
before seeing the honest input or receiving an ideal answer. -/
abbrev Query {X : Type} (I : X → Type) (E : Type) := Σ x, I x → E

section Runs
variable {U V : Type}

def viewA (a : Policy U) : List U → Plan U V → Trace U × V
  | h, ([],j) => (.completed h,j)
  | h, ((i,k)::s,j) =>
      if a h i then viewA a (i::h) (s,j) else (.refused h i,k)

def viewB (b : Policy V) : List V → U → Plan U V → Trace V × U
  | h, u, ([],j) => (.completed (j::h),u)
  | h, u, ((i,k)::s,j) =>
      if b h k then viewB b (k::h) i (s,j) else (.refused h k,u)

def afterA (a : Policy U) (i : U) : ℕ → List U → Trace U
  | 0, h => .completed h
  | n+1, h => if a h i then afterA a i n (i::h) else .refused h i

def afterB (b : Policy V) (j : V) : ℕ → List V → Trace V
  | 0, h => .completed (j::h)
  | n+1, h => if b h j then afterB b j n (j::h) else .refused h j

theorem viewA_true (a : Policy U) (i : U) (j : V) (n : ℕ) (h : List U) :
    viewA a h (List.replicate n (i,j),j) = (afterA a i n h,j) := by
  induction n generalizing h with
  | zero => simp [viewA,afterA]
  | succ n ih =>
    simp only [List.replicate_succ,viewA,afterA]
    split
    · exact ih _
    · rfl

theorem viewB_true (b : Policy V) (i : U) (j : V) (n : ℕ) (h : List V) :
    viewB b h i (List.replicate n (i,j),j) = (afterB b j n h,i) := by
  induction n generalizing h with
  | zero => simp [viewB,afterB]
  | succ n ih =>
    simp only [List.replicate_succ,viewB,afterB]
    split
    · exact ih _
    · rfl

def finalA : U → List (U × V) → U
  | u, [] => u
  | _, (i,_)::s => finalA i s

theorem finalA_true (i : U) (j : V) (n : ℕ) :
    finalA i (List.replicate n (i,j)) = i := by
  induction n <;> simp_all [List.replicate_succ,finalA]

def initialB : Plan U V → V
  | ([],j) => j
  | ((_,k)::_,_) => k

end Runs

namespace Table
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y) (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ)

/-- Sample a complete schedule in advance. At the first special round,
one joint draw is repeated through the end. -/
def plan : ℕ → Draw (Plan (I x) (J y))
  | 0, f => ∑ j, t.q y j * f ([],j)
  | n+1, f =>
    (r * (∑ i, ∑ j, t.n x y i j *
      ∑ k, t.q y k * f ((i,k)::List.replicate n (i,j),j)) +
      ∑ i, ∑ k, t.joint H x y i k * plan n
        (fun s => f ((i,k)::s.1,s.2))) / (1+r)

variable {r H} {K : Matrix (Σ x, I x) X ℚ}

theorem plan_sample (rel : Release t.blocks r H K) (n : ℕ) : Sample (t.plan x y r H n) := by
  induction n with
  | zero => exact Sample.choose _ (t.q_prob y) (fun j f => f ([],j)) (fun j => Sample.pure ([],j))
  | succ n ih =>
    have special := (t.pair_draw x y).bind
      (fun p f => ∑ k, t.q y k * f ((p.1,k)::List.replicate n p,p.2))
      (fun p => (Sample.average (t.q_prob y)).map
        (fun k => ((p.1,k)::List.replicate n p,p.2)))
    have dummy := (t.dummy_draw rel x y).bind
      (fun p f => t.plan x y r H n (fun s => f (p::s.1,s.2)))
      (fun p => ih.map (fun s => (p::s.1,s.2)))
    exact Sample.coin r rel.1 _ _ special dummy

theorem plan_length (n : ℕ)
    (f g : Plan (I x) (J y) → ℚ) (h : ∀ s, s.1.length = n → f s = g s) :
    t.plan x y r H n f = t.plan x y r H n g := by
  induction n generalizing f g with
  | zero =>
    rw [plan,plan]
    exact sum_congr rfl fun j _ => congrArg _ (h ([],j) rfl)
  | succ n ih =>
    have hs (i : I x) (j k : J y) :
        f ((i,k)::List.replicate n (i,j),j) = g ((i,k)::List.replicate n (i,j),j) :=
      h _ (by simp)
    have hd (i : I x) (k : J y) :
        t.plan x y r H n (fun s => f ((i,k)::s.1,s.2)) =
        t.plan x y r H n (fun s => g ((i,k)::s.1,s.2)) :=
      ih _ _ (fun s hl => h _ (by simp [hl]))
    simp only [plan,hs,hd]

end Table
end Fairness8
end

/-! ## Queries -/
/-! A randomized query is chosen using only the local data. The evaluation
functional below supplies both prescribed labels in their joint law. Only
the corrupt party's label is passed to the continuation. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

variable {E : Type}

def valueA (f : E × J y → ℚ) (c : Query I E) : ℚ :=
  ∑ i, ∑ j, t.n c.1 y i j * f (c.2 i,j)

def valueB (f : E × I x → ℚ) (c : Query J E) : ℚ :=
  ∑ i, ∑ j, t.n x c.1 i j * f (c.2 j,i)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem valueA_fixed (f : E × J y → ℚ) (e : E) (z : X) :
    t.valueA y f ⟨z,fun _ => e⟩ = ∑ j, t.d z y j * f (e,j) := by
  rw [valueA,sum_comm]
  simp only [←sum_mul,t.left]

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem valueB_fixed (f : E × I x → ℚ) (e : E) (z : Y) :
    t.valueB x f ⟨z,fun _ => e⟩ = ∑ i, t.c x z i * f (e,i) := by
  simp only [valueB,←sum_mul,t.right]

def requestA (r : ℚ) (K : Matrix (Σ x, I x) X ℚ) (a : Policy (I x)) :
    ℕ → List (I x) → Draw (Query I (Trace (I x)))
  | 0, h, g => ∑ z, uniform X * g ⟨z,fun _ => .completed h⟩
  | n+1, h, g =>
    (r * g ⟨x,fun i => afterA a i (n+1) h⟩ +
      ∑ i, t.p x i * if a h i then requestA r K a n (i::h) g
        else ∑ z, t.beta K x i z * g ⟨z,fun _ => .refused h i⟩) / (1+r)

/-- In Bob's stopping law, h contains observations strictly before the
pending j. In particular the first refusal uses a uniform substitute. -/
def previous (H : Matrix Y (Σ y, J y) ℚ) (h : List (J y)) (w : Y) : ℚ :=
  match h with
  | [] => uniform Y
  | k::_ => t.alpha H y k w

def requestB (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (b : Policy (J y)) :
    ℕ → List (J y) → J y → Draw (Query J (Trace (J y)))
  | 0, h, j, g => ∑ w, t.previous y H h w * g ⟨w,fun _ => .completed (j::h)⟩
  | n+1, h, j, g =>
    if b h j then
      (r * g ⟨y,fun l => afterB b l n (j::h)⟩ +
        ∑ k, t.q y k * requestB r H b n (j::h) k g) / (1+r)
    else ∑ w, t.previous y H h w * g ⟨w,fun _ => .refused h j⟩

theorem previous_prob (rel : Release t.blocks r H K) (h : List (J y)) :
    Prob (t.previous y H h) := by
  cases h with
  | nil => exact unif_prob Y
  | cons k _ => exact t.alpha_prob rel y k

theorem requestA_sample (rel : Release t.blocks r H K) (a : Policy (I x))
    (n : ℕ) (h : List (I x)) : Sample (t.requestA x r K a n h) := by
  induction n generalizing h with
  | zero =>
    exact Sample.choose (E:=Query I (Trace (I x))) _ (unif_prob X) (fun z g => g ⟨z,fun _ => .completed h⟩)
      (fun _ => Sample.pure _)
  | succ n ih =>
    refine Sample.coin (E:=Query I (Trace (I x))) r rel.1 _
      (fun g => ∑ i, t.p x i * if a h i then t.requestA x r K a n (i::h) g
        else ∑ z, t.beta K x i z * g ⟨z,fun _ => .refused h i⟩)
      (Sample.pure (E:=Query I (Trace (I x))) ⟨x,fun i => afterA a i (n+1) h⟩) ?_
    refine Sample.choose _ (t.p_prob x) (fun i g => if a h i then
      t.requestA x r K a n (i::h) g else ∑ z, t.beta K x i z * g ⟨z,fun _ => .refused h i⟩) ?_
    intro i
    cases he : a h i
    · simp only [Bool.false_eq_true,ite_false]
      exact Sample.choose (E:=Query I (Trace (I x))) _ (t.beta_prob rel x i) (fun z g => g ⟨z,fun _ => .refused h i⟩)
        (fun _ => Sample.pure _)
    · exact ih _

theorem requestB_sample (rel : Release t.blocks r H K) (b : Policy (J y))
    (n : ℕ) (h : List (J y)) (j : J y) : Sample (t.requestB y r H b n h j) := by
  induction n generalizing h j with
  | zero =>
    exact Sample.choose (E:=Query J (Trace (J y))) _ (t.previous_prob y rel h)
      (fun w g => g ⟨w,fun _ => .completed (j::h)⟩) (fun _ => Sample.pure _)
  | succ n ih =>
    have hh : t.requestB y r H b (n+1) h j =
        (fun g => if b h j then
          (r * g ⟨y,fun l => afterB b l n (j::h)⟩ +
            ∑ k, t.q y k * t.requestB y r H b n (j::h) k g) / (1+r)
          else ∑ w, t.previous y H h w * g ⟨w,fun _ => .refused h j⟩) := by
      funext g; rw [requestB]
    rw [hh]
    cases he : b h j
    · simp only [Bool.false_eq_true,ite_false]
      exact Sample.choose (E:=Query J (Trace (J y))) _ (t.previous_prob y rel h) (fun w g => g ⟨w,fun _ => .refused h j⟩)
        (fun _ => Sample.pure _)
    · simp only [ite_true]
      exact Sample.coin (E:=Query J (Trace (J y))) r rel.1 _ _ (Sample.pure (E:=Query J (Trace (J y))) ⟨y,fun l => afterB b l n (j::h)⟩)
        (Sample.choose _ (t.q_prob y) _ (ih _))

end Fairness8.Table
end

/-! ## Alice -/
/-! The stopping identity in the distribution of the complete real schedule.
No independent equality on each hidden branch is assumed. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

variable {E : Type}

theorem uniformA (e : E) (f : E × J y → ℚ) :
    ∑ z, uniform X * t.valueA y f ⟨z,fun _ => e⟩ = ∑ j, t.q y j * f (e,j) := by
  simp only [t.valueA_fixed,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul]
  rfl

theorem uniformB (e : E) (f : E × I x → ℚ) :
    ∑ w, uniform Y * t.valueB x f ⟨w,fun _ => e⟩ = ∑ i, t.p x i * f (e,i) := by
  simp only [t.valueB_fixed,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show t.p x i = ∑ w, t.c x w i * uniform Y from rfl]
  simp only [mul_comm (uniform Y)]

theorem refusalA (rel : Release t.blocks r H K) (i : I x) (e : E)
    (f : E × J y → ℚ) :
    r * (∑ j, t.n x y i j * (∑ k, t.q y k * f (e,k))) +
        (∑ j, t.joint H x y i j * f (e,j)) =
    r * (∑ j, t.n x y i j * f (e,j)) +
        t.p x i * ∑ z, t.beta K x i z * t.valueA y f ⟨z,fun _ => e⟩ := by
  rw [←sum_mul,t.right]
  have he :
      ∑ z, t.beta K x i z * t.valueA y f ⟨z,fun _ => e⟩ =
      ∑ j, (∑ z, t.beta K x i z * t.d z y j) * f (e,j) := by
    simp only [t.valueA_fixed,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp only [←sum_mul]
  rw [he]
  simp only [mul_sum,←sum_add_distrib,←mul_assoc]
  refine sum_congr rfl fun j _ => ?_
  have ha := congrArg (fun u => u * f (e,j)) (t.alice_stop rel x y i j)
  simp only [add_mul,mul_sum,sum_mul,←mul_assoc] at ha
  simpa only [sum_mul] using ha

set_option maxHeartbeats 600000 in
theorem alice_schedule (rel : Release t.blocks r H K) (a : Policy (I x))
    (n : ℕ) (h : List (I x)) (f : Trace (I x) × J y → ℚ) :
    t.plan x y r H n (fun s => f (viewA a h s)) =
      t.requestA x r K a n h (t.valueA y f) := by
  induction n generalizing h with
  | zero =>
    rw [plan,requestA,t.uniformA]
    simp only [viewA]
  | succ n ih =>
    rw [plan,requestA]
    have hv : t.valueA y f ⟨x,fun i => afterA a i (n+1) h⟩ =
        ∑ i, ∑ j, t.n x y i j * f (afterA a i (n+1) h,j) := rfl
    rw [hv,mul_sum,mul_sum _ _ r,←sum_add_distrib,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    cases hs : a h i with
    | false =>
      have hc (j : J y) := (t.plan_sample x y rel n).const (f (.refused h i,j))
      simp only [viewA,hs,Bool.false_eq_true,ite_false,afterA,hc]
      exact t.refusalA x y rel i (.refused h i) f
    | true =>
      have hq := (t.q_prob y).2
      have hp := (t.marginals rel x y).2.2 i
      simp only [viewA,hs,ite_true,viewA_true,afterA,←sum_mul,hq,hp,one_mul,ih]

end Fairness8.Table
end

/-! ## Bob -/
/-! Bob sees the current key label before sending. The distribution of the
pending honest backup depends on the previous observation. Factor the
precomputed schedule at the current observation to make this distinction explicit. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}


theorem prior_prob (rel : Release t.blocks r H K) (h : List (J y)) :
    Prob (t.prior x y H h) := by
  cases h with
  | nil => exact t.p_prob x
  | cons k _ =>
    have hm := t.marginals rel x y
    refine ⟨fun i => div_nonneg (hm.1 _ _) (t.q_pos _ _).le,?_⟩
    simp only [prior,←sum_div,hm.2.1,div_self (t.q_pos y k).ne']

theorem previous_value {E : Type} (H : Matrix Y (Σ y, J y) ℚ)
    (h : List (J y)) (e : E) (f : E × I x → ℚ) :
    ∑ w, t.previous y H h w * t.valueB x f ⟨w,fun _ => e⟩ =
      ∑ u, t.prior x y H h u * f (e,u) := by
  cases h with
  | nil => exact t.uniformB x e f
  | cons k v =>
    simp only [t.valueB_fixed,previous,t.bob_prior,substitute,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp only [←sum_mul,mul_comm (t.alpha H y k _)]

theorem headB (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n : ℕ) (h : List (J y))
    (L : Plan (I x) (J y) → ℚ) :
    t.plan x y r H (n+1) L =
      ∑ k, t.q y k * ((r * (∑ i, ∑ j, t.n x y i j *
        L ((i,k)::List.replicate n (i,j),j)) +
        ∑ i, t.prior x y H (k::h) i *
          t.plan x y r H n (fun s => L ((i,k)::s.1,s.2))) / (1+r)) := by
  simp only [plan,←mul_div_assoc,←sum_div,mul_add,sum_add_distrib]
  congr 2
  · have swap (f : I x → J y → J y → ℚ) :
        ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
      rw [sum_comm (f:=fun k i => ∑ j, f i j k)]
      exact sum_congr rfl fun i _ => sum_comm
    simp only [mul_sum]
    rw [swap]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [sum_comm]
    simp only [mul_sum,prior,←mul_assoc,mul_div_cancel₀ _ (t.q_pos y _).ne']

theorem averaged_plan {D : Type} [Fintype D] (rel : Release t.blocks r H K)
    (n : ℕ) (w : D → ℚ) (f : D → Plan (I x) (J y) → ℚ) :
    ∑ k, w k * t.plan x y r H n (f k) =
      t.plan x y r H n (fun s => ∑ k, w k * f k s) := by
  have h := t.plan_sample x y rel n
  rw [h.sum (fun k s => w k * f k s)]
  exact sum_congr rfl fun k _ => (h.smul _ _).symm

set_option maxHeartbeats 850000 in
theorem bob_schedule (rel : Release t.blocks r H K) (n : ℕ) (h : List (J y))
    (b : J y → Policy (J y)) (f : J y → Trace (J y) × I x → ℚ) :
    ∑ u, t.prior x y H h u * t.plan x y r H n (fun s =>
      f (initialB s) (viewB (b (initialB s)) h u s)) =
      ∑ j, t.q y j * t.requestB y r H (b j) n h j (t.valueB x (f j)) := by
  induction n generalizing h b f with
  | zero =>
    simp only [plan,initialB,viewB,requestB,t.previous_value,mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (t.q y _)]
  | succ n ih =>
    rw [t.averaged_plan x y rel (n+1) (t.prior x y H h)
      (fun u s => f (initialB s) (viewB (b (initialB s)) h u s)),t.headB x y r H n h]
    refine sum_congr rfl fun k _ => congrArg (fun c => t.q y k * c) ?_
    have hp := (t.prior_prob x y rel h).2
    cases hs : b k h k with
    | false =>
      let v := ∑ u, t.prior x y H h u * f k (.refused h k,u)
      have hc := (t.plan_sample x y rel n).const v
      have hb := (t.prior_prob x y rel (k::h)).2
      have hn := (t.pair_draw x y).const v
      dsimp only at hn
      simp only [initialB,viewB,hs,Bool.false_eq_true,ite_false,requestB,t.previous_value]
      change (r * (∑ i, ∑ j, t.n x y i j * v) +
        ∑ i, t.prior x y H (k::h) i * t.plan x y r H n (fun _ => v)) / (1+r) = v
      rw [hc,hn,←sum_mul,hb,one_mul,div_eq_iff (by linarith only [rel.1] : 1+r ≠ 0)]
      ring
    | true =>
      simp only [initialB,viewB,hs,ite_true,viewB_true,requestB,←sum_mul,hp,one_mul]
      rw [ih (k::h) (fun _ => b k) (fun _ => f k)]
      rfl

end Fairness8.Table
end

/-! ## Views -/
/-! Release in the authenticated preparation hybrid. A strategy may depend
on the entire supplied local material, private tape, submitted input and
initial backup. The state at preparation can include arbitrary advice.
Blocking after receipt forces a fresh fallback for the honest party. -/
noncomputable section
namespace Fairness8

structure Behavior (U E : Type) where
  block : Bool
  send : Policy U
  record : Trace U → E

def mapQuery {X E V : Type} {I : X → Type} (g : E → V) (c : Query I E) : Query I V :=
  ⟨c.1,g ∘ c.2⟩

namespace Table
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

def releaseA (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n : ℕ) (a : I x → Behavior (I x) E)
    (f : E × J y → ℚ) : ℚ :=
  ∑ u, t.p x u * (if (a u).block then
    ∑ j, t.q y j * f ((a u).record .blocked,j)
  else t.plan x y r H n (fun s =>
    let v := viewA (a u).send [] s
    f ((a u).record v.1,v.2)))

def releaseB (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n : ℕ) (b : J y → Behavior (J y) E)
    (f : E × I x → ℚ) : ℚ :=
  ∑ u, t.p x u * t.plan x y r H n (fun s =>
    let d := b (initialB s)
    if d.block then ∑ i, t.p x i * f (d.record .blocked,i)
    else let v := viewB d.send [] u s
         f (d.record v.1,v.2))

def simulatorA (r : ℚ) (K : Matrix (Σ x, I x) X ℚ) (n : ℕ)
    (a : I x → Behavior (I x) E) : Draw (Query I E) := fun g =>
  ∑ u, t.p x u * (if (a u).block then
     ∑ z, uniform X * g ⟨z,fun _ => (a u).record .blocked⟩
   else t.requestA x r K (a u).send n [] (g ∘ mapQuery (a u).record))

def simulatorB (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n : ℕ)
    (b : J y → Behavior (J y) E) : Draw (Query J E) := fun g =>
  ∑ j, t.q y j * (if (b j).block then
     ∑ w, uniform Y * g ⟨w,fun _ => (b j).record .blocked⟩
   else t.requestB y r H (b j).send n [] j (g ∘ mapQuery (b j).record))

theorem simulatorA_sample (rel : Release t.blocks r H K)
    (n : ℕ) (a : I x → Behavior (I x) E) : Sample (t.simulatorA x r K n a) := by
  unfold simulatorA
  refine Sample.choose _ (t.p_prob x) (fun u g => if (a u).block then
    ∑ z, uniform X * g ⟨z,fun _ => (a u).record .blocked⟩
    else t.requestA x r K (a u).send n [] (g ∘ mapQuery (a u).record)) ?_
  intro u
  cases he : (a u).block
  · exact (t.requestA_sample x rel (a u).send n []).map (mapQuery (a u).record)
  · exact (Sample.average (unif_prob X)).map
      (fun z => (⟨z,fun _ => (a u).record .blocked⟩ : Query I E))

theorem simulatorB_sample (rel : Release t.blocks r H K)
    (n : ℕ) (b : J y → Behavior (J y) E) : Sample (t.simulatorB y r H n b) := by
  unfold simulatorB
  refine Sample.choose _ (t.q_prob y) (fun j g => if (b j).block then
    ∑ w, uniform Y * g ⟨w,fun _ => (b j).record .blocked⟩
    else t.requestB y r H (b j).send n [] j (g ∘ mapQuery (b j).record)) ?_
  intro j
  cases he : (b j).block
  · exact (t.requestB_sample y rel (b j).send n [] j).map (mapQuery (b j).record)
  · exact (Sample.average (unif_prob Y)).map
      (fun w => (⟨w,fun _ => (b j).record .blocked⟩ : Query J E))

theorem simulateA (rel : Release t.blocks r H K) (n : ℕ)
    (a : I x → Behavior (I x) E) (f : E × J y → ℚ) :
    t.releaseA x y r H n a f = t.simulatorA x r K n a (t.valueA y f) := by
  refine sum_congr rfl fun u _ => congrArg (fun c => t.p x u * c) ?_
  cases he : (a u).block
  · exact t.alice_schedule x y rel (a u).send n []
      (fun z => f ((a u).record z.1,z.2))
  · exact (t.uniformA y ((a u).record .blocked) f).symm

theorem simulateB (rel : Release t.blocks r H K) (n : ℕ)
    (b : J y → Behavior (J y) E) (f : E × I x → ℚ) :
    t.releaseB x y r H n b f = t.simulatorB y r H n b (t.valueB x f) := by
  let g (j : J y) (v : Trace (J y) × I x) :=
    if (b j).block then ∑ i, t.p x i * f ((b j).record .blocked,i) else f ((b j).record v.1,v.2)
  refine (t.bob_schedule x y rel n [] (fun j => (b j).send) g).trans ?_
  unfold simulatorB
  refine sum_congr rfl fun j _ => congrArg (fun c => t.q y j * c) ?_
  cases he : (b j).block
  · simp only [g,he,Bool.false_eq_true,ite_false]
    rfl
  · simp only [ite_true,t.uniformB]
    let c := ∑ i, t.p x i * f ((b j).record .blocked,i)
    have hc : t.valueB x (g j) = (fun _ => c) := by
      funext q
      have hh := (t.pair_draw x q.1).const c
      simpa only [valueB,g,he,ite_true,c] using hh
    rw [hc]
    exact (t.requestB_sample y rel (b j).send n [] j).const c

end Table
end Fairness8
end

/-! ## Hybrid -/
/-! A single randomized preparation works for every finite horizon and
every statically corrupted strategy in the authenticated release hybrid. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}


def target (f : I x × J y → ℚ) := ∑ i, ∑ j, t.n x y i j * f (i,j)

def honest (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n : ℕ) : Draw (I x × J y) :=
  fun f => ∑ u, t.p x u * t.plan x y r H n (fun s => f (finalA u s.1,s.2))

theorem honest_sample (rel : Release t.blocks r H K) (n : ℕ) :
    Sample (t.honest x y r H n) :=
  Sample.choose _ (t.p_prob x) (fun u f => t.plan x y r H n (fun s => f (finalA u s.1,s.2)))
    (fun u => (t.plan_sample x y rel n).map (fun s => (finalA u s.1,s.2)))

theorem plan_correct (rel : Release t.blocks r H K) (n : ℕ) (u : I x)
    (f : I x × J y → ℚ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |t.plan x y r H n (fun s => f (finalA u s.1,s.2)) - t.target x y f| ≤ (1 / (1+r)) ^ n := by
  let T := t.target x y f
  induction n generalizing u with
  | zero =>
    have h₁ := (t.plan_sample x y rel 0).interval
      (f:=fun s => f (finalA u s.1,s.2)) (fun _ => hf _)
    have h₂ : 0 ≤ t.target x y f ∧ t.target x y f ≤ 1 := (t.pair_draw x y).interval hf
    rw [pow_zero,abs_le]
    constructor <;> linarith
  | succ n ih =>
    let d := (1/(1+r))^n
    let l (p : I x × J y) := t.plan x y r H n (fun s => f (finalA p.1 s.1,s.2))
    let D := ∑ i, ∑ j, t.joint H x y i j * l (i,j)
    have hd : T - d ≤ D ∧ D ≤ T + d := by
      apply (t.dummy_draw rel x y).interval (f:=l)
      intro p
      have hi : |l p - T| ≤ d := ih p.1
      rw [abs_le] at hi
      constructor <;> linarith
    have he : t.plan x y r H (n+1) (fun s => f (finalA u s.1,s.2)) = (r*T+D)/(1+r) := by
      rw [plan]
      simp only [finalA,finalA_true,←sum_mul,(t.q_prob y).2,one_mul,D,l]
      rfl
    rw [he,pow_succ,← mul_div_assoc,mul_one]
    change |(r*T+D)/(1+r) - T| ≤ d/(1+r)
    rw [div_sub' (show 1+r ≠ 0 by linarith only [rel.1]),abs_div,
      abs_of_pos (show 0 < 1+r by linarith only [rel.1])]
    apply div_le_div_of_nonneg_right _ (by linarith only [rel.1])
    rw [abs_le]
    constructor <;> linarith

theorem honest_correct (rel : Release t.blocks r H K) (n : ℕ)
    (f : I x × J y → ℚ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |t.honest x y r H n f - t.target x y f| ≤ (1 / (1+r)) ^ n := by
  let c := t.target x y f
  let d := (1/(1+r))^n
  have h : c - d ≤ t.honest x y r H n f ∧ t.honest x y r H n f ≤ c + d := by
    apply (Sample.average (t.p_prob x)).interval (f:=fun u =>
      t.plan x y r H n (fun s => f (finalA u s.1,s.2)))
    intro u
    have hi := abs_le.mp (t.plan_correct x y rel n u f hf)
    unfold c d
    constructor <;> linarith
  rw [abs_le]
  unfold c d at h
  constructor <;> linarith

/-- The initial draw includes the substituted input, static strategy and
private material fixed before the initially supplied backup is observed.
It can have arbitrary dependence between those local components. -/
def Hybrid (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) : Prop :=
  0 < r ∧ ∀ n : ℕ,
  (∀ x y, Sample (t.plan x y r H n) ∧ Sample (t.honest x y r H n) ∧
    ∀ f : I x × J y → ℚ, (∀ p, 0 ≤ f p ∧ f p ≤ 1) →
      |t.honest x y r H n f - t.target x y f| ≤ (1/(1+r))^n) ∧
  (∀ (E : Type) (pre : Draw (Σ x, I x → Behavior (I x) E)), Sample pre →
     ∃ S : Draw (Query I E), Sample S ∧ ∀ y (f : E × J y → ℚ),
       pre (fun p => t.releaseA p.1 y r H n p.2 f) = S (t.valueA y f)) ∧
  (∀ (E : Type) (pre : Draw (Σ y, J y → Behavior (J y) E)), Sample pre →
     ∃ S : Draw (Query J E), Sample S ∧ ∀ x (f : E × I x → ℚ),
       pre (fun p => t.releaseB x p.1 r H n p.2 f) = S (t.valueB x f))

theorem hybrid_of_release (rel : Release t.blocks r H K) : t.Hybrid r H := by
  refine ⟨rel.1,fun n => ⟨fun x y =>
    ⟨t.plan_sample x y rel n,t.honest_sample x y rel n,t.honest_correct x y rel n⟩,?_,?_⟩⟩
  · intro E pre hp
    refine ⟨_,hp.bind (fun p => t.simulatorA p.1 r K n p.2)
      (fun p => t.simulatorA_sample _ rel n p.2),?_⟩
    intro y f
    exact congrArg pre (funext fun p => t.simulateA _ y rel n p.2 f)
  · intro E pre hp
    refine ⟨_,hp.bind (fun p => t.simulatorB p.1 r H n p.2)
      (fun p => t.simulatorB_sample _ rel n p.2),?_⟩
    intro x f
    exact congrArg pre (funext fun p => t.simulateB x _ rel n p.2 f)

theorem sufficient (ok : Passes t.C t.D t.N) : ∃ r H, t.Hybrid r H := by
  obtain ⟨r,H,K,rel⟩ := t.certificate.mp ok
  exact ⟨r,H,t.hybrid_of_release rel⟩

end Fairness8.Table
end

/-! ## GameBounds -/
/-! Finite expectation rules for independent material, couplings and
state-preserving sequential replacements. -/
noncomputable section
namespace Fairness8
open Finset Table

namespace Sample
variable {A B : Type} {d : Draw A}

theorem sub (h : Sample d) (f g : A → ℚ) :
    d (fun a => f a - g a) = d f - d g := by
  induction h with
  | pure => rfl
  | choose w _ _ _ ih => simp only [ih,mul_sub,sum_sub_distrib]
  | coin _ _ _ _ _ _ ih ik => simp only [ih,ik]; ring

theorem close (h : Sample d) (f g : A → ℚ) {ε : ℚ}
    (hc : ∀ a, |f a - g a| ≤ ε) : |d f - d g| ≤ ε := by
  rw [←h.sub,abs_le]
  exact h.interval fun a => abs_le.mp (hc a)

theorem couple (h : Sample d) (f g bad : A → ℚ)
    (hc : ∀ a, |f a - g a| ≤ bad a) : |d f - d g| ≤ d bad := by
  rw [←h.sub,abs_le]
  have hneg : d (fun a => -bad a) = -d bad := by
    simpa only [h.const,zero_sub] using h.sub (fun _ => 0) bad
  rw [←hneg]
  exact ⟨h.mono fun a => (abs_le.mp (hc a)).1,h.mono fun a => (abs_le.mp (hc a)).2⟩

theorem swap (h : Sample d) {e : Draw B} (he : Sample e) (f : A → B → ℚ) :
    d (fun a => e (f a)) = e (fun b => d (fun a => f a b)) := by
  induction h with
  | pure => rfl
  | choose w _ _ _ ih =>
    dsimp only
    rw [he.sum (fun i b => w i * _)]
    refine sum_congr rfl fun i _ => ?_
    rw [ih,he.smul]
  | coin r hr l k _ _ ih ik =>
    have aux (p q : B → ℚ) : e (fun b => (r*p b+q b)/(1+r)) =
        (r*e p+e q)/(1+r) := by
      have hadd (u v : B → ℚ) : e (fun b => u b + v b) = e u + e v := by
        have hneg : e (fun b => -v b) = - e v := by
          simpa only [he.const,zero_sub] using he.sub (fun _ => 0) v
        simpa only [hneg,sub_neg_eq_add] using he.sub u (fun b => -v b)
      simp only [div_eq_inv_mul,he.smul,hadd]
    dsimp only
    rw [ih,ik,aux]

end Sample

variable {D : Type} [Fintype D]
def avg (f : D → ℚ) : ℚ := ∑ i, uniform D * f i

theorem avg_law (D : Type) [Fintype D] [Nonempty D] : Sample (avg (D:=D)) :=
  Sample.average (unif_prob D)

theorem avg_perm (σ : D ≃ D) (f : D → ℚ) :
    avg (fun x => f (σ x)) = avg f :=
  Fintype.sum_equiv σ _ _ fun _ => rfl

theorem avg_shift [AddGroup D] (z : D) (f : D → ℚ) :
    avg (fun x => f (z+x)) = avg f := avg_perm (Equiv.addLeft z) f

/-- A deterministic test of a full continuation state may itself launch
a randomized continuation, with arbitrary retained data. -/
theorem postprocess {A B : Type} (p q : Draw A) (k : A → Draw B)
    (hk : ∀ a, Sample (k a)) (ε : ℚ)
    (h : ∀ f, (∀ a, 0 ≤ f a ∧ f a ≤ 1) → |p f - q f| ≤ ε)
    (g : B → ℚ) (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) :
    |p (fun a => k a g) - q (fun a => k a g)| ≤ ε :=
  h _ fun a => (hk a).interval hg

/-- Each hypothesis concerns a single patched execution with the fixed
external distinguisher, including the remainder of the protocol. -/
theorem hybrids (v ε : ℕ → ℚ) (m : ℕ)
    (h : ∀ i < m, |v i - v (i+1)| ≤ ε i) :
    |v 0 - v m| ≤ ∑ i ∈ range m, ε i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    exact (abs_sub_le _ (v m) _).trans
      (add_le_add (ih fun i hi => h i (by omega)) (h m (by omega)))

end Fairness8
end

/-! ## Tickets -/
/-! Realizing a fixed finite rational law by uniform binary blocks.
The common denominator is fixed with the table. -/
noncomputable section
namespace Fairness8.Bits
open Finset Table

abbrev Block (n : ℕ) := Fin n → Bool

variable {D : Type} [Fintype D]

theorem counts (w : D → ℚ) (hw : Prob w) :
    ∃ (N : ℕ) (b : D → ℕ), 0 < N ∧ ∑ i, b i = N ∧
      ∀ i, (b i : ℚ) = N * w i := by
  classical
  let N := ∏ i, (w i).den
  have hp : 0 < N := prod_pos fun i _ => (w i).den_pos
  have hc (i : D) : ∃ b : ℕ, (b : ℚ) = N * w i := by
    have hd : (w i).den ∣ N := dvd_prod_of_mem (fun j => (w j).den) (mem_univ i)
    obtain ⟨k,hk⟩ := hd
    refine ⟨k * (w i).num.toNat, ?_⟩
    have hi : ((w i).num.toNat : ℚ) = ((w i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw.1 i))
    rw [hk,Nat.cast_mul,Nat.cast_mul,hi]
    have he := (div_eq_iff (by exact_mod_cast (w i).den_pos.ne' :
      ((w i).den : ℚ) ≠ 0)).mp (Rat.num_div_den (w i))
    rw [he]
    ring
  choose b hb using hc
  refine ⟨N,b,hp,?_,hb⟩
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.cast_sum]
  simp only [hb,←mul_sum,hw.2,mul_one]

theorem block_size (N : ℕ) (hp : 0 < N) :
    ∃ k : ℕ, N ≤ 2^k ∧ 2^k < 2*N := by
  by_cases he : N = 1
  · subst N
    exact ⟨0,by norm_num,by norm_num⟩
  have hh : 1 < N := by omega
  let k := Nat.clog 2 N
  have hk : N ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hu : 2^(k.pred) < N := Nat.pow_pred_clog_lt_self 2 hh
  have hne : k ≠ 0 := by intro h; rw [h,pow_zero] at hk; omega
  refine ⟨k,hk,?_⟩
  nth_rw 1 [←Nat.succ_pred_eq_of_ne_zero hne]
  rw [pow_succ]
  omega

theorem trial (w : D → ℚ) (hw : Prob w) :
    ∃ (k : ℕ) (decode : Block k → Option D) (p : ℚ), 1/2 ≤ p ∧ p ≤ 1 ∧
      ∀ (f : D → ℚ) (r : ℚ), avg (fun b => (Option.map f (decode b)).getD r) =
        p * (∑ i, w i * f i) + (1-p) * r := by
  classical
  obtain ⟨N,b,hp,hs,hb⟩ := counts w hw
  obtain ⟨k,hk,hu⟩ := block_size N hp
  let R := 2^k - N
  let A := (Σ i, Fin (b i)) ⊕ Fin R
  have ha : Fintype.card A = Fintype.card (Block k) := by
    simp only [A,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,hs,R]
    omega
  let e : Block k ≃ A := Fintype.equivOfCardEq ha.symm
  let key : A → Option D := Sum.elim (fun i => some i.1) (fun _ => none)
  let B : ℚ := Fintype.card (Block k)
  have hB : B = (2^k : ℕ) := by simp [B,Block]
  have hpos : 0 < B := by rw [hB]; positivity
  have hR : (R : ℚ) = B - N := by rw [hB]; exact Nat.cast_sub hk
  refine ⟨k,key ∘ e,N/B,?_,?_,?_⟩
  · rw [le_div_iff₀ hpos]
    have h : B < 2*N := by rw [hB]; exact_mod_cast hu
    linarith
  · rw [div_le_iff₀ hpos,one_mul,hB]
    exact_mod_cast hk
  · intro f r
    let L (a : A) := ((key a).map f).getD r
    change (∑ x, B⁻¹ * L (e x)) = _
    rw [←mul_sum, Fintype.sum_equiv e _ L (fun _ => rfl)]
    have he : (∑ a, L a) = N * (∑ i, w i * f i) + R * r := by
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      simp only [L,key,Sum.elim_inl,Sum.elim_inr,Option.map_some,Option.getD_some,
        Option.map_none,Option.getD_none,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb,
        mul_sum,mul_assoc]
    rw [he,hR]
    field_simp

end Fairness8.Bits
end

/-! ## BitCompiler -/
/-! Every branch uses at most the indicated number of draws. A binary step
is one uniform bit block of a fixed width at that vertex. Rational choices
can be approximated before conditioning on an adaptive continuation. -/
noncomputable section
namespace Fairness8.Bits
open Finset

inductive Binary {E : Type} : ℕ → Draw E → Prop
  | pure (e : E) (n : ℕ) : Binary n (fun f => f e)
  | step {n k : ℕ} (l : Block k → Draw E) (h : ∀ b, Binary n (l b)) :
      Binary (n+1) (fun f => avg (fun b => l b f))
  | pad {n m : ℕ} {l : Draw E} (h : Binary n l) (hm : n ≤ m) : Binary m l

inductive Calls {E : Type} : ℕ → Draw E → Prop
  | pure (e : E) (n : ℕ) : Calls n (fun f => f e)
  | draw {n : ℕ} {D : Type} [Fintype D] (w : D → ℚ) (hw : Prob w) (l : D → Draw E)
      (h : ∀ d, Calls n (l d)) : Calls (n+1) (fun f => ∑ d, w d * l d f)
  | pad {n m : ℕ} {l : Draw E} (h : Calls n l) (hm : n ≤ m) : Calls m l

variable {E D : Type} {k n : ℕ} {l : Draw E}

theorem Binary.sample (h : Binary n l) : Sample l := by
  induction h with
  | pure => exact Sample.pure _
  | step l _ ih => exact (avg_law _).bind l ih
  | pad _ _ ih => exact ih

theorem Calls.sample (h : Calls n l) : Sample l := by
  induction h with
  | pure => exact Sample.pure _
  | draw w hw l _ ih => exact Sample.choose w hw l ih
  | pad _ _ ih => exact ih

def capped (decode : Block k → Option D) (d₀ : D) (c : D → Draw E) : ℕ → Draw E
  | 0 => c d₀
  | m+1 => fun f => avg (fun b => ((decode b).map (fun d => c d f)).getD (capped decode d₀ c m f))

theorem binary_capped (decode : Block k → Option D) (d₀ : D)
    (c : D → Draw E) (h : ∀ d, Binary n (c d)) (m : ℕ) :
    Binary (n+m) (capped decode d₀ c m) := by
  induction m with
  | zero => exact h d₀
  | succ m ih =>
    refine Binary.step (fun b f =>
      ((decode b).map (fun d => c d f)).getD (capped decode d₀ c m f)) ?_
    intro b
    cases he : decode b with
    | none => exact ih
    | some d => exact (h d).pad (Nat.le_add_right n m)

variable [Fintype D]

theorem cap_bound (w : D → ℚ) (hw : Prob w) (decode : Block k → Option D) (p : ℚ)
    (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (h : ∀ (f : D → ℚ) (r : ℚ), avg (fun b => (Option.map f (decode b)).getD r) =
        p * (∑ i, w i * f i) + (1-p) * r)
    (d₀ : D) (c : D → Draw E) (hc : ∀ d, Sample (c d)) (m : ℕ)
    (f : E → ℚ) (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) :
    |capped decode d₀ c m f - ∑ d, w d * c d f| ≤ (1/2:ℚ)^m := by
  let V := ∑ d, w d * c d f
  induction m with
  | zero =>
    have hi := (hc d₀).interval hf
    have hj : 0 ≤ V ∧ V ≤ 1 :=
      (Sample.average hw).interval (f:=fun d => c d f) (fun d => (hc d).interval hf)
    change |c d₀ f - V| ≤ _
    rw [pow_zero,abs_le]
    constructor <;> linarith
  | succ m ih =>
    simp only [capped,h]
    rw [show p * V + (1-p) * capped decode d₀ c m f - V =
      (1-p) * (capped decode d₀ c m f - V) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp'),
      pow_succ,mul_comm ((1/2:ℚ)^m)]
    exact mul_le_mul (by linarith : 1-p ≤ 1/2) ih (abs_nonneg _) (by norm_num)

theorem Calls.compile (h : Calls n l) (m : ℕ) :
    ∃ b : Draw E, Binary (n*m) b ∧ ∀ f : E → ℚ, (∀ e, 0 ≤ f e ∧ f e ≤ 1) →
      |b f - l f| ≤ n * (1/2:ℚ)^m := by
  induction h with
  | pure e n =>
    refine ⟨_,Binary.pure e _,fun f _ => ?_⟩
    rw [sub_self,abs_zero]
    positivity
  | @pad n r l _ hm ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨b,hb.pad (Nat.mul_le_mul_right _ hm),fun f hf => (he f hf).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
  | @draw n D _ w hw l _ ih =>
    choose c hc hh using ih
    obtain ⟨k,dec,p,hp,hp',ht⟩ := trial w hw
    have hn : Nonempty D := by
      by_contra! he
      simpa using hw.2
    obtain ⟨d₀⟩ := hn
    rw [Nat.succ_mul]
    refine ⟨_,binary_capped dec d₀ c hc m,fun f hf => ?_⟩
    have h₁ := cap_bound w hw dec p hp hp' ht d₀ c (fun d => (hc d).sample) m f hf
    have h₂ := (Sample.average hw).close (fun d => c d f) (fun d => l d f)
      (fun d => hh d f hf)
    refine (abs_sub_le _ (∑ d, w d * c d f) _).trans ((add_le_add h₁ h₂).trans ?_)
    push_cast
    exact le_of_eq (by ring)

end Fairness8.Bits
end

/-! ## Packets -/
/-! A complete vector of independently masked, authenticated packets.
The index set is the set of outbound slots for the corrupt party. Incoming
keys are independent and may be held fixed by the test. -/
noncomputable section
namespace Fairness8.Packet
open Finset Table

variable {D C T : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype T] [DecidableEq T] [AddCommGroup C] [AddCommGroup T]

abbrev Keys (D C T : Type) := (D → C) × (D → C → T)
abbrev Public (D C T : Type) := (D → C) × (D → T)

def random : Draw (Keys D C T) := fun f => avg fun r => avg fun u => f (r,u)
def plain : Draw (Public D C T) := fun f => avg fun c => avg fun v => f (c,v)

def tags (c : D → C) (u : D → C → T) (i : D) : T := u i (c i)
def visible (z : D → C) (k : Keys D C T) : Public D C T :=
  (z+k.1,tags (z+k.1) k.2)

def wire (p : Public D C T) (i : D) : C × T := (p.1 i,p.2 i)

/-- Padded invalid encodings are filtered by the decoder. -/
def check (k : Keys D C T) (i : D) (p : C × T) : Option C :=
  if k.2 i p.1 = p.2 then some (p.1 - k.1 i) else none

omit [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C] [Fintype T] [AddCommGroup T] in
theorem correct (z : D → C) (k : Keys D C T) (i : D) :
    check k i (wire (visible z k) i) = some (z i) := by
  simp [check,visible,wire,tags]

omit [DecidableEq T] in
theorem random_sample : Sample (random (D:=D) (C:=C) (T:=T)) :=
  (avg_law (D → C)).bind (fun r f => avg fun u => f (r,u))
    (fun r => (avg_law (D → C → T)).map (fun u => (r,u)))

omit [DecidableEq T] [DecidableEq C] in
theorem plain_sample : Sample (plain (D:=D) (C:=C) (T:=T)) :=
  (avg_law (D → C)).bind (fun c f => avg fun v => f (c,v))
    (fun c => (avg_law (D → T)).map (fun v => (c,v)))

omit [DecidableEq T] [AddCommGroup C] in
theorem vector_tags (c : D → C) (f : (D → T) → ℚ) :
    avg (fun u => f (tags c u)) = avg f := by
  let shift (v : D → T) : D → C → T := fun i _ => v i
  have h (v : D → T) :
      avg (fun u => f (v + tags c u)) = avg (fun u => f (tags c u)) :=
    avg_shift (shift v) (fun u => f (tags c u))
  have g (u : D → C → T) : avg (fun v => f (v + tags c u)) = avg f :=
    avg_perm (Equiv.addRight (tags c u)) f
  have e := (avg_law (D → T)).swap (avg_law (D → C → T))
    (fun v u => f (v + tags c u))
  simp only [g,h,(avg_law _).const] at e
  exact e

omit [DecidableEq T] in
theorem hide (z : D → C) (f : Public D C T → ℚ) :
    random (fun k => f (visible z k)) = plain f := by
  have h (r : D → C) :
      avg (fun u => f (visible z (r,u))) = avg (fun v => f (z+r,v)) :=
    vector_tags (z+r) (fun v => f (z+r,v))
  simp only [random,h]
  exact avg_shift z (fun c => avg fun v => f (c,v))

/-- The first attempted change can depend on every supplied packet, even
the ones for future rounds. The tag for a changed word is still hidden. -/
abbrev Attempt (D C T : Type) := Public D C T → Option (D × C × T)

def succeeds (a : Attempt D C T) (c : D → C) (u : D → C → T) : ℚ :=
  match a (c,tags c u) with
  | none => 0
  | some (i,w,v) => if w ≠ c i ∧ u i w = v then 1 else 0

def tweak (c : D → C) (δ : T) : D → C → T := fun i w => if w = c i then 0 else δ

omit [Fintype D] [DecidableEq D] [Fintype C] [AddCommGroup C] in
theorem guess (a : Attempt D C T) (c : D → C) (u : D → C → T) :
    avg (fun δ => succeeds a c (tweak c δ + u)) ≤ uniform T := by
  have ht (δ : T) : tags c (tweak c δ + u) = tags c u := by
    ext i
    simp [tags,tweak]
  simp only [succeeds,ht]
  cases ha : a (c,tags c u) with
  | none => simpa only [(avg_law T).const] using (unifPos T).le
  | some v =>
    rcases v with ⟨i,w,v⟩
    by_cases he : w = c i
    · simp only [he,ne_eq,not_true_eq_false,false_and,ite_false,(avg_law T).const]
      exact (unifPos T).le
    · have hs (δ : T) : (tweak c δ + u) i w = v ↔ δ = v - u i w := by
        simp [tweak,he,eq_sub_iff_add_eq]
      simp only [hs]
      simp [avg,he]

omit [AddCommGroup C] in
theorem first_guess (a : Attempt D C T) (c : D → C) :
    avg (fun u => succeeds a c u) ≤ uniform T := by
  have h (δ : T) : avg (fun u => succeeds a c (tweak c δ + u)) = avg (fun u => succeeds a c u) :=
    avg_shift _ _
  have ht := (avg_law T).swap (avg_law (D → C → T))
    (fun δ u => succeeds a c (tweak c δ + u))
  simp only [h,(avg_law T).const] at ht
  rw [ht]
  exact ((avg_law _).mono (guess a c)).trans_eq ((avg_law _).const _)

theorem forgery (a : Attempt D C T) (z : D → C) :
    random (fun k => succeeds a (z+k.1) k.2) ≤ uniform T :=
  ((avg_law _).mono (fun r => first_guess a (z+r))).trans_eq ((avg_law _).const _)

end Fairness8.Packet
end

/-! ## Authentication -/
/-! Reject every altered release in a comparison game. A valid alteration
must guess a fresh tag. There is just one first attempt in the comparison
game, and its entire continuation can be arbitrary upon success. -/
noncomputable section
namespace Fairness8.Packet
open Finset Table

variable {D C T S : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype T] [DecidableEq T] [AddCommGroup C] [AddCommGroup T]

omit [Fintype D] [DecidableEq D] [Fintype C] [Fintype T] [AddCommGroup T] in
theorem altered (a : Attempt D C T) (z : D → C) (k : Keys D C T)
    (i : D) (p : C × T) (ha : a (visible z k) = some (i,p))
    (hd : p ≠ wire (visible z k) i) (ok : check k i p ≠ none) :
    succeeds a (z+k.1) k.2 = 1 := by
  have hv : k.2 i p.1 = p.2 := by
    by_contra h
    exact ok (by simp [check,h])
  have he : p.1 ≠ (z+k.1) i := by
    intro eq
    apply hd
    exact Prod.ext eq (by simp only [wire,visible,tags,←eq,hv])
  rw [succeeds]
  change a (z+k.1,tags (z+k.1) k.2) = some (i,p) at ha
  rw [ha]
  exact ite_eq_left ⟨he,hv⟩

def patched (z : D → C) (a : Attempt D C T)
    (good : Public D C T → ℚ) (bad : Keys D C T → ℚ) (k : Keys D C T) : ℚ :=
  if succeeds a (z+k.1) k.2 = 1 then bad k else good (visible z k)

theorem compare (z : D → C) (a : Attempt D C T)
    (good : Public D C T → ℚ) (bad : Keys D C T → ℚ)
    (hg : ∀ p, 0 ≤ good p ∧ good p ≤ 1) (hb : ∀ k, 0 ≤ bad k ∧ bad k ≤ 1) :
    |random (patched z a good bad) - plain good| ≤ uniform T := by
  rw [←hide z good]
  apply le_trans _ (forgery a z)
  apply random_sample.couple
  intro k
  unfold patched
  split
  · rename_i h
    rw [h,abs_le]
    constructor <;> linarith only [hg (visible z k),hb k]
  · rw [sub_self,abs_zero]
    unfold succeeds
    split
    · exact le_rfl
    · split <;> norm_num

/-- Secrets include the complete schedule and any independent incoming
material. The attempt may inspect every outbound packet and may even
depend on the fixed secret. -/
theorem integrate (d : Draw S) (hd : Sample d) (z : S → D → C)
    (a : S → Attempt D C T) (good : S → Public D C T → ℚ) (bad : S → Keys D C T → ℚ)
    (hg : ∀ s p, 0 ≤ good s p ∧ good s p ≤ 1)
    (hb : ∀ s k, 0 ≤ bad s k ∧ bad s k ≤ 1) :
    |d (fun s => random (patched (z s) (a s) (good s) (bad s))) -
      plain (fun p => d (fun s => good s p))| ≤ uniform T := by
  rw [←hd.swap plain_sample good]
  exact hd.close _ _ fun s => compare _ _ _ _ (hg s) (hb s)

end Fairness8.Packet
end

/-! ## Delivered -/
/-! Integrate authentication into the two one-call simulations. The visible
sender material drives the strategy. The attempt may depend on the full
prepared schedule, but the comparison strategy sees only its own view. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

open Packet
variable {E D C T : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype T] [DecidableEq T] [AddCommGroup C] [AddCommGroup T]

abbrev Bundle (U V : Type) := U × Plan U V

def prepare (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n : ℕ) :
    Draw (Bundle (I x) (J y)) :=
  fun f => ∑ u, t.p x u * t.plan x y r H n (fun s => f (u,s))

theorem prepare_sample (rel : Release t.blocks r H K) (n : ℕ) :
    Sample (t.prepare x y r H n) :=
  Sample.choose _ (t.p_prob x) (fun u f => t.plan x y r H n (fun s => f (u,s)))
    (fun u => (t.plan_sample x y rel n).map (fun s => (u,s)))

def payA (a : Public D C T → I x → Behavior (I x) E) (f : E × J y → ℚ)
    (s : Bundle (I x) (J y)) (p : Public D C T) : ℚ :=
  let d := a p s.1
  if d.block then ∑ j, t.q y j * f (d.record .blocked,j)
  else let v := viewA d.send [] s.2
       f (d.record v.1,v.2)

def payB (b : Public D C T → J y → Behavior (J y) E) (f : E × I x → ℚ)
    (s : Bundle (I x) (J y)) (p : Public D C T) : ℚ :=
  let d := b p (initialB s.2)
  if d.block then ∑ i, t.p x i * f (d.record .blocked,i)
  else let v := viewB d.send [] s.1 s.2
       f (d.record v.1,v.2)

theorem senderA (rel : Release t.blocks r H K) (n : ℕ)
    (a : Public D C T → I x → Behavior (I x) E) :
    ∃ S : Draw (Query I E), Sample S ∧
    (∀ g, S g = plain (fun p => t.simulatorA x r K n (a p) g)) ∧
    ∀ y (f : E × J y → ℚ) (z : Bundle (I x) (J y) → D → C)
      (attempt : Bundle (I x) (J y) → Attempt D C T)
      (bad : Bundle (I x) (J y) → Keys D C T → ℚ),
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) → (∀ s k, 0 ≤ bad s k ∧ bad s k ≤ 1) →
      |t.prepare x y r H n (fun s =>
        random (patched (z s) (attempt s) (t.payA x y a f s) (bad s))) -
        S (t.valueA y f)| ≤ uniform T := by
  refine ⟨_,plain_sample.bind (fun p => t.simulatorA x r K n (a p))
    (fun p => t.simulatorA_sample x rel n _),fun _ => rfl,?_⟩
  intro y f z attempt bad hf hb
  have he (p : Public D C T) :
      t.prepare x y r H n (fun s => t.payA x y a f s p) =
        t.simulatorA x r K n (a p) (t.valueA y f) := by
    rw [←t.simulateA x y rel]
    unfold prepare releaseA
    refine sum_congr rfl fun u _ => ?_
    unfold payA
    dsimp only
    by_cases ha : (a p u).block = true
    · simp only [ite_eq_left ha,(t.plan_sample x y rel n).const]
    · simp only [ite_eq_right ha]
  simp only [←he]
  refine integrate _ (t.prepare_sample x y rel n) z attempt (t.payA x y a f) bad ?_ hb
  intro s p
  unfold payA
  dsimp only
  split
  · exact (Sample.average (t.q_prob y)).interval (f:=fun j => f ((a p s.1).record .blocked,j))
      (fun _ => hf _)
  · exact hf _

theorem senderB (rel : Release t.blocks r H K) (n : ℕ)
    (b : Public D C T → J y → Behavior (J y) E) :
    ∃ S : Draw (Query J E), Sample S ∧
    (∀ g, S g = plain (fun p => t.simulatorB y r H n (b p) g)) ∧
    ∀ x (f : E × I x → ℚ) (z : Bundle (I x) (J y) → D → C)
      (attempt : Bundle (I x) (J y) → Attempt D C T)
      (bad : Bundle (I x) (J y) → Keys D C T → ℚ),
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) → (∀ s k, 0 ≤ bad s k ∧ bad s k ≤ 1) →
      |t.prepare x y r H n (fun s =>
        random (patched (z s) (attempt s) (t.payB x y b f s) (bad s))) -
        S (t.valueB x f)| ≤ uniform T := by
  refine ⟨_,plain_sample.bind (fun p => t.simulatorB y r H n (b p))
    (fun p => t.simulatorB_sample y rel n _),fun _ => rfl,?_⟩
  intro x f z attempt bad hf hb
  simp only [←t.simulateB x y rel]
  refine integrate _ (t.prepare_sample x y rel n) z attempt (t.payB x y b f) bad ?_ hb
  intro s p
  unfold payB
  dsimp only
  split
  · exact (Sample.average (t.p_prob x)).interval
      (f:=fun i => f ((b p (initialB s.2)).record .blocked,i)) (fun _ => hf _)
  · exact hf _

end Fairness8.Table
end

/-! ## DrawCount -/
/-! Explicit bounds on the number of non-dyadic draws. Masks and independent
tags use a separate uniform binary tape when their alphabets are bit strings. -/
noncomputable section
namespace Fairness8.Bits.Calls
open Finset

variable {E V : Type} {l : Draw E} {n : ℕ}

theorem map (h : Calls n l) (g : E → V) : Calls n (fun f => l (fun e => f (g e))) := by
  induction h with
  | pure => exact Calls.pure _ _
  | pad _ hm ih => exact ih.pad hm
  | draw w hw l _ ih => exact Calls.draw w hw (fun d f => l d (fun e => f (g e))) ih

theorem coin (r : ℚ) (hr : 0 < r) (l k : Draw E)
    (hl : Calls n l) (hk : Calls n k) : Calls (n+1) (fun f => (r*l f + k f)/(1+r)) := by
  let w (b : Bool) := if b then r/(1+r) else 1/(1+r)
  have hd : 0 < 1+r := by linarith
  have hw : Prob w := by
    constructor
    · intro b
      cases b <;> simp only [w,ite_true,Bool.false_eq_true,ite_false] <;> positivity
    · rw [Fintype.sum_bool]
      simp only [w,ite_true,Bool.false_eq_true,ite_false,←add_div]
      rw [add_comm r,div_self hd.ne']
  let q (b : Bool) := if b then l else k
  have he : (fun f => (r*l f + k f)/(1+r)) = (fun f => ∑ b, w b * q b f) := by
    funext f
    rw [Fintype.sum_bool]
    simp only [w,q,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [he]
  exact Calls.draw _ hw q (by rintro (_|_); exact hk; exact hl)

theorem paired {A B : Type} [Fintype A] [Fintype B] (w : A → B → ℚ)
    (hn : ∀ i j, 0 ≤ w i j) (hw : ∑ i, ∑ j, w i j = 1)
    (d : A → B → Draw E) (hd : ∀ i j, Calls n (d i j)) :
    Calls (n+1) (fun f => ∑ i, ∑ j, w i j * d i j f) := by
  have hp : Prob (fun p : A × B => w p.1 p.2) :=
    ⟨fun _ => hn _ _,by rw [Fintype.sum_prod_type]; exact hw⟩
  simpa only [Fintype.sum_prod_type] using
    Calls.draw _ hp (fun p => d p.1 p.2) (fun _ => hd _ _)

end Fairness8.Bits.Calls

namespace Fairness8.Table
open Bits
variable {X Y E : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

theorem plan_calls (rel : Release t.blocks r H K) (n : ℕ) :
    Calls (2*n+1) (t.plan x y r H n) := by
  induction n with
  | zero =>
    exact Calls.draw _ (t.q_prob y) (fun j f => f ([],j)) (fun j => Calls.pure ([],j) 0)
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    have special := Calls.paired (E:=Plan (I x) (J y)) (n:=2*n+1) (t.n x y)
      (t.nonnegative x y) (by simp only [t.right,t.sumC])
      (fun i j f => ∑ k, t.q y k * f ((i,k)::List.replicate n (i,j),j))
      (fun i j => Calls.draw _ (t.q_prob y) (fun k f =>
        f ((i,k)::List.replicate n (i,j),j)) (fun _ => Calls.pure _ _))
    obtain ⟨hn,_,hp⟩ := t.marginals rel x y
    have dummy := Calls.paired (E:=Plan (I x) (J y)) (n:=2*n+1) (t.joint H x y)
      hn (by simp only [hp,(t.p_prob x).2])
      (fun i k f => t.plan x y r H n (fun s => f ((i,k)::s.1,s.2)))
      (fun i k => ih.map (fun s => ((i,k)::s.1,s.2)))
    exact Calls.coin r rel.1 _ _ special dummy

theorem prepare_calls (rel : Release t.blocks r H K) (n : ℕ) :
    Calls (2*n+2) (t.prepare x y r H n) :=
  Calls.draw _ (t.p_prob x) (fun u f => t.plan x y r H n (fun s => f (u,s)))
    (fun u => (t.plan_calls x y rel n).map (fun s => (u,s)))

theorem queryA_calls (rel : Release t.blocks r H K) (a : Policy (I x))
    (n : ℕ) (h : List (I x)) : Calls (2*n+1) (t.requestA x r K a n h) := by
  induction n generalizing h with
  | zero =>
    exact Calls.draw (E:=Query I (Trace (I x))) _ (unif_prob X) (fun z g => g ⟨z,fun _ => .completed h⟩)
      (fun _ => Calls.pure _ 0)
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    refine Calls.coin (E:=Query I (Trace (I x))) r rel.1 _
      (fun g => ∑ i, t.p x i * if a h i then t.requestA x r K a n (i::h) g
        else ∑ z, t.beta K x i z * g ⟨z,fun _ => .refused h i⟩)
      (Calls.pure (E:=Query I (Trace (I x))) ⟨x,fun i => afterA a i (n+1) h⟩ _) ?_
    refine Calls.draw _ (t.p_prob x) (fun i g => if a h i then
      t.requestA x r K a n (i::h) g else ∑ z, t.beta K x i z * g ⟨z,fun _ => .refused h i⟩) ?_
    intro i
    cases he : a h i
    · simp only [Bool.false_eq_true,ite_false]
      exact Calls.draw (E:=Query I (Trace (I x))) _ (t.beta_prob rel x i)
        (fun z g => g ⟨z,fun _ => .refused h i⟩) (fun _ => Calls.pure _ _)
    · exact ih _

theorem queryB_calls (rel : Release t.blocks r H K) (b : Policy (J y))
    (n : ℕ) (h : List (J y)) (j : J y) : Calls (2*n+1) (t.requestB y r H b n h j) := by
  induction n generalizing h j with
  | zero =>
    exact Calls.draw (E:=Query J (Trace (J y))) _ (t.previous_prob y rel h)
      (fun w g => g ⟨w,fun _ => .completed (j::h)⟩) (fun _ => Calls.pure _ 0)
  | succ n ih =>
    have hh : t.requestB y r H b (n+1) h j =
        (fun g => if b h j then
          (r * g ⟨y,fun l => afterB b l n (j::h)⟩ +
            ∑ k, t.q y k * t.requestB y r H b n (j::h) k g) / (1+r)
          else ∑ w, t.previous y H h w * g ⟨w,fun _ => .refused h j⟩) := by
      funext g; rw [requestB]
    rw [hh,show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    cases he : b h j
    · simp only [Bool.false_eq_true,ite_false]
      exact Calls.draw (E:=Query J (Trace (J y))) _ (t.previous_prob y rel h)
        (fun w g => g ⟨w,fun _ => .refused h j⟩) (fun _ => Calls.pure _ _)
    · simp only [ite_true]
      exact Calls.coin (E:=Query J (Trace (J y))) r rel.1 _ _
        (Calls.pure (E:=Query J (Trace (J y))) ⟨y,fun l => afterB b l n (j::h)⟩ _)
        (Calls.draw _ (t.q_prob y) _ (ih _))

theorem simulatorA_calls (rel : Release t.blocks r H K)
    (n : ℕ) (a : I x → Behavior (I x) E) : Calls (2*n+2) (t.simulatorA x r K n a) := by
  unfold simulatorA
  refine Calls.draw _ (t.p_prob x) (fun u g => if (a u).block then
    ∑ z, uniform X * g ⟨z,fun _ => (a u).record .blocked⟩
    else t.requestA x r K (a u).send n [] (g ∘ mapQuery (a u).record)) ?_
  intro u
  cases he : (a u).block
  · exact (t.queryA_calls x rel (a u).send n []).map (mapQuery (a u).record)
  · exact Calls.draw (E:=Query I E) _ (unif_prob X) (fun z g => g ⟨z,fun _ => (a u).record .blocked⟩)
      (fun _ => Calls.pure _ _)

theorem simulatorB_calls (rel : Release t.blocks r H K)
    (n : ℕ) (b : J y → Behavior (J y) E) : Calls (2*n+2) (t.simulatorB y r H n b) := by
  unfold simulatorB
  refine Calls.draw _ (t.q_prob y) (fun j g => if (b j).block then
    ∑ w, uniform Y * g ⟨w,fun _ => (b j).record .blocked⟩
    else t.requestB y r H (b j).send n [] j (g ∘ mapQuery (b j).record)) ?_
  intro j
  cases he : (b j).block
  · exact (t.queryB_calls y rel (b j).send n [] j).map (mapQuery (b j).record)
  · exact Calls.draw (E:=Query J E) _ (unif_prob Y) (fun w g => g ⟨w,fun _ => (b j).record .blocked⟩)
      (fun _ => Calls.pure _ _)

end Fairness8.Table
end

/-! ## Transfer -/
/-! Quantitative transfer through rational sampling, authentication and
single-call replacements. The last hypotheses are explicit per-context
cryptographic advantages for the given external test. -/
noncomputable section
namespace Fairness8
open Bits Packet Finset Table

def UnitTest {S : Type} (f : S → ℚ) := ∀ s, 0 ≤ f s ∧ f s ≤ 1

def loss (d m : ℕ) : ℚ := d * (1/2:ℚ)^m

structure Approx {S : Type} (L : Draw S) (d m : ℕ) (B : Draw S) : Prop where
  binary : Binary (d*m) B
  close : ∀ f, UnitTest f → |B f - L f| ≤ loss d m

theorem approximate {S : Type} {L : Draw S} {d : ℕ} (h : Calls d L) (m : ℕ) :
    ∃ B, Approx L d m B := by
  obtain ⟨B,hb,he⟩ := h.compile m
  exact ⟨B,hb,he⟩

namespace Packet
variable {D C T S Q : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype T] [DecidableEq T] [AddCommGroup C] [AddCommGroup T]

def game (L : Draw S) (z : S → D → C) (a : S → Attempt D C T)
    (pay : S → Public D C T → ℚ) (bad : S → Keys D C T → ℚ) : ℚ :=
  L (fun s => random (patched (z s) (a s) (pay s) (bad s)))

theorem game_rounding {L B : Draw S} {d m : ℕ} (h : Approx L d m B)
    (z : S → D → C) (a : S → Attempt D C T)
    (pay pay' : S → Public D C T → ℚ) (bad : S → Keys D C T → ℚ)
    (hg : ∀ s, UnitTest (pay s)) (hb : ∀ s, UnitTest (bad s))
    (hf : ∀ s p, |pay' s p - pay s p| ≤ (1/2:ℚ)^m) :
    |game B z a pay' bad - game L z a pay bad| ≤ (1/2:ℚ)^m + loss d m := by
  refine (abs_sub_le _ (game B z a pay bad) _).trans (add_le_add ?_ ?_)
  · apply h.binary.sample.close
    intro s
    apply random_sample.close
    intro k
    unfold patched
    split
    · rw [sub_self,abs_zero]; positivity
    · exact hf s _
  · apply h.close
    intro s
    apply random_sample.interval
    intro k
    unfold patched
    split
    · exact hb _ _
    · exact hg _ _

/-- The chain of adjacent comparisons is the external implementation
boundary. Values v(i) include the entire retained state and continuation. -/
theorem transfer {L B : Draw S} {d m : ℕ} (h : Approx L d m B)
    {q q' : Public D C T → Draw Q} (hs : ∀ p, Approx (q p) d m (q' p))
    (test : Q → ℚ) (ht : UnitTest test)
    (z : S → D → C) (a : S → Attempt D C T)
    (pay pay' : S → Public D C T → ℚ) (bad : S → Keys D C T → ℚ)
    (hg : ∀ s, UnitTest (pay s)) (hb : ∀ s, UnitTest (bad s))
    (hf : ∀ s p, |pay' s p - pay s p| ≤ (1/2:ℚ)^m)
    (hsec : |game L z a pay bad - plain (fun p => q p test)| ≤ uniform T)
    (v ε : ℕ → ℚ) (b : ℕ) (hend : v b = game B z a pay' bad)
    (hstep : ∀ i < b, |v i - v (i+1)| ≤ ε i) :
    |v 0 - plain (fun p => q' p test)| ≤
    (∑ i ∈ range b, ε i) + uniform T + ((2*d+1 : ℕ) : ℚ) * (1/2:ℚ)^m := by
  have hreal := hybrids v ε b hstep
  rw [hend] at hreal
  have hi : |plain (fun p => q p test) - plain (fun p => q' p test)| ≤ loss d m := by
    rw [abs_sub_comm]
    exact plain_sample.close _ _ fun p => (hs p).close test ht
  have hmid := game_rounding h z a pay pay' bad hg hb hf
  refine (abs_sub_le _ (game B z a pay' bad) _).trans
    ((add_le_add hreal ((abs_sub_le _ (game L z a pay bad) _).trans
      (add_le_add hmid ((abs_sub_le _ (plain (fun p => q p test)) _).trans
        (add_le_add hsec hi))))).trans ?_)
  unfold loss
  push_cast
  exact le_of_eq (by ring)

end Packet

namespace Table
variable {X Y E : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem valueA_unit {f : E × J y → ℚ} (hf : UnitTest f) : UnitTest (t.valueA y f) :=
  fun c => (t.pair_draw c.1 y).interval (f:=fun p => f (c.2 p.1,p.2)) (fun _ => hf _)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem valueB_unit {f : E × I x → ℚ} (hf : UnitTest f) : UnitTest (t.valueB x f) :=
  fun c => (t.pair_draw x c.1).interval (f:=fun p => f (c.2 p.2,p.1)) (fun _ => hf _)

theorem uniform_fallbackA (m : ℕ) :
    ∃ Q : Draw (I x), Approx (fun f => ∑ i, t.p x i * f i) 1 m Q :=
  approximate (Calls.draw _ (t.p_prob x) (fun i f => f i) (fun i => Calls.pure i 0)) m

theorem uniform_fallbackB (m : ℕ) :
    ∃ Q : Draw (J y), Approx (fun f => ∑ j, t.q y j * f j) 1 m Q :=
  approximate (Calls.draw _ (t.q_prob y) (fun j f => f j) (fun j => Calls.pure j 0)) m

end Table
end Fairness8
end

/-! ## Scores -/
/-! The two zero-mean equations and the joint payoff, with the actual
probabilities of the finite functionality. -/
noncomputable section
namespace Fairness8
open Finset

abbrev Score {X : Type} (I : X → Type) := (x : X) → I x → ℚ
abbrev Test {X : Type} (I : X → Type) := (x : X) → Option (I x) → ℚ

section Score
variable {X : Type} {I : X → Type}

def readout (k : Score I) : Test I := fun x i => (i.map (k x)).getD 0

def Bounded (k : Score I) : Prop := ∀ x i, |k x i| ≤ 1

def Admissible (k : Test I) : Prop := ∀ x i, |k x i| ≤ 1

theorem Bounded.read {k : Score I} (hk : Bounded k) : Admissible (readout k) := by
  intro x i
  cases i with
  | none => simp [readout]
  | some u => exact hk x u

def row (k : Score I) : Matrix Unit (Σ x, I x) ℚ := Matrix.of fun _ i => k i.1 i.2
def col (k : Score I) : Matrix (Σ x, I x) Unit ℚ := Matrix.of fun i _ => k i.1 i.2

theorem rescale_base {D : Type} [Fintype D] (g : D → ℚ) :
    ∃ c : ℚ, 0 < c ∧ ∀ d, |c * g d| ≤ 1 := by
  let R := ∑ d, |g d|
  have hr : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have hh : 0 < 1+R := by linarith
  refine ⟨(1+R)⁻¹,inv_pos.mpr hh,?_⟩
  intro d
  have h : |g d| ≤ R := single_le_sum (f:=fun i => |g i|)
    (fun _ _ => abs_nonneg _) (mem_univ d)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh,mul_one]
  linarith

theorem rescale [Fintype X] [∀ x, Fintype (I x)] (k : Score I) :
    ∃ c : ℚ, 0 < c ∧ Bounded (I:=I) (fun x i => c * k x i) := by
  obtain ⟨c,hc,hl⟩ := rescale_base (fun p : (Σ x,I x) => k p.1 p.2)
  exact ⟨c,hc,fun x i => hl ⟨x,i⟩⟩

end Score

namespace Table
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J)

def zeroA (k : Score I) : Prop := ∀ y, ∑ x, ∑ i, t.c x y i * k x i = 0
def zeroB (h : Score J) : Prop := ∀ x, ∑ y, ∑ j, t.d x y j * h y j = 0

def pairing (k : Score I) (h : Score J) : ℚ :=
  ∑ x, ∑ y, ∑ i, ∑ j, t.n x y i j * (k x i * h y j)

def productMean (k : Score I) (h : Score J) : ℚ := uniform X * uniform Y * t.pairing k h

omit [Nonempty X] [Nonempty Y] [Fintype Y] in
theorem row_iff (k : Score I) : row k * t.C = 0 ↔ t.zeroA k := by
  have he (y : Y) : (row k * t.C) () y = ∑ x, ∑ i, t.c x y i * k x i := by
    simp only [Matrix.mul_apply,Fintype.sum_sigma,row,C,Matrix.of_apply,mul_comm]
  exact ⟨fun h y => (he y).symm.trans (congrArg (fun M => M () y) h),fun h =>
    Matrix.ext fun _ y => (he y).trans (h y)⟩

omit [Nonempty X] [Nonempty Y] [Fintype X] in
theorem col_iff (h : Score J) : t.D * col h = 0 ↔ t.zeroB h := by
  have he (x : X) : (t.D * col h) x () = ∑ y, ∑ j, t.d x y j * h y j := by
    simp only [Matrix.mul_apply,Fintype.sum_sigma,col,D,Matrix.of_apply]
  exact ⟨fun g x => (he x).symm.trans (congrArg (fun M => M x ()) g),fun g =>
    Matrix.ext fun x _ => (he x).trans (g x)⟩

omit [Nonempty X] [Nonempty Y] in
theorem pairing_eq (k : Score I) (h : Score J) :
    (row k * t.N * col h) () () = t.pairing k h := by
  simp only [Matrix.mul_apply,Fintype.sum_sigma,row,col,N,Matrix.of_apply,sum_mul,pairing]
  have ex (y : Y) :
      ∑ j, ∑ x, ∑ i, k x i * t.n x y i j * h y j =
      ∑ x, ∑ i, ∑ j, t.n x y i j * (k x i * h y j) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [ex]
  exact sum_comm

theorem passes_iff :
    Passes t.C t.D t.N ↔
    ∀ k h, Bounded k → Bounded h → t.zeroA k → t.zeroB h → t.productMean k h = 0 := by
  constructor
  · intro h k l _ _ hk hl
    have hh := h (row k) (col l) ((t.row_iff k).mpr hk) ((t.col_iff l).mpr hl)
    rw [productMean,← t.pairing_eq,hh]
    simp
  · intro h M N hM hN
    let k : Score I := fun x i => M () ⟨x,i⟩
    let l : Score J := fun y j => N ⟨y,j⟩ ()
    have hk : t.zeroA k := (t.row_iff k).mp hM
    have hl : t.zeroB l := (t.col_iff l).mp hN
    obtain ⟨a,ha,hak⟩ := rescale k
    obtain ⟨b,hb,hbl⟩ := rescale l
    have hk' : t.zeroA (fun x i => a * k x i) := by
      intro y
      simp only [mul_left_comm _ a,←mul_sum,hk y,mul_zero]
    have hl' : t.zeroB (fun y j => b * l y j) := by
      intro x
      simp only [mul_left_comm _ b,←mul_sum,hl x,mul_zero]
    have he := h _ _ hak hbl hk' hl'
    have hu : uniform X * uniform Y ≠ 0 := (mul_pos (unifPos X) (unifPos Y)).ne'
    have hz := (mul_eq_zero.mp he).resolve_left hu
    have he' : a * b * t.pairing k l = 0 := by
      refine Eq.trans ?_ hz
      simp only [pairing,mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ =>
        sum_congr rfl fun j _ => ?_
      ring
    have hf := (mul_eq_zero.mp he').resolve_left (mul_pos ha hb).ne'
    ext u v
    exact (t.pairing_eq k l).trans hf

end Table
end Fairness8
end

/-! ## Ordered -/
/-! A bounded ordered two-party protocol has two independent input/tape
records. A party's silent continuation uses its own state and incoming
silences. Its own scheduled sends are still executed. -/
noncomputable section
namespace Fairness8
open Finset Table

structure Local {X : Type} (I : X → Type) (M : Type) where
  Tape : Type
  [finiteTape : Fintype Tape]
  coins : Tape → ℚ
  coinLaw : Prob coins
  State : Type
  init : X → Tape → State
  send : ℕ → State → State × Option M
  recv : ℕ → State → Option M → State
  output : ∀ x, State → Option (I x)

attribute [instance] Local.finiteTape

structure Protocol {X Y : Type} (I : X → Type) (J : Y → Type) where
  M : Type
  A : Local I M
  B : Local J M
  m : ℕ
  turn : ℕ → Bool

namespace Protocol
variable {X Y : Type} {I : X → Type} {J : Y → Type} (P : Protocol I J)

abbrev Ω := (X × P.A.Tape) × (Y × P.B.Tape)

def running (ω : P.Ω) : ℕ → P.A.State × P.B.State
  | 0 => (P.A.init ω.1.1 ω.1.2,P.B.init ω.2.1 ω.2.2)
  | t+1 =>
    let s := running ω t
    if P.turn t then
      let z := P.A.send t s.1
      (z.1,P.B.recv t s.2 z.2)
    else
      let z := P.B.send t s.2
      (P.A.recv t s.1 z.2,z.1)

def silentA : ℕ → ℕ → P.A.State → P.A.State
  | 0, _, s => s
  | d+1, t, s =>
    silentA d (t+1) (if P.turn t then (P.A.send t s).1 else P.A.recv t s none)

def silentB : ℕ → ℕ → P.B.State → P.B.State
  | 0, _, s => s
  | d+1, t, s =>
    silentB d (t+1) (if P.turn t then P.B.recv t s none else (P.B.send t s).1)

def outA (t : ℕ) (ω : P.Ω) : Option (I ω.1.1) :=
  P.A.output ω.1.1 (P.silentA (P.m-t) t (P.running ω t).1)

def outB (t : ℕ) (ω : P.Ω) : Option (J ω.2.1) :=
  P.B.output ω.2.1 (P.silentB (P.m-t) t (P.running ω t).2)

theorem outA_send {t : ℕ} (ht : t < P.m) (h : P.turn t = true) (ω : P.Ω) :
    P.outA t ω = P.outA (t+1) ω := by
  unfold outA
  rw [show P.m-t = (P.m-(t+1))+1 by omega,silentA,running]
  simp [h]

theorem outB_send {t : ℕ} (ht : t < P.m) (h : P.turn t = false) (ω : P.Ω) :
    P.outB t ω = P.outB (t+1) ω := by
  unfold outB
  rw [show P.m-t = (P.m-(t+1))+1 by omega,silentB,running]
  simp [h]

def a (k : Score I) (t : ℕ) (ω : P.Ω) : ℚ := readout k ω.1.1 (P.outA t ω)
def b (h : Score J) (t : ℕ) (ω : P.Ω) : ℚ := readout h ω.2.1 (P.outB t ω)

theorem stable (k : Score I) (h : Score J) (t : ℕ) (ht : t < P.m) (ω : P.Ω) :
    P.a k t ω = P.a k (t+1) ω ∨ P.b h t ω = P.b h (t+1) ω := by
  cases he : P.turn t
  · exact Or.inr (by rw [b,b,P.outB_send ht he])
  · exact Or.inl (by rw [a,a,P.outA_send ht he])

variable [Fintype X] [Fintype Y]

def wa (u : X × P.A.Tape) : ℚ := uniform X * P.A.coins u.2
def wb (u : Y × P.B.Tape) : ℚ := uniform Y * P.B.coins u.2
def w (ω : P.Ω) : ℚ := P.wa ω.1 * P.wb ω.2

variable [Nonempty X] [Nonempty Y]

omit [Fintype Y] [Nonempty Y] in
theorem wa_prob : Prob P.wa := by
  refine ⟨fun u => mul_nonneg (unifPos X).le (P.A.coinLaw.1 _),?_⟩
  rw [Fintype.sum_prod_type,← unifSum X]
  refine sum_congr rfl fun u _ => ?_
  simp only [wa,←mul_sum,P.A.coinLaw.2,mul_one]

omit [Fintype X] [Nonempty X] in
theorem wb_prob : Prob P.wb := by
  refine ⟨fun u => mul_nonneg (unifPos Y).le (P.B.coinLaw.1 _),?_⟩
  rw [Fintype.sum_prod_type,← unifSum Y]
  refine sum_congr rfl fun v _ => ?_
  simp only [wb,←mul_sum,P.B.coinLaw.2,mul_one]

theorem w_prob : Prob P.w := by
  refine ⟨fun u => mul_nonneg (P.wa_prob.1 _) (P.wb_prob.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [w,←mul_sum,P.wb_prob.2,mul_one,P.wa_prob.2]

def quietA (g : Test I) : ℚ := ∑ ω, P.w ω * g ω.1.1 (P.outA 0 ω)
def quietB (g : Test J) : ℚ := ∑ ω, P.w ω * g ω.2.1 (P.outB 0 ω)

theorem start (k : Score I) (h : Score J) :
    Necessity.terminal P.w (P.a k) (P.b h) 0 = P.quietA (readout k) * P.quietB (readout h) := by
  let f (u : X × P.A.Tape) :=
    readout k u.1 (P.A.output u.1 (P.silentA P.m 0 (P.A.init u.1 u.2)))
  let g (v : Y × P.B.Tape) :=
    readout h v.1 (P.B.output v.1 (P.silentB P.m 0 (P.B.init v.1 v.2)))
  have hA : P.quietA (readout k) = ∑ u, P.wa u * f u := by
    unfold quietA
    rw [Fintype.sum_prod_type]
    change ∑ u, ∑ v, P.wa u * P.wb v * f u = _
    simp only [←sum_mul,←mul_sum,P.wb_prob.2,mul_one]
  have hB : P.quietB (readout h) = ∑ v, P.wb v * g v := by
    unfold quietB
    rw [Fintype.sum_prod_type,sum_comm]
    change ∑ v, ∑ u, P.wa u * P.wb v * g v = _
    simp only [←sum_mul,P.wa_prob.2,one_mul]
  rw [hA,hB,Necessity.terminal,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change P.wa u * P.wb v * (f u * g v) = _
  ring

end Protocol
end Fairness8
end

/-! ## Attacks -/
/-! Attacks on a public ordered schedule and their ideal comparisons.
The ideal substitute can be a randomized legal input or early failure.
It is chosen without the honest input. -/
noncomputable section
namespace Fairness8
open Finset Table Necessity

variable {X Y : Type} [Fintype X] [Fintype Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]

namespace Table
variable (t : Table I J)

def idealA (g : Test J) : Option X → ℚ
  | none => ∑ y, uniform Y * g y none
  | some x => uniform Y * ∑ y, ∑ j, t.d x y j * g y (some j)

def idealB (g : Test I) : Option Y → ℚ
  | none => ∑ x, uniform X * g x none
  | some y => uniform X * ∑ x, ∑ i, t.c x y i * g x (some i)

/-- These tests retain the honest output. The distinguisher may ignore the
rest of the view. One substitute law must work for all honest inputs. -/
def againstA (real : Test J → ℚ) (η : ℚ) : Prop :=
  ∃ s : Draw (Option X), Sample s ∧ ∀ g : Test J, Admissible g →
    |real g - s (t.idealA g)| ≤ η

def againstB (real : Test I → ℚ) (η : ℚ) : Prop :=
  ∃ s : Draw (Option Y), Sample s ∧ ∀ g : Test I, Admissible g →
    |real g - s (t.idealB g)| ≤ η

omit [Fintype X] in
theorem nullA {h : Score J} (hz : t.zeroB h) {real : Test J → ℚ} {η : ℚ}
    (hh : Bounded h) (ha : t.againstA real η) : |real (readout h)| ≤ η := by
  obtain ⟨s,hs,hg⟩ := ha
  have he : t.idealA (readout h) = fun _ => 0 := by
    funext v
    cases v with
    | none => simp [idealA,readout]
    | some x =>
      change uniform Y * (∑ y, ∑ j, t.d x y j * h y j) = 0
      rw [hz,mul_zero]
  simpa only [he,hs.const,sub_zero] using hg _ hh.read

omit [Fintype Y] in
theorem nullB {k : Score I} (hz : t.zeroA k) {real : Test I → ℚ} {η : ℚ}
    (hk : Bounded k) (ha : t.againstB real η) : |real (readout k)| ≤ η := by
  obtain ⟨s,hs,hg⟩ := ha
  have he : t.idealB (readout k) = fun _ => 0 := by
    funext v
    cases v with
    | none => simp [idealB,readout]
    | some y =>
      change uniform X * (∑ x, ∑ i, t.c x y i * k x i) = 0
      rw [hz,mul_zero]
  simpa only [he,hs.const,sub_zero] using hg _ hk.read

end Table

def rate (biased : Bool) (a : ℚ) := if biased then (1+a)/2 else 1/2

theorem rate_valid (biased : Bool) {a : ℚ} (ha : |a| ≤ 1) :
    0 ≤ rate biased a ∧ rate biased a ≤ 1 := by
  rw [abs_le] at ha
  cases biased <;> simp only [rate,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith

namespace Protocol
variable (P : Protocol I J)

def unilateral (sender : Bool) (biased : Bool) (a b b' : ℚ) :=
  if sender then rate biased a * b' + (1 - rate biased a) * b else b

def averageSlot (empty : ℚ) (p : ℕ → P.Ω → ℚ) : ℚ :=
  if P.m = 0 then empty
  else (∑ t ∈ range P.m, ∑ ω, P.w ω * p t ω) / (P.m : ℚ)

/-- The chosen sender continues for one message with the specified local
probability. On slots of the other party it goes silent immediately. -/
def corruptA (k : Score I) (biased : Bool) (g : Test J) : ℚ :=
  P.averageSlot (P.quietB g) (fun t ω => unilateral (P.turn t) biased (P.a k t ω)
    (g ω.2.1 (P.outB t ω)) (g ω.2.1 (P.outB (t+1) ω)))

def corruptB (h : Score J) (biased : Bool) (g : Test I) : ℚ :=
  P.averageSlot (P.quietA g) (fun t ω => unilateral (!(P.turn t)) biased (P.b h t ω)
    (g ω.1.1 (P.outA t ω)) (g ω.1.1 (P.outA (t+1) ω)))

omit [∀ x, Fintype (I x)] [∀ y, Fintype (J y)] in
theorem slot_charge (e : ℚ) (p : ℕ → P.Ω → ℚ) :
    (P.m : ℚ) * P.averageSlot e p = charge P.w P.m p := by
  by_cases hm : P.m = 0
  · simp [averageSlot,hm,charge]
  · rw [averageSlot,ite_eq_right hm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
    rfl

omit [Fintype X] [Fintype Y] [∀ x, Fintype (I x)] [∀ y, Fintype (J y)] in
theorem unilateral_eq (sender bias : Bool) (a b b' : ℚ)
    (h : sender = false → b = b') :
    unilateral sender bias a b b' = if bias then signed a b b' else fair b b' := by
  cases sender with
  | true => cases bias <;> simp only [unilateral,rate,signed,fair,Bool.false_eq_true,ite_false,ite_true] <;> ring
  | false =>
    rw [←h rfl]
    cases bias <;> simp [unilateral,signed,fair]
    ring

omit [∀ x, Fintype (I x)] [∀ y, Fintype (J y)] in
theorem chargeA (k : Score I) (h : Score J) (bias : Bool) :
    (P.m : ℚ) * P.corruptA k bias (readout h) =
      charge P.w P.m (fun t ω => if bias then attack (P.a k) (P.b h) t ω
        else control (P.b h) t ω) := by
  rw [corruptA,P.slot_charge]
  refine sum_congr rfl fun t ht => sum_congr rfl fun ω _ => ?_
  refine congrArg (fun c => P.w ω * c) (unilateral_eq _ _ _ _ _ ?_)
  intro he
  rw [P.outB_send (mem_range.mp ht) he]

omit [∀ x, Fintype (I x)] [∀ y, Fintype (J y)] in
theorem chargeB (h : Score J) (k : Score I) (bias : Bool) :
    (P.m : ℚ) * P.corruptB h bias (readout k) =
      charge P.w P.m (fun t ω => if bias then attack (P.b h) (P.a k) t ω
        else control (P.a k) t ω) := by
  rw [corruptB,P.slot_charge]
  refine sum_congr rfl fun t ht => sum_congr rfl fun ω _ => ?_
  refine congrArg (fun c => P.w ω * c) (unilateral_eq _ _ _ _ _ ?_)
  intro he
  rw [P.outA_send (mem_range.mp ht) (by simpa using he)]

end Protocol
end Fairness8
end

/-! ## Necessary -/
/-! A quantitative obstruction for arbitrary ordered, independent-tape
protocols. The hypotheses only test honest correctness and six specific
corruptions. They do not require a statistical simulator of the full view. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J)

open Necessity

abbrev Both {X Y : Type} (I : X → Type) (J : Y → Type) :=
  (x : X) → (y : Y) → Option (I x) → Option (J y) → ℚ

def Correct (P : Protocol I J) (δ : ℚ) : Prop :=
  ∀ f : Both I J, (∀ x y i j, |f x y i j| ≤ 1) →
    |(∑ ω, P.w ω * f ω.1.1 ω.2.1 (P.outA P.m ω) (P.outB P.m ω)) -
     uniform X * uniform Y * (∑ x, ∑ y, ∑ i, ∑ j,
       t.n x y i j * f x y (some i) (some j))| ≤ δ

structure Tested (P : Protocol I J) (k : Score I) (h : Score J) (δ η : ℚ) : Prop where
  eta : 0 ≤ η
  correct : t.Correct P δ
  silenceA : t.againstA P.quietB η
  silenceB : t.againstB P.quietA η
  sendA : ∀ bias, t.againstA (P.corruptA k bias) η
  sendB : ∀ bias, t.againstB (P.corruptB h bias) η

omit [Nonempty X] [Nonempty Y] in
theorem correct_product {P : Protocol I J} {k : Score I} {h : Score J}
    (hk : Bounded k) (hh : Bounded h) {δ : ℚ} (hc : t.Correct P δ) :
    |terminal P.w (P.a k) (P.b h) P.m - t.productMean k h| ≤ δ := by
  apply hc (fun x y i j => readout k x i * readout h y j)
  intro x y i j
  rw [abs_mul]
  exact (mul_le_mul (hk.read x i) (hh.read y j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem necessary_bound (P : Protocol I J) {k : Score I} {h : Score J}
    (hk : Bounded k) (hh : Bounded h) (zk : t.zeroA k) (zh : t.zeroB h)
    {δ η : ℚ} (ht : t.Tested P k h δ η) :
    |t.productMean k h| ≤ δ + 8 * P.m * η + η^2 := by
  have initial : |terminal P.w (P.a k) (P.b h) 0| ≤ η^2 := by
    rw [P.start,abs_mul,pow_two]
    exact mul_le_mul (t.nullB zk hk ht.silenceB) (t.nullA zh hh ht.silenceA)
      (abs_nonneg _) ht.eta
  have hm : 0 ≤ (P.m : ℚ) := Nat.cast_nonneg _
  have ha (bias : Bool) :
      |(P.m : ℚ) * P.corruptA k bias (readout h)| ≤ P.m * η := by
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (t.nullA zh hh (ht.sendA bias)) hm
  have hb (bias : Bool) :
      |(P.m : ℚ) * P.corruptB h bias (readout k)| ≤ P.m * η := by
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (t.nullB zk hk (ht.sendB bias)) hm
  have gap := lower P.w P.m (P.a k) (P.b h) η (P.stable k h)
    (by simpa only [P.chargeA,ite_true] using ha true)
    (by simpa only [P.chargeA,Bool.false_eq_true,ite_false] using ha false)
    (by simpa only [P.chargeB,ite_true] using hb true)
    (by simpa only [P.chargeB,Bool.false_eq_true,ite_false] using hb false)
  have final := t.correct_product hk hh ht.correct
  rw [abs_le] at initial gap final ⊢
  constructor <;> linarith only [initial,gap,final]

/-- A necessary family of output tests. The protocol may even depend on
the two fixed scores and the target tolerance. Polynomial length with
negligible error in those tests suffices for this hypothesis. -/
def Vanishing : Prop :=
  ∀ k h, Bounded k → Bounded h → ∀ ε : ℚ, 0 < ε →
    ∃ (P : Protocol I J) (δ η : ℚ), t.Tested P k h δ η ∧ δ + 8 * P.m * η + η^2 < ε

theorem necessary (ht : t.Vanishing) : Passes t.C t.D t.N := by
  apply t.passes_iff.mpr
  intro k h hk hh zk zh
  by_contra he
  obtain ⟨P,δ,η,hT,hg⟩ := ht k h hk hh _ (abs_pos.mpr he)
  exact (not_lt_of_ge (t.necessary_bound P hk hh zk zh hT)) hg

theorem obstruction (h : ¬ Passes t.C t.D t.N) :
    ∃ k l ε, Bounded k ∧ Bounded l ∧ t.zeroA k ∧ t.zeroB l ∧ 0 < ε ∧
      ∀ (P : Protocol I J) (δ η : ℚ), t.Tested P k l δ η → ε ≤ δ + 8*P.m*η + η^2 := by
  rw [t.passes_iff] at h
  push Not at h
  obtain ⟨k,l,hk,hl,zk,zl,hz⟩ := h
  exact ⟨k,l,_,hk,hl,zk,zl,abs_pos.mpr hz,fun P _ _ hT =>
    t.necessary_bound P hk hl zk zl hT⟩

end Fairness8.Table
end

/-! ## HybridIff -/
/-! The one-round hybrid by itself forces the score test. No simulator
certificate or unproved implementation hypothesis is used in this converse. -/
noncomputable section
namespace Fairness8.Table
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}


def selectPolicy (s : I x → Bool) : I x → Behavior (I x) Unit :=
  fun _ => ⟨false,fun _ i => s i, fun _ => ()⟩

def showScore (h : Score J) (e : Unit × J y) := h y e.2

theorem zero_policy (hy : t.Hybrid r H) (h : Score J) (hh : t.zeroB h)
    (s : I x → Bool) :
    ∑ y, t.releaseA x y r H 1 (selectPolicy x s) (showScore y h) = 0 := by
  let x₀ : (Σ x,I x → Behavior (I x) Unit) := ⟨x,selectPolicy x s⟩
  obtain ⟨S,hS,he⟩ := (hy.2 1).2.1 Unit _ (Sample.pure x₀)
  have hv (y : Y) : t.releaseA x y r H 1 (selectPolicy x s) (showScore y h) =
      S (t.valueA y (showScore y h)) := he y _
  have hs (c : Query I Unit) : ∑ y, t.valueA y (showScore y h) c = 0 := by
    have hf (y : Y) : t.valueA y (showScore y h) c = ∑ j, t.d c.1 y j * h y j := by
      rw [valueA,sum_comm]
      simp only [showScore,←sum_mul,t.left]
    simp only [hf,hh c.1]
  simp only [hv]
  rw [←hS.sum (fun y => t.valueA y (showScore y h))]
  simp only [hs,hS.const]

def qMean (h : Score J) := ∑ j, t.q y j * h y j

def branch (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ)
    (h : Score J) (i : I x) (b : Bool) : ℚ :=
  if b then
    (r*(∑ j, t.n x y i j * h y j) + ∑ j, t.joint H x y i j * t.qMean y h)
  else
    (r*t.c x y i*t.qMean y h + ∑ j, t.joint H x y i j * h y j)

theorem policy_step (s : I x → Bool) (h : Score J) :
    t.releaseA x y r H 1 (selectPolicy x s) (showScore y h) =
      (∑ i, t.branch x y r H h i (s i))/(1+r) := by
  simp only [releaseA,selectPolicy,Bool.false_eq_true,ite_false,←sum_mul,(t.p_prob x).2,one_mul]
  rw [plan,mul_sum,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases hs : s i with
  | true =>
    simp only [viewA,hs,ite_true,plan,showScore,branch,←sum_mul,(t.q_prob y).2,one_mul,qMean,
      List.replicate_zero]
  | false =>
    simp only [viewA,hs,Bool.false_eq_true,ite_false,plan,showScore,branch,←sum_mul,
      (t.q_prob y).2,one_mul,qMean,t.right,List.replicate_zero,mul_assoc]

theorem select_delta (hy : t.Hybrid r H) (h : Score J) (hh : t.zeroB h) (i : I x) :
    ∑ y, (t.branch x y r H h i true - t.branch x y r H h i false) = 0 := by
  classical
  let s (j : I x) : Bool := decide (j = i)
  have he := congrArg₂ (· - ·) (t.zero_policy x hy h hh s)
    (t.zero_policy x hy h hh (fun _ => false))
  simp only [t.policy_step,←sum_div,←sub_div,←sum_sub_distrib,sub_self] at he
  have hz : 1+r ≠ 0 := by linarith only [hy.1]
  have hh' := (div_eq_zero_iff.mp he).resolve_right hz
  refine Eq.trans ?_ hh'
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single i]
  · simp [s]
  · intro j _ hj
    simp [s,hj]
  · simp

omit [Nonempty X] [Nonempty Y] in
theorem kill_joint {k : Score I} (hk : t.zeroA k) (H : Matrix Y (Σ y, J y) ℚ) (j : J y) :
    ∑ x, ∑ i, k x i * t.joint H x y i j = 0 := by
  have hM : row k * (t.C * H) = 0 := by
    rw [←Matrix.mul_assoc,(t.row_iff k).mpr hk,Matrix.zero_mul]
  have h := congrArg (fun M => M () ⟨y,j⟩) hM
  change (row k * (t.C*H)) () ⟨y,j⟩ = 0 at h
  rw [Matrix.mul_apply,Fintype.sum_sigma] at h
  exact h

theorem hybrid_necessary (hy : t.Hybrid r H) : Passes t.C t.D t.N := by
  apply t.passes_iff.mpr
  intro k h _ _ hk hh
  have step (y : Y) :
      ∑ x, ∑ i, k x i * (t.branch x y r H h i true - t.branch x y r H h i false) =
        r * ∑ x, ∑ i, ∑ j, t.n x y i j * (k x i * h y j) := by
    have hM (g : J y → ℚ) :
        ∑ x, ∑ i, ∑ j, k x i * t.joint H x y i j * g j = 0 := by
      have he (x : X) :
          ∑ i, ∑ j, k x i * t.joint H x y i j * g j =
          ∑ j, (∑ i, k x i * t.joint H x y i j) * g j := by
        rw [sum_comm]; simp only [←sum_mul]
      simp_rw [he]
      rw [sum_comm]
      simp only [←sum_mul,t.kill_joint y hk H,zero_mul,sum_const_zero]
    calc
      _ = r * (∑ x, ∑ i, ∑ j, t.n x y i j * (k x i * h y j)) +
            (∑ x, ∑ i, ∑ j, k x i * t.joint H x y i j * t.qMean y h) -
            (r * t.qMean y h * (∑ x, ∑ i, t.c x y i * k x i) +
             ∑ x, ∑ i, ∑ j, k x i * t.joint H x y i j * h y j) := by
        simp only [branch,ite_true,Bool.false_eq_true,ite_false,mul_sum,
          ←sum_add_distrib,←sum_sub_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
        simp only [mul_sub,mul_add,mul_sum]
        congr 2
        · funext j; ring
        · ring
        · exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hM (fun _ => t.qMean y h),hM (h y),hk y]; ring
  have ex (x : X) :
      ∑ y, ∑ i, k x i * (t.branch x y r H h i true - t.branch x y r H h i false) = 0 := by
    rw [sum_comm]
    simp only [←mul_sum,t.select_delta x hy h hh,mul_zero,sum_const_zero]
  have hz : r*t.pairing k h = 0 := by
    rw [pairing,sum_comm,mul_sum]
    simp_rw [←step]
    rw [sum_comm]
    simp only [ex,sum_const_zero]
  rw [productMean,(mul_eq_zero.mp hz).resolve_left hy.1.ne',mul_zero]

theorem hybrid_iff : Passes t.C t.D t.N ↔ ∃ r H, t.Hybrid r H :=
  ⟨t.sufficient,by rintro ⟨_,_,h⟩; exact t.hybrid_necessary h⟩

end Fairness8.Table
end

/-! ## Protocol8 -/
/-! Combined quantitative protocol. The same binary preparation and fallback
algorithms work in the honest experiment and in the two corruptions. -/
noncomputable section
namespace Fairness8.Table
open Packet Bits Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (x : X) (y : Y)
    {r : ℚ} {H : Matrix Y (Σ y, J y) ℚ} {K : Matrix (Σ x, I x) X ℚ}

structure Programs (r : ℚ) (H : Matrix Y (Σ y, J y) ℚ) (n m : ℕ) where
  real : ∀ x y, Draw (Bundle (I x) (J y))
  left : ∀ x, Draw (I x)
  right : ∀ y, Draw (J y)
  setup : ∀ x y, Approx (t.prepare x y r H n) (2*n+2) m (real x y)
  backupA : ∀ x, Approx (fun f => ∑ i, t.p x i * f i) 1 m (left x)
  backupB : ∀ y, Approx (fun f => ∑ j, t.q y j * f j) 1 m (right y)

theorem programs (rel : Release t.blocks r H K) (n m : ℕ) :
    Nonempty (t.Programs r H n m) := by
  choose d hd using fun x y => approximate (t.prepare_calls x y rel n) m
  choose f hf using fun x => t.uniform_fallbackA x m
  choose g hg using fun y => t.uniform_fallbackB y m
  exact ⟨⟨d,f,g,hd,hf,hg⟩⟩

theorem compile (ok : Passes t.C t.D t.N) :
    ∃ r H K, Release t.blocks r H K ∧ t.Hybrid r H ∧
      ∀ n m, Nonempty (t.Programs r H n m) := by
  obtain ⟨r,H,K,rel⟩ := t.certificate.mp ok
  exact ⟨r,H,K,rel,t.hybrid_of_release rel,t.programs rel⟩

variable {n m : ℕ} (P : t.Programs r H n m)

theorem correct_bits (rel : Release t.blocks r H K)
    (f : I x × J y → ℚ) (hf : UnitTest f)
    (v ε : ℕ → ℚ) (b : ℕ)
    (hv : v b = P.real x y (fun s => f (finalA s.1 s.2.1,s.2.2)))
    (hs : ∀ i < b, |v i - v (i+1)| ≤ ε i) :
    |v 0 - t.target x y f| ≤ (∑ i ∈ range b, ε i) + loss (2*n+2) m + (1/(1+r))^n := by
  have hc := hybrids v ε b hs
  rw [hv] at hc
  have hq := (P.setup x y).close (fun s => f (finalA s.1 s.2.1,s.2.2)) (fun _ => hf _)
  exact (abs_sub_le _ (t.honest x y r H n f) _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hc hq)) (t.honest_correct x y rel n f hf))

variable {E D C T : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype T] [DecidableEq T] [AddCommGroup C] [AddCommGroup T]

def actualA (a : Public D C T → I x → Behavior (I x) E) (f : E × J y → ℚ)
    (s : Bundle (I x) (J y)) (p : Public D C T) : ℚ :=
  let d := a p s.1
  if d.block then P.right y (fun j => f (d.record .blocked,j))
  else let v := viewA d.send [] s.2
       f (d.record v.1,v.2)

def actualB (a : Public D C T → J y → Behavior (J y) E) (f : E × I x → ℚ)
    (s : Bundle (I x) (J y)) (p : Public D C T) : ℚ :=
  let d := a p (initialB s.2)
  if d.block then P.left x (fun i => f (d.record .blocked,i))
  else let v := viewB d.send [] s.1 s.2
       f (d.record v.1,v.2)

theorem securityA (rel : Release t.blocks r H K)
    (a : Public D C T → I x → Behavior (I x) E) :
    ∃ S : Public D C T → Draw (Query I E),
      (∀ p, Binary ((2*n+2)*m) (S p)) ∧
      ∀ y (f : E × J y → ℚ) (z : Bundle (I x) (J y) → D → C)
        (attack : Bundle (I x) (J y) → Attempt D C T)
        (bad : Bundle (I x) (J y) → Keys D C T → ℚ)
        (v ε : ℕ → ℚ) (b : ℕ), UnitTest f → (∀ s, UnitTest (bad s)) →
        v b = game (P.real x y) z attack (t.actualA x y P a f) bad →
        (∀ i < b, |v i - v (i+1)| ≤ ε i) →
        |v 0 - plain (fun p => S p (t.valueA y f))| ≤
          (∑ i ∈ range b, ε i) + uniform T + ((2*(2*n+2)+1 : ℕ) : ℚ) * (1/2:ℚ)^m := by
  choose S hs using fun p => approximate (t.simulatorA_calls x rel n (a p)) m
  obtain ⟨L,_,hL,hsec⟩ := t.senderA x rel n a
  refine ⟨S,fun p => (hs p).binary,?_⟩
  intro y f z attack bad v ε b hf hb hv he
  have hnom := hsec y f z attack bad hf hb
  rw [hL] at hnom
  refine transfer (P.setup x y) hs (t.valueA y f) (t.valueA_unit y hf)
    z attack (t.payA x y a f) (t.actualA x y P a f) bad ?_ hb ?_ hnom v ε b hv he
  · intro s p
    unfold payA
    dsimp only
    split
    · exact (Sample.average (t.q_prob y)).interval
        (f:=fun j => f ((a p s.1).record .blocked,j)) (fun _ => hf _)
    · exact hf _
  · intro s p
    unfold actualA payA
    dsimp only
    split
    · simpa only [loss,Nat.cast_one,one_mul] using (P.backupB y).close
        (fun j => f ((a p s.1).record .blocked,j)) (fun _ => hf _)
    · rw [sub_self,abs_zero]
      positivity

theorem securityB (rel : Release t.blocks r H K)
    (a : Public D C T → J y → Behavior (J y) E) :
    ∃ S : Public D C T → Draw (Query J E),
      (∀ p, Binary ((2*n+2)*m) (S p)) ∧
      ∀ x (f : E × I x → ℚ) (z : Bundle (I x) (J y) → D → C)
        (attack : Bundle (I x) (J y) → Attempt D C T)
        (bad : Bundle (I x) (J y) → Keys D C T → ℚ)
        (v ε : ℕ → ℚ) (b : ℕ), UnitTest f → (∀ s, UnitTest (bad s)) →
        v b = game (P.real x y) z attack (t.actualB x y P a f) bad →
        (∀ i < b, |v i - v (i+1)| ≤ ε i) →
        |v 0 - plain (fun p => S p (t.valueB x f))| ≤
          (∑ i ∈ range b, ε i) + uniform T + ((2*(2*n+2)+1 : ℕ) : ℚ) * (1/2:ℚ)^m := by
  choose S hs using fun p => approximate (t.simulatorB_calls y rel n (a p)) m
  obtain ⟨L,_,hL,hsec⟩ := t.senderB y rel n a
  refine ⟨S,fun p => (hs p).binary,?_⟩
  intro x f z attack bad v ε b hf hb hv he
  have hnom := hsec x f z attack bad hf hb
  rw [hL] at hnom
  refine transfer (P.setup x y) hs (t.valueB x f) (t.valueB_unit x hf)
    z attack (t.payB x y a f) (t.actualB x y P a f) bad ?_ hb ?_ hnom v ε b hv he
  · intro s p
    unfold payB
    dsimp only
    split
    · exact (Sample.average (t.p_prob x)).interval
        (f:=fun j => f ((a p (initialB s.2)).record .blocked,j)) (fun _ => hf _)
    · exact hf _
  · intro s p
    unfold actualB payB
    dsimp only
    split
    · simpa only [loss,Nat.cast_one,one_mul] using (P.backupA x).close
        (fun j => f ((a p (initialB s.2)).record .blocked,j)) (fun _ => hf _)
    · rw [sub_self,abs_zero]
      positivity

end Fairness8.Table
end

#print axioms Fairness8.scores_iff
#print axioms Fairness8.release_iff
#print axioms Fairness8.Table.certificate
#print axioms Fairness8.Table.passes_iff
#print axioms Fairness8.Table.alice_schedule
#print axioms Fairness8.Table.bob_schedule
#print axioms Fairness8.Table.simulateA
#print axioms Fairness8.Table.simulateB
#print axioms Fairness8.Table.honest_correct
#print axioms Fairness8.Table.hybrid_of_release
#print axioms Fairness8.Table.hybrid_iff
#print axioms Fairness8.Protocol.stable
#print axioms Fairness8.Protocol.start
#print axioms Fairness8.Protocol.chargeA
#print axioms Fairness8.Protocol.chargeB
#print axioms Fairness8.Table.necessary_bound
#print axioms Fairness8.Table.obstruction
#print axioms Fairness8.Table.necessary
#print axioms Fairness8.Packet.correct
#print axioms Fairness8.Packet.hide
#print axioms Fairness8.Packet.forgery
#print axioms Fairness8.Packet.altered
#print axioms Fairness8.Packet.integrate
#print axioms Fairness8.Table.senderA
#print axioms Fairness8.Table.senderB
#print axioms Fairness8.Bits.trial
#print axioms Fairness8.Bits.Calls.compile
#print axioms Fairness8.Table.prepare_calls
#print axioms Fairness8.Table.simulatorA_calls
#print axioms Fairness8.Table.simulatorB_calls
#print axioms Fairness8.Packet.transfer
#print axioms Fairness8.Table.compile
#print axioms Fairness8.Table.correct_bits
#print axioms Fairness8.Table.securityA
#print axioms Fairness8.Table.securityB
