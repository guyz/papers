import Std

/-! Exact arithmetic for the repeated-draw separation. All weights are nonnegative
integers. For index i the two input factors are dm i and dp i. -/
namespace PrivateDraws

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def dm (i : Int) : Nat := 2^(-i).toNat
def dp (i : Int) : Nat := 2^i.toNat
def alphabet : List Int := [-2,-1,2]
def den : Nat := 225 * 11596
def masses : List (List Nat) := [[8,231,1],[231,4185,2730],[1,2730,1479]]
def coef (i : Int) : Nat := 30 / (dm i + dp i)

def total (g : List Int) (f : Nat → Int → Nat) :=
  (g.zipIdx.map fun p => f p.2 p.1).sum

def cell (m : List (List Nat)) (i j : Nat) :=
  ((m[i]?).getD [])[j]?.getD 0

def normal (a b : Int → Nat) : Nat :=
  total alphabet fun r i => total alphabet fun s j =>
    cell masses r s * coef i * coef j * a i * b j

theorem normalized :
    normal dm dm = den ∧ normal dm dp = den ∧
    normal dp dm = den ∧ normal dp dp = den := by decide +kernel

/-- 15 times the positive part of the posterior bias shifted by one third. -/
def hinge (i : Int) := (coef i * dp i) - 10

def endNumerator := total alphabet fun r i => total alphabet fun s j =>
  cell masses r s * hinge i * hinge j

theorem one_draw : 25 * 11596 = endNumerator + 16 ∧
    endNumerator < 25 * 11596 := by decide +kernel

/-- Numerator for the aggregate output (u,v) on inputs (-1,-1). -/
def agg : Nat → Int → Int → Nat
| 0, u, v => if u = 0 ∧ v = 0 then 1 else 0
| n+1, u, v => total alphabet fun r i => total alphabet fun s j =>
  cell masses r s * coef i * coef j * dm i * dm j * agg n (u-i) (v-j)

def grid2 : List Int := [-4, -3, -2, 0, 1, 4]
def scale2 : Nat := 7
def q2 : List (List Nat) := [
  [290304, 1393200, 0, 580608, 13970880, 9072],
  [54490320, 2188393200, 5698965600, 2669708160, 31994676000, 82555200],
  [1344697200, 75506774400, 612997875000, 127135008000, 959704200000, 95200486920],
  [0, 0, 0, 1717583616, 0, 0],
  [0, 31994676000, 959704200000, 83312167680, 1375165512000, 115193988000],
  [0, 0, 92612593080, 107339904, 129004293600, 9922232376]]

def grid3 : List Int := [-6, -5, -4, -3, -2, -1, 0, 2, 3, 6]
def scale3 : Nat := 217
def q3 : List (List Nat) := [
  [2591834112, 128350656, 0, 0, 0, 0, 18008184902400, 971937792, 23387253120, 10124352],
  [748263749184, 47315146636800, 0, 0, 5393912803776, 0, 83024748576000000, 8891408413440, 213530176944000, 138197404800],
  [36016369804800, 3908302337016000, 68754822456600000, 74207123474947200, 3423192239174400, 133890429526560000, 4964576613948000000, 20547190145664000, 245300393520000000, 628798191840000],
  [577762598952000, 52336287372600000, 1506076878360052800, 7952727931312500000, 81937241305920000, 4612299092319423168, 74704334632200000000, 757427417571761280, 7309778980140000000, 497403942054202656],
  [7775502336, 30733014924864, 0, 0, 23003823661056, 968361759505728, 108239013909734400, 11500453923840, 277823558154240, 179686999296],
  [748392099840, 3463797977740800, 133890429526560000, 335858986544576832, 3494878634826432, 255574395591782400, 14231896167847680000, 52882712469780480, 638741510301888000, 1635151693593600],
  [0, 0, 0, 0, 0, 0, 165522490460712000000, 0, 0, 0],
  [0, 0, 0, 210921797861838720, 0, 0, 2528194379203584000, 4252831899337728, 207903248795450880, 132878535979392],
  [0, 0, 245300393520000000, 7309778980140000000, 0, 638741510301888000, 60905531059027200000, 0, 5264683083685872000, 295776487115568000],
  [0, 0, 0, 456273315569797344, 0, 0, 3719970102925440000, 132878535979392, 308820851590665600, 16377279559460064]]


def check (k scale : Nat) (g : List Int) (q : List (List Nat)) : Bool :=
  g.zipIdx.all (fun p =>
    let r := p.2
    let u := p.1
    let row := fun d : Int → Nat => total g fun s v => cell q r s * d v
    (row dm == row dp) &&
    g.zipIdx.all (fun h =>
      let s := h.2
      let v := h.1
      (cell q r s + cell q s r) * dm u * dm v == scale * agg k u v)) &&
  [dm, dp].all (fun a =>
    2 * (total g fun r u => total g fun s v => cell q r s * a u * dm v)
      == scale * den ^ k)

theorem two_draws : check 2 scale2 grid2 q2 = true := by decide +kernel
theorem three_draws : check 3 scale3 grid3 q3 = true := by decide +kernel

theorem blocks (k : Nat) (h : 2 ≤ k) : ∃ a b : Nat, k = 2*a + 3*b := by
  by_cases h' : k % 2 = 0
  · exact ⟨k/2, 0, by omega⟩
  · exact ⟨(k-3)/2, 1, by omega⟩

#print axioms normalized
#print axioms one_draw
#print axioms two_draws
#print axioms three_draws
#print axioms blocks
end PrivateDraws
