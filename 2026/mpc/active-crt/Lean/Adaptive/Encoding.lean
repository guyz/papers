module
public import Adaptive.Coins

/-!
# Binary words for residue slots

A word consists of its low bit first and has exactly the public width.
A noncanonical residue is recognized before reduction. The proof
includes zero width and arbitrary unused high bit patterns.
-/
@[expose] public section
namespace CRTActive.Coin
variable {w q : ℕ}

def wordBits (x : Fin (2^w)) : Bits w := fun i => (BitVec.ofFin x).getLsbD i

def wordValue (v : Bits w) : Fin (2^w) :=
  ((BitVec.ofBoolListLE (List.ofFn v)).cast (List.length_ofFn)).toFin

theorem bits_value (v : Bits w) : wordBits (wordValue v) = v := by
  funext i
  unfold wordBits wordValue
  rw [BitVec.ofFin_toFin,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,i.isLt]

theorem value_bits (x : Fin (2^w)) : wordValue (wordBits x) = x := by
  have e : BitVec.ofFin (wordValue (wordBits x)) = BitVec.ofFin x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun (bits_value (wordBits x)) ⟨i,hi⟩
  exact congrArg BitVec.toFin e

def binaryWord (w : ℕ) : Fin (2^w) ≃ Bits w :=
  ⟨wordBits,wordValue,value_bits,bits_value⟩

def putResidue (fits : q ≤ 2^w) (x : Fin q) : Bits w :=
  wordBits ⟨x.val,x.isLt.trans_le fits⟩

def takeResidue (q : ℕ) (v : Bits w) : Option (Fin q) :=
  if ok : (wordValue v).val < q then some ⟨(wordValue v).val,ok⟩ else none

theorem accept_iff (fits : q ≤ 2^w) (x : Fin q) (v : Bits w) :
    takeResidue q v = some x ↔ putResidue fits x = v := by
  constructor
  · intro e
    unfold takeResidue at e
    split at e
    · cases Option.some.inj e
      exact bits_value v
    · contradiction
  · rintro rfl
    simp [putResidue,takeResidue,value_bits,x.isLt]

theorem reject_iff (q : ℕ) (v : Bits w) :
    takeResidue q v = none ↔ q ≤ (wordValue v).val := by
  simp [takeResidue]

end CRTActive.Coin
