module
public import Strong23.Graph

/-! Three perfect matchings, indexed on the black side. Pairwise components
are certified by bounded partitions of that side. -/
@[expose] public section
namespace Strong23

structure Matching (H : Type) where
  xy : Equiv.Perm H
  xz : Equiv.Perm H
  yz : Equiv.Perm H

namespace Matching
variable {H : Type}

def graph (g : Matching H) : Graph H (Bool × H) where
  src k := ((false,k), (false,k), (false,k))
  dst k := ((true,g.xy k), (true,g.xz k), (true,g.yz k))

structure Partition (a b : Equiv.Perm H) [Fintype H] [DecidableEq H] where
  block : H → H
  same : ∀ k, block k = block (b.symm (a k))
  small : ∀ k, (Finset.univ.filter fun h => block h = k).card ≤ 16

structure Partitions (g : Matching H) [Fintype H] [DecidableEq H] where
  x : Partition g.xy g.xz
  y : Partition g.xy g.yz
  z : Partition g.xz g.yz

end Matching
end Strong23
