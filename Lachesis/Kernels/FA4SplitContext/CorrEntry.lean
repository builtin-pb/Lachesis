import Kernels.FA4SplitContext.CorrRoute

/-! # The live registers at F4015 -/
namespace Lachesis.FA4SplitContext.Corr
open Flow

def start (c : FA4SplitContext.Call) (tid x : Nat) : Regs :=
  [(0,tid),(1,x),(2,tid%32),(17,2048*c.queries),(18,128),(19,2048),(20,c.queries),
    (22,c.base .part),(23,16*c.queries),(24,c.queries),(25,c.queries),(27,c.base .logs),
    (28,c.base .cuQ),(29,c.base .cuK),(33,c.base .cuQ),(34,c.base .counts),(37,1024)]

end Lachesis.FA4SplitContext.Corr
