import Kernels.FA4SplitContext.TileEntry

/-! # Live registers at the forward dispatcher and workspace entrance -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow

def loaded (c : FA4SplitContext.Call) (tid x : Nat) : Regs :=
  [(7,256),(8,4096),(9,16),(10,128),(11,c.keys),(12,c.base .v),
    (13,16),(14,c.slots),(15,16),(16,c.base .maps),
    (17,2048*c.queries),(18,128),(19,2048),(20,c.queries),(22,c.base .part),
    (23,16*c.queries),(24,c.queries),(25,c.queries),(27,c.base .logs),
    (28,c.base .cuQ),(29,c.base .cuK),(30,2^18*10),(31,2^18*11),(32,2^18*12),
    (33,c.base .cuQ),(34,c.base .counts),(35,c.base .counter)] ++ initial tid x c.grid

def dispatched (c : FA4SplitContext.Call) (tid x r : Nat) : Regs :=
  (130,3392)::(137,3400)::(37,1024)::(43,r)::loaded c tid x

def workspaceRegs (c : FA4SplitContext.Call) (tid x : Nat) : Regs :=
  (659,c.base .maps + 128*x)::(654,x)::(648,x)::(64,1040)::dispatched c tid x 14

end Lachesis.FA4SplitContext.Tile
