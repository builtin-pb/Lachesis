import Kernels.FA4SplitContext.MatrixDesc
import Kernels.FA4SplitContext.TileMeet

/-! # W12's two counters

Ticket i starts after k full K,V pairs. Its first issue is K slot 2k.
The loop starts on V slot 2k+1 and advances by a whole pair per turn.
Only the first PV instruction of each stage's first turn clears A. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow

def qRegs (u : Nat) : Regs :=
  [(1177,dQ u 0),(1179,dQ u 1),(1180,dQ u 2),(1181,dQ u 3),
   (1182,dQ u 4),(1183,dQ u 5),(1184,dQ u 6),(1185,dQ u 7),
   (1186,dQ u 8),(1187,dQ u 9),(1188,dQ u 10),(1189,dQ u 11)]

def common : Regs :=
  [(37,1024),(43,12),(64,1040),(73,1120),(83,1152),(85,1136),(94,1184),
   (130,3392),(137,3400)]

def fixed (batch i : Nat) : Regs := common ++
  [(1170,0),(1190,0x8100490),(1304,batch),
   (1352,1032),(1353,1128),(1354,1144),(1355,1160),(1356,1192),(1357,1048),(1358,i%2)]

def phases (i k : Nat) : Regs :=
  [(1359,consumer (2*k)),(1360,(2*k)%4),(1361,k%2),(1362,i%2)]

def ready (batch i k : Nat) : Regs := phases i k ++
  qRegs 1 ++ fixed batch i

def startTile (c : FA4SplitContext.Call) (b s i k : Nat) : Regs :=
  [(1249,b),(1350,2^16*c.count b+s),(29,c.base .cuK)] ++ ready c.batch i k

def first (batch i k lo hi : Nat) : Regs :=
  (1385,lo)::(1387,hi)::ready batch i k

def beforeValue (batch i k : Nat) : Regs :=
  [(1462,(2*k+1)%4),(1464,consumer (2*k+1)),(1361,k%2),(1362,i%2)] ++
  qRegs 1 ++ fixed batch i

def value (batch i k j : Nat) : Regs :=
  (1468,ind (j ≠ 0))::beforeValue batch i k

def loop (batch i k j limit : Nat) : Regs :=
  [(1402,0),(1430,64),(1466,limit),(1469,j)] ++ value batch i k j

theorem advance (k : Nat) :
    AluOp.apply (.xor 32) [k%2,1] = (k+1)%2 := by
  rw [a_flip (by omega) (by decide)]
  omega

theorem enabled (j : Nat) :
    (AluOp.apply (.setp .ne 32 false) [ind (j ≠ 0),0] != 0) = decide (j ≠ 0) := by
  by_cases h : j = 0
  · subst j; rfl
  · rw [ind_one h,decide_eq_true h]; rfl

end Lachesis.FA4SplitContext.Tile.Matrix
