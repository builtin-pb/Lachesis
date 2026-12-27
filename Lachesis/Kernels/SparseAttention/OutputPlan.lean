import Kernels.SparseAttention.OutputWords
import Kernels.SparseAttention.OutputLayout
import Kernels.SparseAttention.Transfer
import Kernels.SparseAttention.BoxO
import Kernels.SparseAttention.PrologueDefs

/-! # The four batches, from the vote on the denominator to the bulk commit -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Output

def inRegs (t : Thread k) (r i : Nat) (live : Bool) (a : Nat) : Regs :=
  [(7,wp t),(82,2097152*wp t),(85,r),(90,place 896),(129,i/3%2),(132,adr (8*(i%3))),
   (1542,i%3),(1545,t.2),(1557,a),(1560,live.toNat)]

def meets (t : Thread k) (live : Bool) : Nat :=
  4*(if live then 2 else 0) + 4*(if wp t < 2 then 1 else 0) + 4

def tc (t : Thread k) (j : Nat) := 2097152*wp t+64*j

def cells (t : Thread k) (j : Nat) :=
  (List.range 64).map fun z => Loc.cell t.1 t.2 (64*j+z)

def loadPC : Nat → Nat | 0 => 1289 | 1 => 1556 | 2 => 1747 | _ => 1938
def syncPC : Nat → Nat | 0 => 1536 | 1 => 1730 | 2 => 1921 | _ => 2113
def electPC : Nat → Nat | 0 => 1546 | 1 => 1735 | 2 => 1926 | _ => 2118

/-- Only a warp with a nonzero or unordered denominator takes the load.
When it skips, the accumulator entries are zero and the multiplier is one. -/
def factor (live : Bool) (a : Nat) := if live then a else one

def chunk (c o a : Nat) (xs : Nat → Nat) : Action where
  effect _ _ _ r := ∃ v, Words xs a v ∧
    r = ⟨[[.acc ⟨smBytesAt c o 16,.write .weak v⟩]],[]⟩

end Output

namespace Tree
open Output

def oCommit (q : Tree) := record none (fun _ => ⟨[[.commitGroup true]],[]⟩) q

def oSend (t : Thread k) (r s j : Nat) (q : Tree) : Tree :=
  if wp t < 2 then
    elect t (electPC j)
      (if elected t then oStore k t.1 r s (strip (wp t) j) q else q)
  else q

def oBarrier (t : Thread k) (j : Nat) (q : Tree) : Tree :=
  let rest := bar t (syncPC j) .all q
  fence (.proxy (.sp .shared)) (if j = 3 then fence .tcBefore rest else rest)

def oWrite (t : Thread k) (s j a : Nat) (xs : Nat → Nat) (q : Tree) : Tree :=
  (List.range 8).foldr (fun v q =>
    .ask (chunk t.1 (dest s t.2 j v) a (fun z => xs (8*v+z))) fun _ _ => q) q

def oBatch (t : Thread k) (r s j : Nat) (live : Bool) (a : Nat) (q : Tree) : Tree :=
  let rest := oBarrier t j (oSend t r s j q)
  if live then
    .ask (tcRead t (loadPC j) (tc t j) (cells t j) (fun _ _ => True)) fun u v =>
      tcWait t (loadPC j+1) false (oWrite t s j a (fun z => (u.unit 0 z).loaded 4 (v.num z)) rest)
  else oWrite t s j one (fun _ => 0) rest

def output (t : Thread k) (r i : Nat) (live : Bool) (a : Nat) (q : Tree) : Tree :=
  wait t.1 (229464+8*(i%3)) (i/3+1) <|
    fence (.proxy (.sp .shared)) <| fence .tcAfter <|
      (List.range 4).foldr (fun j => oBatch t r (i%3) j live a) (oCommit q)

end Tree
end Lachesis.SparseAttention
