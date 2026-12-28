import Kernels.FA4SplitContext.Ring
import Kernels.FA4Causal.RulesMma

/-! # Query, key and value descriptors of W12

Each slot begins on a 1024-byte boundary. The first 64 columns occupy
one plane, in steps of 16. Each further plane is 128 bytes per row.
For the values we instead move down 16 rows at each instruction. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow
open FA4Causal (hiDesc nudge)

def queries (u : Nat) := 3072 + 49152*u
def buffer (st : Nat) := 134144 + 24576*st
def loQ (u i : Nat) := 65536 + (1024 + queries u)/16 + nudge i
def loK (st : Nat) := 65536 + (1024 + buffer st)/16
def loV (st : Nat) := 33554432 + (1024 + buffer st)/16
def bump (i : Nat) := 2 * (i % 4) + 512 * (i / 4)
def dQ (u i : Nat) := loQ u i + 2^32*hiDesc
def dK (st i : Nat) := loK st + bump i + 2^32*hiDesc
def dV (st i : Nat) := loV st + 128*i + 2^32*hiDesc

theorem decodeQ : ∀ u < 2, ∀ i < 12, Desc.of (dQ u i) =
    some ⟨1024 + queries u + 32*(i%4) + 16384*(i/4),16,1024,0,128⟩ := by decide +kernel

theorem decodeK : ∀ st < 4, ∀ i < 12, Desc.of (dK st i) =
    some ⟨1024 + buffer st + 32*(i%4) + 8192*(i/4),16,1024,0,128⟩ := by decide +kernel

theorem decodeV : ∀ st < 4, ∀ i < 4, Desc.of (dV st i) =
    some ⟨1024 + buffer st + 2048*i,8192,1024,0,128⟩ := by decide +kernel

theorem unpackQ : ∀ u < 2, ∀ i < 12,
    bits (dQ u i) 0 32 = loQ u i ∧ bits (dQ u i) 32 32 = hiDesc := by decide +kernel

theorem shiftQ : ∀ u < 2, ∀ i < 12, AluOp.apply (.add 32)
    [loQ (1-u) i, if u = 0 then 4294964224 else 3072] = loQ u i := by decide +kernel

theorem packQ : ∀ u < 2, ∀ i < 12,
    AluOp.apply (.pack 32) [loQ u i,hiDesc] = dQ u i := by decide +kernel

theorem addK : ∀ st < 4, ∀ i < 12,
    AluOp.apply (.add 32) [loK st,bump i] = loK st + bump i := by decide +kernel

theorem packK : ∀ st < 4, ∀ i < 12,
    AluOp.apply (.pack 32) [loK st + bump i,hiDesc] = dK st i := by decide +kernel

theorem stepV : ∀ st < 4, ∀ i < 3, AluOp.apply (.add 32)
    [loV st + 128*i,128] = loV st + 128*(i+1) := by decide +kernel

theorem packV : ∀ st < 4, ∀ i < 4,
    AluOp.apply (.pack 32) [loV st + 128*i,hiDesc] = dV st i := by decide +kernel

theorem baseKV : ∀ st < 4,
    let t := AluOp.apply (.madLo 32) [st,24576,1024]
    let x := AluOp.apply (.add 32) [t,134144]
    let y := AluOp.apply (.shr 32 false) [x,4]
    let z := AluOp.apply (.and 32) [y,16320]
    AluOp.apply (.or 32) [z,65536] = loK st ∧
    AluOp.apply (.or 32) [z,33554432] = loV st ∧
    loK st < 2^32 ∧ loV st < 2^32 := by decide +kernel

theorem ringAddr : ∀ st < 4,
    let a := AluOp.apply (.shl 32) [st,3]
    AluOp.apply (.add 32) [1024,a] = 1024+8*st ∧
    AluOp.apply (.add 32) [1024+8*st,32] = 1024+(32+8*st) := by decide +kernel

end Lachesis.FA4SplitContext.Tile.Matrix
