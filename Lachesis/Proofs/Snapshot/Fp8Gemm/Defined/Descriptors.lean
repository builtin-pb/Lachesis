import Proofs.Snapshot.Fp8Gemm.Defined.Factors

/-! # The operands of the kernel's four multiplies

Read off the code that computes them, for every stage of the input ring, accumulator and CTA of a cluster. -/
namespace Lachesis.Gemm.Defined.Mma
open Front Project Project.Defined Flow

/-- The multiplies: line, and the registers of A's and B's descriptors, the form, a mask word and whether to add. -/
def factors : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(928,777,774,778,779,780),(947,794,790,795,797,798),(966,812,808,813,815,816),(985,830,827,831,833,834)]

def inputs (r n v : Nat) : Nat := if v = windowVar then r * PTX.ctaSharedWindow else n

def formed (code : List Flow.Line) : Nat × Nat × Nat × Nat × Nat × Nat → Bool
  | (p,a,b,i,z,e) =>
    code[p]? == some (none,.mma .f8f6f4 (.reg 742) 0 (.reg a) none (.reg b) (.reg i) (List.replicate 8 (.reg z)) none (.reg e)) &&
    (resolve code [1002,1024] p [752] 20 a).any (fun t => (List.range 4).all fun r => (List.range 8).all fun n => roomy 128 (t.eval (inputs r n))) &&
    (resolve code [1002,1024] p [752] 20 b).any (fun t => (List.range 4).all fun r => (List.range 8).all fun n => roomy 64 (t.eval (inputs r n))) &&
    resolve code [1002,1024] p [715,683] 20 742 == some (.binary (.add 32) (.binary (.shl 32) (.var 715) (.lit 7)) (.var 683)) &&
    resolve code [1002,1024] p [] 20 i == some (.lit 270532624) && resolve code [1002,1024] p [] 20 z == some (.lit 0)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem sitesFormed : factors.all (formed program.body) = true := by by_reduction

/-- A ring's cursor between a line that uses it and one that moves it. -/
def cursors : List (Nat × Nat × Nat × Nat) := [(895,985,752,8),(880,1002,715,4)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem held : cursors.all (fun (p,q,d,m) => (Traffic.table.live p).contains d && Traffic.table.form d == .var (d+1) &&
    Traffic.cap (d+1) == m && Interval.check ⟨p+1,q,[d]⟩ program.body &&
    program.body[p]?.any fun l => !(Instr.dsts l.2).contains d) = true := by by_reduction

end Lachesis.Gemm.Defined.Mma
