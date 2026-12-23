import Proofs.Snapshot.Fp8Gemm.Traffic.Inbound
import Proofs.Snapshot.Fp8Gemm.Traffic.Boxes
import Proofs.Snapshot.Fp8Gemm.Traffic.Posts

/-!
# Every source of a shared write

The decoder gives us the instruction set for this program. The sparse
value proof only supplies operands. The records can come from any
issued prefix, with their own stop, even before agreement on a wait,
a collective or a work assignment.
-/

namespace Lachesis.Gemm.Traffic

open Front Project Flow

variable {ℓ : KLaunch} {a b c u k home j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
  {out : StepOut Loc} {z : State} (hit : Touch out (octet home j) true)
include h start le hit
local notation "E" => ℓ.env program u t
local notation "S" => x.st k

def accepts (p : Nat) : Flow.Line → Bool
  | (_,.ld ..) | (_,.waitLoop ..) | (_,.mma ..) => true
  | (_,.cpBulk (.sp .global) (.sp .shared) _ _ (.tile [_]) none none false) => true
  | (_,.cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some _) _ true) => true
  | (_,.st ..) | (_,.alloc ..) | (_,.commit ..) | (_,.tryCancel _ _ true) | (_,.mbInit ..) => true
  | (none,.arrive _ (.sp .shared) ..) => localPost p
  | (none,.arrive o .cluster ..) =>
    !(localPost p) && decide (credit p = true → o = .strong (.relaxed,.relaxed) .cluster)
  | (some (630,true),.arrive (.strong (.relaxed,.relaxed) .cluster)
      .cluster 632 (.disp 631 32 0) (.imm 1) (.reg 629)) => true
  | _ => false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 2500000 in
omit h start le hit in
theorem classified : program.body.zipIdx.all
    (fun (l,p) => avoidsShared l.2 || accepts p l) = true := by by_reduction

set_option maxHeartbeats 800000 in
theorem source {line : Flow.Line} (site : program.body[(S).pc]? = some line)
    (active : line.1.eval E S = some true)
    (run : Took E S line.2 out z) : Writer ℓ u t.val home j (S).pc out := by
  have pass := List.all_eq_true.mp classified (line,(S).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  change (avoidsShared line.2 || accepts (S).pc line) = true at pass
  rw [hit.shared run,Bool.false_or] at pass
  unfold accepts at pass
  split at pass <;> try contradiction
  · exact False.elim (Touch.load_only run hit)
  · exact False.elim (Touch.wait_only run hit)
  · exact False.elim (Touch.multiply run hit)
  · exact False.elim (Touch.outbound run hit)
  · exact inbound h x start le hit site run
  · exact put h x start le hit site run
  · exact allocation h x start le hit site run
  · exact commit h x start le hit site run
  · exact cancel h x start le site run
  · exact beginAt h x start le hit site run
  · exact arriveLocal h x start le hit site pass run
  · obtain ⟨pc,ord⟩ := Bool.and_eq_true_iff.mp pass
    exact arriveRemote h x start le hit site (by simpa using pc) (of_decide_eq_true ord) run
  · exact arm h x start le hit site active run

omit le in
theorem writers (hr : rs[k]? = some out) : Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨g,i,site,active,run⟩ := hit.issued (x.step hr)
  exact source (line := (g,i)) h x start (List.getElem?_eq_some_iff.mp hr).choose.le hit site active run

end Lachesis.Gemm.Traffic
