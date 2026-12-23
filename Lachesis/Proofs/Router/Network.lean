import Proofs.Router.Gather
import Proofs.Router.Selection

/-!
# Packing and sorting four keys, PCs 289–348

The four register pairs holding candidate scores and IDs are packed
and sorted using the same five comparisons as `Key.order4`. Preserve
the exact order and the reset key used by the following loop, then
derive a range for every key with no assumption on the scores.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {flag g0 g1 g2 g3 v0 v1 v2 v3 : Nat}

/-- Register state on entry to the unrolled expert-selection loop. -/
def loopRegs (y : Challenge ℓ d) (flag a b c e z prev j : Nat) : Regs :=
  (293,a)::(297,b)::(296,c)::(294,e)::(299,z)::(300,0)::(302,prev)::(303,j)::
  (304,524296+4*j)::(306,(2^32-8+j)%2^32)::(251,8)::routeRegs y flag

private def packedRegs (y : Challenge ℓ d) (flag a b c e low : Nat) : Regs :=
  (260,a)::(269,b)::(278,c)::(287,e)::(286,AluOp.apply (.cvt 64 32 false) [low])::
  (251,8)::routeRegs y flag

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem packCandidates (h : Point y 289 15 6 12 (candidateRegs y flag g0 g1 g2 g3 v0 v1 v2 v3)) :
    Point y 326 15 6 12 (packedRegs y flag
      (Key.encode v0 (expertId y g0)) (Key.encode v1 (expertId y g1))
      (Key.encode v2 (expertId y g2)) (Key.encode v3 (expertId y g3))
      (Key.index (expertId y g3))) := by
  have h := h.arg rfl rfl (by decide) (by decide) 200 rfl
    (by decide) (by decide) (by decide) (by decide)
  rw [y.hc.topK] at h
  router_alu h 9
  have h := h.pin (w := Key.encode v0 (expertId y g0)) rfl
  router_alu h 9
  have h := h.pin (w := Key.encode v1 (expertId y g1)) rfl
  router_alu h 9
  have h := h.pin (w := Key.encode v2 (expertId y g2)) rfl
  router_alu h 9
  exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem sortCandidates {a b c e low : Nat} (h : Point y 326 15 6 12 (packedRegs y flag a b c e low)) :
    ∃ u v w x, Key.order4 a b c e = [u,v,w,x] ∧
      Point y 349 15 6 12 (loopRegs y flag u v w x (Key.reset low) 0 0) := by
  router_alu h 11
  have h := h.branch (q := 338) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 5
  have h := h.branch (q := 344) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 5
  refine ⟨_,_,_,_,rfl,?_⟩
  exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- From the group indices to the four ordered keys in the loop registers.
The scores of real candidates come from this lane's shared read records. -/
theorem network (h : Point y 237 15 6 12 (gatheredRegs y flag g0 g1 g2 g3))
    (h0 : g0 ≤ 8) (h1 : g1 ≤ 8) (h2 : g2 ≤ 8) (h3 : g3 ≤ 8) :
    ∃ v0 v1 v2 v3 a b c e,
      CandidateScore y g0 v0 ∧ CandidateScore y g1 v1 ∧
      CandidateScore y g2 v2 ∧ CandidateScore y g3 v3 ∧
      Key.order4 (Key.encode v0 (expertId y g0)) (Key.encode v1 (expertId y g1))
        (Key.encode v2 (expertId y g2)) (Key.encode v3 (expertId y g3)) = [a,b,c,e] ∧
      Key.Good 287 a ∧ Key.Good 287 b ∧ Key.Good 287 c ∧ Key.Good 287 e ∧
      Key.Good 287 (Key.reset (Key.index (expertId y g3))) ∧
      Point y 349 15 6 12 (loopRegs y flag a b c e (Key.reset (Key.index (expertId y g3))) 0 0) := by
  obtain ⟨v0,v1,v2,v3,h0',h1',h2',h3',h⟩ := gather h h0 h1 h2 h3
  obtain ⟨a,b,c,e,hs,h⟩ := sortCandidates (packCandidates h)
  have good (x) (hx : x ∈ [a,b,c,e]) : Key.Good 287 x := by
    rw [← hs] at hx
    have hm := (Key.order4_spec (Key.encode_lt _ _) (Key.encode_lt _ _)
      (Key.encode_lt _ _) (Key.encode_lt _ _)).1 x |>.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      exact Key.Good.pack _ (expertId_le y (by assumption))
  exact ⟨v0,v1,v2,v3,a,b,c,e,h0',h1',h2',h3',hs,good _ (by simp),good _ (by simp),good _ (by simp),good _ (by simp),
    Key.Good.reset (expertId_le y h3),h⟩

#print axioms network

end Lachesis.Router
