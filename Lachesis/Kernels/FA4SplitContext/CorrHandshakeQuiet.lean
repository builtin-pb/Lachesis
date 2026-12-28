import Kernels.FA4SplitContext.CorrHandshake

/-! # Prefix and suffix disjoint from every handshake -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {B : Block c} {k : KLaunch} {e : Env Reg Location} {x : Entry Location}
  {j u i d b z tid : Nat}


theorem quiet_setup (warp : t.2.2.val/128=2) :
    ∀ x ∈ startup c f t (t.2.2.val/32), NoHandshake x := by
  rw [startup,if_neg (by omega)]
  simp (disch := decide) only [firstSteps,Tile.arguments,broadcasts,joinInit,List.forall_mem_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,NoHandshake.start,
    NoHandshake.load,NoHandshake.twin,NoHandshake.meeting,NoHandshake.barrier,
    show ∀ n, NoHandshake (Tile.initFence (L:=Location) n) from fun _ => NoHandshake.fence,
    and_true,true_and]

theorem quiet_lead : ∀ x ∈ lead c p t, NoHandshake x := by
  simp (disch := decide) only [lead,scan,loads,Tile.rounds,fetch,requestCount]
  split_ifs <;> simp (disch := decide) only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,NoHandshake.load,NoHandshake.wg,NoHandshake.meeting,
    NoHandshake.bar,NoHandshake.releaseOther,and_true,true_and]

theorem quiet_closing : ∀ x ∈ closing e, NoHandshake x := by
  simp (disch := decide) only [closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    NoHandshake.bar,NoHandshake.endStep,and_true,true_and]

theorem quiet_idle (warp : t.2.2.val/128=2) : ∀ x ∈ standby c p f t, NoHandshake x := by
  simp (disch := decide) only [standby,List.forall_mem_append]
  exact ⟨quiet_setup warp,quiet_lead,quiet_closing⟩

theorem Block.quiet_front (warp : t.2.2.val/128=2) :
    ∀ x ∈ B.front t p f, NoHandshake x := by
  refine List.forall_mem_append.mpr ⟨quiet_setup warp,?_⟩
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨quiet_lead,?_⟩,?_⟩
  · unfold choices Fix.prior
    split <;> simp (disch := decide) only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,NoHandshake.load,NoHandshake.meeting,and_true,true_and]
  simp (disch := decide) only [sizes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    NoHandshake.load,and_true,true_and]

private theorem quiet_slab {vec} :
    ∀ x ∈ slab e z tid u j b vec, NoHandshake x := by
  simp (disch := decide) only [slab,tcRead,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    NoHandshake.tc,NoHandshake.scaled,and_true,true_and]

theorem quiet_sweep {vec} :
    ∀ x ∈ sweep e z tid u b vec, NoHandshake x := by
  simp (disch := decide) only [sweep,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,NoHandshake.fence,NoHandshake.tcDone,and_true,true_and]
  repeat' first | exact quiet_slab | constructor

theorem quiet_handoff {winner} : ∀ x ∈ handoff e (shared z) winner b, NoHandshake x := by
  unfold handoff pickup closing
  split <;> simp (disch := decide) only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,NoHandshake.wait,NoHandshake.meeting,NoHandshake.quad,NoHandshake.endStep,
    NoHandshake.bar,
    NoHandshake.releaseOther,and_true,true_and]

theorem quiet_publish {F} : ∀ x ∈ publish t u F, NoHandshake x := by
  refine List.forall_mem_append.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hx
    simp (disch := decide) only [transfer,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> first | exact NoHandshake.tc | exact NoHandshake.four
  simp (disch := decide) only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    NoHandshake.fence,NoHandshake.tcDone,NoHandshake.bar,NoHandshake.releaseOther,and_true,true_and]

namespace Block

theorem quiet_logs {F} : ∀ x ∈ B.logs k tid z F, NoHandshake x := by
  simp (disch := decide) only [logs,putLog]
  split_ifs <;> simp (disch := decide) only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,NoHandshake.single,and_true,true_and,
    NoHandshake.releaseOther]

private theorem quiet_emit {Z} : ∀ x ∈ B.emit k tid u j Z, NoHandshake x := by
  simp (disch := decide) only [emit,stripe,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,NoHandshake.pair,and_true,true_and]

private theorem quiet_later {Z} : ∀ x ∈ B.later k tid u j Z, NoHandshake x := by
  unfold later
  split
  · exact quiet_emit
  simp

theorem quiet_distribution {Z} : ∀ x ∈ B.distribution k z tid u Z, NoHandshake x := by
  simp (disch := decide) only [distribution,List.forall_mem_append]
  iterate 7 refine And.intro ?_ quiet_later
  constructor
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact .twin
  rw [firstRow]
  split
  · refine List.forall_mem_append.mpr ⟨?_,quiet_emit⟩
    simp (disch := decide) only [deferred,pickUp,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,NoHandshake.twin,and_true,true_and]
  simp

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.quiet_distribution
