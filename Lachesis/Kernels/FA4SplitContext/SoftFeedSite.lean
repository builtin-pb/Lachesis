import Kernels.FA4SplitContext.SoftFeed
import Kernels.FA4SplitContext.SoftTestIndex

/-! # Only loop sites can participate in feeding the probability product -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}
  {j i k m pc o y n : Nat} {r : Record}

theorem release_site (shape : (Tile.release pc (shared y n 8)).shape m r)
    (hit : Contact r k o) : k=0 ∧ n=o ∧ o ≤ 136 := by
  obtain ⟨v,rfl⟩ := shape
  cases hit with
  | score => simp at *
  | signal x off w tx z low raw =>
    simp only [List.getElem?_cons_zero,Option.some.injEq,
      List.cons.injEq,Ev.acc.injEq,Access.mk.injEq] at raw
    exact ⟨rfl,Corr.Fix.shared_offset raw.1.1,low⟩

theorem query_site {odd} (shape : (Tile.observe pc (shared y n 8) odd).shape m r)
    (hit : Contact r k o) : k=1 ∧ n=o := by
  obtain ⟨_,_,rfl⟩ := shape
  cases hit with
  | signal => simp at *
  | score x u op half raw =>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,
      List.cons.injEq,Ev.acc.injEq,Access.mk.injEq] at raw
    exact ⟨rfl,Corr.Fix.shared_offset raw.1.1⟩

theorem setup_clear : ∀ y ∈ startup c f t (t.2.2.val/32), Clear y := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Clear.load,Clear.twin,Clear.meeting,Clear.fresh,
    Clear.start,Clear.initFence,Clear.barrier,and_true,true_and]

theorem initial_clear : ∀ y ∈ initialScan c p f t, Clear y := by
  refine List.forall_mem_append.mpr ⟨setup_clear,?_⟩
  simp only [scan,loads,fetch,requestCount,Tile.rounds]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Clear.load,Clear.wg,Clear.named,
    Clear.meeting,and_true,true_and]

theorem prior_clear : ∀ y ∈ priorBlock p f t B, Clear y := by
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨initial_clear,?_⟩,?_⟩
  · unfold choices prior
    split <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,Clear.load,Clear.meeting,and_true,true_and]
  simp only [prefixes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Clear.load,and_true,true_and]

theorem closing_clear : ∀ y ∈ closing t n, Clear y := by
  simp only [closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨Clear.far (by unfold flag; omega),Clear.named,Clear.endStep⟩

theorem standby_clear : ∀ y ∈ standby c p f t, Clear y :=
  List.forall_mem_append.mpr ⟨initial_clear,closing_clear⟩

theorem pickup_clear : ∀ y ∈ pickup t c.batch 0 n, Clear y := by
  simp only [pickup,List.forall_mem_cons]
  refine ⟨Clear.far (by decide),Clear.twin,?_,closing_clear⟩
  intro m r k o shape hit
  have h := release_site shape hit
  omega

theorem report_clear : ∀ y ∈ report t B D, Clear y := by
  simp only [report,arrive64,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Clear.store,Clear.named,and_true]

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.pickup_clear
