import Kernels.FA4SplitContext.SoftCertified

/-! # No ordinary stores outside publication of a scale or statistic -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (StoreFree Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}
  {j i k pc : Nat}

private theorem fresh_free {ls : List Location} {v} :
    StoreFree (fresh pc ls v) := by rintro _ _ rfl _ _; simp

private theorem warp_free : StoreFree (warpSync (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> simp [StepOut.fail,syncEvs,meetEv]

private theorem place_free : StoreFree (place t D j pc i) := by
  rintro _ _ ⟨_,_,h⟩
  exact StoreFree.tc h

private theorem load_free : StoreFree (retrieve t D j pc i) := StoreFree.tc

private theorem setup_free : ∀ y ∈ startup c f t (t.2.2.val/32), StoreFree y := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,StoreFree.load,StoreFree.twin,StoreFree.meeting,fresh_free,
    show StoreFree (Tile.start (L:=Location)) from Corr.Fix.Passive.start.free,
    show ∀ n, StoreFree (Tile.initFence (L:=Location) n) from fun _ => Corr.Fix.Passive.fence.free,
    show ∀ n, StoreFree (Prepare.barrier (S.prog.env t) n) from fun _ => Corr.Fix.Passive.barrier.free,
    and_true,true_and]

private theorem initial_free : ∀ y ∈ initialScan c p f t, StoreFree y := by
  refine List.forall_mem_append.mpr ⟨setup_free,?_⟩
  simp only [scan,loads,fetch,requestCount,Tile.rounds]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,StoreFree.load,StoreFree.wg,StoreFree.bar,StoreFree.meeting,
    and_true,true_and]

theorem prior_free : ∀ y ∈ priorBlock p f t B, StoreFree y := by
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨initial_free,?_⟩,?_⟩
  · unfold choices prior
    split <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,StoreFree.load,StoreFree.meeting,and_true,true_and]
  simp only [prefixes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    StoreFree.load,and_true,true_and]

theorem standby_free : ∀ y ∈ standby c p f t, StoreFree y := by
  refine List.forall_mem_append.mpr ⟨initial_free,?_⟩
  simp only [closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    StoreFree.wait,StoreFree.bar,StoreFree.endStep,and_true,true_and]

theorem pickup_free : ∀ y ∈ pickup t c.batch i k, StoreFree y := by
  simp only [pickup,closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    StoreFree.wait,StoreFree.twin,StoreFree.arrive,StoreFree.bar,StoreFree.endStep,and_true,true_and]

theorem stores_free : ∀ y ∈ stores f t D j pc, StoreFree y := by
  simp only [stores,give]
  split <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    StoreFree.tcDone,place_free,StoreFree.fence,StoreFree.arrive,warp_free,StoreFree.meeting,
    and_true,true_and]

theorem turn_free (h : (turn f t D j)[i]? = some x) (write : ¬StoreFree x) :
    ∃ k, j=k+1 ∧ i=4 ∧ x=correction t D k := by
  have hit := List.mem_of_getElem? h
  cases j with
  | zero =>
    have all : ∀ y ∈ turn f t D 0, StoreFree y := by
      simp only [turn,openBlock,ready,arrive64,readFlag,List.forall_mem_cons,List.forall_mem_append,
        List.not_mem_nil,false_implies,implies_true,StoreFree.wait,StoreFree.fence,
        StoreFree.bar,load_free,and_true,true_and]
      exact stores_free
    exact (write (all x hit)).elim
  | succ k =>
    have tail : ∀ y ∈ (turn f t D (k+1)).drop 5, StoreFree y := by
      simp only [turn,moreBlock,again,List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero,arrive64,readFlag,List.forall_mem_cons,List.forall_mem_append,
        List.not_mem_nil,false_implies,implies_true,StoreFree.wait,StoreFree.fence,
        StoreFree.bar,and_true,true_and]
      exact stores_free
    have lt : i < 5 := by
      by_contra! bad
      apply write
      exact tail x (List.mem_of_getElem? (i:=i-5) (by rw [List.getElem?_drop,Nat.add_sub_of_le bad]; exact h))
    interval_cases i <;> cases Option.some.inj h
    · exact (write .wait).elim
    · exact (write .fence).elim
    · exact (write load_free).elim
    · exact (write load_free).elim
    exact ⟨k,rfl,rfl,rfl⟩

end Lachesis.FA4SplitContext.Soft
