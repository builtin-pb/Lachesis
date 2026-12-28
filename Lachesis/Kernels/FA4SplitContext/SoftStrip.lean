import Kernels.FA4SplitContext.SoftUnused

/-! # A row handshake inside the regular loop
Only the named arrival and the last mbarrier observation can match,
except for the initial parity test on entry to the loop.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}
  {j i k m pc : Nat} {r : Record} {b : Bool}

theorem opened (shape : (observe pc (event t 208) b).shape m r)
    {mode} (hit : Marker r mode) : mode=false := by
  cases hit with
  | named =>
    obtain ⟨_,_,rfl⟩ := shape
    simp at *
  | wake => rfl

theorem entered (shape : (arrive64 t pc).shape m r) (hit : Marker r b) : b=true := by
  cases hit with
  | named => rfl
  | wake =>
    obtain ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ := shape <;>
      simp [StepOut.fail,syncEvs,barEvs,meetEv] at *

theorem setup_unused : ∀ y ∈ startup c f t (t.2.2.val/32), Unused y := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Unused.load,Unused.twin,Unused.meeting,Unused.fresh,
    Unused.start,Unused.initFence,Unused.barrier,and_true,true_and]

theorem initial_unused : ∀ y ∈ initialScan c p f t, Unused y := by
  refine List.forall_mem_append.mpr ⟨setup_unused,?_⟩
  simp only [scan,loads,fetch,requestCount,Tile.rounds]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Unused.load,Unused.wg,Unused.other (by decide : 416 ≠ 64),
    Unused.meeting,and_true,true_and]

theorem prior_unused : ∀ y ∈ priorBlock p f t B, Unused y := by
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨initial_unused,?_⟩,?_⟩
  · unfold choices prior
    split <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,Unused.load,Unused.meeting,and_true,true_and]
  simp only [prefixes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Unused.load,and_true,true_and]

theorem stores_unused : ∀ y ∈ stores f t D j pc, Unused y := by
  simp only [stores,give]
  split <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Unused.tcDone,Unused.placed,Unused.fence,Unused.arrive,Unused.warp,Unused.meeting,
    and_true,true_and]

private theorem stores_only {v : Nat}
    (h : (stores f t D j pc ++ [readFlag t k 208 v])[i]? = some x)
    (shape : x.shape m r) (hit : Marker r b) :
    b=false ∧ i+7 = width f t-1 := by
  let len := (stores f t D j pc).length
  have sz : len+8=width f t := by
    by_cases won : lead f t = (S.prog.env t).lane <;>
      simp only [len,stores,give,width,won,↓reduceIte] <;> rfl
  rcases lt_or_ge i len with lt|ge
  · rw [List.getElem?_append_left lt] at h
    exact (stores_unused x (List.mem_of_getElem? h) shape hit).elim
  rw [List.getElem?_append_right ge] at h
  have eq : i-len=0 := by
    have z : i-len < 1 := (List.getElem?_eq_some_iff.mp h).1
    omega
  rw [eq] at h
  cases Option.some.inj h
  exact ⟨opened shape hit,by omega⟩

theorem turn_only (hw : t.2.2.val < 256) (h : (turn f t D j)[i]? = some x)
    (shape : x.shape m r) (hit : Marker r b) :
    (b=true ∧ i=6) ∨ (b=false ∧ j=0 ∧ i=0) ∨ (b=false ∧ i=width f t-1) := by
  rcases lt_or_ge i 7 with lt|ge
  · cases j with
    | zero =>
      interval_cases i <;> cases Option.some.inj h
      · exact .inr (.inl ⟨opened shape hit,rfl,rfl⟩)
      · exact (Unused.flag96 hw shape hit).elim
      · exact (Unused.fence shape hit).elim
      · exact (Unused.source shape hit).elim
      · exact (Unused.source shape hit).elim
      · exact (Unused.fence shape hit).elim
      exact .inl ⟨entered shape hit,rfl⟩
    | succ j =>
      interval_cases i <;> cases Option.some.inj h
      · exact (Unused.flag96 hw shape hit).elim
      · exact (Unused.fence shape hit).elim
      · exact (Unused.source shape hit).elim
      · exact (Unused.source shape hit).elim
      · exact (Unused.store shape hit).elim
      · exact (Unused.fence shape hit).elim
      exact .inl ⟨entered shape hit,rfl⟩
  have q : ((turn f t D j).drop 7)[i-7]? = some x := by
    rw [List.getElem?_drop,Nat.add_sub_of_le ge]
    exact h
  right; right
  cases j <;> simp only [turn,openBlock,moreBlock,ready,again,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero] at q <;>
    obtain ⟨hb,eq⟩ := stores_only q shape hit <;> exact ⟨hb,by omega⟩

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.turn_only
