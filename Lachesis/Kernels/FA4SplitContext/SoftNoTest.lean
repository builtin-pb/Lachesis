import Kernels.FA4SplitContext.SoftActivity
import Kernels.FA4SplitContext.SoftMarkers

/-! # Identifying the parity tests by script position -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {pc i j m n : Nat} {fp g : List Location} {odd b : Bool}
  {x : Entry Location} {D : Transcript} {B : Block c}

def NotTest (x : Entry Location) :=
  ∀ ⦃pc fp odd⦄, x ≠ Tile.observe pc fp odd

private def probe (fp : List Location) (odd : Bool) : Record :=
  ⟨[[.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity odd)) (.num 0)⟩],
    [.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity odd)) (.num 0)⟩]],[]⟩

private theorem simulated (eq : x = Tile.observe pc fp odd) : x.shape 0 (probe fp odd) :=
  eq.symm ▸ (show (Tile.observe pc fp odd).shape 0 (probe fp odd) from ⟨_,_,rfl⟩)

theorem test_unique (eq : Tile.observe i g b = Tile.observe pc fp odd) : fp = g ∧ odd = b := by
  obtain ⟨_,_,h⟩ := simulated eq
  cases h
  exact ⟨rfl,rfl⟩

theorem NotTest.inc (one : x.meets=1) : NotTest x := by
  rintro _ _ _ rfl
  cases one

private theorem load : NotTest (Prepare.read pc fp i) := by
  intro _ _ _ eq
  obtain ⟨_,h⟩ := simulated eq
  cases h

theorem NotTest.pair : NotTest (twins pc fp g i j) := by
  intro _ _ _ eq
  obtain ⟨_,_,h⟩ := simulated eq
  cases h

private theorem fixed {count} : NotTest (fresh pc fp count) := by
  intro _ _ _ eq
  cases simulated eq

private theorem before_ : NotTest (initFence pc) := by
  intro _ _ _ eq
  cases simulated eq

theorem NotTest.fence {kind} : NotTest (fenceAt pc kind) := by
  intro _ _ _ eq
  cases simulated eq

theorem NotTest.release {tx} : NotTest (Tile.release pc fp tx) := by
  intro _ _ _ eq
  obtain ⟨_,h⟩ := simulated eq
  cases h

theorem NotTest.scalar {A v} : NotTest (Soft.scalar pc fp A v) := by
  intro _ _ _ eq
  obtain ⟨_,_,_,h⟩ := simulated eq
  cases h

theorem NotTest.leave : NotTest Tile.leave := by
  intro _ _ _ eq
  cases simulated eq

private theorem enterNoTest : NotTest Tile.start := by
  intro _ _ _ eq
  cases simulated eq

private theorem sync {q} : NotTest (exchange e pc q) := NotTest.inc rfl
private theorem block : NotTest (Prepare.barrier e pc) := NotTest.inc rfl
private theorem size_ {l} : NotTest (adjust e pc l) := NotTest.inc rfl

theorem NotTest.named {id wait} : NotTest (Prepare.named e pc id n wait) := NotTest.inc rfl

private theorem setup_safe : ∀ y ∈ startup c f t (t.2.2.val/32), NotTest y := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,load,NotTest.pair,sync,fixed,enterNoTest,before_,block,and_true,true_and]

theorem initial_safe : ∀ y ∈ initialScan c p f t, NotTest y := by
  refine List.forall_mem_append.mpr ⟨setup_safe,?_⟩
  simp only [scan,loads,fetch,requestCount,Tile.rounds]
  split_ifs <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,load,size_,NotTest.named,sync,and_true,true_and]

theorem prior_safe : ∀ y ∈ priorBlock p f t B, NotTest y := by
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨initial_safe,?_⟩,?_⟩
  · unfold choices prior
    split <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,load,sync,and_true,true_and]
  simp only [prefixes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    load,and_true,true_and]

private theorem clock {store} : NotTest (tensorWait e pc store) := NotTest.inc rfl
private theorem slot : NotTest (place t D j pc i) := NotTest.inc rfl
private theorem join : NotTest (warpSync e pc) := NotTest.inc rfl

theorem stores_safe : ∀ y ∈ stores f t D j pc, NotTest y := by
  simp only [stores,give]
  split <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    clock,slot,NotTest.fence,NotTest.release,join,sync,and_true,true_and]

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.prior_safe
