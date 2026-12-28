import Kernels.FA4SplitContext.InputStatsQuiet

/-! # Distinguishing statistic loads from the output transpose -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Corr.Fix
open Corr.Fix.Output (atByte used)
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {k : KLaunch}
  {p f : Launched} {e : Env Front.Reg Location} {B : Block c}
  {x u j b tid pc : Nat} {Z : Packed}
  {a : Entry Location} {xs ys : List (Entry Location)}

attribute [local simp] Quiet.load Quiet.twin Quiet.post Quiet.endStep Quiet.start Quiet.fence
  Quiet.meeting Quiet.wg Quiet.bar Quiet.barrier Quiet.tc Quiet.tcDone Quiet.scaled Quiet.pair
  Quiet.single Quiet.four Quiet.wait Far.param Far.arg Far.header

theorem initial (hw : t.2.2.val/128=2) :
    ∀ a ∈ startup c f t (t.2.2.val/32), Quiet a := by
  rw [startup,if_neg (by omega)]
  simp [firstSteps,arguments,broadcasts,joinInit,
    show ∀ n, Quiet (Tile.initFence (L:=Location) n) from fun _ => Quiet.fence]

theorem leading : ∀ a ∈ Corr.Fix.lead c p t, Quiet a := by
  simp only [Corr.Fix.lead,Corr.Fix.scan,loads,Tile.rounds,fetch,requestCount]
  split_ifs <;> simp

theorem idle (hw : t.2.2.val/128=2) : ∀ a ∈ standby c p f t, Quiet a := by
  rw [standby,List.forall_mem_append,List.forall_mem_append]
  exact ⟨initial hw,leading,by simp [Corr.Fix.closing]⟩

theorem early (hw : t.2.2.val/128=2) :
    ∀ a ∈ startup c f t (t.2.2.val/32) ++ cue c p t b, Quiet a := by
  unfold cue Corr.Fix.choices Corr.Fix.prior
  rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_append]
  refine ⟨initial hw,⟨leading,?_⟩,?_⟩
  · split <;> simp
  simp [sizes,beginBars]

private theorem slab_ {vec} : ∀ a ∈ slab e x tid u j b vec, Quiet a := by
  simp [slab,tcRead]

theorem sweep_ {vec} : ∀ a ∈ sweep e x tid u b vec, Quiet a := by
  simp only [sweep,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Quiet.fence,Quiet.tcDone,and_true,true_and]
  repeat' first | exact slab_ | constructor

theorem hand {winner} : ∀ a ∈ Corr.Fix.handoff e (shared x) winner b, Quiet a := by
  have h : ∀ pc q n v w, Quiet (read4 pc (shared x 2384 4) (shared x 2388 4)
      (shared x 2392 4) (shared x 2396 4) q n v w) := by
    intros
    apply Quiet.quad <;> apply Far.mail <;> decide
  unfold Corr.Fix.handoff Corr.Fix.pickup Corr.Fix.closing
  split <;> simp [h]

theorem published {F} : ∀ a ∈ Corr.Fix.publish t u F, Quiet a := by
  refine List.forall_mem_append.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
    simp only [Corr.Fix.transfer,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> first | exact Quiet.tc | exact Quiet.four
  simp

theorem logs_ {F} : ∀ a ∈ B.logs k tid x F, Quiet a := by
  simp only [Block.logs,Block.putLog]
  split_ifs <;> simp

def Above (a : Entry Location) :=
  ∀ ⦃m r x j⦄, a.shape m r → used j → Seen r x j → 2432 ≤ j

private theorem emit : ∀ a ∈ B.emit k tid u j Z, Above a := by
  have ok : ∀ a ∈ B.emit k tid u j Z, Quiet a := by
    simp [Block.emit,Block.stripe]
  exact fun a ha _ _ _ _ hs used h => (ok _ ha hs used h).elim

private theorem later : ∀ a ∈ B.later k tid u j Z, Above a := by
  unfold Block.later
  split
  · exact emit
  simp

private theorem pull_high {v} : Above (pickUp pc x tid u j v Z) := by
  rintro _ _ _ d ⟨_,_,rfl⟩ _ ⟨fp,y,mem,hit⟩
  simp at mem
  rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    obtain ⟨i,lt,loc⟩ := W15.shared_byte hit <;>
    simp [atByte,pull,pad] at loc <;> omega

theorem output : ∀ a ∈ B.distribution k x tid u Z, Above a := by
  simp only [Block.distribution,List.forall_mem_append]
  iterate 7 refine And.intro ?_ later
  constructor
  · intro a hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact pull_high
  rw [Block.firstRow]
  split
  · refine List.forall_mem_append.mpr ⟨?_,emit⟩
    simp only [Block.deferred,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,pull_high,and_true,true_and]
  simp

end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.output
