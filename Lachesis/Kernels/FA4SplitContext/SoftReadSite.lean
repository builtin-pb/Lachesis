import Kernels.FA4SplitContext.SoftIndex
import Kernels.FA4SplitContext.CorrNoUnits

/-! # The only four lane transfers in an iteration
Two loads are at different positions on the first tile. The two stores
occupy the same positions in the opening and steady-state loops. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile
open Tile.Loader (Quiet NoCopy)
open Corr.Fix (Block)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {B : Block c} {D : Transcript} {x : Entry Location} {i j k n pc : Nat}

private theorem init_clear {ls : List Location} {count} : NoCopy (Tile.fresh pc ls count) := by
  rintro _ _ rfl; rfl

private theorem output {ls : List Location} {allow expected} :
    NoCopy (scalar pc ls allow expected) := by
  rintro _ _ ⟨_,_,_,rfl⟩; rfl

attribute [local simp] NoCopy.load NoCopy.twin NoCopy.wait NoCopy.arrive NoCopy.endStep
  NoCopy.fence NoCopy.meeting NoCopy.wg NoCopy.bar NoCopy.waitStart NoCopy.init
  NoCopy.sync Quiet.nil Quiet.cons Quiet.append Corr.Fix.Unissued.named
  Corr.Fix.Unissued.wait init_clear output

private theorem initial_quiet : Quiet (initialScan c p f t) := by
  have start : Quiet (startup c f t (t.2.2.val/32)) := by
    simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
      stageCorrections,stageMail,joinInit]
    split_ifs <;> simp
  refine Quiet.append.mpr ⟨start,?_⟩
  simp only [scan,loads,fetch,requestCount,Tile.rounds]
  split_ifs <;> simp

theorem idle_quiet : Quiet (standby c p f t) := by
  simp [standby,initial_quiet,closing]

private theorem lead_quiet : Quiet (priorBlock p f t B) := by
  refine Quiet.append.mpr ⟨Quiet.append.mpr ⟨initial_quiet,?_⟩,?_⟩
  · unfold choices prior
    split <;> simp
  simp [prefixes]

private theorem stores_only (at_ : (stores f t D j pc ++ [readFlag t i 208 k])[n]? = some x)
    (noise : ¬NoCopy x) : n=1 ∨ n=5 := by
  have short : n < 8 := by
    by_contra! long
    apply noise
    have clear : Quiet ((stores f t D j pc ++ [readFlag t i 208 k]).drop 8) := by
      by_cases won : lead f t=(S.prog.env t).lane <;>
        simp [stores,give,won,readFlag]
    exact clear x (List.mem_of_getElem? (i:=n-8)
      (by rw [List.getElem?_drop,Nat.add_sub_of_le long]; exact at_))
  interval_cases n <;> cases Option.some.inj at_
  · exact (noise Corr.Fix.Unissued.wait).elim
  · exact .inl rfl
  · exact (noise Corr.Fix.Unissued.wait).elim
  · exact (noise .fence).elim
  · exact (noise .arrive).elim
  · exact .inr rfl
  · exact (noise Corr.Fix.Unissued.wait).elim
  exact (noise .fence).elim

private theorem only_turn (at_ : (turn f t D j)[k]?=some x) (noise : ¬NoCopy x) :
    ∃ v < 2, k=sourceIndex j v ∨ k=storeIndex v := by
  by_cases front : k<7
  · cases j <;> interval_cases k <;> cases Option.some.inj at_
    all_goals first
      | exact (noise .wait).elim
      | exact (noise .fence).elim
      | exact (noise Corr.Fix.Unissued.named).elim
      | exact (noise output).elim
      | exact ⟨0,by decide,.inl rfl⟩
      | exact ⟨1,by decide,.inl rfl⟩
  have rest : k=8 ∨ k=12 := by
    suffices k-7=1 ∨ k-7=5 by omega
    have site : ((turn f t D j).drop 7)[k-7]? = some x := by
      rw [List.getElem?_drop,Nat.add_sub_of_le (by omega : 7≤k)]
      exact at_
    cases j <;> simp only [turn,openBlock,moreBlock,ready,again,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] at site <;>
      exact stores_only site noise
  rcases rest with rfl|rfl
  · exact ⟨0,by decide,.inr rfl⟩
  exact ⟨1,by decide,.inr rfl⟩

theorem only_site (pos : 0<size B) (site : (trace p f t B D)[k]?=some x)
    (noise : ¬NoCopy x) :
    ∃ j<size B, ∃ v<2, k=atBlock p f t B j+sourceIndex j v ∨
      k=atBlock p f t B j+storeIndex v := by
  rcases trace_part pos site with before|⟨j,hj,d,rfl,get⟩|⟨d,_,get⟩|⟨d,_,get⟩
  · exact (noise (lead_quiet _ before)).elim
  · obtain ⟨v,hv,h⟩ := only_turn get noise
    exact ⟨j,hj,v,hv,h.imp (congrArg _) (congrArg _)⟩
  · have clear : Quiet (report t B D) := by simp [report,arrive64]
    exact (noise (clear _ (List.mem_of_getElem? get))).elim
  have clear : Quiet (pickup t c.batch 0 (0+size B)) := by simp [pickup,closing]
  exact (noise (clear _ (List.mem_of_getElem? get))).elim

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.only_site
