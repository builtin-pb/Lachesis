import Kernels.FA4SplitContext.MatrixProgressCreditBlank
import Kernels.FA4SplitContext.CorrFeedIndex

/-! # The correction credit follows both published halves -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
open Front Flow Prepare Tile Corr.Fix
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {i j k m n x d h : Nat} {y : Entry Location} {B : Block c}
  {r : Record} {e w : H.E}

namespace Clears

theorem setup (warp : t.2.2.val/128=2) :
    Clears (startup c f t (t.2.2.val/32)) := by
  rw [startup,if_neg (by omega)]
  simp [firstSteps,Tile.arguments,broadcasts,joinInit]

theorem front : Clears (cue c p t B.b) := by
  have go : Clears (lead c p t) := by
    simp only [lead,Corr.Fix.scan,Tile.loads,fetch,requestCount,Tile.rounds]
    split_ifs <;> simp (disch := decide) [Blank.arrive]
  unfold cue
  rw [append,append]
  refine ⟨⟨go,?_⟩,?_⟩
  · unfold Corr.Fix.choices Corr.Fix.prior
    split <;> simp
  simp (disch := decide) [sizes,beginBars,Blank.arrive]

theorem repeatOne {F : Nat → Factors} (hu : h<2) :
    Clears (Corr.Fix.one t F h) := by
  rw [Corr.Fix.one,append]
  constructor
  · unfold Corr.Fix.stage
    split <;> simp [sweep,slab,tcRead]
  simp (disch := omega) [Corr.Fix.signal,Blank.arrive]

theorem repeats {A : Nat → Nat → Factors} :
    Clears (series t A n) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,append,append]
    exact ⟨repeatOne (by decide),repeatOne (by decide),ih⟩

theorem render {F Z} (hu : h<2) :
    Clears (B.stageOut p.ℓ t h F Z) := by
  rw [Block.stageOut,append,append]
  refine ⟨?_,?_,?_⟩
  · unfold stats
    split <;> simp (disch := omega) [Blank.arrive]
  · unfold Corr.Fix.publish
    rw [append]
    constructor
    · intro y hy
      obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
      have ok : Clears (transfer (S.prog.env t) t.2.1.val t.2.2.val h j F) := by
        simp [transfer,tcRead]
      exact ok y hit
    simp
  have emit {j} : Clears (B.emit p.ℓ t.2.2.val h j Z) := by
    simp [Block.emit,Block.stripe]
  have later {j} : Clears (B.later p.ℓ t.2.2.val h j Z) := by
    unfold Block.later
    split
    · exact emit
    simp
  simp only [Block.distribution,append]
  iterate 7 refine And.intro ?_ later
  constructor
  · intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Blank.twin
  rw [Block.firstRow]
  split
  · exact append.mpr ⟨by simp [Block.deferred,pickUp],emit⟩
  simp

theorem log {F} : Clears (B.logs p.ℓ t.2.2.val t.2.1.val F) := by
  simp only [Block.logs,Block.putLog]
  split_ifs <;> simp (disch := decide) [Blank.arrive]

end Clears

noncomputable def prior (H : History c S p f a) (B : Block c) (t : S.Thread) :=
  let F := B.finals H t
  let z := B.packed H t
  B.earlyActions p f t (B.factors H t) ++ B.stageOut p.ℓ t 0 (F 0) (z 0) ++
    B.stageOut p.ℓ t 1 (F 1) (z 1) ++ B.logs p.ℓ t.2.2.val t.2.1.val F

theorem prior_size : (prior H B t).length =
    B.lastAt H t 1+(B.logs p.ℓ t.2.2.val t.2.1.val (B.finals H t)).length := by
  simp only [prior,List.length_append]
  rfl

theorem prior_clear (warp : t.2.2.val/128=2) : Clears (prior H B t) := by
  simp only [prior,Block.earlyActions,Clears.append]
  exact ⟨⟨⟨⟨Clears.setup warp,Clears.front,Clears.repeats⟩,Clears.render (by decide)⟩,
    Clears.render (by decide)⟩,Clears.log⟩

theorem prior_split : B.itinerary H t =
    prior H B t ++ handoff (S.prog.env t) (shared t.2.1.val) (Soft.lead f t) c.batch := by
  rw [Block.itinerary,Block.separate]
  simp only [Block.ending,prior,Soft.lead,List.append_assoc]

theorem correction_only (warp : t.2.2.val/128=2)
    (get : (B.itinerary H t)[i]?=some y)
    (shape : y.shape m r) (hit : Wanted r) :
    Soft.lead f t=(S.prog.env t).lane ∧ i=(prior H B t).length+2 ∧
      y=Tile.release 5296 (shared t.2.1.val 256 8) := by
  rw [prior_split] at get
  by_cases lt : i<(prior H B t).length
  · rw [List.getElem?_append_left lt] at get
    exact ((prior_clear warp _ (List.mem_of_getElem? get) shape).1 hit).elim
  rw [List.getElem?_append_right (by omega)] at get
  generalize eq : i-(prior H B t).length=n at get
  have tail : Clears (Corr.Fix.pickup (S.prog.env t) (shared t.2.1.val) c.batch) := by
    simp (disch := decide) [Corr.Fix.pickup,closing,Blank.arrive]
  unfold handoff at get
  cases n with
  | zero => cases get;exact ((Blank.wait shape).1 hit).elim
  | succ n =>
    rw [List.getElem?_cons_succ] at get
    cases n with
    | zero => cases get;exact ((Blank.meeting shape).1 hit).elim
    | succ n =>
      rw [List.getElem?_cons_succ] at get
      split at get
      · rename_i won
        cases n with
        | zero => cases get;exact ⟨won,by omega,rfl⟩
        | succ n =>
          rw [List.singleton_append,List.getElem?_cons_succ] at get
          exact ((tail _ (List.mem_of_getElem? get) shape).1 hit).elim
      rw [List.nil_append] at get
      exact ((tail _ (List.mem_of_getElem? get) shape).1 hit).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
