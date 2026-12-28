import Kernels.FA4SplitContext.CorrUnitPlace

/-! # Inverting a tensor instruction through the entire correction script -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Tile.Loader (Quiet NoCopy)
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {u d : Nat}
  {x : Entry Location}

private theorem only_load {e : Env Reg Location} {tid z : Nat} {F : Final} {gs : List Nat}
    (get : (gs.flatMap fun g => transfer e z tid u g F)[d]? = some x) (kind : ¬NoCopy x) :
    ∃ g < gs.length, d=3*g := by
  induction gs generalizing d with
  | nil => simp at get
  | cons h gs ih =>
    rw [List.flatMap_cons,transfer] at get
    cases d with
    | zero => exact ⟨0,Nat.succ_pos _,rfl⟩
    | succ d =>
      cases d with
      | zero =>
        cases Option.some.inj get
        exact (kind Unissued.quad).elim
      | succ d =>
        cases d with
        | zero =>
          cases Option.some.inj get
          exact (kind Unissued.quad).elim
        | succ d =>
          obtain ⟨g,hg,eq⟩ := ih (d:=d) get
          exact ⟨g+1,Nat.succ_lt_succ hg,by omega⟩

theorem units_stage (hu : u<2) :
    UnitsAt H B t (outIndex H B t u) (B.stageOut p.ℓ t u (finals H B t u) (packed H B t u)) := by
  refine .append (.quiet Unissued.preface) (.append ?_ (.quiet Unissued.distribution))
  refine .append ?_ (.skip Unissued.wait (.skip .fence
    (.skip .fence (.skip Unissued.named (.quiet Quiet.nil)))))
  intro d x get hit
  obtain ⟨g,hg,rfl⟩ := only_load get hit
  rw [List.length_range] at hg
  exact AccessAt.final hu hg

theorem units_ending :
    UnitsAt H B t (outIndex H B t 0) (B.ending p f t (finals H B t) (packed H B t)) := by
  refine .append (units_stage H B t (u:=0) (by decide)) ?_
  rw [show outIndex H B t 0 +
    (B.stageOut p.ℓ t 0 (finals H B t 0) (packed H B t 0)).length = outIndex H B t 1 from rfl]
  exact .append (units_stage H B t (u:=1) (by decide))
    (.quiet (Quiet.append.mpr ⟨Unissued.logs,Unissued.finish⟩))

theorem units_all (warp : t.2.2.val/128=2) :
    UnitsAt H B t 0 (itinerary H B t) := by
  rw [itinerary,separate,earlyActions,← List.append_assoc]
  refine .append (.append (.quiet (Quiet.append.mpr ⟨Unissued.setup warp,Unissued.inputs⟩)) ?_) ?_
  · rw [Nat.zero_add,List.length_append,← show cursor H B 0 t =
        (startup c f t (t.2.2.val/32)).length+(cue c p t B.b).length by rw [cursor]]
    have h := units_series H B t (le_refl _)
    rw [Nat.sub_self,Nat.mul_zero] at h
    exact h
  rw [Nat.zero_add,List.append_assoc]
  exact units_ending H B t

theorem unit_only (warp : t.2.2.val/128=2) {r : Dispatch.Record} {m : Nat}
    (get : (itinerary H B t)[d]? = some x) (shape : x.shape m r) (noise : r.unit ≠ []) :
    AccessAt H B t d := by
  simpa only [Nat.zero_add] using units_all H B t warp get (fun silent => noise (silent shape))

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.unit_only
