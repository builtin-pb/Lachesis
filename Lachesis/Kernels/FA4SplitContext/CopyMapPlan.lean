import Kernels.FA4SplitContext.CopyOffers
import Kernels.FA4SplitContext.MatrixControl

/-! # The argument loads, edit election and proxy fence -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Matrix
open W15 (Role Table OfferAt)
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {K : Table} {pc m b : Nat}
  {ls : List Location} {k : KLaunch} {winner : Fin 32}

theorem write_role {field : MapField} :
    Role H t K m (edit pc ls c k b field) := by
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ ⟨_,_,rfl,_⟩; simp

theorem edits_plan : Tracks H t [] (replacements ls c k b) := by
  intro K m _
  unfold replacements
  iterate 10 refine .step write_role ?_
  exact .nil

theorem mark_role {y : Ev Location} (no : ∀ l o ins, y ≠ .meet l o ins) :
    Role H t K m (mark pc y) := by
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl l o ins
  simp [Ne.symm (no l o ins)]

theorem edits_plan_all :
    Tracks H t (polls [990,995,996,1012]) (group (S.prog.env t) winner ls c k b) := by
  have post : Tracks H t (polls [1012]) [warpSync (S.prog.env t) 1012,
      fenceAt 1013 (.tmapRelease none)] :=
    .one rfl (fun s a => .warp s a) (.fence .nil)
  have act : Tracks H t (polls [995,996,1012])
      (warpSync (S.prog.env t) 995 :: exchange (S.prog.env t) 996 (fun _ => 0) ::
      ((if winner = (S.prog.env t).lane then replacements ls c k b else []) ++
        [warpSync (S.prog.env t) 1012,fenceAt 1013 (.tmapRelease none)])) := by
    refine .one rfl (fun s a => .warp s a) (.swap ?_)
    split
    · exact edits_plan.append post
    exact post
  unfold group
  refine .swap ?_
  split
  · rename_i win
    rw [if_pos win] at act
    exact fun K m h => .step (mark_role (by simp)) (.step (mark_role (by simp)) (act K m h))
  · rename_i lose
    rw [if_neg lose] at act
    exact act

theorem offset_plan (F : Frame H) (D : W15.Domains H)
    (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
    (ht : t.1.val = 1) (hb : b < c.batch) :
    Tracks H t [] (read 973 (params t 17) c.batch :: offsets c (words c p.ℓ) b) :=
  .load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) (.load (W15.query F D ht hb.le _)
    (.load (Matrix.key F R ht hb.le _) (.load (Matrix.key F R ht hb _) .nil)))

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.edits_plan_all
