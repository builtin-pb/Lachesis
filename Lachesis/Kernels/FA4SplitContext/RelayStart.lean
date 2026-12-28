import Kernels.FA4SplitContext.InitLaunch

/-! # Warp 13 joins the work mailbox -/
namespace Lachesis.FA4SplitContext.Tile.Relay
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n : Nat} {tail : List (Entry (Option Nat × Loc))}

noncomputable def opening (c : FA4SplitContext.Call) (f : Launched) (t : S.Thread) :=
  startup c f t 13 ++ [adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))]

set_option maxHeartbeats 900000 in
theorem dispatch (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 13)
    (next : Walk (S.prog.env t) n 188 6 (initialized c t.2.2.val t.2.1.val 13) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+78)
      (S.prog.env t).start (opening c f t ++ tail) := by
  have code := Tile.text H ht
  have u := units H ht
  simp only [opening,startup,firstSteps,List.cons_append,List.append_assoc,
    List.singleton_append,show ¬13=0 by decide,↓reduceIte]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine identify code warp (by decide) ?_
  refine other_init code u.1 (by decide) (by decide) ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (w:=0) code rfl rfl rfl rfl ?_
  refine setmax code rfl rfl u.2.2 ?_
  iterate 2
    refine Go.alu (w:=0) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (w:=0) code rfl rfl rfl rfl ?_
  refine Go.alu (w:=1) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (w:=1) code rfl rfl rfl (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Relay
#print axioms Lachesis.FA4SplitContext.Tile.Relay.dispatch
