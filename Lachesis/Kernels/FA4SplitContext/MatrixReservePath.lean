import Kernels.FA4SplitContext.MatrixReserveWait
import Kernels.FA4SplitContext.StartAdjust
import Kernels.FA4SplitContext.W15Reached
import Kernels.FA4SplitContext.FVisitLane

/-! # The matrix lane up to its arrival at the allocation barrier -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}
  {i j k l n : Nat} {b : σ.E} {r : Record}

def Status (H : History c S p f a) (t : S.Thread) :=
  Posted H t 0 ∧ (Soft.Missing H t 6 ∨
    (t.2.2.val=384 → Posted H t 5) ∧
      (¬Granted H t ∨ W15.Joined H t 7 ∧ (Soft.Missing H t 7 ∨ Soft.Entered H t)))

noncomputable def startOf (c : FA4SplitContext.Call) (t : S.Thread) :=
  requesting c t ++ [initialGrant t,named (S.prog.env t) 1363 2 416 true]

theorem leading (F : Frame H) (E : W15.Election H) (ht : t.1.val=1) (hw : t.2.2.val/32=12) :
    ∃ tail n, Corr.Fix.FitsRun H t (startOf c t ++ tail) n := by
  obtain ⟨G,D,R⟩ := W15.inputs F E
  obtain ⟨xs,z,n,P,ok,choice⟩ := visible F D G R ht hw (handles F _)
  suffices ∃ tail, xs = startOf c t ++ tail by
    obtain ⟨tail,rfl⟩ := this
    exact ⟨tail,n,z,P,ok.checked⟩
  rcases choice with ⟨_,rfl⟩|⟨_,_,_,_,rfl⟩ <;>
    simp only [working,resting,opening,startOf,requesting,initialGrant,boot,acquire,
      List.append_assoc,List.cons_append,List.nil_append] <;> exact ⟨_,rfl⟩

theorem adjusted {o : Access Location Empty .thread} {loc : Location}
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : 12 ≤ t.2.2.val/32) (wait : σ.Waiting t b)
    (hs : (adjust (S.prog.env t) 180 loc).shape 5 r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (held : o.op.blocks) : False := by
  obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp hit
  cases Soft.Pulse.adjust.delay hs hst _ (List.mem_of_getElem? ha) held with
  | peer send _ =>
    obtain ⟨u,hu,ux,uw,miss⟩ := Soft.peer_missing ht (rnd.blocked t ht b wait) ev
    obtain ⟨_,_,approach⟩ := adjusting rnd ht hw u (Fin.ext (hu.trans ht.symm)) ux uw
    exact miss (approach.joined rnd hu)
  | group _ =>
    obtain ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ := hs <;> cases hst
  | test site => cases congrArg Entry.meets site

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.leading
