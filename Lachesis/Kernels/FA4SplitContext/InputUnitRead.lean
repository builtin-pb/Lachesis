import Kernels.FA4SplitContext.InputUnitTransfer
import Kernels.FA4SplitContext.InputUnitOrigin
import Kernels.FA4SplitContext.SoftRegion
import Kernels.FA4SplitContext.MapWidth

/-! # Every nonwriting unit event of the loader is an input
Use the actual elected lane's script, including at a cut. Neither a
resting CTA nor a nonelected lane of a live CTA issues a transfer. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow Prepare Exec Loader
open Dispatch (Location Record)
open Corr.Fix (Block)
open Partial (high low)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {z e : H.E} {b : Access Location H.E .unit}

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
include F D G R

theorem elected (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (busy : Busy H t z) : ∃ B : Block c, Nonempty (Runner H B t) := by
  obtain ⟨i,y,r,mark,hr,ne⟩ := busy
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := Soft.live_block H live
    obtain ⟨l,hx,⟨M⟩⟩ := Loader.runner F D G R ht owner
    obtain rfl := M.selected ht hx.symm hw mark hr (.inl ne)
    exact ⟨B,⟨M⟩⟩
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := Prepare.segment (idle_loader H ht hw idle) run
  have ok : Combine.Checked P (Loader.resting c p f t).length := by
    intro r hr vis
    have eq := W15.Loader.resting F D ht hw idle P
      (fun _ hr' => Option.some.inj (hr.symm.trans hr') ▸ vis)
    simp [P.steps_eq,eq] at hr
  obtain ⟨_,_,_,get,sh⟩ := Combine.at_point P (ok.seen mark) hr
    (by rintro rfl;exact ne rfl)
  exact (ne (Quiet.idle _ (List.mem_of_getElem? get) sh)).elim

set_option maxHeartbeats 1450000 in
theorem loader_source (U : H.Units) (ht : t.1.val=1)
    (ev : H.X.ev e=.unit z b) (who : H.X.thOf e=some t)
    (no : ¬H.X.Writes e) (hw : t.2.2.val/32=14) :
    Source c p t.2.1.val b ∧ ∃ i, H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) := by
  obtain ⟨B,⟨M⟩⟩ := elected F D G R ht hw (issued ev who)
  obtain ⟨i,y,r,mark,hr,ne⟩ := issued ev who
  obtain ⟨l,pt,place⟩ := M.find mark hr (.inl ne)
  cases place with
  | @k_open j hj =>
    obtain ⟨_,get⟩ := Index.k_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (M.get get) hr
    exact (ne rfl).elim
  | @k_copy j d hj hd =>
    obtain ⟨_,get⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (Runner.rounds hj) hd M.ordinary
    obtain rfl := (Runner.packet pt hr get).issued hr mark
    obtain ⟨_,_,rfl⟩ := pt.shape (M.get get) hr
    exact ⟨direct U (key_box c (2*j) _ B.hh hd) hr mark ev no,i,mark⟩
  | @q_copy u d hu hd =>
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (low c B.b B.s) (high c B.b B.s) B.b hu hd
    obtain rfl := (Runner.packet pt hr get).issued hr mark
    obtain ⟨_,_,rfl⟩ := pt.shape (M.get get) hr
    exact ⟨direct U (query_box c _ B.hh hu hd) hr mark ev no,i,mark⟩
  | @v_open j hj =>
    obtain ⟨_,get⟩ := Index.v_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (M.get get) hr
    exact (ne rfl).elim
  | @v_copy j d hj hd =>
    obtain ⟨_,lo,hi,get⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj) hd
    obtain rfl := (Runner.mapped U pt hr mark lo hi get).issued hr mark
    obtain ⟨_,_,_,_,_,rfl⟩ := indirect_record M.lane U M.ok pt (M.get get) lo hi hr mark
    exact ⟨indirect U (value_box H.contract (2*j+1) _ B.hb B.hh hd) hr mark ev no,i,mark⟩

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.loader_source
