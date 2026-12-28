import Kernels.FA4SplitContext.InputLowSites
import Kernels.FA4SplitContext.CorrWriterSite
import Kernels.FA4SplitContext.CorrLowRead
import Kernels.FA4SplitContext.CorrLowScope
import Kernels.FA4SplitContext.FBarriers

/-! # The first update and the object history of each low barrier -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Exec
open Corr.Fix.Output (atByte)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {x j o : Nat} {l : Location}

theorem occupied (hi : j<316) (yes : keep (1024+j)) :
    j<272 ∧ ∃ o, Low.slot o ∧ atByte x j ∈ shared x o 8 := by
  simp only [keep,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at yes
  refine ⟨by omega,8*(j/8),by unfold Low.slot; omega,?_⟩
  refine List.mem_map.mpr ⟨j%8,List.mem_range.mpr (by omega),?_⟩
  simp [atByte]
  omega

private theorem footprint (F : Frame H) (ok : Low.slot o) (place : l ∈ shared x o 8)
    (rd : H.X.Reads d) (obj : H.X.obj d) (hit : H.X.In d l) :
    H.X.fp d=shared x o 8 := by
  rcases Low.access F ok.1 ok.small rd.not_init (.inr (.inl obj)) place hit with
    ⟨_,_,_,_,_,_,_,_,stage,_⟩|sig
  · exact W15.shared_fp stage.event
  exact (Low.Sender.reading (.inr sig)).2.2

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
include F D G R

theorem barrier (small : j<272) (ok : Low.slot o)
    (place : atByte x j ∈ shared x o 8) (mem : H.X.IsMemOp d) (ni : ¬H.X.IsInit d)
    (hit : H.X.In d (atByte x j)) :
    Low.Initial H x o d ∨
      H.X.obj d ∧ H.X.fp d=shared x o 8 ∧ ∃ z, Low.Initial H x o z ∧ H.X.Cause z d := by
  by_cases rd : H.X.Reads d
  · have obj := (Corr.Fix.Overlay.read_kind F D G R small rd hit).1
    exact .inr ⟨obj,footprint F ok place rd obj hit,
      (Low.read F (barriers F) ok rd (.inl obj) place hit).2⟩
  exact .inl ((Low.write F ok (mem.resolve_left rd) ni place hit).resolve_right fun h =>
    rd h.reading.1)

theorem barrier_order (hi : j<316) (yes : keep (1024+j))
    (wr : H.X.Writes w) (nw : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j))
    (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d) (atD : H.X.In d (atByte x j)) :
    w=d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  obtain ⟨small,o,ok,place⟩ := occupied (x:=x) hi yes
  rcases barrier F D G R small ok place (.inr wr) nw hit with
    first|⟨ob,fp,z,hz,zw⟩ <;>
    rcases barrier F D G R small ok place mem nd atD with first'|⟨ob',fp',y,hy,yd⟩
  · exact .inl (Low.unique F first first')
  · obtain rfl := Low.unique F first hy
    exact .inr (.inr (.inl yd))
  · obtain rfl := Low.unique F first' hz
    exact .inr (.inr (.inr zw))
  exact .inr (.inl (.inr ⟨ob,ob',fun _ => by rw [In,In,fp,fp']⟩))

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.barrier_order
