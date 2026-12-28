import Kernels.FA4SplitContext.InputPhaseCommon
import Kernels.FA4SplitContext.CorrOverlayComplete
import Kernels.FA4SplitContext.MatrixProgressRearm

/-! # The final matrix commit can advance only the first phase -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)

include F D G R in
theorem final (hs : s<2) (send : Low.Sender H x (160+8*s) e) : Valid H e := by
  obtain ⟨rd,wr,fp⟩ := send.reading
  have hit : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (160+8*s)) := by
    rw [In,fp]
    exact List.mem_map.mpr ⟨0,by simp,rfl⟩
  have kind := read_kind F D G R (j:=160+8*s) (by omega) rd hit
  have live : x < c.tickets c.batch := by
    obtain ⟨t,q,i,ls,v,ht,hx,hw,issue,sig⟩ := kind.2 wr (by omega) (by omega)
    obtain ⟨_,_,r,_,hr,busy,ev⟩ := H.issuer sig
    cases ev.symm.trans issue
    obtain ⟨xs,st,n,P,ok,⟨_,rfl⟩|⟨d,hd,_,live,_⟩⟩ :=
      Matrix.visible F D G R ht hw (Matrix.handles F _)
    · obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.checked.seen issue) hr
        (by rintro rfl; exact busy rfl)
      exact (busy (Corr.Fix.Guard.rest _ (List.mem_of_getElem? get) shape)).elim
    exact hx.symm.trans_lt (live.trans_le (c.tickets_mono hd))
  obtain ⟨A,z,word,same,count,_⟩ := occupied F D G R live hs ⟨e,fp,rd,kind.1⟩
  refine first_word send word ?_ count
  obtain ⟨l,mem⟩ := word.byte
  rcases word.writes e wr ⟨l,by rwa [In,fp,←same],mem⟩ with bad|rfl|yes
  · exact (rd.not_init bad).elim
  · exact (word.not_reads_init rd).elim
  exact yes

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.final
