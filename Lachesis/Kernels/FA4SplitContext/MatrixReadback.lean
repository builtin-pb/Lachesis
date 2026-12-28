import Kernels.FA4SplitContext.MatrixWardGraph
import Kernels.FA4SplitContext.MatrixPublication
import Kernels.FA4SplitContext.MatrixExact
import Kernels.DeepSeekRouter.Readback

/-! # Every visible handle reads zero

The grant carries an arbitrary natural as its base. Only the low
32 bits reach shared memory. Agreement at these four bytes suffices. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Nat} {e : H.E}

private theorem slice_zero {i v : Nat} (hi : i < 4) (zero : v%2^32 = 0) :
    Lachesis.bits v (8*i) 8 = Lachesis.bits 0 (8*i) 8 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> unfold Lachesis.bits <;> omega

private theorem zero (rd : H.X.Reads e) (fp : H.X.fp e = shared x 312 4)
    (only : ∀ w l, H.X.rf w l e →
      ∃ v, H.X.fp w = shared x 312 4 ∧ H.X.wv w = .num v ∧ v%2^32 = 0) :
    H.X.rv e = .num 0 := by
  have sp : ∀ l ∈ shared x 312 4, (H.X.space l).bits = 8 := W15.shared_bits H
  rcases H.ok.wf.rv_wf _ rd with ⟨obj,w,l,rf,eq⟩|⟨⟨n,eq,lt⟩,part⟩
  · obtain ⟨v,_,val,_⟩ := only w l rf
    rw [eq,val] at obj
    contradiction
  rw [fp,width_sum sp] at lt
  rw [eq]
  refine congrArg Val.num (num_eq_of_parts (k := 8) lt (by exact Nat.two_pow_pos _) ?_)
  intro i hi
  have hl : H.X.In e (shared x 312 4)[i] := by rw [In,fp]; exact List.getElem_mem hi
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total _ _ rd hl
  obtain ⟨v,fw,ww,zero⟩ := only w _ rf
  have byte := sp _ (List.getElem_mem hi)
  have get := List.getElem?_eq_getElem hi
  have hh := (part w _ rf).2 i i (Lachesis.bits v (8*i) 8) (by rwa [fp]) (by rwa [fw])
    (by rw [ww,byte,Val.part])
  rw [eq,byte,Val.part,Option.some.injEq] at hh
  exact hh.trans (slice_zero (by simpa [shared] using hi) zero)

theorem handles (F : Frame H) (x : Nat) : Handle H x := by
  rintro t ht _ warp i m r hr ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨_,_,_,w,_,pub,cause⟩ := handle_preceded F ht warp ev hr
  have rd : H.X.Reads e := by rw [Exec.Reads,acc?,ev]; rfl
  have wr : H.X.Writes w := by rw [Writes,acc?,pub.written]; rfl
  have ne : w ≠ e := by
    intro same
    have he := pub.written
    rw [same,ev] at he
    cases he
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,ev]; rfl
  have eq : v = .num 0 := by
    rw [← rv]
    apply zero rd (W15.shared_fp ev)
    intro b l rf
    obtain ⟨ww,_,hit,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,W15.shared_fp ev] at hl
    have ni : ¬H.X.IsInit b := fun init =>
      H.ok.no_read_init rf init wr (by rwa [In,W15.shared_fp pub.written])
        (not_init_own pub.written) ne cause
    obtain ⟨j,hj,rfl⟩ := W15.shared_byte hl
    exact WordGuard.written F ww (by omega) (by omega) ni hit
  rw [eq]
  rfl

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.handles
