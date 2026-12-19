import Proofs.FA4.Allocator.Open

/-! # Tensor Memory operations finish before deallocation

A correction lane waits for the tile's O commit, reporting every prior
multiply. Lane transfers use their own wait and before-fence. Both paths
cross the second use of barrier 2 to the allocator.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front Lachesis.FA4.Matrix
open Protocol (At Label)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c j row col pc k : Nat} {i e a : E} {p : Point}
  {b : Block ℓ c} {op : LaneOp} {x : Access Loc Empty .thread}

private theorem soft_end (f : Profile ℓ runs) (h : Soft b t) :
    Label f t (drain ℓ c 3456) (.bar 2 416 false 1 t.2.val) := by
  have ht : t.2.val < 256 := by have := h.group; have := b.hg; omega
  simp [Label,siteAt,Site.drain,drain,h.cta,ht]

private theorem corr_end (f : Profile ℓ runs) (h : Correction c t) :
    Label f t (drain ℓ c 4800) (.bar 2 416 false 1 t.2.val) := by
  simp [Label,siteAt,Site.drain,drain,h.cta,h.group]

private theorem free_label (f : Profile ℓ runs) (h : Lead c t) :
    Label f t (drain ℓ c 1107) (.bar 2 416 true 1 t.2.val) := by
  simp [Label,siteAt,Site.drain,drain,h.1,h.warp]

private theorem end_of_tile (b : Block ℓ c) (pc : Nat) :
    b.tile + 1 < (drain ℓ c pc).outer := Nat.succ_lt_succ b.ht

namespace Context

variable (H : Context d f G) (M : Execution d f G)
include H

private theorem leave (hu : Lead c u) (ha : f.reached u (drain ℓ c 1110))
    (hc : t.1.val = c) (hl : Label f t (drain ℓ c pc) (.bar 2 416 false 1 t.2.val)) :
    Link f G t (drain ℓ c pc) u (drain ℓ c 1107) := by
  have hy := free_label f hu
  have hp : drain ℓ c 1107 < drain ℓ c 1110 :=
    .inr ⟨rfl,.inr ⟨rfl,by change 1107 < 1110; decide⟩⟩
  obtain ⟨_,a,q,hx,hq,_,ho,hs⟩ := H.flow.hand (w := .bar 2) (m := 2) hy rfl
    (prior_reached (H.labels.prior hy.role) ha hp) (Fin.ext (hc.trans hu.1.symm)) hl
    (j := 1) (seat := t.2.val) rfl (by decide)
  obtain ⟨hplain,hpath,hend⟩ := Exec.Obs.path H.admitted ho hs
  exact ⟨a,q,2,3,hx,hq,hpath,hplain,hend⟩

include M

private theorem matrix_end {o : Bool} {op : AsyncOp}
    (hu : Lead c u) (ha : f.reached u (drain ℓ c 1110))
    (ht : Engine f c t) (hj : j < 8) (hp : At f G t (b.mul o j) 0 i)
    (hi : G.Issued e i op) (hc : op.committed = true) (he : G.obj e = false) :
    Received f G e u (drain ℓ c 1107) := by
  obtain ⟨z,hz,hz'⟩ := M.of_cta u 256 (by decide)
  have hh : Correction c z := ⟨by rw [hz]; exact hu.1,by rw [hz']⟩
  have hb := H.leave hu ha hh.cta (corr_end f hh)
  have hl := hh.waitO (f := f) b
  have hlt : b.waitO < drain ℓ c 4800 := .inl (end_of_tile b _)
  have hn := M.notify (ht.commitO b) hl (prior_reached (H.labels.prior hl.role) hb.sent hlt)
    (Fin.ext (ht.cta.trans hh.cta.symm)) (Nat.lt_succ_self _)
  have hpc : b.mul o j < b.commitO := by
    cases o
    · exact Point.trans (Block.qk_commit (b := b) (b' := b) hj rfl le_rfl) (.inr ⟨rfl,.inl b.hz⟩)
    · exact Block.pv_commit hj rfl le_rfl
  exact (hn.report M hi hc he hp hpc).forward M hb hlt

private theorem transfer_end (hu : Lead c u) (ha : f.reached u (drain ℓ c 1110))
    (h : Move f G t i e b j op row col) (he : G.obj e = false) :
    Received f G e u (drain ℓ c 1107) := by
  by_cases ho : op.output = false
  · have ht := h.soft ho
    have hb := H.leave hu ha h.cta (soft_end f ht)
    by_cases hj : op = .pack ∧ j = 3
    · obtain ⟨rfl,rfl⟩ := hj
      obtain ⟨hpr,_⟩ := ht.sync M.matrix
      have hw : f.reached t b.warpP := prior_reached hpr hb.sent (.inl (end_of_tile b _))
      exact (h.late M he hw).forward M hb (.inl (end_of_tile b _))
    · have hop : op = .score ∨ op = .pack ∧ j < 3 := by
        have hv := h.valid
        cases op <;> simp [LaneOp.output,Lane.valid] at ho hj hv ⊢
        omega
      have hpr := H.labels.prior (ht.ready (f := f)).role
      have hw : f.reached t b.ready := prior_reached hpr hb.sent (.inl (end_of_tile b _))
      exact (h.early M he hop hw).forward M hb (.inl (end_of_tile b _))
  have ht := h.correction (by simp_all)
  have hb := H.leave hu ha h.cta (corr_end f ht)
  have hpr := H.labels.prior (ht.releaseO (f := f) b).role
  have hp : b.releaseO < drain ℓ c 4800 := .inl (end_of_tile b _)
  have hw := prior_reached hpr hb.sent hp
  have hreceive : ∃ r, r < b.releaseO ∧ Received f G e t r := by
    cases op with
    | drain => exact h.releaseDrain M he hw
    | rescaleLd => exact h.releaseRescale M (.inl rfl) he hw
    | rescaleSt => exact h.releaseRescale M (.inr rfl) he hw
    | _ => exact (ho rfl).elim
  obtain ⟨_,hl,hrecv⟩ := hreceive
  exact hrecv.forward M hb (Point.trans hl hp)

theorem finished {z : Nat} {v : Val} (he : Touch f G t p i e) (hl : G.In e (.cell c row col))
    (hu : Lead c u) (ha : Here f G u (drain ℓ c 1110) 2 a
      ⟨rectangle c 0 128 512,.rmw .weak (.dealloc z 16) none v⟩) : G.Cause e a := by
  obtain ⟨hr,hc,b,_,h⟩ := he.cell hl
  have hp := ha.position H.events.upTo
  have hrecv : Received f G e u (drain ℓ c 1107) := by
    rcases h with ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,_,h⟩
    · obtain ⟨_,hi⟩ := h.issue
      exact H.matrix_end M hu hp.reached h.engine h.piece h.point hi rfl he.edge.1
    · exact H.matrix_end M hu hp.reached h.engine h.piece h.point h.issue rfl he.edge.1
    · exact H.transfer_end M hu hp.reached h he.edge.1
  obtain ⟨q,k,hq,hrep,hs⟩ := hrecv
  have hlt : drain ℓ c 1107 < drain ℓ c 1110 :=
    .inr ⟨rfl,.inr ⟨rfl,by change 1107 < 1110; decide⟩⟩
  obtain ⟨s,hcomp,hpath⟩ := hrep.trans (Exec.path_plain (hq.po H.events.upTo hp hlt) hs ha.plain.1)
  have hb : G.BaseCause e a := ⟨s,a,.single (.inl hcomp),.refl,.single hpath⟩
  exact hb.on_cell hl (by simp [Exec.In,ha.fp,cell_rectangle,hr,hc]) ((M.handoffs c).space_cell ..) (ha.ne_touch he).symm
    (Touch.not_map he) ha.not_map

end Context
end Lachesis.FA4.Allocator
