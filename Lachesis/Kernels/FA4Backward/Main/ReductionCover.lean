import Kernels.FA4Backward.Main.ReductionUnique

/-! # Main-launch updates are covered by any complete list of contributions

The observed update and the contribution can be found from different
bytes. They must have the same label and reduce the same word. The
argument does not assume completion, order, or values when classifying
a possible competing update. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup

variable {S : Launches} {D : Setup S} {H : History S}
  {y : Cell} {ls : List Loc} {l : Loc} {e : H.E} {ev : Nat → H.E} {w : Nat → Nat}

theorem Issued.rmw (b : Issued D H e)
    (hy : y.Valid {D.c with keys := D.c.padded .k})
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hl : l ∈ ls) (hit : H.X.In e (none,l)) (wr : H.X.Writes e) :
    (∃ q ∈ labels D.c y, H.X.ctaOf e = (1,writer D.c y q)) ∧
      H.X.fp e = ls.map (none,·) ∧
      ∃ o ld v old j, H.X.ev e = .unit o (Bulk.update ld add v old j) ∧
        H.X.asyncOp o = some .bulkGroup ∧ Bulk.word ld j = ls.map (some 1,·) := by
  obtain ⟨_,_,_,named,_⟩ := H.graph
  obtain ⟨q,hq,ct,fp,rmw,_⟩ := b.identify named hy bytes hl hit wr
  exact ⟨⟨q,hq,ct⟩,fp,rmw⟩

/-- This is the non-clearing alternative in `History.Covers`. -/
theorem Issued.covered (b : Issued D H e) (once : Once D H)
    (hy : y.Valid D.c) (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (prod : ∀ q ∈ labels D.c y,
      Issued D H (ev q) ∧ H.Contribution ls (writer D.c y q) (w q) (ev q))
    (hl : l ∈ ls) (hit : H.X.In e (none,l)) (wr : H.X.Writes e) :
    e ∈ (labels D.c y).map ev := by
  obtain ⟨⟨q,hq,ct⟩,_⟩ := b.rmw (Layout.stored hy) bytes hl hit wr
  obtain ⟨chosen,contrib⟩ := prod q hq
  obtain ⟨ct',fp,_,_,_,_,_,_,upd,_⟩ := H.contribution D.inv D.ls bytes contrib
  have target : H.X.In (ev q) (none,l) := by
    rw [Exec.In,fp]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have same := b.unique chosen once (Layout.stored hy) bytes hl hit wr
    hl target (Bulk.update_mem upd).2.1 (ct.trans ct'.symm)
  exact List.mem_map.mpr ⟨q,hq,same.symm⟩

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Issued.covered
