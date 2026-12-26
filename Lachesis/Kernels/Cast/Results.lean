import Kernels.Cast.Numeric

/-!
# What one cast leaves

In every complete execution of every launch that `Contract` admits (`Results`, in `Specification.lean`):

* **Nothing else is written** in global memory but the output, the stored reciprocal and the maximum; and nothing at all where the host's skip flag is 1.
* **Each number is cast from its own input** (`Output`): widened to single precision, multiplied by the scale (1 where the host passes none) and rounded to E4M3, a number too large to the largest. The kernel also stores the reciprocal of the scale and, where the host passes a maximum, raises it to the largest magnitude of all blocks.
* **How near that is** (`Accurate`), for a finite scale `S` of at least `2⁻¹²⁰`: an output times the stored reciprocal is its input, clipped to `±448/S`, to within 6 % of that or `0.001/S`, whichever is larger; an infinity ends as ±448, a NaN as a NaN. Where the old maximum is a number from 0 on or infinity, the new one is exactly the largest of it and the inputs' magnitudes, a NaN counting for nothing.
-/

namespace Lachesis.Cast
set_option maxRecDepth 16384
open Front Flow Pipeline Exec text
open Lachesis.Float (f32 e4m3 val)

/-- The copy, cast, scale and reduction results, with the FP8 error bound at usable scales. -/
theorem results : Results := by
  intro ℓ d hd hc ha runs hr full E G he ad
  obtain rfl : d = program := by rw [text.decoded] at hd; exact (Except.ok.inj hd).symm
  have h : Host ℓ := ⟨hc,ha⟩
  have nf := hr.issued.not_failed (defined h) he ad
  have T := h.told (issued := runs) (fun _ => List.prefix_rfl) hr.later he ad
  obtain ⟨tape,done⟩ := ended h T.inputs (he.quiet nf) full
  obtain ⟨name,P,cov⟩ := Part.full he nf
  have W := Story.whole (S := story h T.inputs tape) P (.full he)
  have play (casts : ¬Skipped ℓ program) : Play h T.inputs tape G name :=
    ⟨⟨P,ad,W.kept,casts,fun t e => casts ((skips h t).mp (by rw [← T.kind t (tape t)]; exact e)),
      T.meets h tape casts⟩,W,cov⟩
  refine ⟨⟨fun casts => ?_,fun w l wr real hl sp => no_other T hr he nf h wr real hl sp⟩,?_⟩
  · have pl := play casts
    exact ⟨fun i hi => pl.element done hi,pl.amax_out done T hr.2.1,pl.scale_inv done⟩
  intro casts fin big
  have pl := play casts
  obtain ⟨s,w,y,fp,ws,sc,rec,last⟩ := pl.published done
  obtain rfl := pl.scale_word sc
  have elem (i) (hi : i < N ℓ) := pl.element_byte hi (pl.element done hi)
  have pos : 0 < val f32 (scaleWord ℓ program) := lt_of_lt_of_le (by positivity) big
  have mod (v : Nat) : e4m3.ex false (v % 256) = e4m3.ex false v := Float.e4m3_ex_mod v
  refine ⟨w,?_,(reciprocal_near rec fin big).1,fun i hi => ?_,fun some_ => pl.amax_num done T hr.2.1 some_⟩
  · refine ⟨_,bytes_at fun j hj => h.inv_some hj,ends_whole ad (w := s) (fun l hl => ?_) fp ws ((AluOp.gives_f32_lt rec).trans_le (by simp [gls]))
      (fun l hl => by obtain ⟨_,_,rfl⟩ := gls_at hl; exact pl.gl_bits _) (gls_nodup fun j hj => h.inv_some hj)⟩
    obtain ⟨j,hj,rfl⟩ := gls_at hl
    exact last j hj
  · obtain ⟨v,ends,cast⟩ := elem i hi
    refine ⟨_,ends,?_⟩
    rw [val,mod]
    dsimp only
    split
    · rename_i eq
      have := cast_close cast rec (by rw [eq]; rfl) fin big
      exact ⟨this.1,this.2.2⟩
    · rename_i eq; exact (cast_inf cast eq fin pos).2
    · rename_i eq; exact cast_nan cast eq

#print axioms results
end Lachesis.Cast
