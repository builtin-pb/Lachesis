import Kernels.FA4SplitContext.CorrSliceEvents

/-! # The complete sequence of correction-side actions for one output column -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {j g u e : Nat}

def cell (t : S.Thread) (u e : Nat) : Dispatch.Location :=
  (some 1,.cell t.2.1.val (t.2.2.val%128) (128+128*u+e))

theorem rescale_events (Q : Along 0 (itinerary H B t) (H.runs t))
    (pt : H.Present t) (U : H.Units)
    (warp : t.2.2.val/128=2) (hj : j < turns c B.b B.s) (hu : u<2) (he : e<128)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0) :
    let F := factors H B t (turns c B.b B.s-(j+1)) u
    let k := sliceAt H B t j u (e/16)
    ∃ i r l w, H.X.ev i = .own t (t,Q.pos k) 0 (.issue .tcLd) ∧
      H.X.ev r = .unit i ⟨[cell t u e],.read .weak (.feed .tmem)
        (.num (F.previous (e/16) (e%16)))⟩ ∧
      H.X.ev l = .own t (t,Q.pos (k+1)) 0 (.issue .tcSt) ∧
      H.X.ev w = .unit l ⟨[cell t u e],.write .weak (written H B t j u e)⟩ := by
  have hg : e/16<8 := by omega
  obtain ⟨rd,wr⟩ := slice_get H B t hj hu hg run
  obtain ⟨i,r,issue,read⟩ := column_read Q pt U rd (d:=e%16) (by omega)
  obtain ⟨l,w,store,write⟩ := column_write Q pt U (fun _ h => trace_active warp h)
    wr (d:=e%16) (by omega)
  rw [show column u (e/16)+e%16=128+128*u+e by unfold column; omega] at read write
  exact ⟨i,r,l,w,issue,read,store,write⟩

noncomputable def finalAt (H : History c S p f a) (B : Block c) (t : S.Thread) (u g : Nat) :=
  outIndex H B t u+8+3*g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem final_get (H : History c S p f a) (B : Block c) (t : S.Thread)
    (hu : u<2) (hg : g<16) :
    (itinerary H B t)[finalAt H B t u g]? = some
      (tcRead (S.prog.env t) (vecPC u g) (tensorAddr t.2.2.val (cellStart u g))
        (rowCells t.2.1.val t.2.2.val (cellStart u g) 8) ((finals H B t u).accum g)) := by
  obtain ⟨tail,drop⟩ := out_drop H B t hu
  rw [finalAt,Nat.add_assoc,← List.getElem?_drop,drop]
  interval_cases g <;> rfl

theorem final_read (Q : Along 0 (itinerary H B t) (H.runs t))
    (pt : H.Present t) (U : H.Units) (hu : u<2) (he : e<128) :
    ∃ i r, H.X.ev i = .own t (t,Q.pos (finalAt H B t u (e/8))) 0 (.issue .tcLd) ∧
      H.X.ev r = .unit i ⟨[cell t u e],.read .weak (.feed .tmem)
        (.num ((finals H B t u).accum (e/8) (e%8)))⟩ := by
  obtain ⟨i,r,issue,read⟩ := column_read Q pt U
    (final_get H B t hu (g:=e/8) (by omega)) (d:=e%8) (by omega)
  rw [show cellStart u (e/8)+e%8=128+128*u+e by unfold cellStart; omega] at read
  exact ⟨i,r,issue,read⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.rescale_events
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.final_read
