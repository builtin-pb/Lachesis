import Kernels.MoeDispatch.Code

/-! # Six views of the code at a thread's launch index -/

namespace Lachesis.Dispatch
open Front Flow

namespace Site
abbrev prepareEnd : Nat := 41
abbrev kernelEnd : Nat := 672
abbrev sanitizeEnd : Nat := 160
abbrev expertEnd : Nat := 19
abbrev stageEnd : Nat := 303
abbrev combineEnd : Nat := 1358
end Site

namespace History
variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread)
include H

private theorem body {line : Nat → Flow.Line} {N : Nat}
    (hb : S.launches[t.1].d.body = (List.range N).map line) :
    OfText (S.prog.env t) line N 0 := by
  refine ⟨fun {pc} hp => ?_, H.window t⟩
  have h : pc < N := Nat.blt_eq.mp hp
  rw [H.code,hb,List.getElem?_append_left (by simpa)]
  simp [h]

theorem prepare_text (hk : t.1.val/8%6 = 0) :
    OfText (S.prog.env t) prepareText.line Site.prepareEnd 0 := by
  apply H.body
  rw [H.contract.call, hk]
  exact prepareText.body

theorem kernel_text (hk : t.1.val/8%6 = 1) :
    OfText (S.prog.env t) kernelText.line Site.kernelEnd 0 := by
  apply H.body
  rw [H.contract.call, hk]
  exact kernelText.body

theorem sanitize_text (hk : t.1.val/8%6 = 2) :
    OfText (S.prog.env t) sanitizeText.line Site.sanitizeEnd 0 := by
  apply H.body
  rw [H.contract.call, hk]
  exact sanitizeText.body

theorem expert_text (hk : t.1.val/8%6 = 3) :
    OfText (S.prog.env t) expertText.line Site.expertEnd 0 := by
  apply H.body
  rw [H.contract.call, hk]
  exact expertText.body

theorem stage_text (hk : t.1.val/8%6 = 4) :
    OfText (S.prog.env t) stageText.line Site.stageEnd 0 := by
  apply H.body
  rw [H.contract.call, hk]
  exact stageText.body

theorem combine_text (hk : t.1.val/8%6 = 5) :
    OfText (S.prog.env t) combineText.line Site.combineEnd 0 := by
  apply H.body
  rw [H.contract.call, hk]
  exact combineText.body

end History
end Lachesis.Dispatch
