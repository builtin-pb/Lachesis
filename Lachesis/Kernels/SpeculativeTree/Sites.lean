import Kernels.SpeculativeTree.Static
import Kernels.SpeculativeTree.Arguments
import Kernels.SpeculativeTree.Launch
import Kernels.SpeculativeTree.Shape

/-! # Parameters and instruction lines at each stage of a call -/

namespace Lachesis.SpeculativeTree
open Front Flow

theorem walkText.at0 : ArgLines walkText.program walkText.line 0 0 3 2 := by
  intro i hi
  interval_cases i <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem walkText.at2 : ArgLines walkText.program walkText.line 2 3 5 1 := by
  intro i hi
  interval_cases i <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem walkText.at3 : ArgLines walkText.program walkText.line 3 5 6 12 := by
  intro i hi
  interval_cases i <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem walkText.at110 : ArgLines walkText.program walkText.line 110 2 86 1 := by
  intro i hi
  interval_cases i <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem chunkText.at0 : ArgLines chunkText.program chunkText.line 0 0 5 8 := by
  intro i hi
  interval_cases i <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem finalText.at0 : ArgLines finalText.program finalText.line 0 4 3 8 := by
  intro i hi
  interval_cases i <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem finalText.at253 : ArgLines finalText.program finalText.line 253 1 197 1 := by
  intro i hi
  interval_cases i
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem finalText.at308 : ArgLines finalText.program finalText.line 308 2 235 1 := by
  intro i hi
  interval_cases i
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem finalText.at321 : ArgLines finalText.program finalText.line 321 3 246 1 := by
  intro i hi
  interval_cases i
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

theorem finalText.at674 : ArgLines finalText.program finalText.line 674 0 623 1 := by
  intro i hi
  interval_cases i
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

namespace History
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
include H

theorem walk_program {κ : Fin S.launches.length} (h : κ.val%3 = 0) :
    S.launches[κ].d = walkText.program := by
  have eq := H.stage κ
  rw [h] at eq
  exact (Option.some.inj eq).symm

theorem walk_text {t : S.Thread} (h : t.1.val%3 = 0) :
    OfText (S.prog.env t) walkText.line 134 0 :=
  H.text t (by rw [H.walk_program h]; exact walkText.body)

theorem chunk_program {κ : Fin S.launches.length} (h : κ.val%3 = 1) :
    S.launches[κ].d = chunkText.program := by
  have eq := H.stage κ
  rw [h] at eq
  exact (Option.some.inj eq).symm

theorem chunk_text {t : S.Thread} (h : t.1.val%3 = 1) :
    OfText (S.prog.env t) chunkText.line 293 0 :=
  H.text t (by rw [H.chunk_program h]; exact chunkText.body)

theorem final_program {κ : Fin S.launches.length} (h : κ.val%3 = 2) :
    S.launches[κ].d = finalText.program := by
  have eq := H.stage κ
  rw [h] at eq
  exact (Option.some.inj eq).symm

theorem final_text {t : S.Thread} (h : t.1.val%3 = 2) :
    OfText (S.prog.env t) finalText.line 681 0 :=
  H.text t (by rw [H.final_program h]; exact finalText.body)

end History
end Lachesis.SpeculativeTree
