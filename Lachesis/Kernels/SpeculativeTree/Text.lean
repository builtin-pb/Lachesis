import Tools.Decode.Command

/-! # EAGLE3, one stream of MultiCtaVerifyTree<4,true> calls on one B300 -/

namespace Lachesis.SpeculativeTree
open Front

def walkText : String := include_str "walk.ptx"
def chunkText : String := include_str "chunk.ptx"
def finalText : String := include_str "final.ptx"

decode_kernel walkText dependent
decode_kernel chunkText dependent
decode_kernel finalText dependent

def texts := [walkText, chunkText, finalText]

noncomputable def programs : List KDecoded :=
  [walkText.program, chunkText.program, finalText.program]

theorem decoded : texts.mapM (decodeKernelText · (dependent := true)) = .ok programs := by
  simp only [texts, List.mapM_cons, List.mapM_nil, walkText.decoded, chunkText.decoded,
    finalText.decoded]
  rfl

theorem marked (d : KDecoded) (hd : d ∈ programs) :
    d.warned.unfused = 0 ∧ d.warned.guardedUni = 0 := by
  simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem decoded_each (d : KDecoded) (hd : d ∈ programs) :
    ∃ text, decodeKernelText text (dependent := true) = .ok d := by
  simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  exacts [⟨_, walkText.decoded⟩, ⟨_, chunkText.decoded⟩, ⟨_, finalText.decoded⟩]

end Lachesis.SpeculativeTree
