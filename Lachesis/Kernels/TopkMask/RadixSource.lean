import Kernels.TopkMask.RadixAtoms
import Kernels.TopkMask.Counter

/-! # A poll counts whole marks

A successful polling load cannot combine unrelated counter bytes. As
soon as one byte is from a mark, atomicity relates the entire load to
that mark. Otherwise all source bytes are zero, even if they are the
individual bytes of the initial allocation. -/

namespace Lachesis.TopkMask.Counter
open Exec Classical

variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc} {A : Finset E} {r : E}

/-- The coherent interval A belongs to this launch. A reset outside
it can be a source of zeros. A current reset is strong, an earlier
launch's last write precedes all of A. -/
theorem poll_source (C : Counter G fp A) (h : G.Admitted) (hr : G.Reads r)
    (hf : G.fp r = fp) (bytes : ∀ l ∈ fp, (G.space l).bits = 8)
    (atomic : ∀ b ∈ A, G.AtomicWith b r)
    (other : ∀ w l, G.rf w l r → w ∉ A →
      (G.IsInit w ∨ G.AtomicWith w r ∨ ∀ b ∈ A, G.co w b) ∧
      ∀ i, (G.fp w)[i]? = some l → (G.wv w).part 8 i = some 0) :
    G.rv r = .num 0 ∨ ∃ b ∈ A, G.ReadsFrom b r ∧ G.rv r = G.wv b := by
  by_cases seen : ∃ b ∈ A, ∃ l, G.rf b l r
  · obtain ⟨b, hb, l, src⟩ := seen
    have all : G.ReadsFrom b r := by
      apply h.readsFrom src (atomic b hb)
      intro w k hw
      by_cases hwA : w ∈ A
      · exact .inr (.inl (atomic w hwA))
      rcases (other w k hw hwA).1 with init | strong | before
      · exact .inl init
      · exact .inr (.inl strong)
      · exact .inr (.inr (before b hb))
    refine .inr ⟨b, hb, all, h.rv_eq hr all.2 ((C.rmw b hb).2.2.1.trans hf.symm)
      (.inr ⟨_, 8, C.increment h hb, hf.symm ▸ bytes, ?_⟩)⟩
    have size := C.width
    rw [width_sum bytes] at size
    rw [hf, size]
    exact (Nat.succ_le_of_lt (MbWord.rank_lt_card hb h)).trans_lt (C.small.trans_lt (by decide))
  · left
    apply Radix.read_zero h hr (hf.symm ▸ bytes)
    exact fun w l hw => (other w l hw (fun ha => seen ⟨w, ha, l, hw⟩)).2

end Lachesis.TopkMask.Counter

#print axioms Lachesis.TopkMask.Counter.poll_source
