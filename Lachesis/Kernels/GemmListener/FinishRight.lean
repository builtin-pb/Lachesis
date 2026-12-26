import Kernels.GemmListener.HeldWords
import Kernels.GemmListener.HeldMeets
import Kernels.GemmListener.HeldPlaces
import Kernels.GemmListener.AnswersHeld
import Kernels.GemmListener.TmemHeld
import Kernels.GemmListener.TmemPtr
import Kernels.GemmListener.TmemHand
import Kernels.GemmListener.TmemAlloc
import Kernels.GemmListener.QuarterBuffers
import Kernels.GemmListener.QuarterScales
import Kernels.GemmListener.QuarterHeap
import Kernels.GemmListener.StagesHeld
import Kernels.GemmListener.Life
import Kernels.GemmListener.AnswersEnd

/-! # In a whole execution nothing is wrong -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {e : E} {l : Loc}

/-- No unit writes where it reads an operand: a copy goes from the host's memory into a stage or from a store buffer into the result, a product from the stages into Tensor Memory. -/
theorem no_self (R : W.Right) {a b : E} (hw : W.H.Writes a) (hl : W.H.In a l) (hl' : W.H.In b l) (hu : W.H.SameUnit a b) (ho : (W.H.operand? b).any (· != .acc) = true) : False := by
  obtain ⟨i0, h1, h2⟩ := hu
  have unit {e : E} (h : W.H.issueOf e = some i0) : ∃ b, W.H.ev e = .unit i0 b := by
    cases he : W.H.ev e <;> simp [Exec.issueOf, he] at h
    subst h; exact ⟨_, rfl⟩
  obtain ⟨a1, ha⟩ := unit h1; obtain ⟨b1, hb⟩ := unit h2
  obtain ⟨t, i, x, o, a0, f, D, ua, rfl, -⟩ := R.unit ha
  obtain ⟨t', i', x', o', b0, f', D', ub, rfl, -⟩ := R.unit hb
  have := D.ev.symm.trans D'.ev; cases this
  have := D.tag.symm.trans D'.tag; cases this
  have hl : l ∈ a0.fp := by simpa [Exec.In, Exec.fp, ha] using hl
  have hl' : l ∈ b0.fp := by simpa [Exec.In, Exec.fp, hb] using hl'
  have by_heap {c o n : Nat} (h : l ∈ by_ c o n) : (∀ i o, l ≠ .heap i o) ∧ ∀ c r q, l ≠ .cell c r q := by
    obtain ⟨p, rfl, -⟩ := mem_by.1 h; rw [sm_eq]; exact ⟨nofun, nofun⟩
  have acc {c a : Nat} (h : l ∈ accFp c a) : ∃ c r q, l = .cell c r q := by obtain ⟨_, _, _, _, h⟩ := mem_acc.1 h; exact ⟨_, _, _, h⟩
  simp only [Exec.Writes, Exec.acc?, ha] at hw
  simp only [Exec.operand?, Exec.acc?, hb] at ho
  generalize x.act = act at ua ub
  cases ub with
  | tcld => cases ua; cases hw
  | loadS hs =>
    obtain ⟨_, _, h⟩ := (hs _ hl').1
    cases ua with
    | loadS => cases hw
    | loadW _ hg => exact (by_heap (hg _ hl)).1 _ _ h
    | loadE => exact (by_heap hl).1 _ _ h
    | loadZ _ hf => exact (by_heap (hf _ hl)).1 _ _ h
  | storeS hs =>
    cases ua with
    | storeS => cases hw
    | storeW hg =>
      obtain ⟨_, _, _, _, _, _, h⟩ := hg _ hl
      unfold Arr.at at h; split at h
      · obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h; exact (by_heap (hs _ hl')).1 _ _ rfl
      · cases h
  | mmaS _ hf =>
    cases ua with
    | mmaS | mmaA => cases hw
    | mmaW => obtain ⟨_, _, _, h⟩ := acc hl; exact (hf _ hl').elim (fun h' => (by_heap h').2 _ _ _ h) fun h' => (by_heap h').2 _ _ _ h
  | _ => cases ho

/-- Every place that is touched is used in order. -/
theorem held (R : W.Right) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hl : W.H.In e l) : Held W.H l W.Done := by
  rcases places R hi hm hl with ⟨c, hc, ⟨p, hp, rfl⟩ | ⟨r, q, rfl⟩ | rfl | rfl⟩ | ⟨i, o, rfl⟩ | ⟨j, rfl⟩ | h
  · by_cases h1 : p < 352
    · exact held_words R hc h1
    by_cases h2 : p < 384
    · exact held_answers R hc ⟨by omega, h2⟩
    by_cases h3 : p < 512
    · exact held_ptr R ⟨by omega, h3⟩
    by_cases h4 : p < 33280
    · exact held_buffers R hc ⟨by omega, h4⟩
    by_cases h5 : p < 33792
    · exact held_scales R hc ⟨by omega, h5⟩
    · exact held_stages R hc (by omega)
  · exact held_cells R hc
  · exact held_alloc R
  · exact held_hand R
  · exact held_heap R
  · exact held_param R
  · exact held_meets R h

open private strong_mem from Proofs.Kit.ByLocation in
/-- As the library's `Executes.checked_of_lifetime`, from `Held` in place of `Protected`. -/
theorem right (R : W.Right) (he : (k.prog d).Executes W.runs W.H) : ¬W.H.Wrong ∧ (W.Done → ¬W.H.Faulty) := by
  have hf : W.H.Fed := fun _ _ _ hr hi ho hl hw hl' => (held R hi (.inl hr) hl).feed hr hi ho hl hw hl'
  have ok : ¬W.H.Wrong := by
    rintro (⟨l, a, b, hw, hm, hi, hi', hl, hl', hu, h1, h2, h3, h4⟩ | ⟨r, ho, w, l, hrf, hv, -⟩ | h | (⟨e, op, hop, hn⟩ | ⟨a, b, hco, hn, ho, hr⟩ | ⟨e, l, hs, hl, hp⟩) | h | ⟨_, _, _, _, h⟩)
    · have hu : ¬W.H.SameUnit a b := fun h => no_self R hw hl hl' h (hu h)
      exact ((held R hi (.inr hw) hl).order (Exec.ne_of_conflict hw hi (fun h => (hu h).elim) h1) hw hm hi hi' hl hl' hu).elim h1 fun h => h.elim h2 fun h => h.elim h3 h4
    · obtain ⟨_, h⟩ := hf.source W.ha ho hrf; rw [h] at hv; cases hv
    · exact unwaited R h
    · obtain ⟨hi, hm⟩ := Exec.acc_mem hop
      suffices op.2.defined from Bool.false_ne_true (hn.symm.trans this)
      by_cases h : W.H.fp e = []
      · obtain ⟨⟨ho, -, hd⟩, -⟩ := empties R hf hi hm h
        exact hd _ hop fun hr => hf.value W.ha hr ho
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
        exact (held R hi hm hl).defined hf hi hm hl op hop
    · obtain ⟨hwa, hwb, l, hl, hl'⟩ := W.ha.wf.co_wf a b hco
      have hi : ¬W.H.IsInit b := fun h => W.ha.co_cycle hco (W.ha.wf.co_init b a h hwa ⟨l, hl', hl⟩ fun e => W.ha.wf.co_irrefl a (e ▸ hco))
      exact (held R hi (.inr hwb) hl').overwrite hco hn ho ⟨hwb, hr⟩ hi hl hl'
    · obtain ⟨hi, hm⟩ := strong_mem hs hl
      exact (held R hi hm hl).nonlocal hf hi hm hl hs hp
    · exact no_retry R h
    · exact R.fine h
  refine ⟨ok, fun hd h => h.elim ok fun h => h.elim ?_ ?_⟩
  · rintro ⟨e, l, h, hn⟩; exact hn (lifetime R hd h)
  · rintro ⟨a, ho, hlast⟩
    suffices (W.H.wv a).owed = false from Bool.false_ne_true (this.symm.trans ho)
    have hw := Exec.writes_of_owed ho
    by_cases hi : W.H.IsInit a
    · obtain ⟨l, v, hev⟩ := hi
      rw [Exec.wv, hev, he.initial_value hev]; exact k.init_owed d l
    by_cases h : W.H.fp a = []
    · exact (empties R hf hi (.inr hw) h).2 hw
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
      exact (held R hi (.inr hw) hl).owed hf hd hw hi hl hlast

end Lachesis.GemmListener
