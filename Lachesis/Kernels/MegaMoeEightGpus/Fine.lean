import Kernels.MegaMoeEightGpus.FineL
import Kernels.MegaMoeEightGpus.Full

/-! # No line fails, given what others told -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- What of a line is quiet once it has its step. -/
theorem alone_kinds : ((List.range len).all fun p => (line p).2.mask.isSome || aloneI (line p).2 || (match (line p).2 with | .cpBulk .. | .trap => true | _ => false)) = true := by decide +kernel

/-- **No line fails**, given what others told. -/
theorem fine_of (T : ∀ t i, i < (W.runs t).length → W.Past t i → Told' W t i) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hd : W.Done t i) : r.fails = false := by
  rcases W.X.whole with hw | hw
  swap
  · refine no_fail fun st hst hf => ?_
    obtain ⟨a, h1⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨b, h2⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h1]; exact h2) : ownAt W.X.all t i a b = some .fail)
    exact hw he
  have hp : W.Past t i := fun m _ _ _ _ hz => hw t m hz
  obtain ⟨hi, hrc⟩ := List.getElem?_eq_some_iff.1 hr
  have N := W.nx hr
  cases hm : (line (W.pc t i)).2.mask.isSome with
  | true => exact W.all_good hr hm hd hp
  | false =>
    have T := T t i hi hp
    have hv : Valid (env k t) (W.st t i) r (W.st t (i + 1)) := hrc ▸ line_valid hi hp T hm
    have hk := List.all_eq_true.1 alone_kinds _ (List.mem_range.2 N.lt)
    obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
    unfold Valid at hv
    rw [N.fetch, show line (W.st t i).pc = _ from hl] at hv
    obtain ⟨told, pick, hv⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨b, -, hv⟩ := hv
    cases b with
    | false => rw [← (Prod.mk.inj (Option.some.inj hv)).1]; rfl
    | true =>
      have hv : i1.step (env k t) (W.st t i) told pick = some (r, W.st t (i + 1)) := hv
      rw [show line (W.st t i).pc = _ from hl] at hk
      rw [hl] at hm
      simp only [hm, Bool.false_or, Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact alone_quiet hk hv
      · cases i1 with
        | cpBulk dw sw dst src sz mb cm gg =>
          have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 N.lt)
          rw [show line (W.st t i).pc = _ from hl] at hf
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
          obtain ⟨⟨rfl, rfl⟩, hz⟩ := hf
          cases sz with
          | bytes n => exact bulk_quiet hv (.inl ⟨n, rfl⟩)
          | tile bs => exact bulk_quiet hv (.inr (tile_map hi hp T hl))
          | im2col => cases hz
        | trap => cases hv
        | _ => cases hk
end World
end Lachesis.MegaMoeEightGpus
