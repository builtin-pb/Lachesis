import Kernels.DeepSeekRouter.Decision
import Kernels.DeepSeekRouter.Completion
import Kernels.DeepSeekRouter.Obtain
import Kernels.DeepSeekRouter.Producer.Length

/-! # Selection threads finish or can advance -/

namespace Lachesis.Router.Producer
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t : S.Thread} {i j k : Nat} {e : H.E}
    {s : KLaunch} {d : Trace g s t} {r : Record}

theorem Trace.Actual.clean (h : d.Actual i r) : r.fails = false := by
  cases h with
  | meet => unfold meetRecord; split <;> rfl
  | _ => rfl

theorem stops (F : Frame H) (ht : t.1.val = 0) : H.Stops t := by
  intro present z run stop
  obtain ⟨P,tail⟩ := H.pick (fun u => Allow (S:=S) u) run
  obtain ⟨E⟩ := election P
  have whole := (P t).whole (E.clear F ht) present
  have fin := (P t).finishes (E.path t ht) ⟨_,(E.laneTrace t ht).has_exit⟩
    (fun _ mem => ((E.laneTrace t ht).classified H ht mem).clean)
  exact (P t).exit present ((P t).ended whole tail stop fin) fin

namespace Election
variable (E : Election P) (F : Frame H)
include E F

theorem health (ht : t.1.val = 0) (present : H.Present t) :
    (H.runs t).length ≤ 2^26 ∧
    ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  constructor
  · rw [← (P t).whole (E.clear F ht) present]
    exact ((P t).upper (E.path t ht)).trans (E.laneTrace t ht).length_le
  intro e q k he
  obtain ⟨i,_,rfl,_⟩ := H.own he
  obtain ⟨mem,hit⟩ := (P t).observed ((P t).aligned_of_present (E.clear F ht) present)
    he (E.path t ht)
  exact Bool.false_ne_true (((E.laneTrace t ht).classified H ht mem).clean.symm.trans
    (StepOut.fails_iff.mpr hit.mem))

theorem delivered_all (exits : ∀ u : S.Thread, u.1.val = 0 →
    ∃ q k e, H.X.ev e = .own u q k .exit) (t : S.Thread) (ht : t.1.val = 0) :
    H.Present t ∧ (P t).cut = (E.laneTrace t ht).length :=
  (P t).full_length (E.clear F ht) (E.path t ht) (exits t ht)

end Election
end Lachesis.Router.Producer
#print axioms Lachesis.Router.Producer.stops
