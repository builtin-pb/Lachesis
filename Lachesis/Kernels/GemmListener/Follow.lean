import Kernels.GemmListener.Opening
import Kernels.GemmListener.Loading
import Kernels.GemmListener.Listening
import Kernels.GemmListener.Asking
import Kernels.GemmListener.Multiplying
import Kernels.GemmListener.Storing

/-! # Every thread follows its list -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- **Whatever it is told, a thread does what its list says.** -/
theorem follows (h : Setup k d) (V : Nat) : ∃ n, ∀ a, Visits a V → Sim k d t a n (env k d t).start {} (acts k t.1 (wp t) (ln t) (el t) a V) := by
  have role : Role k d t := by
    have ht := h.tid t
    have hw : wp t < 8 := by change t.2.val / 32 < 8; omega
    obtain h0 | h1 | h2 | h3 | h4 : wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 ∨ 4 ≤ wp t := by omega
    · exact multiplying_walk h h0
    · by_cases hr : rk k t.1 = 0
      · exact asking_walk h h1 hr
      · exact idle_walk h h1 hr
    · exact loading_walk h h2
    · exact listening_walk h h3
    · exact storing_walk h h4
  obtain ⟨n, hn⟩ := role V
  obtain ⟨n0, h0⟩ := open_walk (t := t) h
  refine ⟨n + n0, fun a hV => ?_⟩
  have := h0 a n _ (hn a hV) (env k d t).start ⟨rfl, rfl, ?_, rfl⟩
  · simpa only [acts, List.append_assoc] using this
  · intro x v hx
    rw [h.initial t]
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | x
    all_goals first | exact hx | exact absurd hx nofun

end Lachesis.GemmListener
