import Kernels.SparseAttention.HangMeetings

/-! # Every lane in a warp reaches the same meetings -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
  {n i j I m : Nat} {zs : List Job} {z : Job} {ps qs : List Point}

theorem calls_eq (eq : meetings ps = meetings qs) : calls ps = calls qs := by
  simpa only [meetings,calls,List.countP_eq_length_filter] using congrArg List.length eq

section
variable (hc : t.1 = s.1) (hw : wp t = wp s)
include hc hw

private theorem atTile :
    meetings (tile H t i j m) = meetings (tile H s i j m) := by
  simp only [tile,meetings_append,afterScale,meetings_give,hw,hc]
  simp only [beforeScale,meetings_append,meetings_bar,meetings_wait,meetings_call,
    meetings_give,hw]

private theorem loop_agree {js : List Nat} :
    meetings (loop H t I js m) = meetings (loop H s I js m) := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    have same := atTile (H := H) (m := m) (i := I+j) (j := j) hc hw
    rw [loop,loop,meetings_append,meetings_append,calls_eq same,same,ih]

private theorem row_agree :
    meetings (softJob H t z m) = meetings (softJob H s z m) := by
  have same := loop_agree (H := H) (I := z.I) (js := List.range (tiles k z.r)) (m := m) hc hw
  simp only [softJob,meetings_give,meetings_append,same,calls_eq same,finish,hc,hw,meetings_reply]

private theorem soft_agree :
    meetings (soft H t zs m I) = meetings (soft H s zs m I) := by
  induction zs generalizing m I with
  | nil => simp only [soft,hw]
  | cons z zs ih =>
    have same := row_agree (H := H) (m := m) (z := z) hc hw
    rw [soft,soft,meetings_append,meetings_append,calls_eq same,same,ih]

theorem together (H : History k d) :
    meetings (itinerary H t) = meetings (itinerary H s) := by
  simp only [itinerary,meetings_append,hc,hw,initialMeetings]
  split
  · rw [soft_agree hc hw]
  · rw [meetings_other,meetings_other,hw]

end
end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.together
