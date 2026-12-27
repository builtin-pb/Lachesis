import Kernels.SparseAttention.CancelJobs

/-! # Reading the job list from the scheduler's issue stream

No agreement among the readers is assumed. Even on a prefix, the
launch schedule fixes the sequence that their loads must match. -/

namespace Lachesis.SparseAttention
open Front

def askOf (r : Rec) : Option Nat :=
  match r.own with
  | [[.issue (.tryCancel x)]] => some x
  | _ => none

def answers (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas) : List Nat :=
  if h : 296 < k.nthreads then (runs (c,⟨296,h⟩)).filterMap askOf else []

def tasks (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas) : List Nat :=
  replies k (answers k runs c)

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {c : Fin k.nctas}
    {t : Thread k} {i p raw : Nat} {r : Rec}

theorem asked (ha : askOf r = some raw) : r.own = [[.issue (.tryCancel raw)]] := by
  unfold askOf at ha
  split at ha
  · next x he => cases ha; exact he
  · cases ha

theorem own_request (hr : (runs t)[i]? = some r) (ha : askOf r = some raw) :
    ownAt runs t i 0 0 = some (.issue (.tryCancel raw)) := by
  simp only [ownAt,hr,Option.bind_some,asked ha]
  rfl

theorem request_at {rs : List Rec} (hr : rs[i]? = some r) (ha : askOf r = some raw) :
    (rs.filterMap askOf)[(rs.take i).countP (fun a => (askOf a).isSome)]? = some raw := by
  induction rs generalizing i with
  | nil => simp at hr
  | cons a rs ih =>
    cases i with
    | zero => cases hr; simp [ha]
    | succ i =>
      have rest := ih (i := i) hr
      rw [List.take_succ_cons, List.countP_cons]
      cases h : askOf a <;> simpa [List.filterMap_cons,h] using rest

namespace Setup

def scheduler (h : Setup k d) (c : Fin k.nctas) : Thread k :=
  (c,⟨296,by rw [h.nthreads]; decide⟩)

variable (h : Setup k d)
include h

theorem scheduler_lane (c : Fin k.nctas) :
    wp (h.scheduler c) = 9 ∧ ln (h.scheduler c) = 8 := by
  change 296 / 32 = 9 ∧ 296 % 32 = 8
  decide

theorem scheduler_eq (hw : wp t = 9) (hl : ln t = 8) : h.scheduler t.1 = t := by
  refine Prod.ext rfl (Fin.ext ?_)
  change 296 = t.2.val
  unfold wp at hw
  unfold ln at hl
  omega

theorem answers_eq (runs : Thread k → List Rec) (c : Fin k.nctas) :
    answers k runs c = (runs (h.scheduler c)).filterMap askOf := by
  rw [answers,dite_eq_left (show 296 < k.nthreads by rw [h.nthreads]; decide)]
  rfl

theorem answer_request (hx : raw ∈ answers k runs c) :
    ∃ i, ownAt runs (h.scheduler c) i 0 0 = some (.issue (.tryCancel raw)) := by
  rw [h.answers_eq] at hx
  obtain ⟨r,hr,ha⟩ := List.mem_filterMap.mp hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  exact ⟨i,own_request hi ha⟩

theorem tasks_jobs (hs : (k.prog d).Scheduled runs) (c : Fin k.nctas) :
    Jobs k c (tasks k runs c) := by
  refine jobs_replies h _ ?_
  intro x hx
  obtain ⟨i,hi⟩ := h.answer_request hx
  exact hs.1 _ _ _ _ hi

theorem tasks_length (hs : (k.prog d).Scheduled runs) (c : Fin k.nctas) :
    (tasks k runs c).length ≤ rows k := by
  refine length_replies h (h.cta (h.scheduler c)) ?_ ?_
  · rw [h.answers_eq,List.pairwise_filterMap,List.pairwise_iff_getElem]
    intro i j hi hj hij x hx y hy a ex ey
    have ci : (k.prog d).Cancels runs (h.scheduler c) i a :=
      ⟨x,0,own_request (List.getElem?_eq_getElem hi) hx,ex⟩
    have cj : (k.prog d).Cancels runs (h.scheduler c) j a :=
      ⟨y,0,own_request (List.getElem?_eq_getElem hj) hy,ey⟩
    exact hij.ne (((hs.2.2 _ _ _ ci).1 _ _ cj).2.symm)
  · intro x hx he
    obtain ⟨i,hi⟩ := h.answer_request hx
    have ca : (k.prog d).Cancels runs (h.scheduler c) i c := ⟨x,0,hi,he⟩
    have empty := (hs.2.2 _ _ _ ca).2 (h.scheduler c) (h.clu _)
    simp [ownAt,empty] at hi

theorem tasks_bound (hs : (k.prog d).Scheduled runs) (c : Fin k.nctas) :
    32 * (tasks k runs c).length < 2^28 := by
  have := h.tasks_length hs c
  have := h.rows_lt
  omega

theorem task_of_request (hw : wp t = 9) (hl : ln t = 8)
    (hr : (runs t)[i]? = some r) (ha : askOf r = some raw)
    (hord : ((runs t).take i).countP (fun a => (askOf a).isSome) = p)
    (hp : p < (tasks k runs t.1).length) :
    (tasks k runs t.1)[p]? = some raw := by
  have atp := request_at hr ha
  rw [hord] at atp
  refine (get_replies hp).trans ?_
  rw [h.answers_eq, h.scheduler_eq hw hl, List.getD_eq_getElem?_getD, atp]
  rfl

end Setup
end Lachesis.SparseAttention
