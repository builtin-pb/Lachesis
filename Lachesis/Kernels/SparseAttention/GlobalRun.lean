import Kernels.SparseAttention.GlobalStats
import Kernels.SparseAttention.Body

/-! # Store address bounds in a history, including a final incomplete record -/

namespace Lachesis.SparseAttention.History
open Front Flow Outward

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {r : Rec} {i : Nat}

theorem addresses (A : CLC.Started H H.start) (past : H.Past t i) (late : H.start t ≤ i)
    (hr : (H.runs t)[i]? = some r) :
    Shield.Bound t (H.st t i) ∧ Track t (H.st t i) := by
  have len := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨m,hs,hc⟩ := since_bar late past len.le
  clear hr
  induction i,late using Nat.le_induction with
  | base => exact ⟨Shield.start H.setup hs, beginTrack hs⟩
  | succ j late ih =>
    obtain ⟨bound,old⟩ := ih (past.mono (by omega)) (by omega)
    have here := past j (by omega)
    have prev := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
    have now := List.getElem?_eq_getElem (l := H.runs t) (i := j+1) len
    let before := ((H.runs t).take j).drop (H.start t)
    have size : H.start t + before.length = j := by
      simp only [before,List.length_drop,List.length_take,min_eq_left (show j ≤ (H.runs t).length by omega)]
      omega
    have run : Issues (env k d t) (H.st t (H.start t)) before (H.st t j) := by
      conv_rhs => rw [← size]
      refine H.tape_run ?_ (fun _ _ _ hr => (H.st_tape t).next hr)
      intro l b hb
      unfold before at hb
      rw [List.getElem?_drop,List.getElem?_take] at hb
      split at hb
      · exact hb
      · contradiction
    have step := (route_of hs hc run prev here).1
    obtain ⟨_,_,route⟩ := Shield.along (Shield.next_goes H.setup step.1).2.2
      (Shield.next_goes H.setup ((H.st_tape t).next now)).1.ne
    have adv : Advance H t j _ (H.st t j) (H.st t (j+1)) :=
      ⟨A,here,prev,step,bound,old,check H.setup step.1 bound.pc route⟩
    exact ⟨bound.next H.setup step route,adv.track⟩

end Lachesis.SparseAttention.History
