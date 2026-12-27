import Kernels.SparseAttention.Entrance
import Kernels.SparseAttention.ShieldProtocol

/-! # Dispatcher protection for any observed prefix -/

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {i : Nat}

theorem post (past : H.Past t i) (le : H.start t ≤ i) :
    Shield.Letters t 0 0 (((H.runs t).take (i+1)).drop (H.start t)) := by
  by_cases lo : H.start t ≤ (H.runs t).length
  swap
  · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    exact .nil
  let j := min i (H.runs t).length
  have hj : H.start t ≤ j := le_min le lo
  have len : j ≤ (H.runs t).length := min_le_right ..
  have hi : j ≤ i := min_le_left ..
  let before := ((H.runs t).take j).drop (H.start t)
  have size : H.start t + before.length = j := by
    simp only [before,List.length_drop,List.length_take,min_eq_left len]
    omega
  obtain ⟨m,hs,hc⟩ := since_bar hj (past.mono hi) len
  have run := body (rs := before) hs hc (by
    intro n r hr
    unfold before at hr
    rw [List.getElem?_drop,List.getElem?_take] at hr
    split at hr
    · exact hr
    · contradiction) (past.mono (by omega))
  rw [size] at run
  by_cases lt : i < (H.runs t).length
  · have he : j = i := min_eq_left lt.le
    have hn := (H.st_tape t).next (List.getElem?_eq_getElem lt)
    rw [List.take_succ_eq_append_getElem lt,List.drop_append_of_le_length (by
      rw [List.length_take,min_eq_left lt.le]; exact le)]
    unfold before at run
    rw [he] at run
    exact Shield.letters_last H.setup hs run hn
  · have he : j = (H.runs t).length := min_eq_right (by omega)
    have eq : (H.runs t).take (i+1) = (H.runs t).take j := by
      rw [he,List.take_of_length_le (by omega),List.take_length]
    rw [eq]
    exact Shield.letters H.setup hs run

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.post
