import Kernels.SparseAttention.BankStartBound
import Kernels.SparseAttention.BankAfter
import Kernels.SparseAttention.BankPlan
import Kernels.SparseAttention.HangSeats

/-! # The initial count of every pipeline word, from the prologue -/

namespace Lachesis.SparseAttention.Bank
open Front History

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
    {i j o l : Nat} {a b : H.E} {v : Nat × MbCount} {w : Address}

theorem countAt (h : v ∈ bank t) (lt : v.1 < 229624) : Word v.1 ∧ v.2.val = count v.1 := by
  have checked : (controlWords ++ pipelineWords).all (fun x =>
      decide (229400 ≤ x.1 ∧ x.1+8 ≤ 229640 ∧ x.1%8 = 0 ∧ (x.1 < 229624 → x.2.val = count x.1))) :=
    by decide +kernel
  have mem : v ∈ controlWords ++ pipelineWords := by
    unfold bank at h
    split_ifs at h <;> first | contradiction | exact List.mem_append_left _ h | exact List.mem_append_right _ h
  obtain ⟨lo,hi,al,eq⟩ := of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  exact ⟨⟨lo,hi,al⟩,eq lt⟩

theorem owner (H : History k d) (c : Fin k.nctas) (w : Address) :
    ∃ (t : Thread k) (n : MbCount), t.1 = c ∧ (w.val,n) ∈ bank t := by
  have checked : (List.range 28).all (fun i =>
      (controlWords ++ pipelineWords).any (fun x => x.1 == 229400+8*i)) :=
    by decide +kernel
  have bounds := w.property.1
  have al := w.property.2
  unfold Cell at bounds
  obtain ⟨⟨o,n⟩,mem,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked
    ((w.val-229400)/8) (List.mem_range.mpr (by omega)))
  simp only [beq_iff_eq] at e
  have eq : o = w.val := by omega
  rw [eq] at mem
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨t,ht,hw,he⟩ := Progress.leader_at H c (by decide : 0 < 12)
    exact ⟨_,n,ht,by simpa only [bank,hw,he,↓reduceIte] using h⟩
  · obtain ⟨t,ht,hw,he⟩ := Progress.leader_at H c (by decide : 1 < 12)
    exact ⟨_,n,ht,by simpa [bank,hw,he] using h⟩

structure Fresh (H : History k d) (t : Thread k) (i : Nat) (o : Nat) (e : H.E) (n : MbCount) : Prop where
  pre : i < H.start t
  rec_ : (H.runs t)[i]? = some (fresh t.1 (o,n))
  ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨mb t.1 o,.fresh n⟩)

variable {n m : MbCount}

theorem visible (cell : Cell o) (c : Nat) (n : MbCount) :
    ¬History.Quiet (fresh c (o,n)) :=
  touched cell (c := c) (by simp [Touch,fresh,mb,CLC.mem_word])

theorem Fresh.mem (h : Fresh H t i o a n) (cell : Cell o) :
    (o,n) ∈ bank t :=
  List.mem_of_getElem? (seed_at (H.past_of h.ev) h.pre h.rec_ (visible cell _ _))

theorem Fresh.count_eq (h : Fresh H t i o a n) (cell : Cell o) : n.val = count o :=
  (countAt (h.mem cell) cell.2).2

theorem Fresh.unique (h : Fresh H t i o a n) (g : Fresh H u j o b m)
    (hc : t.1 = u.1) (cell : Cell o) : a = b := by
  obtain rfl : n = m := Subtype.ext ((h.count_eq cell).trans (g.count_eq cell).symm)
  have l := seed_at (H.past_of h.ev) h.pre h.rec_ (visible cell _ _)
  have r := seed_at (H.past_of g.ev) g.pre g.rec_ (visible cell _ _)
  obtain rfl := bank_lane hc (h.mem cell) (g.mem cell)
  obtain ⟨li,le⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨ri,re⟩ := List.getElem?_eq_some_iff.mp r
  have eq := ((bank_nodup t).getElem_inj_iff (hi := li) (hj := ri)).mp (le.trans re.symm)
  rcases lt_trichotomy i j with lt|e|lt
  · exact (eq.not_lt (notices_before h.rec_ (visible cell _ _) lt)).elim
  · subst j
    exact CLC.one_own h.ev g.ev h.rec_ ⟨_,rfl⟩
  · exact (eq.symm.not_lt (notices_before g.rec_ (visible cell _ _) lt)).elim

end Lachesis.SparseAttention.Bank
