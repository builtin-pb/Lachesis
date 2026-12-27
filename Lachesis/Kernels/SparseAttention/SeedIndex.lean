import Kernels.SparseAttention.Seed

/-! # Uniqueness of the initialization of each barrier -/

namespace Lachesis.SparseAttention.History
open Front CLC

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {i j : Nat} {b : Bool} {w : Nat × MbCount}

theorem same_elected (hc : t.1 = u.1) (hw : wp t = wp u)
    (ht : elected t) (hu : elected u) : t = u := by
  unfold elected at ht hu
  rw [hw,hc] at ht
  apply Prod.ext hc
  apply Fin.ext
  unfold wp at hw
  unfold ln at ht hu
  omega

theorem bank_lane (hc : t.1 = u.1) (ht : w ∈ bank t) (hu : w ∈ bank u) : t = u := by
  have separate : List.Disjoint controlWords pipelineWords := by
    intro w hw
    have hx := List.all_eq_true.mp (show controlWords.all (fun v => decide (v ∉ pipelineWords)) = true by decide +kernel) _ hw
    rw [decide_eq_true_eq] at hx
    exact hx
  apply same_elected hc
  · unfold bank at ht hu
    split_ifs at ht hu <;> first | omega | (cases ht; done) | (cases hu; done) |
      exact (separate ht hu).elim | exact (separate hu ht).elim
  · by_contra he; simp [bank,he] at ht
  · by_contra he; simp [bank,he] at hu

theorem bank_nodup (t : Thread k) : (bank t).Nodup := by
  unfold bank
  split_ifs <;> decide +kernel

theorem seed_at (past : H.Past t i) (early : i < H.start t)
    (hr : (H.runs t)[i]? = some (fresh t.1 w)) (vis : ¬Quiet (fresh t.1 w)) :
    (bank t)[(H.notices t i).length]? = some w := by
  rcases in_place hr past early with h|⟨a,w',b,hb,e,he⟩|⟨m,v,_,_,he⟩
  · exact (vis h).elim
  · obtain rfl := fresh_inj he
    rw [hb,e,List.length_map,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · exact (announce (congrArg StepOut.own he.symm)).elim

theorem one_seed (hc : t.1 = u.1)
    (pt : H.Past t i) (pu : H.Past u j) (et : i < H.start t) (eu : j < H.start u)
    (ht : (H.runs t)[i]? = some (initRec t.1 b)) (hu : (H.runs u)[j]? = some (initRec u.1 b)) :
    t = u ∧ i = j := by
  let w := (offset b, CLC.count b)
  have l := seed_at (w := w) pt et ht (visible_init t.1 b)
  have r := seed_at (w := w) pu eu hu (visible_init u.1 b)
  obtain rfl := bank_lane hc (List.mem_of_getElem? l) (List.mem_of_getElem? r)
  obtain ⟨li,le⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨ri,re⟩ := List.getElem?_eq_some_iff.mp r
  have eq := ((bank_nodup t).getElem_inj_iff (hi := li) (hj := ri)).mp (le.trans re.symm)
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy i j with lt|e|lt
  · exact (eq.not_lt (notices_before ht (visible_init t.1 b) lt)).elim
  · exact e
  · exact (eq.symm.not_lt (notices_before hu (visible_init t.1 b) lt)).elim

theorem init_prior (pt : H.Past t i) (en : H.Entered t i) (hw : w ∈ bank t) :
    ∃ j < i, (H.runs t)[j]? = some (fresh t.1 w) := by
  have hi := en.eq pt
  obtain ⟨m,v,hm,hv⟩ := en
  rcases in_place hv pt (by omega) with h|⟨_,_,_,_,_,e⟩|⟨_,_,_,e,_⟩
  · exact (h.no_bar (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))) (List.mem_singleton_self _) _ (List.mem_singleton_self _)).elim
  · exact (announce (congrArg StepOut.own e)).elim
  · have found : fresh t.1 w ∈ H.notices t i := by rw [e]; exact List.mem_map_of_mem hw
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp found).1
    rw [List.getElem?_take] at hj
    split at hj
    · exact ⟨j,by assumption,hj⟩
    · cases hj

end Lachesis.SparseAttention.History
