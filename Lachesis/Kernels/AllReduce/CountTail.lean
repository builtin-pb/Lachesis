import Kernels.AllReduce.CountHit

/-! # The accesses in the norm's tail -/

namespace Lachesis.AllReduce.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {x : H.E}
    {i p r b : Nat}

theorem Source.single {e} (src : H.Source x t p ⟨[[e]],[]⟩) : ∃ a, e = Ev.acc a := by
  rcases src with ⟨k,stage,a,hk,ha,_⟩|⟨_,_,_,_,_,hu,_⟩
  · cases k <;> simp at hk
    subst stage
    exact ⟨a,(List.mem_singleton.mp ha).symm⟩
  · simp at hu

namespace Control
variable (A : H.Control)

theorem before_end (hn : 8 ≤ t.1.val % 16) (hi : i < (A.path t).cut) :
    i < Norm.afterGrid (A.grid t) t.2.1.val t.2.2.val := by
  obtain ⟨m,p⟩ := (A.norm t hn).2.2.2
  by_contra! le
  apply (A.path t).running _ (le.trans_lt hi)
  unfold Exited
  rw [p.here.pc]
  simp

theorem get_low (hi : i < 4) :
    (A.revised t).getD i 0 =
      (Norm.low ((A.first t).get 0) ((A.first t).get 1) ((A.first t).get 2) ((A.first t).get 3)).getD i 0 := by
  rw [revised,List.getD_eq_getElem?_getD,List.getElem?_append_left]
  · rfl
  · exact hi

theorem get_high (h : 4 ≤ i) : (A.revised t).getD i 0 =
    (Norm.high (C.rows.getD (t.1.val/16) 0)).getD (i-4) 0 := by
  rw [revised,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  · rfl
  · exact h

private theorem storing (hl : H.X.In x (none,.heap (8+r) b)) (hn : 8 ≤ t.1.val % 16)
    (cap : t.2.1.val = 0 ∧ t.2.2.val = 0) (hi : i < 8)
    (ev : H.X.ev x = .own t (t,A.atStore t i) 0 (.acc ⟨heapBytes t.1.val 8 (4*i) 4,
      .write .weak ((A.revised t).getD i 0 % 2^32)⟩)) :
    A.AccessAt r (b/4) x := by
  obtain ⟨hr,idx⟩ := index_own ev hl
  rw [← idx]
  exact ⟨t.1.val/16,.inr (.inl ⟨t,by unfold AllReduce.norm; omega,cap.1,cap.2,hi,ev⟩)⟩

theorem tail (hr : r < 8) (hl : H.X.In x (none,.heap (8+r) b)) (hn : 8 ≤ t.1.val % 16)
    (lo : A.grid t ≤ p) (hi : p < (A.path t).cut)
    (src : H.Source x t p ((A.path t).recd p)) : A.AccessAt r (b/4) x := by
  obtain ⟨m,walk⟩ := (A.norm t hn).2.2.2
  rcases (walk.path.at_step lo (A.before_end hn hi)).2 with empty|act
  · rw [empty] at src
    exact (src.forbid apartWords.empty hr (.inl rfl) hl).elim
  simp only [Norm.tail,List.mem_cons,Prod.mk.injEq] at act
  rcases act with ⟨_,eq⟩|act
  · rw [eq] at src
    obtain ⟨_,bad⟩ := src.single
    cases bad
  by_cases cap : t.2.1.val = 0 ∧ t.2.2.val = 0
  · simp only [ite_eq_left cap,Norm.collect,Norm.write,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at act
    rcases act with ((⟨_,eq⟩|⟨_,eq⟩|⟨ep,eq⟩|⟨_,eq⟩)|(⟨ep,eq⟩|⟨ep,eq⟩|⟨ep,eq⟩))|⟨_,eq⟩ <;>
      rw [eq] at src
    · exact (src.forbid apartWords.param hr (.inl rfl) hl).elim
    · exact (src.forbid apartWords.param hr (.inl rfl) hl).elim
    · obtain ⟨k,u,v,ev⟩ := src.spin
      obtain ⟨rank,idx⟩ := index_own (i := 8) ev hl
      rw [ep] at ev
      exact ⟨t.1.val/16,.inr (.inr ⟨idx.symm,.inr (.inl
        ⟨t,k,u,v,by unfold AllReduce.norm; omega,cap.1,cap.2,ev⟩)⟩)⟩
    · obtain ⟨_,bad⟩ := src.single
      cases bad
    · obtain ⟨j,hj,ev⟩ := src.store (o := 0)
      rw [Nat.zero_add,ep] at ev
      refine A.storing hl hn cap (i := j) (by omega) ?_
      rw [A.get_low hj,atStore,ite_eq_left hj]
      exact ev
    · obtain ⟨j,hj,ev⟩ := src.store (o := 4)
      rw [ep] at ev
      refine A.storing hl hn cap (i := 4+j) (by omega) ?_
      rw [A.get_high (by omega),Nat.add_sub_cancel_left,atStore,ite_eq_right (by omega)]
      exact ev
    · obtain ⟨j,hj,ev⟩ := src.store (o := 8)
      obtain rfl : j = 0 := by omega
      obtain ⟨rank,idx⟩ := index_own (i := 8) ev hl
      rw [ep] at ev
      exact ⟨t.1.val/16,.inr (.inr ⟨idx.symm,.inr (.inr
        ⟨t,by unfold AllReduce.norm; omega,cap.1,cap.2,ev⟩)⟩)⟩
    · obtain ⟨_,bad⟩ := src.single
      cases bad
  · simp only [ite_eq_right cap,List.mem_singleton,Prod.mk.injEq] at act
    rw [act.2] at src
    obtain ⟨_,bad⟩ := src.single
    cases bad

end Control
end Lachesis.AllReduce.History
