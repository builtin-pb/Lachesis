import Kernels.MoeDispatch.Done.Reset

/-! # Local order on a counter

The order of grids is lexicographic in call and stage. Only the
reset-to-dispatch edge of a call needs the in-flight wait.
-/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j j' r o s s' i k : Nat} {w : Wr} {e f : H.E}

structure LocalOp (H : History S C) (j r s : Nat) (e : H.E) : Prop where
  thread : ∃ t : S.Thread, H.X.thOf e = some t ∧ t.1.val = launch j s r
  launched : H.X.launchAt e = launch j s r
  plain : H.X.Plain e
  generic : H.X.proxy e = .generic
  past : s = 1 → H.PastGrid e

theorem Reset.localOp (h : Reset H j r o e) : LocalOp H j r 0 e := by
  obtain ⟨t,i,k,idx,_,ev⟩ := h
  exact ⟨⟨t,by simp [thOf,ev],idx⟩,(H.own_launch ev).trans idx,
    by simp [Plain,tcgen05,issueOf,ev],proxy_own ev,by omega⟩

theorem Increment.localOp (h : Increment H j r o w e) : LocalOp H j r 1 e := by
  obtain ⟨t,i,_,idx,past,ev⟩ := h
  exact ⟨⟨t,by simp [thOf,ev],idx⟩,(H.own_launch ev).trans idx,
    by simp [Plain,tcgen05,issueOf,ev],proxy_own ev,fun _ => past⟩

theorem LocalOp.read {fp v} (idx : t.1.val = launch j 1 r)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) (past : H.PastGrid e) :
    LocalOp H j r 1 e :=
  ⟨⟨t,by simp [thOf,ev],idx⟩,(H.own_launch ev).trans idx,
    by simp [Plain,tcgen05,issueOf,ev],proxy_own ev,fun _ => past⟩

theorem LocalOp.earlier (a : LocalOp H j r s e) (b : LocalOp H j' r s' f)
    (hr : r < 8) (hs : s ≤ 1) (hs' : s' ≤ 1) (lt : 2*j+s < 2*j'+s') :
    e ≠ f ∧ H.X.Cause e f := by
  obtain ⟨u,hu,iu⟩ := a.thread
  obtain ⟨v,hv,iv⟩ := b.thread
  have idx := b.launched.trans iv.symm
  unfold launch at iu iv
  have before : u.1.val < v.1.val := by omega
  have rank : u.1.val%8 = v.1.val%8 := by omega
  refine ⟨H.prior_ne hu hv before,?_⟩
  by_cases second : s' = 1
  · exact H.grid_cause hu hv (b.past second) before rank b.plain b.generic idx
  exact H.stream_cause hu hv before rank (.inl (by omega)) b.plain b.generic

theorem CounterWord.reset_before (B : CounterWord H r o w) (b : LocalOp H j r 1 f) :
    ∃ a, Reset H j r o a := by
  obtain ⟨t,ht,idx⟩ := b.thread
  have bound := H.contract.bound t.1
  have hr := B.rank
  apply B.reset (by unfold launch at idx; omega)
  intro u iu
  unfold launch at idx iu
  exact H.grid_exit ht (b.past rfl) (by omega) (by omega)

end Lachesis.Dispatch
