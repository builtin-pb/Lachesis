import Kernels.MoeDispatch.Done.Last

/-! # The done increment is exactly the release at the end of a row

Each nonempty block sends lane zero through the single counter site.
The occurrence of the site implies that the earlier grid wait is
present, so even a prefix contains the reset.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j r : Nat} {e : H.E}

theorem Send.Plan.past {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {n z u i k x}
    (p : Send.Plan P j r n z u) (pa : P.Aligned)
    (ev : H.X.ev e = .own t (t,i) k x)
    (lt : Send.rowAt t.1.val n ≤ i) : H.PastGrid e := by
  have h := p.enter.path.record
    (k := if n = 0 then entry t.1.val+Site.emptyGrid else entry t.1.val+15)
    (r := ⟨[[.asyncWait .grid]],[]⟩) (by simp [Send.beginGrid])
  exact Exchange.past pa ev (h.2.1.trans_le lt) h.2.2

namespace History.Sends
variable {D : H.Sends} {hk : t.1.val/8%6 = 1}

theorem arrival (hr : r < 8) (idx : t.1.val = Dispatch.launch j 1 r)
    (lane : t.2.2.val = 0) (live : C.rows j r ≠ 0)
    (at_ : AtStep H t ((D.plan t hk).triggerAt+9) 0 e) :
    Increment H j r At.done .release e ∧
    H.X.ev e = .own t (t,(D.plan t hk).triggerAt+9) 0 (.acc ⟨heapBytes t.1.val r At.done 4,
      .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4)
        (some .ret) ((D.plan t hk).last.bid.done.told.own 0)⟩) ∧
    H.X.ctaOf e = (t.1.val,t.2.1.val) := by
  have ct : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  have rt : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  have recd := Finish.done_at (D.plan t hk).post.path lane (by rwa [ct,rt])
  have ev := at_.action (D.aligned t hk)
    (x := .acc ⟨heapBytes t.1.val r At.done 4,
      .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4)
        (some .ret) ((D.plan t hk).last.bid.done.told.own 0)⟩)
    (by rw [←rt,Send.Plan.triggerAt,recd]; rfl)
  have before : Send.rowAt t.1.val (C.rows (t.1.val/48) (t.1.val%8)) ≤ (D.plan t hk).triggerAt :=
    (D.plan t hk).send.path.le
  have past := (D.plan t hk).past (D.aligned t hk) ev (before.trans (Nat.le_add_right _ _))
  refine ⟨⟨t,_,_,idx,past,ev⟩,ev,?_⟩
  obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
  rw [ctaOf_own ev,cta]; rfl

namespace Counter
variable (B : D.Counter)
include B

theorem doneWord (hr : r < 8) : CounterWord H r At.done .release := by
  refine ⟨hr,.inl rfl,B.plans,?_⟩
  intro b hb e wr ni hit
  rcases B.done hr hb wr ni hit with h|⟨t,hk,rank,lane,live,at_⟩
  · exact .inl h
  exact .inr ⟨_,(arrival (D := D) (hk := hk) hr (by unfold Dispatch.launch; omega) lane live at_).1⟩

theorem from_block (hr : r < 8) (h : Increment H j r At.done .release e) :
    ∃ t : S.Thread, ∃ hk, t.1.val = Dispatch.launch j 1 r ∧ t.2.2.val = 0 ∧ C.rows j r ≠ 0 ∧
      AtStep H t ((D.plan t hk).triggerAt+9) 0 e := by
  obtain ⟨_,wr,fp,ni⟩ := h.facts hr
  have hit : H.X.In e (byte r (At.done+0)) := by
    rw [In,fp]
    exact List.mem_of_getElem? (AllReduce.globalBytes.get (by decide : 0 < 4))
  rcases B.done hr (by decide : 0 < 4) wr ni hit with ⟨m,z⟩|⟨t,hk,rank,lane,live,at_⟩
  · have eq := z.localOp.launched.symm.trans h.localOp.launched
    unfold Dispatch.launch at eq
    omega
  have idx : t.1.val = Dispatch.launch j 1 r := by
    obtain ⟨_,ev⟩ := at_
    exact (H.own_launch ev).symm.trans h.localOp.launched
  rw [show t.1.val/48 = j by unfold Dispatch.launch at idx; omega] at live
  exact ⟨t,hk,idx,lane,live,at_⟩

end Counter
end History.Sends
end Lachesis.Dispatch
