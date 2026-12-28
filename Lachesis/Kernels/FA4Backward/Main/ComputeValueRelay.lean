import Kernels.FA4Backward.Main.ComputeValueTouch
import Kernels.FA4Backward.Handoff

/-! # Passing tensor operations through the elected lane

Both links use observations. No release semantics is required of
the relaxed arrival. The load or store has reached its own wait
before either observation. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {H : History S} {t v u : S.Thread}
  {i j k s n m p : Nat} {w x o e a b f g : H.E} {l : Place}

def RelayAt (H : History S) (f g : H.E) : Prop :=
  ∃ a q, H.X.po f a ∧ H.X.Obs a q ∧ H.X.blocks q ∧ H.X.po q g

theorem RelayAt.move (edge : RelayAt H f g) (base : H.X.BaseCause x f)
    (cell : H.X.In x l) (space : H.X.space l = .tmem)
    (first : H.X.ev f = .own t (t,i) 0 (.fence .tcBefore))
    (second : H.X.ev g = .own u (u,j) 0 (.fence .tcAfter)) :
    H.X.BaseCause x g := by
  obtain ⟨_,_,pre,obs,hb,post⟩ := edge
  exact tensor_relay base ⟨l,cell,space⟩ (by simp [tcBeforeFence,first])
    pre obs hb post (by rw [tcAfterFence,second])

theorem released {kind : Bool}
    (issued : H.X.ev o = .own t (t,n) 0 (.issue (if kind then .tcSt else .tcLd)))
    (body : H.X.IssueEdge o x)
    (wait : H.X.ev w = .own t (t,i) 2 (.asyncWait (.tc kind)))
    (fence : H.X.ev f = .own t (t,j) 0 (.fence .tcBefore))
    (ni : n < i) (ij : i < j) :
    H.X.BaseCause x f := by
  obtain ⟨_,done,path⟩ := Exec.Issued.wait_before (w:=kind)
    ⟨body.2,by rw [asyncOp,issued]⟩ body.1 wait fence
    (H.po issued wait (.inl ni)) (H.po wait fence (.inl ij))
  exact done.reach.path path

theorem handed {op : AsyncOp}
    (first : RelayAt H f a) (second : RelayAt H b g)
    (head : H.X.ev f = .own t (t,j) 0 (.fence .tcBefore))
    (inward : H.X.ev a = .own v (v,k) 0 (.fence .tcAfter))
    (outward : H.X.ev b = .own v (v,s) 0 (.fence .tcBefore)) (ks : k < s)
    (tail : H.X.ev g = .own u (u,p) 0 (.fence .tcAfter))
    (issue : H.X.ev o = .own u (u,m) 0 (.issue op)) (pm : p < m)
    (tc : op.tcgen05 = true) (work : H.X.IssueEdge o e)
    (base : H.X.BaseCause x f) (cell : H.X.In x l) (space : H.X.space l = .tmem) :
    H.X.BaseCause x e := by
  have start := first.move base cell space head inward
  have middle : H.X.BasePath a b := CausalPo.base (.of (H.po inward outward (.inl ks))
    (.inl (by simp [tcgen05,inward,outward])))
  have stop := second.move (start.path middle) cell space outward tail
  have last : H.X.BasePath g o := CausalPo.base (.of (H.po tail issue (.inl pm))
    (.inl (by simp [tcgen05,tail,issue,tc])))
  exact stop.path (last.trans (IssueEdge.base work))

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.released
#print axioms Lachesis.Backward.Main.handed
