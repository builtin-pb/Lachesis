import Kernels.MoeDispatch.Exchange.ClockSafety
import Kernels.MoeDispatch.Exchange.Prepare

/-! # Phase read cases for the six-grid classifier -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {r j u i k : Nat} {v : Val} {e : H.E}
    {P : H.Prefix t (fun _ => True)}

theorem Clock.PhaseRead.other (K : Clock H) {q}
    (rank : t.1.val%8 = r) (code : t.1.val/8%6 = 1 ∨ t.1.val/8%6 = 2 ∨ t.1.val/8%6 = 5)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩))
    (past : H.PastGrid e) : K.PhaseRead r e :=
  ⟨t,_,_,_,_,he,rank,by omega,fun _ => past,by omega,by omega⟩

theorem Clock.PhaseRead.stage (K : Clock H) {q}
    (rank : t.1.val%8 = r) (code : t.1.val/8%6 = 4)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,
      .read (.strong .relaxed .gpu) .ret v⟩)) : K.PhaseRead r e :=
  ⟨t,_,_,_,_,he,rank,by omega,by omega,fun _ => rfl,by omega⟩

theorem prepare_first (traces : Updates H) (cov : TickCoverage H)
    (hr : r < 8) (idx : t.1.val = launch j 0 r) (lane : t.2.2.val = 0)
    (pa : P.Aligned) (p : Prepare.Plan P r 0)
    (he : H.X.ev e = .own t (t,entry t.1.val+15) k
      (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩)) :
    (traces.clock cov).PhaseRead r e := by
  have code : t.1.val/8%6 = 0 := by unfold launch at idx; omega
  have block := (H.prepare_dims t code).1
  refine ⟨t,_,_,_,_,he,by unfold launch at idx; omega,by omega,by omega,by omega,?_⟩
  intro _ w hw
  rw [show t.1.val/48 = j by unfold launch at idx; omega] at hw
  obtain ⟨_,a,ha,x,y,sw⟩ := hw
  rw [prepare_at] at ha
  have same := AllReduce.thread_ext (t:=t) (u:=a) (idx.trans ha.symm) (by omega) (lane.trans y.symm)
  subst a
  have hw := sw.action pa (prepareUpdate pa p (i:=2*j) (by omega)).word
  exact .inr (CausalPo.ordinary (H.po he hw (.inl (by unfold tickAt; split <;> omega)))
    (by simp [tcgen05,he]) (by simp [tcgen05,hw])).base

theorem prepare_second (traces : Updates H) (cov : TickCoverage H) (plans : Prepares H)
    (hr : r < 8) (idx : t.1.val = launch j 0 r) (pa : P.Aligned) (p : Prepare.Plan P r u)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩))
    (lt : Prepare.joinAt (entry t.1.val) u < i) :
    (traces.clock cov).PhaseRead r e := by
  have code : t.1.val/8%6 = 0 := by unfold launch at idx; omega
  refine ⟨t,_,_,_,_,he,by unfold launch at idx; omega,by omega,by omega,by omega,?_⟩
  intro _ w hw
  rw [show t.1.val/48 = j by unfold launch at idx; omega] at hw
  obtain ⟨z,tick,path⟩ := plans.prior hr idx pa p he lt (by simp [tcgen05,he])
  rw [(traces.clock cov).once hw ⟨hr,tick⟩]
  exact .inl path

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.prepare_second
