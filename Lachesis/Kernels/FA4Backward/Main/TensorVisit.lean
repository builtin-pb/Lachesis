import Kernels.FA4Backward.Main.ForwardClose
import Kernels.FA4Backward.Main.NamedSync
import Kernels.FA4Backward.Main.PortProtocol
import Kernels.FA4Backward.Main.ComputeValueGates

/-! # What passing either end of a named barrier implies in a prefix -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Forward Named

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {H : History S} {f g q e : H.E} {i j n k c : Nat} {pos : S.Thread → Nat → Nat}
  {b : BarId} {x : Ev Place}


theorem passed_barrier
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (h : Active D t) (st : Seat t b) (tag : Tag D t b i true)
    (past : H.Present t n) (lt : pos t i < n) :
    ∃ q v w, H.X.ev q = .own t (t,pos t i) 3 (waitFor (block t) b v w) ∧
      Wait D H pos (.bar (block t) b) (phase D t b i + 1) q := by
  obtain ⟨pc,atI⟩ := tag.2
  obtain ⟨r,m,hr,hs,ok⟩ := (emb t h).prior past lt atI
  have visit : Visit D H pos t b i true := ⟨tag,pc,m,r,hr,hs.1,ok _ rfl⟩
  obtain ⟨v,w,arr,wait⟩ := visit.stages h
  obtain ⟨q,hq⟩ := past.before lt wait
  exact ⟨q,v,w,hq,t,i,v,w,h,rfl,st,visit,rfl,arr,hq⟩

theorem doorSeat (hw : warp t = 12) : Seat t 5 := by
  refine ⟨by decide,Nat.zero_le _,?_⟩
  change tid t < 416
  unfold warp at hw
  omega

theorem closing_wait (D : Setup S) (hw : warp t = 12) :
    Tag D t 5 (atClose D t) true := by
  refine ⟨nofun,1596,?_⟩
  rw [atClose,ite_eq_left hw]
  exact close_at D hw 1

theorem before_free
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (prot : (plan D H pos).Protocol Word.mode H.X)
    (h : Active D t) (st : Seat t 5) (last : FreeCells D H pos (block t) f) :
    ∃ a v, H.X.ev a = .own t (t,pos t (atClose D t)) 2 (arrive (block t) 5 v) ∧
      H.X.BasePath a f := by
  obtain ⟨u,hu,hw,_,same,v,hf⟩ := last
  have su := doorSeat hw
  have lt : atClose D u < atFree D u := by
    rw [atClose,ite_eq_left hw,atFree]; omega
  obtain ⟨q,r,w,hq,wait⟩ := passed_barrier emb hu su (closing_wait D hw)
    ⟨_,_,_,hf⟩ ((emb u hu).mono lt)
  obtain ⟨z,tag⟩ := closing h st
  have count : phase D t 5 (atClose D t) < phase D u 5 (atClose D u) + 1 := by
    rw [phase_close h st,phase_close hu su]; decide
  obtain ⟨a,b,ha,path⟩ := wait.from_tag tag count prot plan.named_arr (.inr (.inr wait)) h same.symm st
  have step : H.X.CausalPo q f := ⟨H.po hq hf (.inl ((emb u hu).mono lt)),
    by simp [allocator,tcgen05,hq,waitFor],.inr (.inr (.inr (by simp [allocator,tcgen05,hf,acc?])))⟩
  rw [same] at ha
  exact ⟨_,_,ha,path.trans step.base⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.before_free
