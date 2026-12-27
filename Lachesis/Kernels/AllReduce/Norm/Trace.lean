import Kernels.AllReduce.Norm.Arrival
import Kernels.AllReduce.Norm.Load
import Kernels.AllReduce.Norm.MathBefore
import Kernels.AllReduce.Norm.MathAfter
import Kernels.AllReduce.Norm.Reduce

/-! # A whole normalization thread -/

namespace Lachesis.AllReduce.Norm
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    (Q : H.Prefix t)

set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

theorem trace (hn : 8 ≤ t.1.val%16) :
    Nonempty (Plan Q (t.1.val/16) (t.1.val%8) (C.rows.getD (t.1.val/16) 0) t.2.1.val t.2.2.val) := by
  have h := H.norm_text t hn
  have hl := H.contract.call t.1
  obtain ⟨lo,hi⟩ := H.contract.bounds t.1
  obtain ⟨hx,hu⟩ := H.norm_dims t hn
  have ent := Q.norm_entry hn
  obtain ⟨v,nt,a,b,load⟩ := load H hl h hn hi hx hu rfl ent.resume
  obtain ⟨count,inc,bar⟩ := arrive H hl hn hu rfl load.resume
  obtain ⟨k,rs,V,recv,path,res,limit⟩ := receive Q hn hu rfl bar.resume (hx.trans_le hi)
  obtain ⟨f,g,P,rows,pre⟩ := before H hl h hn hi hx hu rfl recv.resume
  obtain ⟨W,sh,sh',sync,vec,input,pass,pass',su,su',shared,sum⟩ := reduce H hn rfl pre.resume
  obtain ⟨w,R,data,early,middle,weight,out⟩ := after H hl h hn hi hx hu rfl rows input pass pass' sum.resume
  obtain ⟨u,tail⟩ := finish H hl h lo hi hx hu out.resume
  have front := (((((ent.join load).join bar).join recv).join pre).join sum).join out
  refine ⟨v,nt,a,b,count,inc,k,rs,V,f,g,P,W,sh,sh',sync,vec,w,R,u,
    path,res,limit,rows,input,su,su',shared,data,early,middle,weight,?_,tail⟩
  simp only [List.append_assoc] at front ⊢
  exact front

end Lachesis.AllReduce.Norm
#print axioms Lachesis.AllReduce.Norm.trace
