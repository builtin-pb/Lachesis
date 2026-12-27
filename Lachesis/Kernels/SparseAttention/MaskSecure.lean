import Kernels.SparseAttention.MaskCausal
import Kernels.SparseAttention.SharedPSecure

/-! # Every access to the three mask words, including stalled executions -/
namespace Lachesis.SparseAttention.MaskRole
open Front Memory Progress Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j p n m o z b c : Nat} {A B : Access Loc Empty .thread} {y w : Job}
    {x e : H.E} {a : MbOp} {u v : Cursor}

theorem payload (hz : Bank.Mask z) (ni : ¬H.X.IsInit e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (sm c z)) : Payload H c e := by
  rcases mem with rd|wr
  · obtain ⟨t,i,fp,v,_,cta,ev⟩ := Bank.slotReader (.inr hz) rd hit
    exact ⟨.read ev,by rw [originCta,ev]; exact (H.graph.own_cta ev).trans cta,
      fun _ => by rw [wv,ev,acc?,ev];rfl,
      fun _ _ => by rw [wv,ev,acc?,ev];rfl⟩
  obtain ⟨t,i,n,_,ev,_,_,cta⟩ := H.maskWriter hz wr hit ni
  exact .write cta ev

theorem secure {done : Prop} (O : Memory.Order H)
    (exe : (k.prog d).Executes H.runs H.X) (hz : Bank.Mask z) :
    Secure H (sm c z) done := by
  refine sharedSecure ?_ (payload hz)
  rintro ⟨x,y,wr,mem,nx,ny,hx,hy,_,_,fwd,back,diff⟩
  obtain ⟨s,i,n,hr,left,sw,sl,sc⟩ := H.maskWriter hz wr hx nx
  rcases mem with read|write
  · obtain ⟨t,j,fp,V,tw,tc,right⟩ := Bank.slotReader (.inr hz) read hy
    exact (causal O exe (Fin.ext (sc.trans tc.symm)) sw (by omega) tw hz left right hx hy).elim fwd back
  obtain ⟨t,j,m,_,right,tw,tl,tc⟩ := H.maskWriter hz write hy ny
  have same : s = t := by
    refine Prod.ext (Fin.ext (sc.trans tc.symm)) (Fin.ext ?_)
    unfold ln at sl tl
    unfold wp at sw tw
    omega
  subst t
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact fwd (H.ok.po_acc_cause (H.po left right (.inl lt)) left right
      (by rw [proxy,left]) (by rw [proxy,right]))
  · obtain rfl := CLC.one_own left right hr ⟨_,rfl⟩
    exact diff ⟨⟨wr,by simp [Reads,acc?,left,Op.reads]⟩,⟨wr,by simp [Reads,acc?,left,Op.reads]⟩,
      rfl,rfl,by rw [wv,left,acc?,left]; rfl⟩
  exact back (H.ok.po_acc_cause (H.po right left (.inl lt)) right left
    (by rw [proxy,right]) (by rw [proxy,left]))

end Lachesis.SparseAttention.MaskRole
#print axioms Lachesis.SparseAttention.MaskRole.secure
