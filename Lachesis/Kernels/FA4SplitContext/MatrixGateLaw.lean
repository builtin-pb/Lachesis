import Kernels.FA4SplitContext.MatrixGateWord
import Kernels.FA4SplitContext.MatrixRecorded
import Kernels.FA4SplitContext.CombineForecast

/-! # The named-barrier protocol has 416 distinct seats
A contribution to the second barrier can appear only after this lane's
acquiring wait at the first. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Prepare Exec Exec.Ring2
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {x i m : Nat} {w : H.E} {v : Val}

theorem rules (F : Frame H) : (phases H).Rules H.X where
  finite := H.graph.finite_noninitial
  valid _ _ := by change 0<416; decide
  next _ _ := rfl
  word _ h := (recordings F).word h
  bounds h := by
    obtain ⟨_,_,_,site,rfl,_⟩ := h
    exact site.group
  unique h h' := by
    obtain ⟨t,i,v,atT,seat,ev⟩ := h
    obtain ⟨u,j,z,atU,seat',ev'⟩ := h'
    have eq : t=u := Combine.same_thread (atT.launch.trans atU.launch.symm)
      (atT.cta.trans atU.cta.symm) (seat.symm.trans seat')
    subst u
    obtain rfl := atT.once atU
    exact atT.same ev ev'
  seat h h' := by
    obtain ⟨_,_,_,atT,seat,ev⟩ := h
    obtain ⟨_,_,_,atU,seat',ev'⟩ := h'
    cases ev.symm.trans ev'
    exact ⟨atT.slot atU,seat.trans seat'.symm⟩
  update h := by
    obtain ⟨_,_,v,_,_,ev⟩ := h
    exact ⟨.thread,.release,.cta,none,v,by rw [acc?,ev]; rfl,trivial⟩
  test {x n b} h := by
    obtain ⟨t,m,i,w,v,z,atT,rfl,ev,ev'⟩ := h
    refine .inr ⟨rfl,m,t.2.2.val,w,rfl,⟨t,i,v,atT,rfl,ev⟩,?_,?_⟩
    · exact H.ok.base_cause (CausalPo.ordinary (H.po ev ev' (.inr ⟨rfl,by decide⟩))
        (by rw [tcgen05,ev]; rfl) (by rw [tcgen05,ev']; rfl)).base
        (by rw [proxy,ev]; rfl) (by rw [proxy,ev']; rfl)
        (by rw [address,ev,address,ev']; rfl)
    exact ⟨t,(t,i),3,[loc x],.acquire,.cta,z,by rw [ev',rv,acc?,ev]; rfl⟩
  reuse {x m p w} h _ := by
    obtain ⟨t,i,v,atT,_,ev⟩ := h
    obtain ⟨rfl,j,lt,early⟩ := atT.prior F ev
    obtain ⟨u,z,arr,wait⟩ := early.raw rfl
    obtain ⟨a,ha⟩ := H.earlier ev (.inl lt) arr
    obtain ⟨b,hb⟩ := H.earlier ev (.inl lt) wait
    exact ⟨b,⟨t,0,j,a,u,z,early,rfl,ha,hb⟩,
      .single (.inl (.inl ⟨.inl (by rw [Exec.blocks,acc?,hb]; rfl),H.po hb ev (.inl lt),
        .inl (by rw [acq,acc?,hb]; rfl)⟩))⟩
  floor _ h := by cases h

end Lachesis.FA4SplitContext.Tile.Matrix.Gate

#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.rules
