import Kernels.AllReduce.Norm.Warp

/-! # The three barrier lines

Barrier 1 has a dynamic count and two entry sites. Barrier 0 has count zero, denoting the whole block. The same meeting argument applies to all three sites. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {i j pc m : Nat} {b : Regs} {rs : Actions}

def part (m : Nat) : Fin 16 := if m=0 then 1 else 0

def atBar (t : S.Thread) (m : Nat) (u : Told) : List (List (Ev Location)) :=
  barEvs ((S.prog.env t).bar (part m)) ((if m=0 then 896 else 0),none) 0 896 1
    (m != 0 || t.2.2.val < 32) (u.own 2) (u.own 3)

set_option maxRecDepth 8000
set_option maxHeartbeats 1300000

theorem arriving {op : Instr Reg} (H : History S C) (hn : 8 ≤ t.1.val%16)
    (p : T.Walk i j pc m b rs)
    (hp : Nat.blt pc Site.normEnd = true) (hc : normText.line pc = (none,op))
    (pos : pc = Meet.site (t.2.2.val/32) m) (hm : op.mask = some (.imm full))
    (acts : ∀ u c, Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op (part m).val false u c (atBar (S := S) t m u)
        (some (T.state j)) (ArgOk (part m).val u.ins)) :
    ∃ v, T.Walk i (j+1) (pc+1) (m+1) b (rs ++ [(j,barrier (S := S) t m v)]) := by
  have h := H.norm_text t hn
  let v := offer (T.state j) (part m).val
  have pc' := p.here.pc.trans pos
  have ready : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (barrier (S := S) t m v, {T.state j with meets := (T.state j).meets + 1}.adv) := by
    rw [acts,meetStep_some (by rw [hm]; rfl) (names_full hm)
      (by rw [meet_offer,arg_offer]; rfl),maskAt_full hm,sync H hn p.here.mt pc']
    rfl
  obtain ⟨u,c,hstep,good⟩ := picked T (p.here.fetch h hp hc) ready
    (follows t m _ v (atBar (S := S) t m v))
  rw [acts] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [maskAt_full hm,sync H hn p.here.mt pc'] at eq
    refine ⟨u,p.path.act (p.live h hp) eq,?_⟩
    rw [hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,p.here.kn,trivial⟩
  · exact (good.2 _ _ _ eq).elim

theorem count_bar (H : History S C) (hn : 8 ≤ t.1.val%16)
    (p : T.Walk i j (if t.2.2.val < 32 then Site.countSync else Site.countArrive) 0 b rs)
    (hc : b.lookup 53 = some 896) :
    ∃ v, T.Walk i (j+1) (if t.2.2.val < 32 then 49 else 55) 1 b
      (rs ++ [(j,barrier (S := S) t 0 v)]) := by
  have h := H.norm_text t hn
  have val := p.here.kn.opd h (show opd 0 b (.reg 53) = some 896 from hc)
  have id : (T.state j).barId (S.prog.env t) (.imm 1) = some 1 := rfl
  by_cases hw : t.2.2.val < 32
  · rw [ite_eq_left hw] at p ⊢
    apply arriving H hn p rfl rfl (by simp [Meet.site,show t.2.2.val / 32 = 0 by omega]) rfl
    intro u c
    rw [Instr.step,id]
    simp only [Option.bind_eq_bind,Option.bind_some,val,atBar,part,weight_one H hn,hw,
      decide_true]
    rfl
  · rw [ite_eq_right hw] at p ⊢
    apply arriving H hn p rfl rfl (by simp [Meet.site,show t.2.2.val / 32 ≠ 0 by omega]) rfl
    intro u c
    rw [Instr.step,id]
    simp only [Option.bind_eq_bind,Option.bind_some,val,atBar,part,weight_one H hn,hw,
      decide_false]
    rfl

theorem partials_bar (H : History S C) (hn : 8 ≤ t.1.val%16)
    (p : T.Walk i j Site.warpSums 6 b rs) :
    ∃ v, T.Walk i (j+1) 288 7 b (rs ++ [(j,barrier (S := S) t 6 v)]) := by
  apply arriving H hn p rfl rfl rfl rfl
  intro u c
  have id : (T.state j).barId (S.prog.env t) (.imm 0) = some 0 := rfl
  have cnt : (S.prog.env t).barCount 0 true = some 896 := by simp [Env.barCount,cta H hn]
  simp only [Instr.step,id,Option.bind_eq_bind,Option.bind_some,TState.val,Nat.zero_mod,
    show (BarForm.sync (R := Reg) != .arrive) = true by rfl,cnt,weight_one H hn]
  rfl

end Lachesis.AllReduce.Norm
