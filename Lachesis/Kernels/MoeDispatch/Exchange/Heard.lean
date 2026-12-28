import Kernels.MoeDispatch.Exchange.Combine
import Kernels.MoeDispatch.Bar.Path

/-! # Passing the eight acquires to an arbitrary pulling lane -/

namespace Lachesis.Dispatch
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow}
    {r s n x u i k j : Nat} {e : H.E}

/-- The spin is the longest record before the CTA meeting. Even it
has no third stage. The barrier must have one. -/
theorem Combine.Prelude.after_acquire (p : Combine.Prelude P r n x u)
    (hu : u < 8) (cut : i < P.cut) (at_ : H.barAt t i) :
    Combine.acquireAt x u (entry t.1.val+14) < i := by
  have hi : Combine.checkAt x u (entry t.1.val+14) ≤ i := by
    by_contra! lt
    obtain ⟨pc,m,v,eq⟩ := at_
    have recd := Option.some.inj ((P.agree _ cut).symm.trans eq)
    have short : (P.recd i).own[2]? = none := by
      rcases (p.front.path.at_step (Nat.zero_le _) lt).2 with silent|a
      · rw [silent]; rfl
      simp only [Combine.grid,Combine.announce,ite_eq_left (show u < 32 by omega),
        ite_eq_left hu,Combine.phaseRead,Combine.signal,Combine.poll,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
      unfold admission at a
      split_ifs at a <;> simp only [List.mem_cons,List.not_mem_nil,or_false,false_or,Prod.mk.injEq] at a <;>
        repeat' first | apply Or.elim a <;> clear a <;> intro a | (rw [a.2]; rfl)
    rw [recd] at short
    have z : ((Bar.arrival (S.prog.env t) pc m v).own[2]?).isSome = true := rfl
    rw [short] at z
    cases z
  rw [Combine.checkAt,ite_eq_left (by omega)] at hi
  omega

theorem Exchange.Combines.heard (A : Combines H)
    (K : Clock H) (cov : Covered H 1 (Announced H)) (D : Side H 0)
    (hs : s < 8) (hr : r < 8) (idx : t.1.val = launch j 5 r)
    {y} (ev : H.X.ev e = .own t (t,i) k y)
    (lt : 0 < H.barIndex t i) (ordinary : H.X.tcgen05 e = false) :
    Heard (Side.both D (A.side K cov)) (2*j+1) s r e := by
  have n := Combines.threads H t.1 (by unfold launch at idx; omega)
  let v : S.Thread := ⟨t.1,t.2.1,⟨s,by rw [n]; omega⟩⟩
  have sv : v.2.2.val = s := rfl
  obtain ⟨_,Q,_,qa,⟨p⟩⟩ := A (t:=v) hr idx
  obtain ⟨c,arr,_,path⟩ := H.prior_arrival (t:=v) (r:=0) ev rfl rfl lt ordinary
  obtain ⟨m,_,at_,_,_,hc⟩ := H.bar_arrival t arr
  have early := p.after_acquire (show v.2.2.val < 8 from hs) (qa.seen hc) at_
  obtain ⟨g,hg,po⟩ := previous qa hc early (k:=0) (x:=.fence (.thread .acquire .sys))
    (by rw [p.acquire hs]; rfl)
  have before : Combine.pollStart v.2.1.val v.2.2.val (entry v.1.val+14)+8 <
      Combine.acquireAt v.2.1.val v.2.2.val (entry v.1.val+14) := by
    rw [Combine.acquireAt,ite_eq_left (show v.2.2.val < 8 from hs)]
    omega
  obtain ⟨b,hb,bg⟩ := previous qa hg before (k:=1)
    (x:=.acc ⟨heapBytes v.1.val r (At.combine C.capacity v.2.2.val) 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (reply p.f p.c 0) true)) (p.s.own 1)⟩)
    (by rw [p.spin_at hs]; rfl)
  refine ⟨b,g,?_,⟨v,_,_,hg,bg⟩,?_⟩
  · rw [Side.c_poll]
    exact ⟨hs,hr,v,idx,sv,_,hb⟩
  exact (CausalPo.ordinary po (by simp [tcgen05,hg]) (by simp [tcgen05,hc])).base.trans path

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Exchange.Combines.heard
