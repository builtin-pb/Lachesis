import Kernels.MoeDispatch.Combine.Events
import Kernels.MoeDispatch.Combine.OnlyWriter
import Kernels.MoeDispatch.Combine.Returns
import Proofs.Kit.Step

/-! # Lifting a completed vector to its host row -/

namespace Lachesis.Dispatch.Combine
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {route : Router} {F : Flags H}
    {j r x a w b : Nat}

def Exited (H : History S C) : Prop :=
  ∀ t : S.Thread, t.1.val/8%6 = 5 → ∃ q k e, H.X.ev e = .own t q k .exit

structure Computed (F : Flags H) (d : Rows) (j r x a : Nat) (v : Vector) : Prop where
  sums : v.correct d.count
  read : ∀ k < d.count, ∀ w < 4, ∃ t : S.Thread, ∃ e i,
    t.1.val = launch j 5 r ∧ H.X.ctaOf e = (launch j 5 r,x) ∧
    H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val (d.peer k)
      (row C j r d k + 16*a + w*4) 4,.read .weak .ret ((v.input k).told.own w)⟩) ∧
    Heard F (2*j+1) (d.peer k) r e
  write : ∀ w < 4, ∀ b < 4, let off := x*rowBytes+16*a+w*4+b
    ∃ e, ¬H.X.IsInit e ∧ H.X.ctaOf e = (launch j 5 r,x) ∧
      puts H.X e (localMem j r 6) off (bits (v.out w) (8*b) 8)

private theorem put {t : S.Thread} {e : H.E} {i off v : Nat}
    (hr : r < 8) (idx : t.1.val = launch j 5 r)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val 8 off 4,
      .write .weak (v%2^32)⟩)) (hb : b < 4) :
    puts H.X e (localMem j r 6) (off+b) (bits v (8*b) 8) := by
  have hc : t.1.val/8%6 = 5 := by unfold launch at idx; omega
  have hm := (H.tensor_at t.1 (i:=0) (p:=6) (by rw [hc]; rfl)).memory
  rw [show t.1.val/48 = j by unfold launch at idx; omega,
    show t.1.val%8 = r by unfold launch at idx; omega] at hm
  refine ⟨by simp [Writes,acc?,ev,Op.writes],b,?_,?_⟩
  · rw [H.heap_own ev hm]; exact AllReduce.globalBytes.get hb
  rw [wv,acc?,ev]
  exact congrArg some (bits_mod v 32 (8*b) 8 (by omega))

theorem Replay.computed (R : Replay H route) (ready : H.Ready) (done : Exited H)
    (heard : AfterBar F) (hj : j < C.count) (hr : r < 8) (hx : x < C.rows j r)
    (ha : a < 896) : ∃ v, Computed F (route j r x).compact j r x a v := by
  obtain ⟨t,idx,block,lane⟩ := H.contract.lane hj (s:=5) (by decide) hr (x:=x) (u:=a%256)
    (by change x < max (C.rows j r) 1; omega) (Nat.mod_lt _ (by decide))
  have hc : t.1.val/8%6 = 5 := by unfold launch at idx; omega
  have jt : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = r := by unfold launch at idx; omega
  have at_ : forThread (S:=S) route t = route j r x := by rw [forThread,jt,rt,block]
  have live : active (S:=S) t C := by unfold active; rw [jt,rt]; omega
  have vec : t.2.2.val + 256*(a/256) = a := by omega
  have hz : a/256 < trips t.2.2.val :=
    (cover _ (H.combine_dims t hc).2 _).mpr (vec.symm ▸ ha)
  obtain ⟨q,k,e,ev⟩ := done t hc
  have cut := R.end_of_exit ready hc ev
  have present := (H.exit_last ev).1
  let p := R.path t hc
  have correct := p.correct live _ hz
  have same := congrArg Routes.compact at_
  rw [same] at correct
  refine ⟨_,correct,?_,?_⟩
  · intro k hk w hw
    have bound := (Routes.compact_valid p.valid).bounds
    have at_k : k < (forThread (S:=S) route t).compact.count := by rwa [at_]
    obtain ⟨f,i,hf,past⟩ := p.pulled cut present live hz at_k hw
    rw [vec,same,jt,rt] at hf
    have peer := (bound _ at_k).1
    rw [same] at peer
    exact ⟨t,f,i,idx,by rw [ctaOf_own hf,H.cta_location,idx,block],hf,
      heard peer hr idx hf past (by simp [tcgen05,hf])⟩
  intro w hw b hb
  obtain ⟨f,i,hf⟩ := p.stored cut present live hz hw
  rw [block,vec] at hf
  exact ⟨f,not_init_own hf,by rw [ctaOf_own hf,H.cta_location,idx,block],put hr idx hf hb⟩

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.computed
