import Proofs.Snapshot.Fp8Gemm.CLC.Audience
import Proofs.Snapshot.Fp8Gemm.CLC.Prior
import Proofs.Snapshot.Shared.Protocol.Async

/-! # Observations in the issuing CTA are ordered after all earlier requests -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x : Actor} {n i j : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {s : Fin 2} {z : Member}
local notation "S" => fun l => place h u (manager l)

theorem preceding {prior : Nat}
    (p : reading v u x (turn s n) e)
    (old : G.ev f = .own (S 0) (S 0,begin v u 0 j+26) 0 (.issue (.tryCancel prior)))
    (same : G.ctaOf e = G.ctaOf f) (lt : j < turn s n) :
    G.BasePath f e := by
  classical
  obtain ⟨q,ask,po⟩ := awoke v u p
  obtain ⟨lo,all⟩ := (matched v u).acquired (request v u ask)
  obtain ⟨z,hz,path⟩ := all n lo .completion (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨d,msg⟩ := packet_of_notify v u (r := x.1.1) (s := s) (n := n) hz.2
  obtain ⟨i,raw,b,_,_,issue,put,done⟩ := msg.issued
  obtain ⟨_,read⟩ := woke v u ask
  obtain ⟨_,_,event⟩ := load_event v u p
  have held := v.index.heldUnit (v.run _) msg.bytes.2
  have live := v.index.record (e := d) (t := S 0) (i := begin v u 0 (turn s n)+26)
    (by rw [msg.bytes.2]; rfl)
  obtain ⟨a,_,ha⟩ := v.index.fence held live
    (j := begin v u 0 (turn s n)+23) (by omega) (((v.schedule u 0).1.sends msg.bytes.1).release rfl)
  have before : begin v u 0 j + 26 < begin v u 0 (turn s n) + 23 := by
    have step := (pos_inc (v.entry (S 0)) (0 : Fin 32)).monotone (show j+1 ≤ turn s n from lt)
    rw [pos_succ] at step
    unfold begin
    unfold span at step
    split at step <;> omega
  have ordinary : G.CausalPo f a :=
    .of (v.index.part.events.order old ha (.inl before)) (.inl (by rw [Exec.tcgen05,Exec.tcgen05,old,ha]; rfl)) (by simp [Exec.allocator,Exec.acc?,old])
  refine ordinary.base.trans ((path.fenced ha issue (by simp) done read
    (v.index.part.events.order ha issue (.inl (by omega))) ?_ ?_).trans po.base)
  · rw [v.cta_own read]
    exact v.cta_unit (n := 7) (r := ℓ.clusters.cta u x.1.1) (off := 208+8*s.val) issue done
  rw [v.cta_own event,v.cta_own old] at same
  rw [v.cta_own ha,v.cta_own read]
  exact same.symm

theorem turn_read {p : Loc} (put : deposits v u r i e)
    (rf : G.rf e p f) (th : G.IsThread f) :
    ∃ x, reading v u x i f := by
  obtain ⟨_,_,_,_,out⟩ := data_event v u put
  obtain ⟨_,rd,here,hit⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have inData : p ∈ dataBytes ℓ u r i := by rw [Exec.In,Exec.fp,out] at here; exact here
  obtain ⟨x,j,_,read⟩ := reader v u rd th inData hit
  rw [← turn_index j] at read
  obtain ⟨d,hd,src⟩ := source v u read
  obtain rfl := v.admitted.wf.rf_unique _ _ _ _ rf (src _ hit)
  have eq := (Name.unit.inj (put.2.symm.trans hd.2)).2.1
  have h : i = turn (cell j) (j/2) := (pos_inc _ _).injective (Nat.add_right_cancel eq)
  exact ⟨x,h.symm ▸ read⟩

end Lachesis.Gemm.CLC
