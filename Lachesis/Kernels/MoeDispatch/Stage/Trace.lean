import Kernels.MoeDispatch.Stage.Copy

/-! # Stage, from admission through exit

Count and lane predicates may skip different amounts of code.
On the staged path every case ends at the same barrier and on the
direct path every thread bypasses it. Only thread zero triggers.
-/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i j x u n : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

private theorem to_join (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256) {cnt : VectorRead}
    (p : T.Walk (i+36) (i+36) (if used x (C.slots (t.1.val/48)) cnt then 36 else Site.stageBarrier)
      0 (ready C (t.1.val/48) (t.1.val%8) x u) []) :
    let m := C.slots (t.1.val/48)
    ∃ vs, T.Walk (i+36) (joinAt i x u m cnt) Site.stageBarrier 0 [(2,u)]
      (if used x m cnt ∧ u < 224 then copies t.1.val (t.1.val%8) C.capacity i x u vs else []) := by
  by_cases live : used x (C.slots (t.1.val/48)) cnt
  · simp only [joinAt,live,ite_true,true_and] at p ⊢
    have q := select H hk staged hx hu p
    by_cases active : u < 224
    · simp only [active,ite_true] at q ⊢
      obtain ⟨vs,r⟩ := copy H hk staged hx active q.resume
      exact ⟨vs,q.join r⟩
    simp only [active,ite_false] at q ⊢
    exact ⟨fun _ => ⟨.all,.all⟩,q.keep _ ⟨rfl,trivial⟩⟩
  simp only [joinAt,live,ite_false,false_and] at p ⊢
  exact ⟨fun _ => ⟨.all,.all⟩,p.keep _ ⟨rfl,trivial⟩⟩

private theorem tail (H : History S C) (hk : t.1.val/8%6 = 4) (hu : u < 256)
    (p : T.Walk j j 318 n [(2,u)] []) :
    ∃ first, T.Walk j (last j u+1) (S.prog.env t).code.length n []
      (signal j u first ++ [(last j u,⟨[[.exit]],[]⟩)]) := by
  have h := H.stage_text t hk
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u,0]) (w := ind (u ≠ 0)) h rfl rfl rfl rfl rfl (test_nonzero (by omega))
  have p := p.branch (w := ind (u ≠ 0)) h rfl rfl rfl
  by_cases zero : u = 0
  · rw [ite_eq_left (ind_zero (not_not.mpr zero))] at p
    have p := p.one (out := ⟨[[.fence (.thread .release .gpu)]],[]⟩) h rfl rfl (fun _ _ => rfl)
    obtain ⟨first,p⟩ := p.launchDependents h rfl rfl
    simp only [signal,last,zero,ite_true]
    exact ⟨first,p.exit h rfl rfl⟩
  rw [ite_eq_right (ind_ne.mpr zero)] at p
  simp only [signal,last,zero,ite_false]
  exact ⟨false,p.exit h rfl rfl⟩

theorem trace (P : H.Prefix t (fun _ => True)) (hk : t.1.val/8%6 = 4) :
    Nonempty (Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val
      (C.direct (t.1.val/48) (t.1.val%8))) := by
  obtain ⟨hx,hu⟩ := H.stage_dims t hk
  have h := H.stage_text t hk
  have ent := P.beginAt (H.stage_regs t hk)
  obtain ⟨phase,p⟩ := head H hk hx ent.resume
  cases staged : C.direct (t.1.val/48) (t.1.val%8) with
  | true =>
    simp only [staged,ite_true,regs] at p
    have q := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
    have q := q.branch (w := 1) h rfl rfl rfl
    have q := q.keep [(2,t.2.2.val)] ⟨rfl,trivial⟩
    obtain ⟨first,r⟩ := tail H hk hu q.resume
    have run := (ent.join q).join r
    refine ⟨first,phase,⟨.all,.all⟩,fun _ => ⟨.all,.all⟩,.all,?_⟩
    simp only [actions,tailAt,ite_true,List.append_nil,List.append_assoc] at run ⊢
    exact run
  | false =>
    simp only [staged,Bool.false_eq_true,ite_false] at p hx
    have hm := (H.contract.valid.step _ (H.contract.bound t.1)).1
    have live : t.2.1.val < 8*C.slots (t.1.val/48) := by omega
    obtain ⟨cnt,q⟩ := count H hk staged live p.resume
    obtain ⟨vs,r⟩ := to_join H hk staged live hu (cnt := cnt) q.resume
    obtain ⟨meeting,r⟩ := r.barSync h rfl rfl (by intro _ _ _ _ _ _; trivial)
    obtain ⟨first,s⟩ := tail H hk hu r.resume
    have run := (((ent.join p).join q).join r).join s
    refine ⟨first,phase,cnt,vs,meeting,?_⟩
    simp only [actions,tailAt,Bool.false_eq_true,ite_false,List.append_assoc] at run ⊢
    exact run

end Lachesis.Dispatch.Stage
#print axioms Lachesis.Dispatch.Stage.trace
