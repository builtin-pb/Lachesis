import Kernels.MoeDispatch.Stage.Copy

/-! # Stage, from admission through exit -/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {j x u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem active (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256)
    (p : T.Walk (j+13) (j+13) 42 0 (ready C (t.1.val/48) (t.1.val%8) x u) []) :
    ∃ vs, T.Walk (j+13) (if u < 128 then j+76 else j+81) 301 0 []
      (copies t.1.val (t.1.val%8) C.capacity j x u vs) := by
  have q := select H hk staged hx hu p
  by_cases low : u < 128
  · rw [ite_eq_left low] at q ⊢
    obtain ⟨vs,last⟩ := lower H hk staged hx hu low q.resume
    exact ⟨vs,q.join last⟩
  · rw [ite_eq_right low] at q ⊢
    obtain ⟨vs,last⟩ := upper H hk staged hx hu low q.resume
    exact ⟨vs,q.join last⟩

theorem trace (P : H.Prefix t (fun _ => True)) (hk : t.1.val/8%6 = 4) :
    Nonempty (Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val
      (C.direct (t.1.val/48) (t.1.val%8))) := by
  obtain ⟨hx,hu⟩ := H.stage_dims t hk
  have h := H.stage_text t hk
  have ent := P.beginAt (H.stage_regs t hk)
  obtain ⟨first,phase,p⟩ := head H hk hx hu ent.resume
  cases staged : C.direct (t.1.val/48) (t.1.val%8) with
  | true =>
    simp only [staged,ite_true] at p
    have run := (ent.join p).exit h rfl rfl
    refine ⟨first,phase,⟨.all,.all⟩,fun _ => ⟨.all,.all⟩,?_⟩
    simp only [actions,last,ite_true,List.append_nil,List.append_assoc] at run ⊢
    exact run
  | false =>
    simp only [staged,Bool.false_eq_true,ite_false] at p hx
    have hm := (H.contract.valid.step _ (H.contract.bound t.1)).1
    have live : t.2.1.val < 8*C.slots (t.1.val/48) := by omega
    obtain ⟨cnt,q⟩ := count H hk staged live p.resume
    by_cases present : used t.2.1.val (C.slots (t.1.val/48)) cnt
    · rw [ite_eq_left present] at q
      obtain ⟨vs,r⟩ := active H hk staged live hu q.resume
      have run := (((ent.join p).join q).join r).exit h rfl rfl
      refine ⟨first,phase,cnt,vs,?_⟩
      simp only [actions,last,Bool.false_eq_true,ite_false,ite_eq_left present,List.append_assoc] at run ⊢
      exact run
    · rw [ite_eq_right present] at q
      have run := ((ent.join p).join q).exit h rfl rfl
      refine ⟨first,phase,cnt,fun _ => ⟨.all,.all⟩,?_⟩
      simp only [actions,last,Bool.false_eq_true,ite_false,ite_eq_right present,List.append_nil,List.append_assoc] at run ⊢
      exact run

end Lachesis.Dispatch.Stage
#print axioms Lachesis.Dispatch.Stage.trace
