import Kernels.MoeDispatch.Prepare.Head

/-! # Each prepare thread clears one sent word and one word of the next bank -/

namespace Lachesis.Dispatch.Prepare
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {j r u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem tail (H : History S C) (hk : t.1.val/8%6 = 0) (hr : t.1.val%8 = r) (hu : u < 8)
    (p : T.Walk j j Site.prepareBarrier 0 (regs C r u) []) :
    ∃ meeting phase, T.Walk j (j+20) (S.prog.env t).code.length 1 []
      ([(j,barrier (S := S) t 0 Site.prepareBarrier meeting)] ++ clear t.1.val r j u phase ++
       [(j+19,⟨[[.exit]],[]⟩)]) := by
  have h := H.prepare_text t hk
  have g := H.buffers_at t.1 (show r < 8 by omega)
  rw [hr] at g
  let b := C.buffer r r
  have hb : b + At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned (by omega) _
  have room := control_room C.capacity
  obtain ⟨meeting,p⟩ := p.barSync h rfl rfl (by intro _ _ _ _ _ _; trivial)
  have p := p.alu (ns := [u,8]) (w := 0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,positive32 (by decide),positive32 (by omega)]; exact ind_zero (by omega))
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [b+At.sent 0]) (w := b+At.sent 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u,4]) (w := u*4) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by decide))
  have p := p.alu (ns := [b+At.sent 0,u*4]) (w := b+At.sent u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold At.sent; omega)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.put (xs := [0]) h rfl rfl
    (show some (ofInt 64 (↑(b+At.sent u) + 0)) = some (b+At.sent u) from
      congrArg some (ofInt_add (by omega) (by unfold At.sent; omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := At.sent u) (by decide)
      (by change (b+At.sent u) % (4*1) = 0; unfold At.sent; omega)
      (by unfold At.sent; omega))
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑b + 0)) = some (b+0) from congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := 0) (by decide)
      (by change (b+0) % (4*1) = 0; omega) (by omega))
  let phase : VectorRead := ⟨a,c⟩
  let v := phase.get 0
  let z := (v+4294967295)%2^32
  let w := 1-bank v
  have hw : w < 2 := by dsimp [w]; omega
  have p := p.alu (ns := [v,4294967295]) (w := z) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [z,1]) (w := z/2) h rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P := 2) rfl, Nat.mod_eq_of_lt (by unfold z; omega : z < 2^32)])
  have p := p.alu (ns := [z/2]) (w := 2^32-1-(z/2)%2^32) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [2^32-1-(z/2)%2^32,1]) (w := w) h rfl rfl rfl rfl rfl (bank_clear v)
  have p := p.alu (ns := [w,8,u]) (w := w*8+u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [b+At.received 0 0]) (w := b+At.received 0 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [w*8+u,4]) (w := (w*8+u)*4) h rfl rfl rfl rfl rfl
    (a_wide (by omega) (by decide))
  have p := p.alu (ns := [b+At.received 0 0,(w*8+u)*4]) (w := b+At.received w u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold At.received; omega)
  have p := p.alu (ns := [2^32-1]) (w := 2^32-1) h rfl rfl rfl rfl rfl rfl
  have p := p.put (xs := [2^32-1]) h rfl rfl
    (show some (ofInt 64 (↑(b+At.received w u) + 0)) = some (b+At.received w u) from
      congrArg some (ofInt_add (by omega) (by unfold At.received; omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := At.received w u) (by decide)
      (by change (b+At.received w u) % (4*1) = 0; unfold At.received; omega)
      (by unfold At.received; omega))
  exact ⟨meeting,phase,p.exit h rfl rfl⟩

theorem trace (P : H.Prefix t (fun _ => True)) (hk : t.1.val/8%6 = 0) :
    Nonempty (Plan P (t.1.val%8) t.2.2.val) := by
  obtain ⟨hx,hu⟩ := H.prepare_dims t hk
  have hs := H.prepare_regs t hk
  rw [show t.2.1.val = 0 by omega] at hs
  have ent := P.beginAt hs
  obtain ⟨first,prev,before⟩ := head H hk rfl hu ent.resume
  obtain ⟨meeting,phase,after⟩ := tail H hk rfl hu before.resume
  refine ⟨first,prev,phase,meeting,?_⟩
  have run := (ent.join before).join after
  simp only [actions,List.append_assoc] at run ⊢
  exact run

end Lachesis.Dispatch.Prepare
#print axioms Lachesis.Dispatch.Prepare.trace
