import Kernels.MoeDispatch.Prepare.Plan
import Kernels.MoeDispatch.Send.Layout

/-! # Prepare through the phase update -/

namespace Lachesis.Dispatch
open Front Lachesis.Flow

theorem test_nonzero {x : Nat} (hx : x < 2^31) :
    AluOp.apply (.setp .ne 32 true) [x,0] = ind (x ≠ 0) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,positive32 hx,positive32 (v := 0) (by decide),ind]

theorem control_room (c : Nat) : 256 ≤ At.size c :=
  le_trans (At.control_le c) (le_trans (Nat.le_add_right _ _) (At.ranks_size c))

namespace Prepare
variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i r u : Nat}

def regs (C : Calls) (r u : Nat) : Regs :=
  let b := C.buffer r r
  [(3,b+At.sent 0),(4,b+At.received 0 0),(5,b+At.done),(6,8),(8,b),(12,u)]

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem head (H : History S C) (hk : t.1.val/8%6 = 0) (hr : t.1.val%8 = r) (hu : u < 8)
    (p : T.Walk i i 0 0 (initial [0,8,u]) []) :
    ∃ first prev, T.Walk i (joinAt i u) Site.prepareBarrier 0 (regs C r u)
      (beginGrid (S := S) t.1 i first ++ update t.1.val r i u prev) := by
  have h := H.prepare_text t hk
  have call := H.contract.call t.1
  rw [hk,hr] at call
  have hd : S.launches[t.1].d = prepareText.program := by rw [call]; rfl
  let b := C.buffer r r
  have p := p.loadScalar (idx := 0) (x := 3) (n := 8) (v := b+At.sent 0) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 1) (x := 4) (n := 8) (v := b+At.received 0 0) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 2) (x := 5) (n := 8) (v := b+At.done) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 3) (x := 6) (n := 4) (v := 8) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 4) (x := 7) (n := 8) (v := b) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  have p := p.one (out := ⟨[[.asyncWait .grid]],[]⟩) h (pc := Site.prepareGrid) rfl rfl (fun _ _ => rfl)
  obtain ⟨first,p⟩ := p.launchDependents h rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [8]) (w := 8) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,8,u]) (w := u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)]; omega)
  have p := p.alu (ns := [u,0]) (w := ind (u ≠ 0)) h rfl rfl rfl rfl rfl (test_nonzero (by omega))
  have p := p.branch (w := ind (u ≠ 0)) h rfl rfl rfl
  by_cases yes : u = 0
  · rw [ite_eq_left (ind_zero (not_not.mpr yes))] at p
    have g := H.buffers_at t.1 (show r < 8 by omega)
    rw [hr] at g
    have hb : b + At.size C.capacity < 2^64 := g.bound
    have al : 128 ∣ b := H.contract.valid.buffer_aligned (by omega) _
    have room := control_room C.capacity
    have p := p.alu (ns := [b+At.done]) (w := b+At.done) h rfl rfl rfl rfl rfl rfl
    obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
      (show some (ofInt 64 (↑b + 0)) = some (b+0) from congrArg some (ofInt_add (by omega) (by omega)))
      (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := 0) (by decide)
        (by change (b+0) % (4*1) = 0; omega) (by omega))
    let prev : VectorRead := ⟨a,c⟩
    have p := p.alu (ns := [prev.get 0,1]) (w := (prev.get 0+1)%2^32) h rfl rfl rfl rfl rfl rfl
    have p := p.put (xs := [(prev.get 0+1)%2^32]) h rfl rfl
      (show some (ofInt 64 (↑b + 0)) = some (b+0) from congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := 0) (by decide)
        (by change (b+0) % (4*1) = 0; omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.put (xs := [0]) h rfl rfl
      (show some (ofInt 64 (↑(b+At.done) + 0)) = some (b+At.done) from
        congrArg some (ofInt_add (by omega) (by unfold At.done; omega)))
      rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := At.done) (by decide)
        (by change (b+4) % (4*1) = 0; omega) (by unfold At.done; omega))
    refine ⟨first,prev,?_⟩
    rw [joinAt,update,ite_eq_left yes,ite_eq_left yes]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr yes)] at p
    refine ⟨first,⟨.all,.all⟩,?_⟩
    rw [joinAt,update,ite_eq_right yes,ite_eq_right yes]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Prepare
end Lachesis.Dispatch
