import Kernels.MoeDispatch.Stage.Head

/-! # The fixed shape selects four vectors for each of 224 lanes -/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow
variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i x u : Nat}

def src (C : Calls) (call r x : Nat) := C.tensor call r 5+x*rowBytes
def dst (C : Calls) (r x : Nat) := C.buffer r r+At.contributions C.capacity+x*rowBytes

def selected (C : Calls) (call r x u : Nat) : Regs :=
  [(2,u),(13,8*C.slots call),(41,src C call r x),(49,dst C r x),(54,u)]

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem select (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256)
    (p : T.Walk (i+36) (i+36) 36 0 (ready C (t.1.val/48) (t.1.val%8) x u) []) :
    T.Walk (i+36) (i+58) (if u < 224 then 58 else Site.stageBarrier) 0
      (selected C (t.1.val/48) (t.1.val%8) x u) [] := by
  let r := t.1.val%8
  let n := t.1.val/48
  let m := C.slots n
  let b := C.buffer r r
  let a := C.tensor n r 5
  let z := b + At.contributions C.capacity
  have h := H.stage_text t hk
  have hm : m ≤ C.capacity := (H.contract.valid.step _ (H.contract.bound t.1)).2.1
  have hc := H.contract.valid.room
  have small : x < 2^31 := by unfold m n at hm; omega
  have nrow : x < 8*m := hx
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have g := H.buffers_at t.1 hr
  have s := H.tensor_at t.1 (p := 5) (i := 0) (by rw [hk]; simp [Calls.tensors,staged])
  have hb : b + (At.contributions C.capacity+8*C.capacity*rowBytes) < 2^64 := g.bound
  have hs : a + 8*m*rowBytes < 2^64 := s.bound
  have row : rowBytes = 14336 := rfl
  have ds : src C n r x < 2^64 :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right rowBytes nrow.le) a) hs
  have dd : dst C r x < 2^64 := by
    change b+At.contributions C.capacity+x*rowBytes < _
    rw [Nat.add_assoc]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right rowBytes (show x ≤ 8*C.capacity by omega)) _) _) hb
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  let localRank := AluOp.apply (.setp .eq 32 true) [x/m,r]
  have p := p.alu (ns := [x/m,r]) (w := localRank) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x,rowBytes]) (w := x*rowBytes) h rfl rfl rfl rfl rfl (wideSigned small (by decide))
  have p := p.alu (ns := [x,rowBytes]) (w := x*rowBytes) h rfl rfl rfl rfl rfl (wideSigned small (by decide))
  have p := p.alu (ns := [a]) (w := a) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [a,x*rowBytes]) (w := src C n r x) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt ds)
  have p := p.alu (ns := [7168,x]) (w := 7168*x) h rfl rfl rfl rfl rfl (wideSigned (by decide) small)
  have p := p.alu (ns := [7168*x,1]) (w := x*rowBytes) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 2) rfl,row]; omega)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,x*rowBytes]) (w := x*rowBytes) h rfl rfl rfl rfl rfl (by rw [a_add,row]; omega)
  have p := p.alu (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [z,x*rowBytes]) (w := dst C r x) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt dd)
  let tmp := AluOp.apply .selp [x*rowBytes,dst C r x,localRank]
  have p := p.alu (ns := [x*rowBytes,dst C r x,localRank]) (w := tmp) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tmp,dst C r x,0]) (w := dst C r x) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256,256]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [7168,7168]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u,223]) (w := ind (¬u < 224)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu]; unfold ind; split <;> split <;> omega)
  have p := p.branch (w := ind (¬u < 224)) h rfl rfl rfl
  simp only [ind_eq,not_not] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Stage
