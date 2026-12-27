import Kernels.MoeDispatch.Stage.Head

/-! # The copy width partitions the block

The stride is 256 vectors. Exactly the first 128 lanes can fit a fourth
one within the row. Their path is unrolled, the others take a loop.
-/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow
variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {j x u : Nat}

def src (C : Calls) (call r x : Nat) := C.tensor call r 5+x*rowBytes
def dst (C : Calls) (r x : Nat) := C.buffer r r+At.contributions C.capacity+x*rowBytes

def selected (C : Calls) (call r x u : Nat) : Regs :=
  [(22,u),(44,src C call r x),(52,dst C r x),(53,rowBytes),(56,256),
   (57,4096),(58,16*u),(67,if u < 128 then 3 else 2)]

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

private theorem maximum {y : Nat} (h : y < rowBytes) :
    AluOp.apply (.max 32 false) [rowBytes,y] = rowBytes := by
  change (if decide (((rowBytes % 2^32 : Nat) : Int) < ((y % 2^32 : Nat) : Int)) = true then
    y % 2^32 else rowBytes % 2^32) = _
  simp only [decide_eq_true_eq,Int.ofNat_lt]
  unfold rowBytes at *
  split <;> omega

theorem select (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256)
    (p : T.Walk (j+13) (j+13) 42 0 (ready C (t.1.val/48) (t.1.val%8) x u) []) :
    T.Walk (j+13) (j+47) (if u < 128 then 90 else 76) 0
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
  have p := p.alu (ns := [7168,1]) (w := rowBytes) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [7168,7]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256,4]) (w := 4096) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u,4]) (w := 16*u) h rfl rfl rfl rfl rfl (by rw [a_shl (P := 16) rfl]; omega)
  have p := p.alu (ns := [16*u,rowBytes]) (w := 0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,row,positive32 (by decide),positive32 (by omega)]; exact ind_zero (by omega))
  have p := p.branch (w := 0) h rfl rfl rfl
  let y := 16*u+4096
  have hy : y < rowBytes := by rw [row]; unfold y; omega
  have p := p.alu (ns := [16*u,4096]) (w := y) h rfl rfl rfl rfl rfl (by rw [a_add]; unfold y; omega)
  have p := p.alu (ns := [rowBytes,y]) (w := rowBytes) h rfl rfl rfl rfl rfl (maximum hy)
  have p := p.alu (ns := [y,rowBytes]) (w := 1) h rfl rfl rfl rfl rfl (by rw [a_ltu]; exact ind_one (by omega))
  have p := p.alu (ns := [1,0,1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [y,1]) (w := y+1) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  let rem := rowBytes-(y+1)
  have p := p.alu (ns := [rowBytes,y+1]) (w := rem) h rfl rfl rfl rfl rfl (a_sub_nat hy (by decide))
  have p := p.alu (ns := [rem,4096]) (w := rem/4096) h rfl rfl rfl rfl (div_ok (by decide))
    (a_div_nat (by unfold rem; omega) (by decide))
  let runs := if u < 128 then 3 else 2
  have p := p.alu (ns := [rem/4096,1]) (w := runs) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold runs rem y; split <;> omega)
  have p := p.alu (ns := [runs,3]) (w := runs) h rfl rfl rfl rfl rfl
    (by unfold runs; split <;> rfl)
  have p := p.alu (ns := [runs,3]) (w := ind (u < 128)) h rfl rfl rfl rfl rfl
    (by unfold runs; split <;> rename_i h'
        · rw [ind_one h']; rfl
        · rw [ind_zero h']; rfl)
  have p := p.branch (w := ind (u < 128)) h rfl rfl rfl
  simp only [ind_eq,ite_not] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Stage
