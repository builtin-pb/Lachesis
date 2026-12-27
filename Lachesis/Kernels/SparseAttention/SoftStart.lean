import Kernels.SparseAttention.Spec
import Kernels.SparseAttention.MmaRegs
import Kernels.SparseAttention.PrologueDefs
import Kernels.SparseAttention.Input
import Kernels.SparseAttention.Alloc

/-! # A softmax warp enters and leaves a row

The first group wait precedes the release of the previous O buffer.
The last one precedes the warp 3 deallocation or the other warps' exit. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Soft

def pAddr (t : Thread k) := adr (4096*(wp t/2) + 512*(wp t%2) + 16*ln t)

def saved (t : Thread k) (i : Nat) : Regs :=
  [(0,t.2),(3,262144),(7,wp t),(82,2097152*wp t),(90,place 896),
    (91,Arr.len.addr k),(100,pAddr t),(101,i)]

def row (t : Thread k) (r p I : Nat) : Regs :=
  (102,p%2)::(85,r)::saved t I

def loop (t : Thread k) (r p i j top total center : Nat) : Regs :=
  (112,tiles k r)::(116,j)::(117,top)::(118,total)::(119,center)::row t r p i

private theorem addresses :
    ∀ w : Fin 4, ∀ l : Fin 32,
      let x := AluOp.apply (.add 32) [w,AluOp.apply (.shr 32 false) [w,31]]
      let a := AluOp.apply (.and 32) [AluOp.apply (.shl 32) [x,11],4294963200]
      let b := AluOp.apply (.and 32) [AluOp.apply (.shl 32) [w,9],512]
      let c := AluOp.apply (.or 32) [AluOp.apply (.shl 32) [l,4],b]
      AluOp.apply (.add 32) [1024, AluOp.apply (.or 32) [a,c]] =
        adr (4096*(w.val/2) + 512*(w.val%2) + 16*l.val) := by decide +kernel

end Soft

namespace Tree

def drain := record none (fun _ => ⟨[[.asyncWait (.groupRead 0)]],[]⟩)

def softExit (t : Thread k) : Tree :=
  drain (if wp t = 3 then dealloc t 2150 exit else exit)

def softCount (t : Thread k) (r p : Nat) (q : Tree) : Tree :=
  param k 72 8 <| length k r <| drain <| arrive t.1 229560 p t.2 0 q

end Tree

namespace Walk
variable {n m r p I : Nat} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem drain (h : Setup k d) {pc : Nat} {b : Regs}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.asyncWait (.groupRead 0)))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.drain q) :=
  record h (after := fun _ _ s => s.adv) hp hc (fun _ _ _ _ => rfl)
    (fun _ _ _ hs => ⟨_,hs.next,cont⟩)

theorem softExit (h : Setup k d) {b : Regs} (hw : b.lookup 7 = some (wp t)) :
    Walk (env k d t) (n+9) 2145 m b (Tree.softExit t) := by
  have T := h.ofText t
  have lim := h.warp t
  refine drain h rfl rfl ?_
  refine Go.alu T rfl rfl (ns := [wp t,3]) (by simp [vals,opd,hw]) rfl rfl (a_ne _ _) ?_
  split
  · refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine dealloc h rfl rfl rfl rfl ?_
    refine Go.jump T rfl rfl ?_
    exact exit h rfl rfl
  · refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    exact exit h rfl rfl

theorem softStart (h : Setup k d) (hw : wp t < 4)
    (cont : Walk (env k d t) n 151 m (Soft.row t t.1 0 0) q) :
    Walk (env k d t) (n+21) 130 m (common t) (Tree.param k 72 8 q) := by
  have T := h.ofText t
  have addr := Soft.addresses ⟨wp t,hw⟩ ⟨ln t,Nat.mod_lt _ (by decide)⟩
  refine Go.alu T rfl rfl rfl rfl rfl (w := 2097152*wp t)
    (by rw [a_shl (P := 2097152) rfl]; omega) ?_
  iterate 8 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine param h (o := 72) rfl rfl rfl (by decide) ?_
  iterate 8 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Soft.pAddr t) addr ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem softCount (h : Setup k d) (hr : r < rows k)
    (cont : Walk (env k d t) n 174 m (Soft.loop t r p I 0 negInf 0 0xf149f2ca) q) :
    Walk (env k d t) (n+21) 151 m (Soft.row t r p I) (Tree.softCount t r p q) := by
  have T := h.ofText t
  have ha := h.area .len
  simp only [Arr.size] at ha
  have hl : Arr.len.addr k + 4*r < 2^64 := by omega
  have nz : AluOp.apply (.setp .eq 64 false) [Arr.len.addr k,0] = 0 := by
    rw [a_eq, Nat.mod_eq_of_lt (by omega : Arr.len.addr k < 2^64)]
    exact ind_zero h.host.lengths
  refine Go.alu T rfl rfl rfl rfl rfl nz ?_
  refine Go.past T rfl rfl rfl rfl ?_
  refine param h (o := 72) rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_offset hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt hl)) ?_
  refine length h hr rfl rfl ?_ ?_
  · change some (ofInt 64 (((Arr.len.addr k + 4*r : Nat) : ℤ) + 0)) = _
    rw [add_zero, ofInt_nat hl]
  refine Go.jump T rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.add63 hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_sign hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_add hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_shr hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_max hr) ?_
  refine drain h rfl rfl ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
  iterate 4 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
