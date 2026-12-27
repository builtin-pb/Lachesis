import Kernels.SparseAttention.MaskRoleBits

/-! # Forming the byte in register 3108

Each 64-bit register holds two consecutive slots. Process the pairs
in reverse register order, starting with the most significant half. -/

namespace Lachesis.SparseAttention
open Front Flow

namespace MaskRole

/-- Live across a scheduler reply. `a` counts tiles across rows. -/
def saved (k : KLaunch) (l a : Nat) : Regs :=
  [(3014,a), (3012,8*l), (3011,pool k), (3010,2048), (3009,Arr.ids.addr k),
    (3008,field k 24 4), (3007,Arr.len.addr k), (9,l)]

def row (k : KLaunch) (l p a r : Nat) : Regs :=
  (3013,p%2)::(3006,r)::saved k l a

def tile (k : KLaunch) (l p a r i : Nat) : Regs :=
  [(3027,i), (3026,2048*r+8*l), (3024,tiles k r), (3016,count k r), (3013,p%2)] ++ saved k l a

end MaskRole

namespace Walk
open MaskRole
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem assembleMask {k : KLaunch} {d : KDecoded} {t : Thread k}
    {n m p a r i : Nat} {q : Tree}
    (h : Setup k d) (hr : r < rows k) (hl : ln t < 8) (hi : i < tiles k r)
    (cont : Walk (env k d t) n 2927 m
      ((3108,packed (fun j => selected k r (64*i + 8*ln t + j)))::tile k (ln t) p a r i) q) :
    Walk (env k d t) (n+67) 2860 m
      (put ((3029,64*i)::(3028,8*ln t)::tile k (ln t) p a r i) [3034,3035,3036,3037]
        (fun j => slot k r (64*i+8*ln t + 2*j) + 2^32 * slot k r (64*i+8*ln t + 2*j+1))) q := by
  have T := h.ofText t
  let b := 64*i + 8*ln t
  have ht := h.tiles_le hr
  have hb : b+7 < 2048 := by unfold b; omega
  have idx : AluOp.apply (.add 32) [64*i,8*ln t] = b :=
    (a_add ..).trans (Nat.mod_eq_of_lt (by omega))
  have add (j : Nat) (hj : j < 8) : AluOp.apply (.add 32) [b,j] = b+j :=
    (a_add ..).trans (Nat.mod_eq_of_lt (by omega))
  have mark (j n : Nat) (hj : j < 8) := choose h hr (i := b+j) (by omega) n
  refine unpackPair h (r := r) (i := b+6) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl idx ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 7 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 7 65408 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 6 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 6 64 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine unpackPair h (r := r) (i := b+4) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 5 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 5 32 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 4 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 4 16 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine unpackPair h (r := r) (i := b+2) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 3 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 3 8 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 2 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 2 4 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine unpackPair h (r := r) (i := b) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add 1 (by decide)) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mark 1 2 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (MaskRole.low h hr (i := b) (by omega)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.assembleMask
