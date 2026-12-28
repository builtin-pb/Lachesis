import Kernels.FA4SplitContext.CorrPassed
import Kernels.FA4SplitContext.CorrGather

/-! # Every emitted stripe names two adjacent FP32 pairs of the actual split -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  (B : Block c) (H : History c S p f a)

def out (tid u j v : Nat) := B.rows.offset tid (128*u) (16*j) + 128*v

def bytes (k : KLaunch) (tid u j v d : Nat) :=
  (arrayBytes c k .part (B.out tid u j v + 8*d) 8).map (some 1,·)

def stripe (k : KLaunch) (pc tid u j v : Nat) (z : Packed) :=
  pairOut pc (B.bytes k tid u j v 0) (B.bytes k tid u j v 1) (z j v 0%2^64) (z j v 1%2^64)

theorem out_eq (K : Host c p f a) (tid u j v : Nat) :
    B.out tid u j v = 4*c.vector (c.q B.b + B.row tid u j) B.h (col tid+32*v) B.s := by
  unfold out offset
  rw [B.split_eq,B.head_eq,B.base_eq K]
  unfold Call.vector row
  ring

variable {u tid j v : Nat}

theorem bound (K : Host c p f a) (valid : B.has tid u j) :
    B.rows.offset tid (128*u) (16*j) + 400 ≤ c.bytes .part := by
  apply B.rows.part_fits
  rw [B.base_eq K]
  have := B.room K
  unfold has row at valid
  omega

include H in
theorem address (hu : u<2) (valid : B.has tid u j) (hv : v<4) :
    ofInt 64 ((B.rows.group tid (128*u) (16*j) : Int) + ↑(128*v : Nat)) =
      c.base .part + B.out tid u j v := by
  have size := B.bound H.contract valid
  have left := Corr.below H (x:=.part) (o:=B.rows.offset tid (128*u) (16*j)) (by omega)
  have right := Corr.below H (x:=.part) (o:=B.out tid u j v) (by unfold out; omega)
  rw [B.rows.part_shape tid (128*u) (16*j) (by omega) (B.sign_ok H.contract), Nat.mod_eq_of_lt left,
    ← Int.natCast_add,Nat.add_assoc]
  exact ofInt_nat right

variable (ht : t.1.val = 1)
include H ht

theorem vector_mem (valid : B.has t.2.2.val u j) (hv : v<4) :
    (S.prog.env t).elems (.sp .global) 8 2 (c.base .part + B.out t.2.2.val u j v) =
      some [B.bytes p.ℓ t.2.2.val u j v 0,B.bytes p.ℓ t.2.2.val u j v 1] := by
  let off := B.out t.2.2.val u j v
  have size := B.bound H.contract valid
  have room : off+16 ≤ c.bytes .part := by unfold off out; omega
  have base : 16 ∣ c.base .part := (H.contract.arrays .part).1
  have hal : (c.base .part + off)%16 = 0 := by unfold off out offset col; rw [Nat.mul_assoc 2048 c.queries]; omega
  have all := (H.array_bytes .part t (sp:=.sp .global) (.inr rfl) (by decide) hal room).1
  have lo := (H.array_bytes .part t (sp:=.sp .global) (.inr rfl) (off:=off) (n:=8)
    (by decide) (by omega) (by omega)).1
  have hi := (H.array_bytes .part t (sp:=.sp .global) (.inr rfl) (off:=off+8) (n:=8)
    (by decide) (by omega) (by omega)).1
  rw [← Nat.add_assoc] at hi
  rw [ht] at lo hi
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at all lo hi
  obtain ⟨_,guarded,_⟩ := all
  obtain ⟨_,_,a'⟩ := lo
  obtain ⟨_,_,b'⟩ := hi
  have ready := (Option.guard_eq_some' _).mp guarded
  change (S.prog.env t).elems (.sp .global) 8 2 (c.base .part+off) = _
  simp only [Env.elems,show 8*2 = 16 by rfl,ready,guard,↓reduceIte,show List.range 2 = [0,1] by rfl,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,List.mapM_cons,List.mapM_nil,
    Nat.zero_mul,Nat.one_mul,Nat.add_zero,a',b']
  try rfl

theorem send {pc m n d x y : Nat} {r : Regs} {tail : List (Entry (Option Nat × Loc))}
    (hu : u<2) (ok : B.has t.2.2.val u j) (v : Nat) (hv : v<4) (z : Packed)
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.st .weak (.sp .global) 8 (.disp d 64 ↑(128*v : Nat)) [.reg x,.reg y]))
    (dst : r.lookup d = some (B.rows.group t.2.2.val (128*u) (16*j)))
    (src : vals 0 r [.reg x,.reg y] = some [z j v 0%2^64,z j v 1%2^64])
    (next : Walk (S.prog.env t) n (pc+1) m r tail) :
    Walk (S.prog.env t) (n+1) pc m r (B.stripe p.ℓ pc t.2.2.val u j v z :: tail) := by
  refine put_pair (Tile.text H ht) hp hc ?_ (B.vector_mem H ht ok hv) src next
  rw [opd,dst]
  exact congrArg some (B.address H hu ok hv)

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.send
