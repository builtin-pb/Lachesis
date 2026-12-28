import Kernels.FA4SplitContext.CopyView
import Kernels.FA4SplitContext.TileRegion

/-! # Byte footprints in the actual allocations -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front
open FA4Causal (spot spot_low)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {x : Buffer} {n row col h off : Nat} {i : Nat × Nat × Nat}

def inside (n row : Nat) (i : Nat × Nat × Nat) := decide (row+i.1 < n)
def src (c : FA4SplitContext.Call) (x : Buffer) (col row h : Nat) (i : Nat × Nat × Nat) :=
  c.row x (row+i.1) h + 2*(col+i.2.1) + i.2.2
def dst (sh : Nat) (i : Nat × Nat × Nat) := sh + spot i.1 i.2.1 i.2.2

def fromByte (c : FA4SplitContext.Call) (k : KLaunch) (x : Buffer) (col row h : Nat)
    (i : Nat × Nat × Nat) : (Option Nat × Loc) :=
  (some 1,arrayLoc c k x (src c x col row h i - c.base x))
def toByte (cta off : Nat) (i : Nat × Nat × Nat) : (Option Nat × Loc) :=
  (some 1,Loc.byte "__dynamic_shmem__0" (some (cta,none)) (dst off i))

structure Region (c : FA4SplitContext.Call) (x : Buffer) (n col row h off : Nat) : Prop where
  kind : x = .q ∨ x = .k ∨ x = .v
  extent : n ≤ if x = .q then c.queries else c.keys
  column : col+64 ≤ if x = .v then 128 else 192
  head : h < 16
  aligned : col%64 = 0
  block : off%1024 = 0
  fit : off+128*rows x ≤ 232448

variable (R : Region c x n col row h off)

private theorem qk_bound {r cols rows e y head base : Nat} (ht : r < rows)
    (hc : cols+64 ≤ 192) (he : e < 64) (hy : y < 2) (hh : head < 16) :
    base ≤ base + (6144*r + 384*head) + 2*(cols+e) + y ∧
    base + (6144*r + 384*head) + 2*(cols+e) + y < base + 6144*rows := by omega

private theorem v_bound {r cols rows e y head base : Nat} (ht : r < rows)
    (hc : cols+64 ≤ 128) (he : e < 64) (hy : y < 2) (hh : head < 16) :
    base ≤ base + (8192*r + 512*head) + 2*(cols+e) + y ∧
    base + (8192*r + 512*head) + 2*(cols+e) + y < base + (8192*rows-256) := by omega

include R in
theorem Region.bounds (he : i.2.1 < 64) (hy : i.2.2 < 2) (ht : row+i.1 < n) :
    c.base x ≤ src c x col row h i ∧ src c x col row h i < c.base x + c.bytes x := by
  rcases R.kind with rfl|rfl|rfl
  · exact qk_bound (base:=c.base .q) (ht.trans_le R.extent) R.column he hy R.head
  · exact qk_bound (base:=c.base .k) (ht.trans_le R.extent) R.column he hy R.head
  · exact v_bound (base:=c.base .v) (ht.trans_le R.extent) R.column he hy R.head

include R in
theorem Region.places (hi : i ∈ indices x) :
    off ≤ dst off i ∧ dst off i < off + 128*rows x := by
  obtain ⟨hr,he,hy⟩ := mem.mp hi
  obtain ⟨eq,small⟩ := spot_low (r:=i.1) he hy
  unfold dst
  omega

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht R
theorem Region.locate (hi : i ∈ indices x) (in_ : inside n row i) :
    (S.prog.env t).locate (.sp .global) 1 (src c x col row h i) =
      some (fromByte c p.ℓ x col row h i) := by
  have idx := mem.mp hi
  have inRange : row+i.1 < n := of_decide_eq_true in_
  obtain ⟨lo,hi⟩ := R.bounds (i:=i) idx.2.1 idx.2.2 inRange
  have one := (H.array_bytes x t (.inr rfl) (off:=src c x col row h i - c.base x)
    (by decide : 0 < 1) (Nat.mod_one _) (by omega)).1
  unfold fromByte
  rw [Env.bytes,Nat.add_sub_of_le lo] at one
  cases eq : (S.prog.env t).locate (.sp .global) 1 (src c x col row h i) with
  | none => simp [eq] at one
  | some y =>
    simp [eq,List.range_succ,arrayBytes] at one
    rw [one,ht]

theorem Region.place (hi : i ∈ indices x) :
    (S.prog.env t).locate (.sp .shared) 1 (dst (1024+off) i) =
      some (toByte t.2.1.val off i) := by
  obtain ⟨_,lim⟩ := R.places hi
  have dyn : S.launches[t.1].ℓ.dyn = 232448 := by rw [second H ht,H.contract.forward.2.2]
  have loc := H.shared_locate t (off:=dst off i) (Nat.mod_one _) (Nat.mod_one _)
    (by rw [dyn]; exact lim.trans_le R.fit)
  rw [ht] at loc
  rw [dst,Nat.add_assoc]
  exact loc

end Lachesis.FA4SplitContext.Tile.Strip
