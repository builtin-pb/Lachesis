import Kernels.FA4Backward.Coordinates
import Kernels.FA4Backward.Vector
import Proofs.Kit.Flow.Arith

/-!
# Global transfers in both gradient converters

Both texts load a complete tile of 128 rows by 128 columns, in 16-byte
vectors down each thread's row. After the shared-memory permutation the
same thread stores eight consecutive columns of each of sixteen rows.
Only the output has a tail guard. On Q, a row number includes two bits
of head index. On K and V a final load may reach padded accumulator rows.
-/

namespace Lachesis.Backward.Post
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches}

def extent (c : Call) (x : Grad) := if x = .q then c.tiles else (c.keys+127)/128

def height (c : Call) (x : Grad) := if x = .q then 4*c.queries else c.keys

variable (D : Setup S) (x : Grad) (t : S.Thread)

def tile := block t % extent D.c x
def group := block t / extent D.c x % D.c.groups x
def batch := block t / (extent D.c x * D.c.groups x)
def left := height D.c x - 128*tile D x t

/-- Physical gradient coordinate from a row and column within this CTA. -/
def cell (r e : Nat) : Cell :=
  ⟨x,batch D x t,
    if x = .q then 4*group D x t+r%4 else group D x t,
    if x = .q then 32*tile D x t+r/4 else 128*tile D x t+r,e⟩

/-- Offset in words of the first load within a tile. -/
def offset (x : Grad) (i : Nat) :=
  if x = .q then 8192*(i/64) + 4*(i%64) else 4*i

/-- Byte displacements at Q 35–66 and KV 26–57, in instruction order. -/
def displacement (x : Grad) (j : Nat) :=
  if x = .q then 2048*(j%16) + 1024*(j/16) else 2048*j

def source (j : Nat) :=
  let a := Buffer.accum x
  D.c.base a + 4*(batch D x t*D.c.plane a + group D x t*D.c.stride a +
    16384*tile D x t + offset x (tid t)) + displacement x j

def row (t : S.Thread) (j : Nat) := tid t/16 + 8*j
def column (t : S.Thread) := 8*(tid t%16)

def dest (j : Nat) :=
  let y := cell D x t (row t j) (column t)
  D.c.matrix (.result x) y.b y.h y.i y.e

def launchId (x : Grad) : Nat := match x with | .q => 2 | .k => 3 | .v => 4

structure Active (D : Setup S) (x : Grad) (t : S.Thread) : Prop where
  launch : t.1.val = launchId x

variable {D x t} {j r e k : Nat}

namespace Active

variable (h : Active D x t)
include h

theorem bounds : tid t < 128 ∧ tile D x t < extent D.c x ∧
    group D x t < D.c.groups x ∧ batch D x t < D.c.batch := by
  cases x with
  | q =>
    obtain ⟨i,a,b,c,_⟩ := D.dq_bounds t h.launch
    exact ⟨i,a,b,c⟩
  | k =>
    obtain ⟨i,a,b,c,_⟩ := D.kv_bounds t (.inl h.launch)
    exact ⟨i,a,b,c⟩
  | v =>
    obtain ⟨i,a,b,c,_⟩ := D.kv_bounds t (.inr h.launch)
    exact ⟨i,a,b,c⟩

theorem limits : tile D x t < 2^17 ∧ group D x t < 2^16 ∧ batch D x t < 2^16 ∧
    height D.c x < 2^31 := by
  obtain ⟨_,hm,hg,hb⟩ := h.bounds
  obtain ⟨q,_,kv,pack,head,b⟩ := D.grid_widths
  obtain ⟨m,n,k,_⟩ := Layout.widths D.inv.sizes
  refine ⟨?_,?_,hb.trans b,?_⟩
  · cases x
    · exact hm.trans q
    all_goals exact hm.trans kv
  · cases x
    · exact hg.trans pack
    all_goals exact hg.trans (head.trans (by decide : (2:Nat)^15 < 2^16))
  · unfold height
    split <;> omega

theorem remaining : 0 < left D x t ∧ left D x t < 2^31 ∧
    (x = .q → 128 ≤ left D x t) := by
  have hm := h.bounds.2.1
  have hh := h.limits.2.2.2
  unfold left
  refine ⟨?_,by omega,?_⟩
  · cases x <;> simp only [height,extent,Call.tiles,reduceCtorEq,↓reduceIte] at hm ⊢ <;> omega
  rintro rfl
  simp only [height,extent,Call.tiles,↓reduceIte] at hm ⊢
  omega

theorem row_lt (hj : j < 16) : row t j < 128 := by
  have := h.bounds.1
  unfold row
  omega

theorem stored (hr : r < 128) (he : e < 128) :
    (cell D x t r e).Valid { D.c with keys := D.c.padded .k } := by
  obtain ⟨_,hm,hg,hb⟩ := h.bounds
  refine ⟨hb,?_,?_,he⟩
  · cases x <;> simp only [cell,Call.channels,Call.groups,Call.packs,reduceCtorEq,↓reduceIte] at hg ⊢ <;>
      omega
  · cases x <;> simp only [cell,Call.rows,extent,Call.tiles,Call.padded,Call.pairs,
      reduceCtorEq,↓reduceIte] at hm ⊢ <;> omega

theorem valid (hr : r < left D x t) (he : e < 128) :
    (cell D x t r e).Valid D.c := by
  obtain ⟨_,_,hg,hb⟩ := h.bounds
  refine ⟨hb,?_,?_,he⟩
  · cases x <;> simp only [cell,Call.channels,Call.groups,Call.packs,reduceCtorEq,↓reduceIte] at hg ⊢ <;>
      omega
  · cases x <;> simp only [cell,Call.rows,left,height,reduceCtorEq,↓reduceIte] at hr ⊢ <;> omega

/-! ## Thirty-two loads of four FP32 words -/

theorem source_word (j : Nat) (hk : k < 4) :
    accumulator D.c (cell D x t (tid t) (4*j+k)) = source D x t j + 4*k := by
  have ht := h.bounds.1
  have hm : (128*tile D x t + tid t)/128 = tile D x t := by omega
  have hr : (128*tile D x t + tid t)%128 = tid t := by omega
  have lo : (4*j+k)%4 = k := by omega
  cases x with
  | q =>
    have head : (4*group D .q t + tid t%4)/4 = group D .q t := by omega
    have packed : 4*(32*tile D .q t + tid t/4) + (4*group D .q t + tid t%4)%4 =
        128*tile D .q t + tid t := by omega
    have hi : (4*j+k)/64 = j/16 := by omega
    have mid : (4*j+k)%64/4 = j%16 := by omega
    simp only [accumulator,cell,source,displacement,offset,↓reduceIte,
      head,packed,hm,hr,lo,hi,mid]
    omega
  | k | v =>
    have hi : (4*j+k)/4 = j := by omega
    simp only [accumulator,cell,source,displacement,offset,reduceCtorEq,↓reduceIte,hm,hr,lo,hi]
    omega

theorem source_access (hj : j < 32) : D.Access (.accum x) (source D x t j) 16 := by
  have each (k : Nat) (hk : k < 4) :=
    Layout.accumulator_range D.inv.sizes (h.stored h.bounds.1 (by omega : 4*j+k < 128))
  have lo := (each 0 (by decide)).1
  have up := (each 3 (by decide)).2
  rw [h.source_word j (by decide : 0 < 4),Nat.mul_zero,Nat.add_zero] at lo
  rw [h.source_word j (by decide : 3 < 4),Nat.add_assoc] at up
  refine ⟨lo,up,?_,by decide⟩
  have al := (D.inv.memory.allocated (.accum x)).2.1
  simp only [source,Call.plane,Call.stride,Nat.mul_left_comm _ 128]
  by_cases hx : x = .q
  · subst x
    simp only [offset,displacement,↓reduceIte]
    omega
  simp only [offset,displacement,ite_eq_right hx]
  omega

theorem source_disp (hj : j < 32) :
    ofInt 64 ((source D x t 0 : Int) + (displacement x j : Int)) = source D x t j := by
  refine Flow.ofInt_add ?_ (h.source_access hj).lt
  have z : displacement x 0 = 0 := by unfold displacement; split <;> rfl
  simp only [source,z,Nat.add_zero,Nat.cast_add]

/-- Register `i` of the conversion holds two consecutive FP32 lanes. -/
theorem source_lane {i : Nat} (hi : i < 64) (hk : k < 2) :
    let a := source D x t (i/2) + (i%2)*8
    D.Access (.accum x) a 8 ∧
      accumulator D.c (cell D x t (tid t) (2*i+k)) = a + 4*k := by
  dsimp only
  refine ⟨(h.source_access (by omega : i/2 < 32)).part (w := 8) (n := 2)
    (Nat.mod_lt i (by decide)),?_⟩
  rw [show 2*i+k = 4*(i/2)+(2*(i%2)+k) by omega,
    h.source_word (i/2) (by omega : 2*(i%2)+k < 4)]
  omega

/-! ## Sixteen guarded stores of eight BF16 words -/

omit h in
theorem dest_word (D : Setup S) (x : Grad) (t : S.Thread) (j k : Nat) :
    let y := cell D x t (row t j) (column t + k)
    D.c.matrix (.result x) y.b y.h y.i y.e = dest D x t j + 2*k := by
  dsimp only [dest,cell,Call.matrix]
  omega

theorem dest_access (live : row t j < left D x t) :
    D.Access (.result x) (dest D x t j) 16 := by
  have each (k : Nat) (hk : k < 8) :=
    Layout.matrix (x := .result x)
      (h.valid live (by unfold column; omega : column t + k < 128)) (.inl rfl)
  have lo := (each 0 (by decide)).1
  have up := (each 7 (by decide)).2.1
  rw [dest_word D x t j 0,Nat.mul_zero,Nat.add_zero] at lo
  rw [dest_word D x t j 7,Nat.add_assoc] at up
  refine ⟨lo,up,?_,by decide⟩
  have al := (D.inv.memory.allocated (.result x)).2.1
  dsimp only [dest,cell,Call.matrix,column]
  omega

/-- The four 32-bit elements of the final store each hold two BF16 lanes. -/
theorem dest_lane {i : Nat} (live : row t j < left D x t) (hi : i < 4) (hk : k < 2) :
    let a := dest D x t j + i*4
    let y := cell D x t (row t j) (column t + (2*i+k))
    D.Access (.result x) a 4 ∧ y.Valid D.c ∧
      D.c.matrix (.result x) y.b y.h y.i y.e = a + 2*k := by
  dsimp only
  refine ⟨(h.dest_access live).part (w := 4) (n := 4) hi,
    h.valid live (by unfold column; omega : column t + (2*i+k) < 128),?_⟩
  rw [dest_word D x t j (2*i+k)]
  omega

/-- Recover the CTA, thread number, store index and slot from the
gradient cell. The guard is precisely the packed row bound. -/
theorem store_indices (hj : j < 16) (hk : k < 8) :
    let y := cell D x t (row t j) (column t+k)
    let a := if x = .q then y.h/4 else y.h
    let r := if x = .q then 4*y.i+y.h%4 else y.i
    block t = linearIndex (extent D.c x,D.c.groups x,D.c.batch) (r/128,a,y.b) ∧
      16*(r%8)+y.e/8 = tid t ∧ r%128/8 = j ∧ y.e%8 = k ∧
      (row t j < left D x t ↔ r < height D.c x) := by
  intro y a r
  have packed : a = group D x t ∧ r = 128*tile D x t + row t j := by
    dsimp only [r,a,y,cell]
    split_ifs <;> omega
  have last := h.row_lt hj
  have first : r/128 = tile D x t := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [first,packed.1]
    exact (linearIndex_pos (extent D.c x,D.c.groups x,D.c.batch) (block t)).symm
  · have hi := h.bounds.1
    change 16*(r%8)+(column t+k)/8 = tid t
    rw [packed.2]
    unfold row column
    omega
  · have hi := h.bounds.1
    rw [packed.2]
    unfold row
    omega
  · change (column t+k)%8 = k
    unfold column
    omega
  · unfold left
    omega

/-- The unique source thread in the same CTA for one store vector.
The two loads supplying it have indices `2*(tid t%16)` and its successor.
This identifies the global words on each side of the shared transfer. -/
theorem source_thread (hj : j < 16) :
    ∃! u : S.Thread, u.1.val = t.1.val ∧ block u = block t ∧ tid u = row t j ∧
      Active D x u ∧ ∀ k < 8,
        2*(tid t%16)+k/4 < 32 ∧
        accumulator D.c (cell D x t (row t j) (column t+k)) =
          source D x u (2*(tid t%16)+k/4) + 4*(k%4) := by
  have nt : (job t).ℓ.nthreads = 128 := by
    cases x with
    | q => rw [D.dq t h.launch,KLaunch.nthreads,D.inv.dq.shape.2.1]; rfl
    | k => rw [D.dk t h.launch,KLaunch.nthreads,D.inv.dk.shape.2.1]; rfl
    | v => rw [D.dv t h.launch,KLaunch.nthreads,D.inv.dv.shape.2.1]; rfl
  have hi : row t j < (job t).ℓ.nthreads := by rw [nt]; exact h.row_lt hj
  let u : S.Thread := ⟨t.1,t.2.1,⟨row t j,hi⟩⟩
  have hu : Active D x u := ⟨h.launch⟩
  refine ⟨u,⟨rfl,rfl,rfl,hu,?_⟩,?_⟩
  · intro k hk
    refine ⟨by omega,?_⟩
    rw [show column t+k = 4*(2*(tid t%16)+k/4)+k%4 by unfold column; omega]
    exact hu.source_word _ (Nat.mod_lt k (by decide))
  rintro v ⟨hv,hb,ht,_⟩
  exact Setup.thread_ext hv hb ht

end Active
end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.Active.source_access
#print axioms Lachesis.Backward.Post.Active.dest_access
#print axioms Lachesis.Backward.Post.Active.source_thread
