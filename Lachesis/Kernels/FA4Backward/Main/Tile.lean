import Kernels.FA4Backward.Main.Peer
import Kernels.FA4Backward.Main.Interval
import Kernels.FA4Backward.Main.Maps
import Kernels.FA4Causal.RulesCopy
import Proofs.Kit.TensorRows

/-! # Tensor loads in warp 13

The seven maps expose 64, 128 or 256 shared rows of 128 bytes per
copy. In the five-axis loads one shared row represents one subhead
of one token. As in FA4Causal.RulesCopy, use the same swizzled
coordinates as the multiplier. Number rows symbolically so the
largest copy and even a box wholly past the end use the same proof.
-/

namespace Lachesis.Backward.Main
open Front Setup
open FA4Causal (spot spot_low spot_inj sm sm_inj hostAt hostAt_of)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace Tile

/-- In parameter order. The `t` suffix follows host.md. G and Qᵗ
use a 32-token box, Gᵗ and Q a 16-token box. -/
inductive Plane | q | qt | k | kt | v | g | gt

namespace Plane

def slot : Plane → Nat
  | .q => 0 | .qt => 1 | .k => 2 | .kt => 3 | .v => 4 | .g => 5 | .gt => 6

def buf : Plane → Buffer
  | .q | .qt => .q
  | .k | .kt => .k
  | .v => .v
  | .g | .gt => .g

def height : Plane → Nat
  | .q | .gt => 16
  | .qt | .g => 32
  | .k | .v => 128
  | .kt => 256

def packed (z : Plane) : Bool := decide (z.buf = .q ∨ z.buf = .g)

def rows (z : Plane) := if z.packed then z.height*4 else z.height

def groups (z : Plane) (c : Call) := if z.packed then c.packs else c.heads

def length (z : Plane) (c : Call) := if z.packed then c.queries else c.keys

theorem pair (z : Plane) (c : Call) :
    c.maps[z.slot]? = some (mapAt z.slot, c.view z.buf z.height) := by
  cases z <;> rfl

theorem ready (z : Plane) {S : Launches} {D : Setup S} {t : S.Thread} (h : Active D t) :
    (S.prog.env t).tmap (mapAt z.slot) = some (D.c.view z.buf z.height) ∧
    (D.c.view z.buf z.height).Ok := by
  have hm : (mapAt z.slot, D.c.view z.buf z.height) ∈ (job t).ℓ.maps := by
    rw [D.main t h.launch,D.inv.main.maps]
    exact List.mem_of_getElem? (z.pair D.c)
  refine ⟨?_,((D.admitted t).maps _ hm).1⟩
  rw [map_at D h.launch (by cases z <;> decide : z.slot < 7)]
  cases z <;> rfl

theorem axes (z : Plane) (c : Call) :
    (c.view z.buf z.height).axes = ⟨128,2,64,1⟩ ::
      if z.packed then [⟨4,256,4,1⟩,⟨c.queries,2048*c.heads,z.height,1⟩,
          ⟨c.packs,1024,1,1⟩,⟨c.batch,2048*c.heads*c.queries,1,1⟩]
        else [⟨c.keys,256*c.heads,z.height,1⟩,⟨c.heads,256,1,1⟩,
          ⟨c.batch,256*c.heads*c.keys,1,1⟩] := by
  cases z <;> rfl

theorem matrix (z : Plane) (c : Call) (b h i e : Nat) :
    c.matrix z.buf b h i e = c.base z.buf +
      2*(((b*z.length c+i)*(if z.packed then 8*c.heads else c.heads)+h)*128+e) := by
  cases z <;> rfl

end Plane
end Tile

/-- Column, row and group are the map coordinates, before unfolding
a pack of four. The batch is the slowest coordinate. -/
structure Tile where
  plane : Tile.Plane
  col : Nat
  row : Nat
  head : Nat
  batch : Nat

namespace Tile
variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Tile}
  {c : Call} {p x i r e y : Nat}

structure Valid (a : Tile) (c : Call) : Prop where
  half : a.col = 0 ∨ a.col = 64
  fits : a.row < 2^31
  group : a.head < a.plane.groups c
  seq : a.batch < c.batch

def coords (a : Tile) : List Nat :=
  if a.plane.packed then [a.col,0,a.row,a.head,a.batch]
  else [a.col,a.row,a.head,a.batch]

def credit (a : Tile) := 128*a.plane.rows

def token (a : Tile) (r : Nat) := a.row + (if a.plane.packed then r/4 else r)
def channel (a : Tile) (r : Nat) := if a.plane.packed then 4*a.head + r%4 else a.head

abbrev Index := Nat × Nat × Nat

def indices (a : Tile) : List Index :=
  (List.range a.plane.rows).flatMap fun r =>
    (List.range 64).flatMap fun e => (List.range 2).map fun y => (r,e,y)

def live (a : Tile) (c : Call) (i : Index) : Bool :=
  decide (a.token i.1 < a.plane.length c)

def address (a : Tile) (c : Call) (i : Index) :=
  c.matrix a.plane.buf a.batch (a.channel i.1) (a.token i.1) (a.col+i.2.1) + i.2.2

def offset (i : Index) := spot i.1 i.2.1 i.2.2

def pairs (a : Tile) (c : Call) (sh : Nat) :=
  a.indices.map fun i => (if a.live c i then some (a.address c i) else none, sh + offset i)

theorem credit_pos (a : Tile) : 0 < a.credit := by
  unfold credit
  cases a.plane <;> decide

theorem mem_indices {j : Index} :
    j ∈ a.indices ↔ j.1 < a.plane.rows ∧ j.2.1 < 64 ∧ j.2.2 < 2 := by
  obtain ⟨r,e,y⟩ := j
  simp [indices]

theorem indices_length (a : Tile) : a.indices.length = a.credit := by
  simp only [indices,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,credit]
  omega

theorem offset_lt {j : Index} (hj : j ∈ a.indices) : offset j < a.credit := by
  obtain ⟨hr,he,hy⟩ := mem_indices.mp hj
  obtain ⟨eq,lt⟩ := spot_low (r:=j.1) he hy
  unfold offset credit
  omega

theorem offset_inj {j k : Index} (hj : j ∈ a.indices) (hk : k ∈ a.indices)
    (eq : offset j = offset k) : j = k := by
  obtain ⟨_,he,hy⟩ := mem_indices.mp hj
  obtain ⟨_,hf,hz⟩ := mem_indices.mp hk
  obtain ⟨e,f,g⟩ := spot_inj he hy hf hz eq
  exact Prod.ext e (Prod.ext f g)

theorem offset_onto (hi : i < a.credit) : ∃ j ∈ a.indices, offset j = i := by
  unfold credit at hi
  let d := i%128 ^^^ i/128%8*16
  have hd : d < 128 := Nat.xor_lt_two_pow (n:=7) (by omega) (by omega)
  have he : d/2 < 64 := by omega
  have hy : d%2 < 2 := by omega
  refine ⟨(i/128,d/2,d%2),mem_indices.mpr ⟨by dsimp only; omega,he,hy⟩,?_⟩
  dsimp only [offset]
  rw [(spot_low he hy).1,Nat.div_add_mod]
  unfold d
  rw [Nat.xor_xor_cancel_right]
  omega

theorem Valid.signed (v : a.Valid c) (hc : c.Sizes) :
    a.coords.map (toInt 32) = a.coords.map (fun n : Nat => (n : Int)) := by
  have h := hc.grid
  have g := v.group
  unfold Plane.groups at g
  unfold Call.packs at g h
  have hc : a.col < 2^31 := by have := v.half; omega
  have hh : a.head < 2^31 := by split at g <;> omega
  have hb : a.batch < 2^31 := by have := v.seq; omega
  unfold coords
  split <;> simp only [List.map_cons,List.map_nil,signed_nat hc,signed_nat v.fits,
    signed_nat hh,signed_nat hb,signed_nat (by decide : 0 < 2^31)]

/-- The address belongs to a real input cell and its byte is inside
the allocation. No global memory is read for the other rows. -/
theorem Valid.access (v : a.Valid D.c) {j : Index} (hj : j ∈ a.indices)
    (hl : a.live D.c j) :
    D.Access a.plane.buf (a.address D.c j) 1 := by
  obtain ⟨_,he,hy⟩ := mem_indices.mp hj
  have hi : a.token j.1 < a.plane.length D.c := of_decide_eq_true hl
  let d : Grad := if a.plane.packed then .q else .k
  let cell : Cell := ⟨d,a.batch,a.channel j.1,a.token j.1,a.col+j.2.1⟩
  have ok : cell.Valid D.c := by
    have hg := v.group
    have half := v.half
    refine ⟨v.seq,?_,?_,by dsimp only [cell]; omega⟩
    · by_cases z : a.plane.packed <;>
        simp only [cell,d,channel,Plane.groups,z,Bool.false_eq_true,↓reduceIte,Call.packs,Call.channels] at hg ⊢ <;> omega
    · by_cases z : a.plane.packed <;>
        simp only [cell,d,Plane.length,z,Bool.false_eq_true,↓reduceIte,Call.rows] at hi ⊢ <;> exact hi
  have kind : (cell.x = .q ∧ a.plane.buf ∈ [Buffer.q,.o,.g]) ∨
      (cell.x ≠ .q ∧ a.plane.buf ∈ [Buffer.k,.v]) := by
    dsimp only [cell,d]
    cases a.plane <;> decide
  obtain ⟨lo,up,_⟩ := Layout.matrix (x:=a.plane.buf) ok (.inr kind)
  unfold address
  dsimp only [cell] at lo up
  exact ⟨by omega,by omega,Nat.mod_one _,Nat.one_pos⟩

theorem Valid.location (v : a.Valid D.c) {j : Index} (hj : j ∈ a.indices)
    (hl : a.live D.c j) :
    D.A.ℓ.allocLoc 1 (a.address D.c j) = some (hostAt D.A.ℓ (a.address D.c j)) := by
  have acc := v.access (D:=D) hj hl
  obtain ⟨A,hA,lo,hi⟩ := (D.inv.memory.allocated a.plane.buf).2.2
  obtain ⟨i,ha⟩ := List.mem_iff_getElem?.mp hA
  have adm := (D.adm.2.1 D.A (by rw [D.ls]; simp)).2.1
  apply hostAt_of
  rw [allocLoc_eq _ ha (lo.trans acc.lo) (by have := acc.hi; omega) (Nat.mod_one _) Nat.one_pos
      (fun k B hB => adm.apart k i B A hB ha)]
  rfl

end Tile
end Lachesis.Backward.Main
