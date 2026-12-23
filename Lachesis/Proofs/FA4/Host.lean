import Proofs.FA4.Divider
import Proofs.FA4.Output.Statement
import Proofs.Kit.Input
import Proofs.Kit.Lines
import Proofs.Kit.Sample

/-!
# The static-persistent host launch

K:fa4-1cta:7–51. The host fixes the arguments and device memory. A grid of
`min(tiles, SMs)` is one choice of `g`. The proof works for every positive grid
whose last increment fits. Interpreting the model's progress result on hardware
uses D-FAIR. All started CTAs must fit concurrently, enabled steps must eventually
run and waiting reads must eventually see the coherence-last writes.
-/

namespace Lachesis.FA4

open Lachesis.Front

/-- The scheduler has a query length for Q and O and a key length for K and V. -/
def mapRows (sq sk i : Nat) : Nat := if i = 6 ∨ i = 7 then sk else sq

/-- Addresses are in bytes. Each allocation carries its own initial bytes, including
arbitrary Q, K and V contents. O and LSE need no initialization. The scale is the
already rounded f32 multiplier of the base-two exponential (`softmax_scale · log₂ e`).
`unused i` supplies the unread part of slot i in little-endian order, and `mapOf` the hardware's reading of a
descriptor's bytes as a map (`Env.mapOf`). -/
structure Host where
  g : Nat
  sq : Nat
  sk : Nat
  nh : Nat
  nb : Nat
  scaleBits : Fin (2^32)
  q : Nat
  k : Nat
  v : Nat
  o : Nat
  lse : Nat
  allocs : List Alloc
  /-- Outer byte strides per tensor slot. The default is B,S,H,D as in
  hardware/tests/hwprice4/bench.cpp:158–164. -/
  strides : Nat → Nat × Nat × Nat := fun i => (256*nh, 256, 256 * mapRows sq sk i * nh)
  /-- LSE element strides. The default is B,H,S with rows contiguous (K:37–39). -/
  lseHead : Nat := sq
  lseBatch : Nat := sq * nh
  unused : Nat → Nat := fun _ => 0
  mapOf : Nat → Option Tmap

def Host.qBlocks (x : Host) := (x.sq + 255) / 256
def Host.count (x : Host) := x.qBlocks * x.nh * x.nb

/-- Start of the contiguous vector of sq individual LSE words of one head
and batch. The strides count elements and the pointer counts bytes. -/
def Host.lseVector (x : Host) (h b : Nat) :=
  x.lse + 4 * (x.lseHead * h + x.lseBatch * b)

/-- The four tensor maps in slots 5–8, in the kernel's coordinate order
(column, row, head, batch). Each row is two 128-byte TMA boxes wide. -/
def Host.view (x : Host) (i : Nat) : Tmap :=
  tensor (if i = 5 then x.q else if i = 6 then x.k else if i = 7 then x.v else x.o)
    (mapRows x.sq x.sk i) x.nh x.nb 128 (x.strides i)

/-- The opaque descriptor bytes are arbitrary: the host supplies the hardware's reading of them (`Env.mapOf`), and the
claim holds under any reading of the descriptors as the maps. The model resolves each descriptor
through `maps` at its parameter address. K:35–51 reads only the indicated fields of
the other parameters (`params_read`). LSE's strides count f32 elements. -/
def launch (x : Host) : KLaunch :=
  let u := fun i n => x.unused i % 256^n
  { grid := (x.g, 1, 1), block := (512, 1, 1), dyn := 232448,
    args := [x.sq + 2^32 * u 0 12, x.sk + 2^32 * u 1 12, u 2 16, u 3 16,
      x.lse + 2^64 * u 4 16 + 2^192 * x.lseHead + 2^256 * x.lseBatch,
      u 5 128, u 6 128, u 7 128, u 8 128, x.scaleBits, u 10 32, u 11 32,
      divider x.qBlocks + 2^80 * u 12 2, u 13 4, divider x.nh + 2^80 * u 14 2,
      u 15 4, x.count, u 17 4],
    allocs := x.allocs,
    maps := [5,6,7,8].map fun i => (paramGeneric + 2^18 * (i+1), x.view i), mapOf := x.mapOf }

/-- A tensor of halves whose fields fit their widths has bits a litmus launch reads as it (`mapOfBits`): those of
any map's edits (`mapOfBits_set`). -/
theorem tensor_bits {base rows nh nb : Nat} {s : Nat × Nat × Nat} (hb : base < 2 ^ 64) (hr : rows < 2 ^ 32)
    (hh : nh < 2 ^ 32) (hn : nb < 2 ^ 32) (hs : s.1 < 2 ^ 64 ∧ s.2.1 < 2 ^ 64 ∧ s.2.2 < 2 ^ 64) :
    ∃ y < 2 ^ 1024, mapOfBits y = some (tensor base rows nh nb 128 s) := by
  have h0 : mapOfBits (mapBits (tensor 0 0 0 0 128)) = some (tensor 0 0 0 0 128) := by decide +kernel
  obtain ⟨_, -, h1⟩ := mapOfBits_set (f := .address) (v := base) h0 rfl
  obtain ⟨_, -, h2⟩ := mapOfBits_set (f := .dim 1) (v := rows) h1 (ite_eq_left (Nat.one_dvd _))
  obtain ⟨_, -, h3⟩ := mapOfBits_set (f := .dim 2) (v := nh) h2 (ite_eq_left (Nat.one_dvd _))
  obtain ⟨_, -, h4⟩ := mapOfBits_set (f := .dim 3) (v := nb) h3 (ite_eq_left (Nat.one_dvd _))
  obtain ⟨_, -, h5⟩ := mapOfBits_set (f := .stride 0) (v := s.1) h4 rfl
  obtain ⟨_, -, h6⟩ := mapOfBits_set (f := .stride 1) (v := s.2.1) h5 rfl
  obtain ⟨y, hy, h7⟩ := mapOfBits_set (f := .stride 2) (v := s.2.2) h6 rfl
  refine ⟨y, hy, h7.trans ?_⟩
  simp [Tmap.set, tensor]
  omega

/-- The example launches of both schedulers pack the five buffers in one allocation; the descriptors hold the maps'
bits as a litmus launch reads them (`mapBits`, `mapOfBits`). -/
def Host.packed (g sq sk nh nb : Nat) : Host :=
  let x : Host :=
    { g, sq, sk, nh, nb, scaleBits := 0, q := 2^24, k := 2^24 + 2^22, v := 2^24 + 2^23,
      o := 2^24 + 3*2^22, lse := 2^25,
      strides := fun i => (256, 256 * mapRows sq sk i, 256 * mapRows sq sk i * nh),
      allocs := [⟨2^24,2^25,fun _ => some 0⟩], mapOf := mapOfBits }
  { x with unused := fun i => if i ∈ [5,6,7,8] then mapBits (x.view i) else 0 }

/-- A whole row of one host tensor starts at its column zero. The rest of
the row occupies the next 255 bytes, irrespective of the outer strides. -/
def Host.Row (x : Host) (i p : Nat) : Prop :=
  ∃ r h b, Out.elemAddr (x.view i) [0,r,h,b] = some p

/-- The host's sizes and buffers. Inputs may alias one another. Rows of different
tensors may alternate in an allocation. Initialization and separation apply only
to the rows, leaving padding free. Safety permits all f32 multiplier bits. -/
structure Host.Range (x : Host) : Prop where
  /-- A launchable grid. The scheduler reads only its x dimension. -/
  grid : 0 < x.g
  /-- A positive query count fits its signed LSE guard and gives a nonzero block divisor. -/
  rows : 0 < x.sq ∧ x.sq < 2^31
  /-- At least one key gives a defined mean. The error estimate allows at most 8192 key blocks. -/
  keys : 0 < x.sk ∧ x.sk ≤ 2^20
  /-- A nonzero head divisor and a nonempty batch axis for the CUDA tensor maps. -/
  heads_pos : 0 < x.nh
  batches_pos : 0 < x.nb
  /-- The greatest index stepped is count − 1. Its last increment must fit a signed word. -/
  schedule : x.count + x.g ≤ 2^31
  /-- Valid global allocations, away from the model's other generic address windows. -/
  addresses : ∀ A ∈ x.allocs, A.base + A.size ≤ 2^64 ∧
    Front.Apart A.base A.size sharedGeneric PTX.ctaSharedWindow ∧
    Front.Apart A.base A.size localGeneric (2^31)
  disjoint : x.allocs.Pairwise (fun A B => Front.Apart A.base A.size B.base B.size)
  /-- Outer byte strides have to describe a nonoverlapping tensor map with
  aligned copy origins. For either dense storage order see `dense_layout`. -/
  layout : ∀ i ∈ [5,6,7,8], (x.view i).Ok
  /-- TMA needs aligned bases, and loading an uninitialized input reads leftover data. -/
  aligned : ∀ i ∈ [5,6,7,8], (x.view i).base % 16 = 0
  /-- The launch reads each descriptor as its map. -/
  descriptors : ∀ i ∈ [5,6,7,8], x.mapOf (x.unused i % 256 ^ 128) = some (x.view i)
  inputs : ∀ i ∈ [5,6,7], ∀ p, x.Row i p → (launch x).Written p 256
  /-- Each O row must fit and must not race a load. -/
  output : ∀ p, x.Row 8 p → (launch x).Buffer p 256
  separate : ∀ p, x.Row 8 p → ∀ i ∈ [5,6,7], ∀ q, x.Row i q → Front.Apart p 256 q 256
  /-- Every LSE vector needs aligned, allocated f32 words. -/
  lse : x.lse % 4 = 0 ∧ ∀ h < x.nh, ∀ b < x.nb, (launch x).Buffer (x.lseVector h b) (4*x.sq)
  /-- Each outer LSE stride must fit its parameter field. -/
  widths : x.lseHead < 2^64 ∧ x.lseBatch < 2^64
  /-- Avoid collisions between LSE stores. It is necessary and sufficient to
  check the offsets on the two axes alone (lse_spacing_iff). -/
  spacing : ∀ i < x.nh, ∀ j < x.nb, 0 < i+j →
    Front.Apart (x.lseHead*i) x.sq (x.lseBatch*j) x.sq
  /-- Each head's contiguous LSE vector is separate from all four tensors. -/
  apart : ∀ h < x.nh, ∀ b < x.nb, ∀ i ∈ [5,6,7,8], ∀ p, x.Row i p →
    Front.Apart (x.lseVector h b) (4*x.sq) p 256

variable {x : Host} {d : KDecoded}

theorem Host.scale_eq (x : Host) : arg (launch x) 9 0 4 = x.scaleBits := by
  change x.scaleBits.val / 1 % 256^4 = _
  rw [Nat.div_one]
  exact Nat.mod_eq_of_lt x.scaleBits.isLt

theorem Host.mapAt_launch (hd : decodeKernelText text = .ok d) (x : Host)
    {i : Nat} (hi : i ∈ [5,6,7,8]) : mapAt (launch x) d i = some (x.view i) := by
  rw [mapAt_eq hd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

/-- A host row fits inside its tensor's span. This lets a caller use an entire
allocated span as a simple sufficient condition. -/
theorem Host.Row.span {i p : Nat} (hp : x.Row i p) :
    (x.view i).base ≤ p ∧ p + 256 ≤ (x.view i).base + extent (x.view i) := by
  obtain ⟨r,h,b,hp⟩ := hp
  simp [Out.elemAddr,Host.view,tensor] at hp
  obtain ⟨⟨hr,hh,hb⟩,rfl⟩ := hp
  have := Nat.mul_le_mul_right (x.strides i).1 (show r ≤ mapRows x.sq x.sk i - 1 by omega)
  have := Nat.mul_le_mul_right (x.strides i).2.1 (show h ≤ x.nh - 1 by omega)
  have := Nat.mul_le_mul_right (x.strides i).2.2 (show b ≤ x.nb - 1 by omega)
  simp [Host.view,extent,tensor]
  omega

/-- A copy can access only the 256 bytes of some logical row, including
when the tensor view has gaps. Use the coordinates of the actual TMA byte. -/
theorem Host.row_of_reaches {i n : Nat} (hn : Reaches (x.view i) n) :
    ∃ p, x.Row i p ∧ p ≤ n ∧ n < p + 256 := by
  obtain ⟨cs,sh,ps,⟨o,u⟩,hm,hp,hn⟩ := hn
  change o = some n at hn
  subst o
  obtain ⟨_,xs,j,hj,hx,_,he⟩ :=
    Tmap.byte_digits (a0 := ⟨128,2,64,1⟩) rfl hm hp
  change Fin 4 → Nat at xs
  have hcol : xs 0 < 128 := hx (0 : Fin 4)
  have hr : xs 1 < mapRows x.sq x.sk i := hx (1 : Fin 4)
  have hh : xs 2 < x.nh := hx (2 : Fin 4)
  have hb : xs 3 < x.nb := hx (3 : Fin 4)
  change j < 2 at hj
  let p := (x.view i).base +
    (xs 1 * (x.strides i).1 + (xs 2 * (x.strides i).2.1 + xs 3 * (x.strides i).2.2))
  have hn : n = p + xs 0 * 2 + j := by
    rw [he]
    unfold p
    change (x.view i).base + (xs 0 * 2 + (xs 1 * (x.strides i).1 +
      (xs 2 * (x.strides i).2.1 + xs 3 * (x.strides i).2.2))) + j = _
    omega
  refine ⟨p,⟨xs 1,xs 2,xs 3,?_⟩,by omega,by omega⟩
  simp [Out.elemAddr,Host.view,tensor,hr,hh,hb,p]

/-- Both dense layouts satisfy the tensor map rules at every positive size.
In B,S,H,D consecutive heads are 256 bytes apart, in B,H,S,D consecutive
rows are. Both occupy exactly the product of their dimensions in halves. -/
theorem dense_layout {r h b : Nat} (hr : 0 < r) (hh : 0 < h) (hb : 0 < b)
    (a : Nat) {s : Nat × Nat × Nat}
    (hs : s = (256*h,256,256*r*h) ∨ s = (256,256*r,256*r*h)) :
    (tensor a r h b 128 s).Ok ∧ extent (tensor a r h b 128 s) = 256 * r * h * b := by
  constructor
  · have := Nat.le_mul_of_pos_right 256 hr
    have := Nat.le_mul_of_pos_right 256 hh
    have := Nat.le_mul_of_pos_right (256*r) hh
    have hrh := Nat.le_mul_of_pos_left (256*h) hr
    rw [← Nat.mul_assoc, Nat.mul_comm r 256] at hrh
    rcases hs with rfl|rfl <;> refine ⟨rfl,?_,?_,List.Pairwise.filter _ ?_,by simp [tensor]⟩
    all_goals first
      | solve | simp [tensor,Tmap.align,hr,hh]
      | solve | simp [tensor,Tmap.align,Nat.mul_assoc,Nat.mul_mod]
      | simp [tensor,Tmap.align,Nat.mul_comm r 256,Nat.mul_comm h 256,Nat.mul_comm h (256*r),
          show r*(256*h) = 256*r*h by ring]; omega
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rcases hs with rfl|rfl <;> simp [extent,tensor] <;> ring

private theorem buffer_loc {ℓ : KLaunch} {p n a al : Nat}
    (hw : ℓ.Buffer p n) (hl : p ≤ a) (hu : a < p+n) (ha : a % al = 0) :
    (ℓ.allocLoc al a).isSome := by
  obtain ⟨A,hm,hb,he⟩ := hw
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hm
  rw [KLaunch.allocLoc,ite_eq_left ha,List.findSome?_isSome_iff]
  refine ⟨(A,k), List.mk_mem_zipIdx_iff_getElem?.mpr hk, ?_⟩
  simp [show A.base ≤ a by omega, show a < A.base + A.size by omega]

/-- No remainder in a product of whole batches. -/
theorem batches_of_count {ℓ : KLaunch} {nb : Nat} (hp : 0 < blocks ℓ * heads ℓ)
    (hm : tiles ℓ = blocks ℓ * heads ℓ * nb) : batches ℓ = nb := by
  rw [batches,hm]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm nb]; omega
  · rw [Nat.succ_mul, Nat.mul_comm nb]; omega

/-- For two colliding vectors, take the absolute head and batch displacements.
Their separate offsets are at least as close as the original vector starts.
Conversely, an overlap on the axes gives actual colliding rows. This covers
arbitrary stride orders, padding and singleton axes. -/
theorem lse_spacing_iff (m nh nb H B : Nat) :
    (∀ i < nh, ∀ j < nb, 0 < i+j → Front.Apart (H*i) m (B*j) m) ↔
    ∀ r < m, ∀ h < nh, ∀ b < nb, ∀ r' < m, ∀ h' < nh, ∀ b' < nb,
      r + H*h + B*b = r' + H*h' + B*b' → r = r' ∧ h = h' ∧ b = b' := by
  constructor
  · intro sep r hr h hh b hb r' hr' h' hh' b' hb' he
    by_cases same : h = h' ∧ b = b'
    · obtain ⟨rfl,rfl⟩ := same
      omega
    have gap := sep (h-h'+(h'-h)) (by omega) (b-b'+(b'-b)) (by omega) (by omega)
    simp only [Front.Apart,Nat.mul_add,Nat.mul_sub] at gap
    omega
  · intro distinct i hi j hj pos
    unfold Front.Apart
    by_contra gap
    have := distinct (B*j-H*i) (by omega) i hi 0 (by omega)
      (H*i-B*j) (by omega) 0 (by omega) j hj (by simp only [Nat.mul_zero]; omega)
    omega

#print axioms lse_spacing_iff

namespace Host.Range

variable (hx : x.Range)
include hx

theorem blocks_pos : 0 < x.qBlocks := by
  have := hx.rows.1
  unfold qBlocks
  omega

theorem count_pos : 0 < x.count := Nat.mul_pos (Nat.mul_pos hx.blocks_pos hx.heads_pos) hx.batches_pos

theorem count_lt : x.count < 2^31 := by have := hx.grid; have := hx.schedule; omega

theorem head_lt : x.nh < 2^31 := by
  exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ hx.blocks_pos).trans
    (Nat.le_mul_of_pos_right _ hx.batches_pos)) hx.count_lt

theorem rows_fit : x.qBlocks * 256 ≤ 2^31 := by
  have := hx.rows.2
  unfold qBlocks
  omega

theorem seqQ_eq : seqQ (launch x) = x.sq := by
  change (x.sq + 2^32 * (x.unused 0 % 256^12)) / 1 % 256^4 = _
  have := hx.rows.2
  omega

theorem seqK_eq : arg (launch x) 1 0 4 = x.sk := by
  change (x.sk + 2^32 * (x.unused 1 % 256^12)) / 1 % 256^4 = _
  have := hx.keys.2
  omega

theorem tiles_eq : tiles (launch x) = x.count := by
  change x.count / 1 % 256^4 = _
  have := hx.count_lt
  omega

theorem blocks_eq : blocks (launch x) = x.qBlocks ∧ Divider (launch x) 12 :=
  divider_of (pad := x.unused 12 % 256^2) rfl hx.blocks_pos
    (by have := hx.rows_fit; omega) (Nat.mod_lt _ (by decide))

theorem heads_eq : heads (launch x) = x.nh ∧ Divider (launch x) 14 :=
  divider_of (pad := x.unused 14 % 256^2) rfl hx.heads_pos
    (by have := hx.head_lt; omega) (Nat.mod_lt _ (by decide))

theorem batches_eq : batches (launch x) = x.nb := by
  apply batches_of_count
  · rw [hx.blocks_eq.1,hx.heads_eq.1]
    exact Nat.mul_pos hx.blocks_pos hx.heads_pos
  · rw [hx.tiles_eq,hx.blocks_eq.1,hx.heads_eq.1]; rfl

private theorem lse_lt : x.lse < 2^64 := by
  obtain ⟨A,ha,_,hn⟩ := hx.lse.2 0 hx.heads_pos 0 hx.batches_pos
  have := (hx.addresses A ha).1
  have := hx.rows.1
  simp only [lseVector,Nat.mul_zero,Nat.add_zero] at hn
  omega

theorem lse_eq (r h b : Nat) :
    lseAt (launch x) r h b = x.lseVector h b + 4*r := by
  let w := x.lse + 2^64 * (x.unused 4 % 256^16) + 2^192 * x.lseHead + 2^256 * x.lseBatch
  change w / 1 % 256^8 + 4 * (r + w / 256^24 % 256^8 * h + w / 256^32 % 256^8 * b) = _
  have := hx.lse_lt
  have := hx.widths
  rw [show w / 1 % 256^8 = x.lse by omega, show w / 256^24 % 256^8 = x.lseHead by omega,
    show w / 256^32 % 256^8 = x.lseBatch by omega]
  unfold lseVector
  omega

private theorem allocated {i : Nat} (hi : i ∈ [5,6,7,8]) :
    ((launch x).allocLoc 16 (x.view i).base).isSome := by
  have hr : 0 < mapRows x.sq x.sk i := by unfold mapRows; split; exact hx.keys.1; exact hx.rows.1
  have row : x.Row i (x.view i).base := by
    refine ⟨0,0,0,?_⟩
    simp [Out.elemAddr,Host.view,tensor,hr,hx.heads_pos,hx.batches_pos]
  have buf : (launch x).Buffer (x.view i).base 256 := by
    rw [show [5,6,7,8] = [5,6,7] ++ [8] by rfl, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact KLaunch.Written.buffer (hx.inputs _ hi _ row)
    · exact hx.output _ row
  exact buffer_loc buf le_rfl (by omega) (hx.aligned i hi)

theorem fits : ∀ p ∈ (paramLayout.map Prod.snd).zip (launch x).args, p.2 < 256 ^ p.1 := by
  have hq := (divider_spec hx.blocks_pos (by have := hx.rows_fit; omega)
    (x.unused 12 % 256^2) (Nat.mod_lt _ (by decide))).1
  have hh := (divider_spec hx.heads_pos (by have := hx.head_lt; omega)
    (x.unused 14 % 256^2) (Nat.mod_lt _ (by decide))).1
  have := hx.rows.2
  have := hx.keys.2
  have := hx.lse_lt
  have := hx.widths
  have := hx.count_lt
  simp only [paramLayout, launch, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left, List.forall_mem_cons, List.not_mem_nil, forall_false, implies_true, and_true]
  repeat' apply And.intro
  all_goals omega

/-- Both forward schedulers use the same maps, allocation checks and block
directives. Each supplies its grid, argument vector and parameter layout. -/
theorem admits_at {grid : Nat × Nat × Nat} {args : List Nat} {layout : List (Nat × Nat)}
    (hp : d.params.map (fun v => (v.base,v.size)) = layout)
    (hg : d.V.vars.all (·.space != .global) = true)
    (he : d.dirs = [.reqntid (512,1,1), .minnctapersm 1, .maxnreg 128] ∧ d.peers = false)
    (slots : ∀ i ∈ [5,6,7,8], layout[i]? = some (2^18 * (i+1),128))
    (size : 0 < grid.1 ∧ grid.1 < 2^31 ∧ 0 < grid.2.1 ∧ grid.2.1 ≤ 65535 ∧ 0 < grid.2.2 ∧ grid.2.2 ≤ 65535)
    (len : args.length = layout.length)
    (fits : ∀ p ∈ (layout.map Prod.snd).zip args, p.2 < 256 ^ p.1)
    (desc : ∀ i ∈ [5,6,7,8], args[i]? = some (x.unused i % 256 ^ 128)) :
    ({launch x with grid, args} : KLaunch).Admits d := by
  have hsize : d.params.map (·.size) = layout.map Prod.snd := by
    rw [← hp, List.map_map]; rfl
  refine ⟨⟨size.2.1, size.2.2.2.1, size.2.2.2.2.2⟩, ?_, ?_, ?_, fun A hA => (hx.addresses A hA).1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [launch]
  · have h := congrArg List.length hsize
    rw [List.length_map,List.length_map] at h
    exact len.trans h.symm
  · intro p n hm
    apply fits (p.size,n)
    rw [← hsize,List.zip_map_left]
    exact List.mem_map_of_mem hm
  · intro k k' A A' hk hk' hne
    obtain ⟨hk₁,rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨hk₂,rfl⟩ := List.getElem?_eq_some_iff.mp hk'
    have disj := List.pairwise_iff_getElem.mp hx.disjoint
    rcases Nat.lt_or_gt_of_ne hne with h|h
    · exact disj k k' hk₁ hk₂ h
    · exact Or.symm (disj k' k hk₂ hk₁ h)
  · intro A hA c t n hn hu
    obtain ⟨_,hs,hl⟩ := hx.addresses A hA
    unfold Front.Apart at hs hl
    have ns : ¬(sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol ((launch x).clusters).shape * PTX.ctaSharedWindow) := by
      simp only [launch, PTX.vol, Nat.one_mul]; omega
    have nl : ¬(localGeneric ≤ n ∧ n - localGeneric < slotSpace) := by simp only [slotSpace]; omega
    have empty : d.V.vars.filter (·.space == .global) = [] := by
      simpa [List.filter_eq_nil_iff, List.all_eq_true] using hg
    rw [Vars.locateIn_generic, ite_eq_right ns, ite_eq_right nl, d.vars_locate _ (by decide)]
    simp [Vars.locate, empty]
  · simp only [launch, List.pairwise_map]
    decide
  · intro p hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    refine ⟨hx.layout i hi, ?_, hx.allocated hi⟩
    have hpi : (d.params.map fun v => (v.base,v.size))[i]? = some (2^18 * (i+1),128) := by
      rw [hp]
      exact slots _ hi
    rw [List.getElem?_map] at hpi
    obtain ⟨q,hq,hqe⟩ := Option.map_eq_some_iff.mp hpi
    obtain ⟨hb,hs⟩ := Prod.mk.inj hqe
    refine ⟨q, _, List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hq, desc i hi⟩), by rw [hb], by rw [hb,hs], ?_⟩
    have h := hx.descriptors i hi
    change x.mapOf (bits _ (8 * (paramGeneric + 2^18 * (i+1) - paramGeneric - q.base)) (8 * 128)) = some (x.view i)
    rwa [hb, Nat.add_sub_cancel_left, Nat.sub_self, Nat.mul_zero, bits, Nat.pow_zero, Nat.div_one, Nat.pow_mul,
      Nat.mod_mod]
  · rw [he.1,he.2]
    refine ⟨?_, Nat.succ_pos _, ⟨one_dvd _, one_dvd _, one_dvd _⟩, Nat.le_add_left 1 31, nofun, by simp [PTX.EntryDir.Meets, launch]⟩
    exact Nat.mul_pos (Nat.mul_pos size.1 size.2.2.1) size.2.2.2.2.1

theorem admits (hd : decodeKernelText text = .ok d) : (launch x).Admits d := by
  have hp := params_of
  have hg := no_globals
  have he := fa4_dirs
  rw [hd] at hp hg he
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp hg he
  have hgrid : x.g < 2^31 := by have := hx.schedule; have := hx.count_pos; omega
  exact hx.admits_at (grid := (launch x).grid) hp hg ⟨he.1,he.2.1⟩ (by decide)
    ⟨hx.grid,hgrid,by simp [launch]⟩ rfl hx.fits fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> rfl

/-! ## All the host's launches satisfy the contract -/

/-- The part of the launch contract that depends only on the buffers and
their parameters. The scheduler can change the grid and the other arguments. -/
theorem forward {grid : Nat × Nat × Nat} {args : List Nat}
    (ha : ({launch x with grid, args} : KLaunch).Admits d)
    (hm : ∀ {i}, i ∈ [5,6,7,8] → mapAt (launch x) d i = some (x.view i))
    (sq : seqQ {launch x with grid, args} = x.sq)
    (lse : ∀ r h b, lseAt {launch x with grid, args} r h b = x.lseVector h b + 4*r) :
    Forward {launch x with grid, args} d x.qBlocks x.nh x.nb := by
  have view {i : Nat} (hi : i ∈ [5,6,7,8]) :
      mapAt {launch x with grid, args} d i = some (x.view i) := hm hi
  have hin (i : Nat) (hi : i ∈ [5,6,7]) := view (i := i) (List.mem_append_left [8] hi)
  have ho := view (i := 8) (by simp)
  refine ⟨ha,rfl,rfl,le_refl _,?_,?_,?_,by rw [ho]; simp [Host.view,tensor],hx.rows_fit,?_,?_⟩
  · exact fun i hi => ⟨x.view i,hm hi,rfl,rfl,rfl⟩
  · intro i hi m hm' n hn
    obtain rfl : m = x.view i := Option.some.inj ((Option.mem_def.mp hm').symm.trans (hin i hi))
    obtain ⟨p,row,lo,up⟩ := Host.row_of_reaches hn
    have hw := hx.inputs i hi p row
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (buffer_loc (KLaunch.Written.buffer hw) lo up (Nat.mod_one _))
    have loc : ({launch x with grid, args} : KLaunch).allocLoc 1 n = some l := hl
    rw [Holds,loc,Option.any_some,bne_iff_ne]
    exact KLaunch.Written.init ha hw ⟨lo,up⟩ hl
  · rw [ho]
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · intro n hn
      obtain ⟨p,row,lo,up⟩ := Host.row_of_reaches hn
      exact buffer_loc (hx.output p row) lo up (Nat.mod_one _)
    · intro i hi
      rw [hin i hi]
      simp only [Option.some.injEq, forall_eq']
      intro n hn hn'
      obtain ⟨p,row,lo,up⟩ := Host.row_of_reaches hn
      obtain ⟨q,row',lo',up'⟩ := Host.row_of_reaches hn'
      rcases hx.separate p row i hi q row' with h|h <;> omega
  · rw [sq]
    intro r hr h hh b hb
    rw [lse]
    have ha : x.lseVector h b % 4 = 0 := by
      unfold lseVector
      have := hx.lse.1
      omega
    refine ⟨by omega,fun j hj => buffer_loc (hx.lse.2 h hh b hb) (by omega) (by omega) (Nat.mod_one _),?_⟩
    intro i hi'
    rw [view hi']
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    intro j hj hn
    obtain ⟨p,row,lo,up⟩ := Host.row_of_reaches hn
    rcases hx.apart h hh b hb i hi' p row with h|h <;> omega
  · rw [sq]
    intro r hr h hh b hb r' hr' h' hh' b' hb' he
    rw [lse,lse] at he
    apply (lse_spacing_iff ..).mp hx.spacing r hr h hh b hb r' hr' h' hh' b' hb'
    unfold lseVector at he
    omega

theorem contract (hd : decodeKernelText text = .ok d) : Contract (launch x) d := by
  refine ⟨?_,rfl,⟨hx.blocks_eq.2,hx.heads_eq.2⟩,by rw [hx.tiles_eq]; exact hx.schedule⟩
  rw [hx.blocks_eq.1,hx.heads_eq.1,hx.batches_eq]
  exact hx.forward (grid := (launch x).grid) (args := (launch x).args)
    (hx.admits hd) (@Host.mapAt_launch d hd x) hx.seqQ_eq hx.lse_eq

#print axioms contract

end Host.Range

end Lachesis.FA4
