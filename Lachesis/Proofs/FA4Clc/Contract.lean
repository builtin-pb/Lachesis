import Proofs.FA4.Contract
import Proofs.FA4Clc.Decode

/-!
# Launches of FlashAttention-4's causal forward kernel

The host uses one CTA per cluster (the contract's `cluster`), 512 threads per
CTA, bf16 inputs and head dimension 128. At this shape each rank-zero `mapa`
names the issuing CTA.

Each CTA begins with its own tile. At K:fa4-clc-causal:785 the load warp asks
to cancel a cluster that has yet to start. The CTA's roles read the response
from offset 2352. On success the working roles decode the returned coordinates
just as they decoded their own. On failure they leave the tile loop. A
cancelled cluster has no records and contributes to no running CTA's barriers.

The scheduler groups head and batch pairs into L2 sections and visits query
blocks in reverse order. The causal mask then gives each tile its own number
of key blocks. The contract leaves the sequence lengths open, including
queries longer than the keys. It also leaves open the strides, swizzle, scale
word, unused arguments and section width.
-/

namespace Lachesis.FA4Clc

open Lachesis Lachesis.Front
open Lachesis.FA4 (arg mapAt Divider)

/-- The file's text. -/
def text : String := include_str "../../../kernels/fa4-clc-causal.ptx"

/-! ## Reading a launch -/

/-- The scheduler's sizes the kernel reads (K:fa4-clc-causal:245–248, :434–437, :934–936, :1828–1830, :6143–6146): the
query blocks of 256 rows (parameter 14, upstream's `num_block`), the heads (parameter 15, `num_head`) and a section's
pair width (parameter 17, `l2_minor`). The batches are the grid's `z`, the count the host's grid `(num_block,
num_head, num_batch)` and its sizes are computed for (the kernel reads no batch count); the head·batch pairs and the
tiles follow. -/
def blocks (ℓ : KLaunch) : Nat := arg ℓ 14 0 4
def heads (ℓ : KLaunch) : Nat := arg ℓ 15 0 4
def minor (ℓ : KLaunch) : Nat := arg ℓ 17 0 4
def batches (ℓ : KLaunch) : Nat := ℓ.grid.2.2
def pairs (ℓ : KLaunch) : Nat := heads ℓ * batches ℓ
def tiles (ℓ : KLaunch) : Nat := blocks ℓ * pairs ℓ

/-! ## The contract -/

/-- **The launches fa4-clc-causal's claim covers**: the front end's, and what `Safe` needs that FA4's host launcher
(CuTe DSL's `FlashAttentionForwardSm100`, causal, `use_clc_scheduler`, `SingleTileLPTScheduler`) guarantees: the
premises FlashAttention-4's forward kernels share (`FA4.Forward`, `Proofs/FA4/Contract.lean`) at this kernel's query
blocks, heads and batches, and its scheduler's own. Each field cites the lines needing it and what goes wrong without
it; the shared premises' fa4-1cta lines (`FA4.Forward`'s fields) have these counterparts here:
* `admits`: the same directives (K:fa4-clc-causal:39–40, `dirs_of`), so 512 threads a CTA (`block_of`).
* `cluster`: one CTA a cluster, as the scheduler's grid (`grid`).
* `arch`: `.target sm_103a` (K:fa4-clc-causal:2); the MMAs (K:fa4-clc-causal:1123–1125 and on, instruction descriptor
  `0x8200490`, K:fa4-clc-causal:969) have no arithmetic elsewhere (`arch_needed`).
* `smem`: the same footprint, the barriers and the response slot from offset 0 (K:fa4-clc-causal:90–224, the slot at
  2352) to the K/V ring's third stage, which ends at `134144 + 3 · 32768 = 232448` (K:fa4-clc-causal:540–548, :651–659,
  :702–753; `ring_end`).
* `maps`: each fill expects 32768 bytes, two 16 KiB boxes (K:fa4-clc-causal:528–548, :565–581, :603–620, :640–659,
  :689–710, :734–753); O's store reads its box from 16 KiB staging (K:fa4-clc-causal:309–325).
* `inputs`: the loads at K:fa4-clc-causal:540, :548, :573, :581, :612, :620, :651, :659, :702, :710, :745, :753.
* `output`, `columns`: O's store, K:fa4-clc-causal:309–325.
* `rows`: a query block's first row is `256 ·` the reversed block (`shl.b32 … 8`, K:fa4-clc-causal:293–295, :492–496,
  :7517–7518); past `2^31` the O row (K:fa4-clc-causal:309) and LSE's index (K:fa4-clc-causal:7523–7530) are negative.
* `lse`, `lseDistinct`: LSE's stores (K:fa4-clc-causal:7530, :7541) under their guard (K:fa4-clc-causal:7523–7541) at
  parameter 4's pointer and strides (K:fa4-clc-causal:49–51, :7511–7528), every head and batch the decode reaches
  (`sections`). -/
structure Contract (ℓ : KLaunch) (d : KDecoded) : Prop extends FA4.Forward ℓ d (blocks ℓ) (heads ℓ) (batches ℓ) where
  /-- The grid is at most the tile grid along `x` and `y`. FA4's `grid` asked `y = z = 1` (its kernel reads `%ctaid.x`
  alone); this kernel reads all three (`reads_sregs`) and numbers a CTA's tile `(z · heads + y) · blocks + x`, and a
  response's alike (K:fa4-clc-causal:249–250, :438–439, :977–978, :1841–1843, :6158–6160; :367–368, :820–821,
  :1794–1795, :6098–6099, :7575–7576), by its parameters, not by the grid. Past `blocks` along `x`, CTA `(blocks, 0,
  0)` and CTA `(0, 1, 0)` number one tile (`collide`), so two CTAs, or a CTA and the one that cancelled the other, run
  it and store its O (K:fa4-clc-causal:309–325) and LSE (K:fa4-clc-causal:7530, :7541) at the same bytes unordered: a
  **race**; with one head and one batch the extra CTA's index is past the last tile, decoded to a block past the last
  (its O row negative, a copy with no step) or a batch past the last (its LSE store past LSE's elements): **undefined**,
  or a **race** where those bytes are another tile's. Likewise past `heads` along `y` (CTA `(0, heads, 0)` and CTA
  `(0, 0, 1)`). The host's grid is
  `(num_block, num_head, num_batch)` (`_clc_grid_shape`, cluster 1). A response names a cluster of the grid
  (`clcAnswer`), so this bounds every tile a response gives too. -/
  grid : ℓ.grid.1 ≤ blocks ℓ ∧ ℓ.grid.2.1 ≤ heads ℓ
  /-- The scheduler's sizes are the host's for the grid's batches (`SingleTileLPTScheduler.Params.create`): the divisors
  of parameters 18, 20, 22 and 24 are the heads, the section width, a section's tiles (`minor · blocks`) and the
  residual section's width (`max (pairs % minor) 1`), and parameter 26 counts the full sections. These make the
  decode (K:fa4-clc-causal:251–283, and alike in every role; over exact quotients, `dec`, which `dividers` and
  `schedule` make the 32-bit one) number each tile below `tiles` by a distinct block below `blocks` and pair below
  `pairs` (`dec_range`, `dec_inj`, for every size, `Decode.lean`), and each pair by a distinct head below `heads` and
  batch below `batches` (`pair_split`). With a section's width wrong (parameter 20's divisor 1 where
  `minor` is 2, two pairs, two blocks), tile 2 decodes to block 2 and its reversed block `blocks − 1 − 2` is negative
  (`bad_section`): its O row is negative, a copy with no step, **undefined** (K:fa4-clc-causal:295, :309); with
  parameter 26 one too many, a residual section's pairs decode past the last batch, its LSE store past LSE's elements,
  at no allocation's byte, **undefined**, or at another tile's, a **race** (K:fa4-clc-causal:7530, :7541). Any section
  width is left open: the host's is a power of two from the L2 size, or `num_head · num_batch` (`lpt_global`). Stated
  as the host's sizes, a choice: at some shapes a size is unread or any larger one serves (the residual width where
  the pairs fill whole sections, the full width and a section's tiles where one section holds every pair), and only
  the decode restated as a premise would leave those open. -/
  sections : arg ℓ 18 0 4 = heads ℓ ∧ arg ℓ 20 0 4 = minor ℓ ∧ arg ℓ 22 0 4 = minor ℓ * blocks ℓ ∧
    arg ℓ 24 0 4 = max (pairs ℓ % minor ℓ) 1 ∧ arg ℓ 26 0 4 = pairs ℓ / minor ℓ
  /-- FA4's `dividers`, at this kernel's four: parameters 18, 20, 22 and 24 divide by their divisors (`Divider`; the
  divisor at bytes 0–3, the multiplier at 4–7 and the shifts at 8 and 9, read at K:fa4-clc-causal:56–67 and applied at
  :253–283). A wrong divider decodes a tile to a negative block (`FA4.bad_divider`), its O store a copy with no step,
  **undefined**, or two tiles to one block, head and batch, their O and LSE stores a **race**. -/
  dividers : Divider ℓ 18 ∧ Divider ℓ 20 ∧ Divider ℓ 22 ∧ Divider ℓ 24
  /-- The tile index fits a signed word. FA4's `schedule` bounded an index stepped by the grid; here no index is stepped
  (each is a `%ctaid` or a response's, numbered as in `grid`), and the bound is on the tiles: every index is computed
  in 32-bit words (`mad.lo.s32`, K:fa4-clc-causal:249–250 and alike), the dividers are exact below `2^31` only
  (`Divider`), and the section is compared signed (`setp.lt.s32`, K:fa4-clc-causal:260, :376, :449, :829, :988, :1803,
  :1853, :6107, :6170, :7584). Past `2^32` two CTAs number one tile (`wrap`: CTA `(0, 0, 1)` and CTA `(0, 0, 0)` at
  `2^17` blocks and `2^15` heads), a **race** as in `grid`. The host's tile count is an `Int32`. -/
  schedule : tiles ℓ ≤ 2 ^ 31


/-! ## What each premise protects, decided on the kernel -/

/-- The front end decodes the file. -/
theorem decodes : (decodeKernelText text).toOption.isSome = true := by native_decide

/-- The decoded parameters' `.param` slots and sizes: parameter `i` at `2^18·(i+1)`, the maps 128 bytes. -/
def paramLayout : List (Nat × Nat) :=
  [(262144, 16), (524288, 16), (786432, 16), (1048576, 16), (1310720, 40), (1572864, 128), (1835008, 128),
    (2097152, 128), (2359296, 128), (2621440, 4), (2883584, 32), (3145728, 32), (3407872, 4), (3670016, 4),
    (3932160, 4), (4194304, 4), (4456448, 4), (4718592, 4), (4980736, 12), (5242880, 4), (5505024, 12), (5767168, 4),
    (6029312, 12), (6291456, 4), (6553600, 12), (6815744, 4), (7077888, 4), (7340032, 12), (7602176, 4), (7864320, 4)]

theorem params_of :
    (decodeKernelText text).toOption.map (fun d => d.params.map fun v => (v.base, v.size)) = some paramLayout := by
  native_decide

/-- The decode declares no `.global` variable. -/
theorem no_globals : (decodeKernelText text).toOption.map (fun d => d.V.vars.all (·.space != .global)) = some true := by
  native_decide

/-- The entry's directives, and its `tcgen05` unpaired: no CTA needs a peer. -/
theorem dirs_of : (decodeKernelText text).toOption.map (fun d => (d.dirs,d.peers,d.paired)) =
    some ([.reqntid (512, 1, 1), .minnctapersm 1, .maxnreg 128], false, false) := by
  native_decide

theorem single_of {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    d.peers = false ∧ d.paired = false := by
  have h := FA4.of_decode dirs_of hd
  exact ⟨congrArg (·.2.1) h,congrArg (·.2.2) h⟩

theorem block_of {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d) (ha : ℓ.Admits d) :
    ℓ.block = (512, 1, 1) :=
  FA4.block_of_dirs (congrArg Prod.fst (FA4.of_decode dirs_of hd)) ha

/-- Both uniform-branch counters and the count of float operations read as unfused are zero. -/
theorem warnings : (decodeKernelText text).toOption.map
    (fun d => (d.warned.uni, d.warned.guardedUni, d.warned.unfused)) = some (0, 0, 0) := by native_decide

/-- `grid`: the kernel reads its place in all three axes and no grid size (no `%nctaid`). -/
theorem reads_sregs :
    (decodeKernelText text).toOption.map (·.sregs) = some [.tid .x, .ctaid .x, .ctaid .y, .ctaid .z] := by
  native_decide

/-- What stays open: the parameters the kernel's `ld.param`s read are 0, 1, 4, 9, 14, 15, 17, 18, 20, 22, 24 and 26
(the maps' parameters are read by their address only, `cvta.param`); 2, 3, 10–13, 16, 19, 21, 23, 25 and 27–29 are
never read. -/
theorem params_read : (decodeKernelText text).toOption.map (fun d =>
    (List.range d.params.length).filter fun i => d.body.any fun (_, ins) => match ins with
      | .ld _ (.sp .param) _ _ (.imm a) => (d.params[i]?).any fun q => decide (q.base ≤ a ∧ a < q.base + q.size)
      | _ => false) = some [0, 1, 4, 9, 14, 15, 17, 18, 20, 22, 24, 26] := by
  native_decide

/-- The load warp has the only cancellation site (K:fa4-clc-causal:785). -/
theorem one_cancel : (decodeKernelText text).toOption.map (fun d =>
    (d.body.countP fun p => match p.2 with | .tryCancel .. => true | _ => false,
      d.body.any fun p => match p.2 with | .ldNc .. => true | _ => false)) = some (1, false) := by
  native_decide

/-- A launch of one CTA with `n` bytes of dynamic shared memory. -/
def probe (n : Nat) : KLaunch :=
  { grid := (1, 1, 1), block := (512, 1, 1), dyn := n, args := List.replicate 30 0, allocs := [] }

/-- `smem`: the ring's last byte, at offset 232447 of the dynamic array (window address 1024, the decode's), is a byte
at 232448 bytes of dynamic shared memory and none at 232447. -/
theorem ring_end : (decodeKernelText text).toOption.map (fun d =>
    ((((probe 232447).env d 0 0).bytes (.sp .shared) 1 1 (1024 + 232447)).isSome,
      (((probe 232448).env d 0 0).bytes (.sp .shared) 1 1 (1024 + 232447)).isSome)) = some (false, true) := by
  native_decide

/-- `arch`: the kernel's QKᵀ MMA form (instruction descriptor `0x8200490`, bf16, K:fa4-clc-causal:969) has arithmetic
on the B300 and none on an architecture the records do not measure. -/
theorem arch_needed : (IDesc.of 0x8200490).map (fun q =>
    let x : Mma := { toIDesc := q, kind := .f16, aTmem := false, d := 0, a := 0, b := 0, accumulate := false,
                     masks := [] }
    ((x.arith 0).isSome, (x.arith Env.b300).isSome)) = some (false, true) := by
  native_decide

/-- `grid`: past `blocks` along `x`, CTA `(blocks, 0, 0)` numbers the tile CTA `(0, 1, 0)` does, `(z · heads + y) ·
blocks + x` (K:fa4-clc-causal:249–250). -/
theorem collide (b h : Nat) : (0 * h + 0) * b + b = (0 * h + 1) * b + 0 := by simp

/-- `schedule`: at `2^17` blocks and `2^15` heads, CTA `(0, 0, 1)`'s index `2^32` wraps in a 32-bit word to CTA `(0, 0,
0)`'s. -/
theorem wrap : ((1 * 2 ^ 15 + 0) * 2 ^ 17 + 0) % 2 ^ 32 = ((0 * 2 ^ 15 + 0) * 2 ^ 17 + 0) % 2 ^ 32 := by decide

/-- `sections`: at two blocks, two pairs and a section width of 2 (a section's tiles `2 · 2 = 4`, one full section),
tile 2's section `2 / 4 = 0` is full, so its block is its offset over parameter 20's divisor: over 1 (wrong) block 2,
reversed `2 − 1 − 2 = −1`; over 2 (`minor`) block 1, reversed 0. -/
theorem bad_section : 2 / (2 * 2) < 2 / 2 ∧ (2 : Int) - 1 - ((2 % (2 * 2) / 1 : Nat) : Int) = -1 ∧
    (2 : Int) - 1 - ((2 % (2 * 2) / 2 : Nat) : Int) = 0 := by decide

/-- The map at each parameter, from the decoded slots (`params_of`, `FA4.mapAt_layout`). -/
theorem mapAt_eq {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (i : Nat) :
    mapAt ℓ d i = ((paramLayout.map Prod.fst)[i]?).bind fun b => ℓ.maps.lookup (paramGeneric + b) :=
  FA4.mapAt_layout (FA4.of_decode params_of hd) ℓ i

#print axioms decodes
#print axioms block_of
#print axioms reads_sregs
#print axioms params_read
#print axioms one_cancel
#print axioms ring_end
#print axioms arch_needed
#print axioms collide
#print axioms wrap
#print axioms bad_section
#print axioms warnings
#print axioms single_of

end Lachesis.FA4Clc
