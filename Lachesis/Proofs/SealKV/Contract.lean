import Proofs.SealKV.Decode
import Proofs.Kit.Host

/-!
# Host contract for SealKV's narrow merge

Source references are to Dao-AILab/sealkv-kv-quant-inference at c8b0bc8.
The launcher assigns one warp to each query row
(`sealkv/csrc/k4v4_decode.cu:1568–1586`). The split decoder supplies the
piece table and workspace on the same stream. The contract describes
the bytes already present when the merge starts.
-/

namespace Lachesis.SealKV

open Front

/-- Batch size, number of decode warps and number of slots in the cache pool. -/
structure Shape where
  batches : Nat
  warps : Nat
  cacheSlots : Nat

variable (ℓ : KLaunch)

def op : Nat := ℓ.arg 0
def lse : Nat := ℓ.arg 1
def ptab : Nat := ℓ.arg 2
def output : Nat := ℓ.arg 3
def rows : Nat := ℓ.arg 4
def heads : Nat := ℓ.arg 5
def group : Nat := ℓ.arg 6
def seqLens : Nat := ℓ.arg 7
def hostLen : Nat := ℓ.arg 8
def slotMap : Nat := ℓ.arg 9

def batch (r : Nat) : Nat := r / (heads ℓ * group ℓ)
def headRow (r : Nat) : Nat := r / group ℓ
def query (r : Nat) : Nat := r % group ℓ

/-- Without a slot map, the batch row is its own cache slot
(`sealkv/csrc/k4v4_decode.cu:309–311`). -/
def cacheSlot (b : Nat) : Nat :=
  if slotMap ℓ = 0 then b else ℓ.word (slotMap ℓ + 4 * b)

def lengthWord (b : Nat) : Nat :=
  if seqLens ℓ = 0 then hostLen ℓ else ℓ.word (seqLens ℓ + 4 * cacheSlot ℓ b)

def liveBatch (b : Nat) : Prop := 0 < toInt 32 (lengthWord ℓ b)

/-- One 16-byte table entry per batch row and KV head. -/
def tableEntry (bh : Nat) : Nat := ptab ℓ + 16 * bh

def firstWarp (bh : Nat) : Nat := ℓ.word (tableEntry ℓ bh)
def pieceCount (bh : Nat) : Nat := ℓ.word (tableEntry ℓ bh + 4)
def firstParity (bh : Nat) : Nat := ℓ.word (tableEntry ℓ bh + 8)

def pieceSlot (bh p : Nat) : Nat :=
  2 * (firstWarp ℓ bh + p) + if p = 0 then firstParity ℓ bh else 0

def pieceRow (r p : Nat) : Nat := pieceSlot ℓ (headRow ℓ r) p * group ℓ + query ℓ r
def lseAddr (r p : Nat) : Nat := lse ℓ + 4 * pieceRow ℓ r p
def opAddr (r p : Nat) : Nat := op ℓ + 512 * pieceRow ℓ r p
def outAddr (r : Nat) : Nat := output ℓ + 256 * r

/-- PTX f32 negative infinity, the decode's marker for a fully masked piece. -/
def maskedWord : Nat := 0xff800000

def splitRow (r : Nat) : Prop :=
  r < rows ℓ ∧ liveBatch ℓ (batch ℓ r) ∧ 1 < toInt 32 (pieceCount ℓ (headRow ℓ r))

/-- The host has written an int32 or f32 word at this address. -/
structure Word (ℓ : KLaunch) (a : Nat) : Prop where
  holds : ℓ.Holds a 4 (ℓ.word a)
  width : ℓ.word a < 2^32

theorem Word.written {ℓ : KLaunch} {a : Nat} (h : Word ℓ a) : ℓ.Written a 4 := by
  obtain ⟨A,hm,hlo,hhi,hb⟩ := h.holds
  refine ⟨A,hm,hlo,hhi,fun j hj => ?_⟩
  have he := hb j hj
  cases h : A.init (a-A.base+j) with
  | none => simp [h] at he
  | some x => rfl

/-- Obligations of the host and the preceding split decode
(`sealkv/csrc/k4v4_decode.cu:1313–1327,1360–1407,1568–1586` and
`sealkv/kernels/k4v4.py:76–89`). -/
structure Contract (d : KDecoded) (s : Shape) : Prop where
  /-- Ordinary legal launch and argument widths, with disjoint allocations
  outside the declared variables. -/
  admits : ℓ.Admits d
  /-- Clusters of one CTA (S:1681–1685); a launch at another cluster shape is not covered. -/
  cluster : ℓ.cluster = (1, 1, 1)
  /-- A B300 launch, one-dimensional blocks and grid, no dynamic shared
  memory and only scalar kernel parameters. -/
  arch : ℓ.arch = Env.b300
  block : ℓ.block = (256, 1, 1)
  grid : ℓ.grid = ((rows ℓ + 7) / 8, 1, 1)
  dynamic : ℓ.dyn = 0
  maps : ℓ.maps = []
  /-- The host's `(rows * 32 + 255) / 256` fits signed int32. This also
  bounds the device's linear warp index, including the padding warps. -/
  gridRange : rows ℓ * 32 + 255 < 2^31
  /-- One dimension for each query head of a KV head; the launcher passes
  the product as `rows`. The device divides by both group and heads × group. -/
  rowShape : 0 < s.batches ∧ 0 < heads ℓ ∧ 0 < group ℓ ∧
    rows ℓ = s.batches * (heads ℓ * group ℓ)
  /-- The workspace size uses the split decode's total warp count.
  The signed slot arithmetic includes the loop's post-increment. -/
  warpRange : 0 < s.warps ∧ 2 * s.warps + 4 < 2^31
  /-- Capacities in bytes for `Op [2W,R,128]`, `Lse [2W,R]`,
  `PTab [B,Hkv,4]` and the BF16 output `O [rows,128]`. -/
  opBuffer : ℓ.Buffer (op ℓ) (512 * (2 * s.warps * group ℓ))
  lseBuffer : ℓ.Buffer (lse ℓ) (4 * (2 * s.warps * group ℓ))
  tableBuffer : ℓ.Buffer (ptab ℓ) (16 * (s.batches * heads ℓ))
  outputBuffer : ℓ.Buffer (output ℓ) (256 * rows ℓ)
  opAlignment : op ℓ % 16 = 0
  lseAlignment : lse ℓ % 4 = 0
  tableAlignment : ptab ℓ % 16 = 0
  outputAlignment : output ℓ % 4 = 0
  /-- With a sequence-length array, every selected slot is a nonnegative
  int32 index in that array, and its length word was written. If a slot
  map is present, its selected word was written too. -/
  lengths : seqLens ℓ ≠ 0 → ∀ b < s.batches,
    (slotMap ℓ ≠ 0 → slotMap ℓ % 4 = 0 ∧ Word ℓ (slotMap ℓ + 4 * b)) ∧
    cacheSlot ℓ b < s.cacheSlots ∧ cacheSlot ℓ b < 2^31 ∧
    seqLens ℓ % 4 = 0 ∧ Word ℓ (seqLens ℓ + 4 * cacheSlot ℓ b)
  /-- Only positive-length batch rows have a table entry. The decoder
  initializes its fourth word to zero, and the PTX loads the whole vector. -/
  tableWritten : ∀ b < s.batches, liveBatch ℓ b → ∀ h < heads ℓ,
    ∀ i < 4, Word ℓ (tableEntry ℓ (b * heads ℓ + h) + 4*i)
  /-- The table selects at most the decode's available warps. A row with
  at most one piece returns without inspecting the warp or parity. -/
  pieces : ∀ r, splitRow ℓ r →
    firstParity ℓ (headRow ℓ r) < 2 ∧
    firstWarp ℓ (headRow ℓ r) + pieceCount ℓ (headRow ℓ r) ≤ s.warps
  /-- The decode initialized each selected LSE word and the value vector of
  each unmasked piece. Unused workspace may contain unwritten bytes. -/
  piecesWritten : ∀ r, splitRow ℓ r → ∀ p < pieceCount ℓ (headRow ℓ r),
    Word ℓ (lseAddr ℓ r p) ∧
    (ℓ.word (lseAddr ℓ r p) ≠ maskedWord → ℓ.Written (opAddr ℓ r p) 512)
  /-- Output is disjoint from the read-only views, even if a caller puts
  several views into a single allocation. The optional views are used
  only when a sequence-length pointer is present. -/
  outputApart : Apart (output ℓ) (256 * rows ℓ) (op ℓ) (512 * (2 * s.warps * group ℓ)) ∧
    Apart (output ℓ) (256 * rows ℓ) (lse ℓ) (4 * (2 * s.warps * group ℓ)) ∧
    Apart (output ℓ) (256 * rows ℓ) (ptab ℓ) (16 * (s.batches * heads ℓ)) ∧
    (seqLens ℓ ≠ 0 →
      Apart (output ℓ) (256 * rows ℓ) (seqLens ℓ) (4 * s.cacheSlots) ∧
      (slotMap ℓ ≠ 0 → Apart (output ℓ) (256 * rows ℓ) (slotMap ℓ) (4 * s.batches)))

/-- The installed global declarations are below the first special address window. -/
def GlobalsBelow (d : KDecoded) : Prop :=
  ∀ v ∈ d.V.vars, v.space = .global → v.base + v.size ≤ sharedGeneric

instance (d : KDecoded) : Decidable (GlobalsBelow d) := by unfold GlobalsBelow; infer_instance

end Lachesis.SealKV
