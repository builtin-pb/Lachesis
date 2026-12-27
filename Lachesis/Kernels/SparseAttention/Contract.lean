import Kernels.SparseAttention.Text
import Proofs.Kit.Sample

/-!
# FlashMLA, sparse prefill with a 64-head buffer

One launch. The table already contains physical slots. Its entries need not be sorted or distinct.
Only positions before the row's length whose slot is in the cache contribute. See host.md for the
producer, optional head padding and the provenance of the launch.
-/

namespace Lachesis.SparseAttention
open Front

inductive Arr | q | kv | ids | len | out | mx | lse
  deriving DecidableEq

/-- The second parameter contains the four tensor maps. -/
def place (off : Nat) := paramGeneric + 2 * slotSize + off

section
variable (k : KLaunch)

def field (off bytes : Nat) := (k.arg 0).field off bytes
def rows := k.grid.1
def pool := field k 4 4
def scale2 := field k 32 4

def Arr.addr : Arr → Nat
  | q => ((k.maps.lookup (place 128)).map (·.base)).getD 0
  | kv => field k 48 8
  | ids => field k 56 8
  | len => field k 72 8
  | out => ((k.maps.lookup (place 896)).map (·.base)).getD 0
  | mx => field k 112 8
  | lse => field k 120 8

def Arr.size : Arr → Nat
  | q => rows k * 73728
  | kv => pool k * 1152
  | ids => rows k * 8192
  | len => rows k * 4
  | out => rows k * 65536
  | mx | lse => rows k * 256

def count (r : Nat) := k.word (Arr.len.addr k + 4 * r)
def tiles (r : Nat) := max 2 ((count k r + 63) / 64)
def slot (r i : Nat) := k.word (Arr.ids.addr k + 4 * (2048 * r + i))

/-- Negative int32 slots have unsigned value at least 2^31. Count duplicates by position. -/
def selected (r i : Nat) : Bool := i < count k r && slot k r i < pool k

def descriptors (q kv out : Nat) : List (Nat × Tmap) :=
  let heads (base width box pitch : Nat) : Tmap :=
    { base, axes := [⟨width, 2, box, 1⟩, ⟨64, pitch, 64, 1⟩, ⟨rows k, 64 * pitch, 1, 1⟩], span := 2 * box, atom := 16 }
  [(128, heads q 512 64 1152), (512, heads (q+1024) 64 32 1152), (896, heads out 512 64 1024),
   (1152, { base := kv, axes := [⟨512, 2, 64, 1⟩, ⟨pool k, 1152, 1, 1⟩], span := 128, atom := 16 })]

/-- The host's call. The sparse table and counts are written by the preceding remap.
A padding half of Q and vacant cache slots can contain leftover bytes. -/
structure Contract : Prop where
  arch : k.arch = Env.b300
  grid : 0 < rows k ∧ k.grid.2 = (1, 1)
  block : k.block = (384, 1, 1)
  cluster : k.cluster = (1, 1, 1)
  dyn : k.dyn = 230704
  cache : 0 < pool k
  heads : field k 8 4 = 64
  topk : field k 24 4 = 2048
  noSink : field k 64 8 = 0
  lengths : Arr.len.addr k ≠ 0
  strides : field k 88 4 = 576 ∧ field k 96 4 = 2048
  maps : k.maps = (descriptors k (Arr.q.addr k) (Arr.kv.addr k) (Arr.out.addr k)).map fun p => (place p.1, p.2)
  room : ∀ a : Arr, a.size k ≤ 275040 * 2 ^ 20
  buffers : ∀ a : Arr, k.Buffer (a.addr k) (a.size k)
  aligned : ∀ a : Arr, (match a with | .q | .kv | .out => 16 | .ids => 32 | _ => 4) ∣ a.addr k
  apart : ∀ a ∈ [Arr.out, .mx, .lse], ∀ b : Arr, a ≠ b → Apart (a.addr k) (a.size k) (b.addr k) (b.size k)
  indices : k.Written (Arr.ids.addr k) (Arr.ids.size k)
  counts : k.Written (Arr.len.addr k) (Arr.len.size k)
  bounded : ∀ r < rows k, count k r ≤ 2048

end

/-! ## One token, physical slot 64 of two 64-token pages -/

def spots : Arr → Nat
  | .q => 0x7fe93d200000 | .kv => 0x7fe93d400000 | .ids => 0x7fe93d600000 | .len => 0x7fe93d800000
  | .out => 0x7fe93da00000 | .mx => 0x7fe93dc00000 | .lse => 0x7fe93de00000

def numbers : List (Nat × Nat) :=
  [(0,1), (4,128), (8,64), (12,1), (16,576), (20,512), (24,2048), (28,0x3e0a7ab9), (32,0x3e47c895),
   (40,spots .q), (48,spots .kv), (56,spots .ids), (72,spots .len), (80,36864), (84,576),
   (88,576), (92,576), (96,2048), (100,2048), (104,spots .out), (112,spots .mx), (120,spots .lse),
   (128,32768), (132,512), (140,148)]

def sample : KLaunch :=
  let args := (numbers.map fun p => p.2 * 256 ^ p.1).sum
  let base : KLaunch :=
    { grid := (1,1,1), block := (384,1,1), cluster := (1,1,1), dyn := 230704, arch := Env.b300
      leader := fun _ _ _ => 0, policy := fun _ => false, args := [args,0], maps := [], mapOf := mapOfBits
      allocs := [⟨spots .q, 73728, fun _ => some 0⟩, ⟨spots .kv, 147456, fun _ => some 0⟩,
        ⟨spots .ids, 8192, fun i => some (if i = 0 then 64 else if i < 4 then 0 else 255)⟩,
        ⟨spots .len, 4, fun i => some (if i = 0 then 1 else 0)⟩, ⟨spots .out, 65536, fun _ => none⟩,
        ⟨spots .mx, 256, fun _ => none⟩, ⟨spots .lse, 256, fun _ => none⟩] }
  let maps := descriptors base (spots .q) (spots .kv) (spots .out)
  { base with args := [args, (maps.map fun p => mapBits p.2 * 256 ^ p.1).sum]
              maps := maps.map fun p => (place p.1, p.2) }

set_option maxRecDepth 4096 in
theorem sample_contract : Contract sample where
  arch := rfl
  grid := by decide +kernel
  block := rfl
  cluster := rfl
  dyn := rfl
  cache := by decide +kernel
  heads := by decide +kernel
  topk := by decide +kernel
  noSink := by decide +kernel
  lengths := by decide +kernel
  strides := by decide +kernel
  maps := by decide +kernel
  room a := by cases a <;> decide +kernel
  buffers a := by unfold KLaunch.Buffer; cases a <;> decide +kernel
  aligned a := by cases a <;> decide +kernel
  apart a ha b h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    unfold Apart
    rcases ha with rfl | rfl | rfl <;> cases b <;> first | exact absurd rfl h | decide +kernel
  indices := ⟨_, .tail _ (.tail _ (.head _)), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  counts := ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  bounded r hr := by
    change r < 1 at hr
    have : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    subst r
    decide +kernel

end Lachesis.SparseAttention
