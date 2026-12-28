import Kernels.MoeGemm.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# The first product of a layer's experts: the claim

`kernel.ptx` multiplies, for each of 32 experts, the tokens that the expert was sent (rows of 7,168 FP8 numbers) by the expert's own weight (4,096 rows of as many), and writes the products as bf16. An expert has room for `M` tokens, but only the first `count g` of them are there, and the kernel reads that number itself. The work is cut into tiles of 128 tokens by 128 rows of weight, of the experts one after another; 148 blocks, in pairs, take every 148th tile. In each block one lane loads 128 numbers of each row at a time into eight stages of shared memory, one warp transposes the scale factors (a scale for each row and 128 numbers, four to a word), four warps store the results; the pair's first block has a warp that starts the products for both.

**What the claim leaves out.** The kernel works in whole tiles of 128 tokens. Where `M` is no multiple of 128, the last tile of an expert whose tokens reach into the partial tile at its room's end runs on into the next expert's rows. If the next expert has tokens too, two blocks write those rows, and the next expert's results may be wrong: a known fault of the library (DeepGEMM pull request 492 and issue 514, both open). `Contract` admits no launch in which a tile runs over (`fits`), also not the harmless ones, which end in the room of an expert without tokens or behind the last expert. (With `M` below 128 a tile can run over an expert without tokens into one that has some.) For `M` below 128 that is every launch in which any expert got a token. With `M` a multiple of 128, as by vLLM's default, nothing is left out.

The device text comes from DeepGEMM with `edits.patch`. The host is unchanged. Only counted rows supply tokens. The kernel reads the remainder of the last tile too, but the consumer skips those outputs.

`Contract` is what the host gives, `sample` a launch of the size of one call of vLLM's, its numbers synthetic, and `claim` (`Claim.lean`) the theorem: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: the numbers and the scales, what the output held before, where the arrays are, and the parameters that the kernel never reads.
-/

namespace Lachesis.MoeGemm
open Front

section
variable (k : KLaunch)

/-- How many tokens an expert has room for. -/
def M : Nat := k.arg 1

/-- How many tokens expert `g` was sent, and that number rounded up to whole tiles: the rows that the kernel reads and writes. -/
def count (g : Nat) : Nat := k.word (k.arg 0 + 4 * g)
def tiled (g : Nat) : Nat := (count k g + 127) / 128 * 128

/-! ## The five matrices, each given to the kernel by a tensor map -/

inductive Mat | tokens | weights | tokenScales | weightScales | out
  deriving DecidableEq

/-- The parameter that holds the matrix's map; the parameters lie `2 ^ 18` bytes apart. -/
def Mat.param : Mat → Nat | tokens => 5 | weights => 6 | tokenScales => 7 | weightScales => 8 | out => 9
def Mat.place (m : Mat) : Nat := paramGeneric + 2 ^ 18 * (m.param + 1)

/-- Bytes of an element; elements in a row; rows. The scales lie the other way round: a row has one word of each token, or of each row of weight, and 14 rows are an expert's, for 512 numbers each. -/
def Mat.elem : Mat → Nat | tokens | weights => 1 | tokenScales | weightScales => 4 | out => 2
def Mat.cols : Mat → Nat | tokens | weights => 7168 | tokenScales => M k | weightScales | out => 4096
def Mat.rows : Mat → Nat | tokens | out => 32 * M k | weights => 32 * 4096 | tokenScales | weightScales => 32 * 14

/-- Bytes from a row to the next, the rows being packed. -/
def Mat.pitch (m : Mat) : Nat := m.elem * m.cols k

/-- What one copy takes: elements of a row, and rows; and the bytes within which it is swizzled, 16 where it is not. -/
def Mat.box : Mat → Nat × Nat × Nat
  | tokens => (128, 64, 128) | weights => (128, 128, 128) | tokenScales | weightScales => (128, 1, 16) | out => (64, 16, 128)

def Mat.map (m : Mat) (base : Nat) : Tmap :=
  { base, axes := [⟨m.cols k, m.elem, m.box.1, 1⟩, ⟨m.rows k, m.pitch k, m.box.2.1, 1⟩], span := m.box.2.2, atom := 16 }

/-- Where the matrix begins, and its bytes. -/
def Mat.base (m : Mat) : Nat := ((k.maps.lookup m.place).map (·.base)).getD 0
def Mat.size (m : Mat) : Nat := m.rows k * m.pitch k

/-- **What the host gives.** -/
structure Contract : Prop where
  /-- A block for each of a B300's 148 SMs, 256 threads a block, in pairs. -/
  grid : k.grid = (148, 1, 1)
  block : k.block = (256, 1, 1)
  cluster : k.cluster = (2, 1, 1)
  arch : k.arch = Env.b300
  /-- The shared memory that the kernel lays out itself. -/
  dyn : k.dyn = 213820
  /-- Whole words of scales to 16 bytes, which the host asserts; and it multiplies `M` by 32 in an `int`. -/
  room : 0 < M k ∧ 4 ∣ M k ∧ 32 * M k < 2 ^ 31
  /-- The five maps, and no other. -/
  maps : k.maps = [Mat.tokens, .weights, .tokenScales, .weightScales, .out].map fun m => (m.place, m.map k (m.base k))
  /-- The 32 counts are written. -/
  counts : 4 ∣ k.arg 0 ∧ k.Written (k.arg 0) (4 * 32)
  /-- No expert has more tokens than it has room for, and its last tile, too, lies in its room: the host makes sure of the second only where 128 divides `M` (see above). -/
  fits : ∀ g < 32, tiled k g ≤ M k
  /-- The matrices are in memory, and nothing that the kernel reads lies in the output. -/
  buffers : ∀ m : Mat, 16 ∣ m.base k ∧ k.Buffer (m.base k) (m.size k)
  apart : Apart (k.arg 0) (4 * 32) (Mat.out.base k) (Mat.out.size k) ∧ ∀ m ≠ Mat.out, Apart (m.base k) (m.size k) (Mat.out.base k) (Mat.out.size k)
  /-- The weights and their scales are written, and of the tokens and theirs each expert's rows, as many as its count says. The rows behind them, to the end of its last tile, the kernel reads too: they may hold anything, or nothing yet. -/
  weights : ∀ m ∈ [Mat.weights, .weightScales], k.Written (m.base k) (m.size k)
  tokens : ∀ g < 32, k.Written (Mat.tokens.base k + g * M k * 7168) (count k g * 7168)
  tokenScales : ∀ g < 32, ∀ q < 14, k.Written (Mat.tokenScales.base k + (14 * g + q) * (4 * M k)) (4 * count k g)

end

/-! ## One call -/

/-- The tokens of the sample's experts: none for the first, 308 for the second, 58 for each other. -/
def sent (g : Nat) : Nat := if g = 0 then 0 else if g = 1 then 308 else 58

/-- **A launch of the size of a decoding step of vLLM's with DeepSeek-V3**, its numbers synthetic (all ones, all scales 1, where the real ones scale each 128 numbers by their largest), on eight B300s with 32 experts each: 256 requests a rank, each token to eight experts, so 16,384 rows, of which this rank's experts got 2,048. Each has room for all that eight ranks may send, 2,048 rows. Every tensor is an allocation of its own, `2 ^ 30` bytes after the last; the rows that no token fills have no initial token bytes or scale bytes. -/
def sample : KLaunch :=
  let at_ (i : Nat) := 2 ^ 34 + i * 2 ^ 30
  let two (m : Mat) (cols rows : Nat) (i : Nat) : Tmap :=
    { base := at_ i, axes := [⟨cols, m.elem, m.box.1, 1⟩, ⟨rows, m.elem * cols, m.box.2.1, 1⟩], span := m.box.2.2, atom := 16 }
  let five : List (Mat × Tmap) := [(.tokens, two .tokens 7168 (32 * 2048) 0), (.weights, two .weights 7168 (32 * 4096) 1),
    (.tokenScales, two .tokenScales 2048 (32 * 14) 2), (.weightScales, two .weightScales 4096 (32 * 14) 3), (.out, two .out 4096 (32 * 2048) 4)]
  { grid := (148, 1, 1), block := (256, 1, 1), cluster := (2, 1, 1), dyn := 213820
    args := [at_ 5, 2048, 4096, 7168, 0, 0, 1, 2, 3, 4]
    allocs := [
      ⟨at_ 0, 32 * 2048 * 7168, fun j => if j / 7168 % 2048 < sent (j / 7168 / 2048) then some 0x38 else none⟩,
      ⟨at_ 1, 32 * 4096 * 7168, fun _ => some 0x30⟩,
      ⟨at_ 2, 32 * 14 * (4 * 2048), fun j => if j / 4 % 2048 < sent (j / 8192 / 14) then some 0x7f else none⟩,
      ⟨at_ 3, 32 * 14 * (4 * 4096), fun _ => some 0x7a⟩,
      ⟨at_ 4, 32 * 2048 * (2 * 4096), fun _ => none⟩,
      ⟨at_ 5, 4 * 32, fun j => some (Fin.ofNat 256 (sent (j / 4) / 256 ^ (j % 4)))⟩]
    maps := five.map fun p => (p.1.place, p.2)
    mapOf := fun n => (five[n]?).map (·.2)
    arch := Env.b300, leader := fun _ _ _ => 0, policy := fun _ => false }

theorem sample_contract : Contract sample := by
  have hM : M sample = 2048 := rfl
  have hc : ∀ g < 32, tiled sample g ≤ 384 := by decide +kernel
  have he : ∀ g < 32, count sample g = sent g := by decide +kernel
  have hn : ∀ g < 32, count sample g ≤ 384 := by decide +kernel
  have hb : ∀ m : Mat, m.base sample = 2 ^ 34 + (m.param - 5) * 2 ^ 30 := by intro m; cases m <;> decide +kernel
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, ⟨by decide +kernel, ?_⟩, fun g hg => (hc g hg).trans (by decide), fun m => ⟨by cases m <;> decide +kernel, ?_⟩, ⟨by unfold Apart; decide +kernel, fun m hm => ?_⟩, fun m hm => ?_, fun g hg => ?_, fun g hg q hq => ?_⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  · unfold KLaunch.Buffer; cases m <;> decide +kernel
  · unfold Apart; cases m <;> first | exact absurd rfl hm | decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨_, .tail _ (.head _), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  · refine ⟨_, .head _, ?_, ?_, ?_⟩
    · rw [hb, hM]; simp only [Mat.param]; omega
    · rw [hb, hM]; have := hn g hg; simp only [Mat.param]; omega
    intro j hj
    rw [hb, hM]
    let x := 2 ^ 34 + g * 2048 * 7168 - 2 ^ 34 + j
    change (if x / 7168 % 2048 < sent (x / 7168 / 2048) then some (0x38 : Fin 256) else none).isSome
    have h := hn g hg
    have hq : x / 7168 / 2048 = g := by unfold x; omega
    have hj' : x / 7168 % 2048 < count sample g := by unfold x; omega
    rw [hq, ← he g hg, if_pos hj'] <;> rfl
  · refine ⟨_, .tail _ (.tail _ (.head _)), ?_, ?_, ?_⟩
    · rw [hb, hM]; simp only [Mat.param]; omega
    · rw [hb, hM]; have := hn g hg; simp only [Mat.param]; omega
    intro j hj
    rw [hb, hM]
    let x := (2 ^ 34 + 2 * 2 ^ 30) + (14 * g + q) * (4 * 2048) - (2 ^ 34 + 2 * 2 ^ 30) + j
    change (if x / 4 % 2048 < sent (x / 8192 / 14) then some (0x7f : Fin 256) else none).isSome
    have h := hn g hg
    have hq' : x / 8192 / 14 = g := by unfold x; omega
    have hj' : x / 4 % 2048 < count sample g := by unfold x; omega
    rw [hq', ← he g hg, if_pos hj'] <;> rfl

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.MoeGemm
#print axioms Lachesis.MoeGemm.sample_contract
#print axioms Lachesis.MoeGemm.sample_admits
