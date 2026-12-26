import Mathlib.Data.Int.CardIntervalMod
import Kernels.Llama4Routing.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# A routing kernel: the claim

`kernel.ptx` is the last of the three launches by which FlashInfer sorts a batch's tokens by expert, where each token has one expert. The launches before it found each token's expert and counted each expert's tokens. This one gives every token whose expert is one of this GPU's a place, so that an expert's tokens lie together, each expert's from a multiple of a tile on; it writes the maps between tokens and places, marks the unused places with -1, and says for each tile whose it is and where its tokens end.

The text is the shipped one with one edit of its source, `E-bound-store.patch`: no store at a place or a tile that was reckoned from loaded counts leaves its array (`host.md`, The text).

`Contract` is what the host gives, `sample` a launch of the size of one of vLLM's, and `claim` (`Claim.lean`) the theorem: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: what the outputs held before, the scores beside the ids, which ids there are, where the arrays are, and the flag of an early start. The claim is about this launch alone: its arrays hold what the launches before wrote, and its wait for them has nothing left to wait for.
-/

namespace Lachesis.Llama4Routing
open Front

section
variable (k : KLaunch)

/-! ## The numbers of the call: fields of the one parameter -/

/-- The `w` bytes at offset `o` of the parameter. -/
def par (o w : Nat) : Nat := (k.arg 0).field o w

/-- How many tokens and experts there are; a tile is so many places, `2 ^ log` where the host found that it is a power of two; this GPU has the `locals` experts from `start` on. -/
def tokens := par k 96 4
def experts := par k 100 4
def log := par k 104 4
def tile := par k 108 4
def start := par k 112 4
def locals := par k 120 4

/-- The most tiles that any division of the tokens among the experts fills, and their places: the arrays are as long. -/
def tilesMost := min (experts k) (tokens k) + (tokens k - min (experts k) (tokens k)) / tile k
def places := tilesMost k * tile k

/-! ## The arrays, each of 32-bit words -/

/-- The tokens' ids, each packed above a 16-bit score; the counts; the places in use; a token's place; a place's token, twice; a tile's expert; where a tile's tokens end; the tiles in use. -/
inductive Arr | packed | counts | size | placeOf | indexAt | tokenAt | batch | limit | tiles
  deriving DecidableEq

def Arr.addr : Arr → Nat
  | .packed => par k 168 8 | .counts => par k 8 8 | .size => par k 16 8 | .placeOf => par k 24 8 | .indexAt => par k 32 8 | .tokenAt => par k 40 8 | .batch => par k 48 8 | .limit => par k 56 8 | .tiles => par k 64 8

def Arr.len : Arr → Nat
  | .packed | .placeOf => tokens k | .counts => 2 * experts k | .size | .tiles => 1 | .indexAt | .tokenAt => places k | .batch | .limit => tilesMost k

/-- Token `i`'s id. -/
def id_ (i : Nat) : Nat := k.word (Arr.packed.addr k + 4 * i) / 65536

/-- How many tokens of expert `e` there are, if it is one of this GPU's; the others are not counted. -/
def tokensOf (e : Nat) : Nat := if start k ≤ e ∧ e < start k + locals k then Nat.count (id_ k · = e) (tokens k) else 0

/-- **What the host gives.** -/
structure Contract : Prop where
  /-- A block for each 1,024 tokens, 1,024 at most, of 128 threads each, and no clusters. -/
  grid : k.grid = (min ((tokens k + 1023) / 1024) 1024, 1, 1)
  block : k.block = (128, 1, 1)
  cluster : k.cluster = (1, 1, 1)
  maps : k.maps = []
  /-- Fewer tokens go another way. -/
  tokens_ : 256 < tokens k
  experts_ : experts k ≤ 128
  locals_ : 0 < locals k ∧ start k + locals k ≤ experts k
  /-- This GPU's experts are neighbors, and a token has one expert. -/
  stride : par k 116 4 = 0
  each : par k 176 4 = 1
  /-- A tile is of any size. For a power of two the host gives its logarithm, with a flag but for the tile of one place; for another size -1, without the flag. -/
  tile_ : 0 < tile k ∧ (tile k = 2 ^ log k ∧ par k 1 1 = (if log k = 0 then 0 else 1) ∨ log k = 2 ^ 32 - 1 ∧ par k 1 1 = 0)
  /-- The host reckons the arrays' lengths in 32-bit signed numbers, and the kernel in the same rounds an expert's tokens up to a tile. -/
  places_ : places k + tile k ≤ 2 ^ 31
  /-- The ids come packed, not in an array of their own. -/
  ids : par k 80 8 = 0
  /-- Every array is given, but the maps between tokens and places may be left out. -/
  given : ∀ x : Arr, x.addr k = 0 → x = .placeOf ∨ x = .indexAt ∨ x = .tokenAt
  arrays : ∀ x : Arr, x.addr k ≠ 0 → 4 ∣ x.addr k ∧ k.Buffer (x.addr k) (4 * x.len k)
  apart : ∀ x y : Arr, x ≠ y → x.addr k ≠ 0 → y.addr k ≠ 0 → Apart (x.addr k) (4 * x.len k) (y.addr k) (4 * y.len k)
  /-- The launches before have written the ids and each expert's count, with as many zeros behind the counts. -/
  packed : k.Written (Arr.packed.addr k) (4 * tokens k)
  counts : ∀ e < experts k, k.Holds (Arr.counts.addr k + 4 * e) 4 (tokensOf k e) ∧ k.Holds (Arr.counts.addr k + 4 * (experts k + e)) 4 0

end

/-! ## One call -/

/-- **A launch of the size of a step of vLLM's with Llama 4 Scout**, its inputs synthetic: 8,192 tokens, 16 experts, all on this GPU, tiles of 64. Every tensor is an allocation of its own, `2 ^ 20` bytes after the last. The tokens go to the experts in turn. (The logits, which this kernel does not read, are all 0 here, so the launches before would have sent every token to expert 0.) -/
def sample : KLaunch :=
  let at_ (i : Nat) := 2 ^ 34 + i * 2 ^ 20
  { grid := (8, 1, 1), block := (128, 1, 1), dyn := 0, arch := 100
    args := [1 + 256 + at_ 1 * 256 ^ 8 + at_ 2 * 256 ^ 16 + at_ 3 * 256 ^ 24 + at_ 4 * 256 ^ 40 + at_ 5 * 256 ^ 48 + at_ 6 * 256 ^ 56 + at_ 7 * 256 ^ 64 + at_ 8 * 256 ^ 72 + at_ 9 * 256 ^ 88 + 8192 * 256 ^ 96 + 16 * 256 ^ 100 + 6 * 256 ^ 104 + 64 * 256 ^ 108 + 16 * 256 ^ 120 + at_ 0 * 256 ^ 168 + 256 ^ 176]
    allocs := [
      ⟨at_ 0, 4 * 8192, fun j => some (match j % 4 with | 1 => 0x3f | 2 => Fin.ofNat 256 (j / 4 % 16) | _ => 0)⟩,
      ⟨at_ 1, 4 * 512, fun j => if j < 4 * 16 then some (if j % 4 = 1 then 2 else 0) else if j < 4 * 32 then some 0 else none⟩,
      ⟨at_ 2, 4, fun _ => none⟩, ⟨at_ 3, 4 * 8192, fun _ => none⟩, ⟨at_ 4, 4 * 9153, fun _ => none⟩, ⟨at_ 5, 4 * 143, fun _ => none⟩, ⟨at_ 6, 4 * 143, fun _ => none⟩, ⟨at_ 7, 4, fun _ => none⟩,
      ⟨at_ 8, 2 * 8192, fun _ => none⟩, ⟨at_ 9, 2 * (8192 * 16), fun _ => some 0⟩]
    leader := fun _ _ _ => 0, policy := fun _ => false }

/-- A word in a launch's first allocation. -/
theorem word_head {k : KLaunch} {A : Alloc} {r : List Alloc} (h : k.allocs = A :: r) {p j : Nat} (hp : p = A.base + j) (hj : j + 4 ≤ A.size) : k.word p = ((List.range 4).map fun t => ((A.init (j + t)).map Fin.val).getD 0 * 256 ^ t).sum := by
  subst hp
  have f : k.allocs.find? (fun B => B.base ≤ A.base + j ∧ A.base + j + 4 ≤ B.base + B.size) = some A := by
    rw [h, List.find?_cons, decide_eq_true ⟨Nat.le_add_right .., by omega⟩]
  unfold KLaunch.word
  rw [f, Option.map_some, Option.getD_some, Nat.add_sub_cancel_left]

theorem sample_id {i : Nat} (hi : i < 8192) : id_ sample i = i % 16 := by
  have p : Arr.packed.addr sample = 2 ^ 34 + 0 * 2 ^ 20 := by decide +kernel
  have e (t : Nat) (ht : t < 4) : (4 * i + t) % 4 = t ∧ (4 * i + t) / 4 = i := by omega
  rw [id_, word_head (k := sample) rfl (congrArg (· + 4 * i) p) (show 4 * i + 4 ≤ 4 * 8192 by omega)]
  simp [List.range, List.range.loop, e]
  omega

theorem sample_tokensOf {e : Nat} (he : e < 16) : tokensOf sample e = 512 := by
  have t : tokens sample = 8192 := by decide +kernel
  rw [tokensOf, ite_eq_left (by rw [show start sample = 0 by decide +kernel, show locals sample = 16 by decide +kernel]; omega), t]
  rw [Nat.count_eq_card_filter_range, Finset.filter_congr (q := (· ≡ e [MOD 16])) fun i hi => by
    rw [sample_id (Finset.mem_range.1 hi), Nat.ModEq, Nat.mod_eq_of_lt he], ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by decide)]
  simp

theorem sample_contract : Contract sample where
  grid := by decide +kernel
  block := rfl
  cluster := rfl
  maps := rfl
  tokens_ := by decide +kernel
  experts_ := by decide +kernel
  locals_ := by decide +kernel
  stride := by decide +kernel
  each := by decide +kernel
  tile_ := by decide +kernel
  places_ := by decide +kernel
  ids := by decide +kernel
  given x := by cases x <;> decide +kernel
  arrays x := by
    cases x
    case indexAt => exact fun h => absurd (by decide +kernel) h
    all_goals refine fun _ => ⟨by decide +kernel, ?_⟩
    all_goals unfold KLaunch.Buffer
    all_goals decide +kernel
  apart x y := by cases x <;> cases y <;> unfold Apart <;> decide +kernel
  packed := ⟨_, .head _, by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  counts e he := by
    have he : e < 16 := lt_of_lt_of_eq he (by decide +kernel)
    rw [sample_tokensOf he]
    unfold KLaunch.Holds
    revert e; decide +kernel

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.Llama4Routing
