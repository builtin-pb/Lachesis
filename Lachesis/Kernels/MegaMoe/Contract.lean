import Kernels.MegaMoe.Text
import Front.Prog
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# A layer of experts in one launch: the contract

`kernel.ptx` runs a whole mixture-of-experts layer on one GPU: each row, 2,048 FP8 numbers with a scale to each 32, goes to one of 16 experts, or to none if it is padding. An expert multiplies its rows by a first matrix (4,096 by 2,048), turns the products into 2,048 numbers a row, gates times values, rounds these to FP8 with new scales, and multiplies them by a second matrix (2,048 by 2,048); the result is the row's output, in bf16. No launch goes before this one to sort the rows, and none comes between the products: the 148 blocks, in pairs, decide among themselves at run time who lists the rows by their experts, who fetches them, who multiplies and who stores. For all that they use one buffer in global memory: at its head the words by which they signal and take tasks; then the layer's input; then a pool of 21,120 places in which the rows are laid together by expert, in tiles of 240; then the numbers between the two products, and parts of the output.

`Contract` is what the host gives, `sample` one call of vLLM's; `claim` (`Claim.lean`) says that on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: the input's numbers, scales and weights, which experts the rows go to, the experts' matrices, what the buffer holds but for its first words, what the output held before, where the tensors are, and the table of the device's halves, which the kernel does not read. What the layer computes is stated in `Layer.lean` and proved in `Results.lean`.
-/

namespace Lachesis.MegaMoe
open Front

/-! ## The six tensors -/

/-- The buffer; the output; the experts' first matrices, and their scales; the second ones, and theirs. -/
inductive Arr | buffer | output | first | firstScale | second | secondScale
  deriving DecidableEq

def Arr.nth : Arr → Nat | buffer => 0 | output => 1 | first => 2 | firstScale => 3 | second => 4 | secondScale => 5

section
variable (k : KLaunch)

/-- How many rows there are. -/
def rows : Nat := k.arg 2

/-- Where a tensor lies, and its bytes. -/
def Arr.addr (x : Arr) : Nat := ((k.allocs[x.nth]?).map (·.base)).getD 0
def Arr.size : Arr → Nat
  | buffer => 371311872 | output => 2 * 2048 * rows k
  | first => 16 * 4096 * 2048 | firstScale => 16 * 4096 * 2048 / 32 | second => 16 * 2048 * 2048 | secondScale => 16 * 2048 * 2048 / 32

/-- An address in the buffer. -/
def inBuffer (off : Nat) : Nat := Arr.buffer.addr k + off

/-! ## The buffer's words

Of the buffer's bytes the first 155,357,952 are words by which the blocks work together; every launch on the buffer leaves them ready for the next. Behind them, among other things, is the input. -/

/-- **The words that are not zero after `c` launches**, by their offsets: two barriers of the blocks, whose top bit turns with each launch; the count itself; and two signals, up for two launches and down for two. -/
def after (c : Nat) : List (Nat × Nat) :=
  [(0, 2 ^ 31 * (c % 2)), (4, 2 ^ 31 * (c % 2)), (16, c % 2 ^ 32), (20, if c % 4 = 1 ∨ c % 4 = 2 then 1 else 0), (24, if c % 4 = 2 ∨ c % 4 = 3 then 1 else 0)]

/-! ## The tensor maps -/

/-- Rows of the pool, 2,048 bytes each, at `base`: `span` bytes of `box` rows at a time. -/
def poolMap (span base box : Nat) : Tmap :=
  { base, axes := [⟨2048, 1, span, 1⟩, ⟨21120, 2048, box, 1⟩], span, atom := 16 }

/-- Scales, four to a word: a word for each row and 128 columns, the rows of 128 columns together; `box` words at a time. -/
def scaleMap (base rows columns box : Nat) : Tmap :=
  { base, axes := [⟨rows, 4, box, 1⟩, ⟨columns, 4 * rows, 1, 1⟩], span := 16, atom := 16 }

/-- The 16 experts' matrices of `n` rows, in halves of `n / 2`: from a matrix's first half to its second, and from an expert to the next. They lie one after another; or, where vLLM has moved each half to its half of the device (`halves`), all first halves, then all second ones. -/
def strides (halves : Bool) (n : Nat) : Nat × Nat := if halves then (16 * (n / 2 * 2048), n / 2 * 2048) else (n / 2 * 2048, n * 2048)
def matrixMap (halves : Bool) (base n : Nat) : Tmap :=
  { base, axes := [⟨2048, 1, 128, 1⟩, ⟨n / 2, 2048, 128, 1⟩, ⟨2, (strides halves n).1, 1, 1⟩, ⟨16, (strides halves n).2, 1, 1⟩], span := 128, atom := 16 }

/-- The nine maps, for tensors at `a`. In the buffer the pool's rows begin at byte 192,314,112, their scales at 235,567,872, the numbers between the products at 246,465,792, and their scales at 289,719,552. -/
def nine (halves : Bool) (a : Arr → Nat) : List Tmap :=
  [poolMap 128 (a .buffer + 192314112) 120, scaleMap (a .buffer + 235567872) 168960 16 256, matrixMap halves (a .first) 4096, scaleMap (a .firstScale) 4096 256 128,
    poolMap 64 (a .buffer + 246465792) 40, poolMap 128 (a .buffer + 246465792) 120, scaleMap (a .buffer + 289719552) 168960 16 256, matrixMap halves (a .second) 2048, scaleMap (a .secondScale) 2048 256 128]

/-- The maps for an expert's last tile, 8, 16, ..., 112 rows high: 14 over the rows, 14 over the numbers between the products, 128 bytes apart in one parameter. -/
def low (a : Arr → Nat) : List (Nat × Tmap) :=
  [192314112, 246465792].zipIdx.flatMap fun (off, t) => (List.range 14).map fun q => (128 * (14 * t + q), poolMap 128 (a .buffer + off) (8 * (q + 1)))

/-- Parameter `i`'s place. -/
def place (i : Nat) : Nat := paramGeneric + 2 ^ 18 * (i + 1)

/-- **Every map at its place**: the nine from the fifth parameter on, twice, as the host passes them again for the shared expert that this model lacks; and the low ones, in the 23rd. -/
def placed (halves : Bool) (a : Arr → Nat) : List (Nat × Tmap) :=
  ((nine halves a ++ nine halves a).zipIdx 4).map (fun (m, i) => (place i, m)) ++ (low a).map fun (off, m) => (place 22 + off, m)

/-! ## The contract -/

/-- What the host knows of a launch beside what it passes: how many went before it on the buffer; the expert of each row, `2 ^ 64 - 1` for padding; and whether the matrices were moved in halves. -/
structure Call where
  before : Nat
  expert : Nat → Nat
  halves : Bool

/-- **What the host gives.** -/
structure Contract (C : Call) : Prop where
  /-- A block on each of a B300's 148 processors, 512 threads a block, in pairs. -/
  arch : k.arch = Env.b300
  grid : k.grid = (148, 1, 1)
  block : k.block = (512, 1, 1)
  cluster : k.cluster = (2, 1, 1)
  /-- The shared memory that the kernel lays out itself. -/
  dyn : k.dyn = 205940
  /-- For these numbers of rows the host takes tiles of 240, and so this text; for others, other texts. -/
  rows_ : (2858 < rows k ∧ rows k ≤ 3600) ∨ (5838 < rows k ∧ rows k ≤ 7337) ∨ (8839 < rows k ∧ rows k ≤ 11098) ∨ (11852 < rows k ∧ rows k ≤ 17280)
  /-- The six tensors, each an allocation, and all but the output written. -/
  tensors : k.allocs.map (·.size) = [Arr.buffer, .output, .first, .firstScale, .second, .secondScale].map (Arr.size k)
  aligned : ∀ x : Arr, 16 ∣ x.addr k
  written : ∀ x : Arr, x ≠ .output → k.Written (x.addr k) (x.size k)
  /-- None lies in the first 2 GiB of the addresses by which PTX names parameters: a premise of ours, which a driver's own addresses, near 2 ^ 47, meet. -/
  clear : ∀ x : Arr, x.addr k + x.size k ≤ 2 ^ 42 ∨ 2 ^ 42 + 2 ^ 31 < x.addr k
  /-- The buffer's words are as the launches before left them. -/
  words : (∀ w ∈ after C.before, k.Holds (inBuffer k w.1) 4 w.2) ∧ ∀ b, 28 ≤ b → b < 155357952 → k.Holds (inBuffer k b) 1 0
  /-- Each row's expert, of the 16, or -1. -/
  experts : ∀ i < rows k, (C.expert i < 16 ∨ C.expert i = 2 ^ 64 - 1) ∧ k.Holds (inBuffer k (192106752 + 8 * i)) 8 (C.expert i)
  /-- The output's address; no statistics; the buffer's address, with no other GPU's behind it; and no normalization. -/
  output : k.arg 0 = Arr.output.addr k
  statistics : k.arg 1 = 0
  buffer : (k.arg 3).field 0 8 = Arr.buffer.addr k ∧ (k.arg 3).field 8 580 = 0
  normalization : k.arg 24 = 0 ∧ k.arg 25 = 0
  /-- The maps, and no other. -/
  maps : k.maps.Perm (placed C.halves (Arr.addr k))

end

/-! ## One call -/

/-- Where a driver may put the six tensors. -/
def spots : Arr → Nat
  | .buffer => 0x7fe93d200000 | .output => 0x7fe954000000 | .first => 0x7fe958000000 | .firstScale => 0x7fe960000000 | .second => 0x7fe964000000 | .secondScale => 0x7fe968000000

/-- Of every 17 rows one goes to each expert, and one is padding. -/
def route (i : Nat) : Nat := if i % 17 < 16 then i % 17 else 2 ^ 64 - 1

/-- **A whole step of vLLM's with ZAYA1-8B**: 16,384 rows, the first launch on a buffer of zeros, the matrices moved to their halves of the device. The numbers are all zeros. The bits that stand for a map are its number in the list. -/
def sample : KLaunch :=
  { grid := (148, 1, 1), block := (512, 1, 1), cluster := (2, 1, 1), dyn := 205940
    args := [spots .output, 0, 16384, spots .buffer] ++ List.range 18 ++ [((low spots).zipIdx.map fun ((off, _), i) => 2 ^ (8 * off) * (i + 18)).sum] ++ [0, 0, 0]
    allocs := [
      ⟨spots .buffer, 371311872, fun b => some (Fin.ofNat 256 (if 192106752 ≤ b ∧ b < 192106752 + 8 * 16384 then route ((b - 192106752) / 8) / 256 ^ ((b - 192106752) % 8) else 0))⟩,
      ⟨spots .output, 2 * 2048 * 16384, fun _ => none⟩,
      ⟨spots .first, 16 * 4096 * 2048, fun _ => some 0⟩, ⟨spots .firstScale, 16 * 4096 * 2048 / 32, fun _ => some 0⟩,
      ⟨spots .second, 16 * 2048 * 2048, fun _ => some 0⟩, ⟨spots .secondScale, 16 * 2048 * 2048 / 32, fun _ => some 0⟩]
    maps := placed true spots
    mapOf := fun x => ((placed true spots)[x]?).map (·.2)
    arch := Env.b300, leader := fun _ _ _ => 0, policy := fun _ => false }

theorem sample_addr (x : Arr) : x.addr sample = spots x := by cases x <;> rfl

/-- A number in the sample's buffer. -/
theorem sample_holds {off n v : Nat} (h : off + n ≤ 371311872) (hv : ∀ j < n, (if 192106752 ≤ off + j ∧ off + j < 192106752 + 8 * 16384 then route ((off + j - 192106752) / 8) / 256 ^ ((off + j - 192106752) % 8) else 0) % 256 = v / 256 ^ j % 256) : sample.Holds (inBuffer sample off) n v := by
  refine ⟨_, .head _, ?_, ?_, fun j hj => ?_⟩
  · exact Nat.le_add_right _ _
  · show spots .buffer + off + n ≤ spots .buffer + 371311872; omega
  · have e : inBuffer sample off - spots .buffer = off := Nat.add_sub_cancel_left ..
    show some ((if 192106752 ≤ inBuffer sample off - spots .buffer + j ∧ inBuffer sample off - spots .buffer + j < 192106752 + 8 * 16384 then route ((inBuffer sample off - spots .buffer + j - 192106752) / 8) / 256 ^ ((inBuffer sample off - spots .buffer + j - 192106752) % 8) else 0) % 256) = _
    rw [e, hv j hj]

/-- The first launch, with these experts and the matrices moved. -/
def sampleCall : Call := ⟨0, route, true⟩

theorem sample_contract : Contract sample sampleCall where
  arch := rfl
  grid := rfl
  block := rfl
  cluster := rfl
  dyn := rfl
  rows_ := by decide +kernel
  tensors := by decide +kernel
  aligned x := by cases x <;> decide +kernel
  written x hx := by
    cases x
    · exact ⟨_, .head _, le_rfl, le_rfl, fun _ _ => rfl⟩
    · exact absurd rfl hx
    · exact ⟨_, .tail _ (.tail _ (.head _)), le_rfl, le_rfl, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), le_rfl, le_rfl, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), le_rfl, le_rfl, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), le_rfl, le_rfl, fun _ _ => rfl⟩
  clear x := by cases x <;> decide +kernel
  words := by
    have zero : ∀ off n, off + n ≤ 155357952 → sample.Holds (inBuffer sample off) n 0 := fun off n h =>
      sample_holds (by omega) fun j hj => by rw [ite_eq_right (by omega)]; simp
    refine ⟨fun w hw => ?_, fun b _ hb => zero b 1 (by omega)⟩
    simp only [after, sampleCall, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact zero _ _ (by decide)
  experts i hi := by
    have hi : i < 16384 := hi
    refine ⟨by unfold sampleCall route; dsimp only; split_ifs <;> simp_all, sample_holds (by omega) fun j hj => ?_⟩
    rw [ite_eq_left (by omega), show (192106752 + 8 * i + j - 192106752) / 8 = i by omega, show (192106752 + 8 * i + j - 192106752) % 8 = j by omega]
    rfl
  output := rfl
  statistics := rfl
  buffer := by decide +kernel
  normalization := by decide +kernel
  maps := by rw [show Arr.addr sample = spots from funext sample_addr]; exact .refl _

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.sample_contract
#print axioms Lachesis.MegaMoe.sample_admits
