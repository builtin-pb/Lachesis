import Kernels.AllReduce.Text
import Proofs.Kit.Sample

/-!
# Edited FlashInfer kernels for a sum over eight GPUs followed by RMSNorm

These kernels and their caller differ from FlashInfer 0.7.8 as pinned by SGLang. The edits change the slot operations, fences, bounds, polling, rounding and parameter interface (`edits.patch`, `host-edits.patch`, `host.md`).

**Which calls.** For DeepSeek-V3 on eight B300s we consider only the experts' workspace, which receives fused calls only. Start with that workspace idle on every rank and take a nonempty stretch of calls of 75–2,048 rows each. Smaller calls use other texts on the same workspace. There is no barrier between ranks when the text changes, so the entry state must hold independently. The attention workspace gets the embedding's plain sum every forward pass, from another text with no barrier before the first fused call. We exclude it.

**Progress.** The no-hang part of safety assumes D-FAIR, which treats all blocks of a launch as resident. At most seven blocks per row owned by a rank may wait there for peers. Through 1,688 rows that is at most 1,477 waiting blocks per rank, within the register bound of 1,480. At 1,689 rows one rank already has 1,484. Progress above 1,688 rows can depend on the order in which blocks start. See `host.md` for the bound and the role of D-VA in cross-address polling.

Each rank contributes to every row and needs the sum. Its two launches can overlap.

* In `kernel.ptx`, **the push**, each of the eight ranks (one GPU, one process) stores its summand of row `t` into a buffer of rank `t % 8`. That rank waits for the eight summands, adds them, and stores the sum once, at the *multicast address*, which stands for the same place in every rank's memory.
* In `norm.ptx`, **the norm**, each rank waits for the sums in its own rank's buffer, adds the residual stream, and scales each row by its root mean square.

**The payload itself signals arrival.** A slot consists of four 32-bit words. A word is empty when it holds the bits of f32 −0.0. The senders remove bf16 −0.0 from both halves. The reader waits for any empty word and reloads the whole slot after each wait. Each rank fills one buffer of three and empties the preceding one. Its peers may already be filling the third. There is no stamp to distinguish one use from another.

The row count can change at every call. Each call has sixteen launches. `Contract` is what the host gives, `sample` four calls, the last of which uses the first one's slots again, and `claim` the safety and realizability statement for all those programs. `host.md` names the host's line for each clause. The host may choose the tensor contents and the mapping of each buffer in each process. The ranks can run in any order. What the calls compute is stated in `Results.lean`.
-/

namespace Lachesis.AllReduce
open Front

/-! ## The program -/

/-- A call's tensors on one rank: the rank's summands, the residual stream and the norm's weight, which it reads; the normed rows and the new residual stream, which it writes. -/
inductive Arr | shard | residual | gamma | output | prenormed
  deriving DecidableEq

def arrs : List Arr := [.shard, .residual, .gamma, .output, .prenormed]
def Arr.nth : Arr → Nat | shard => 0 | residual => 1 | gamma => 2 | output => 3 | prenormed => 4
def Arr.Read (x : Arr) : Prop := x = .shard ∨ x = .residual ∨ x = .gamma
def Arr.Written (x : Arr) : Prop := x = .output ∨ x = .prenormed

/-- A tensor's bytes, for `n` rows of 7,168 bf16 numbers. The weight is one row. -/
def Arr.size (n : Nat) : Arr → Nat
  | gamma => 2 * 7168
  | _ => 2 * 7168 * n

/-- What the host knows of the calls. The program's memories have numbers: rank `r`'s buffers are memory `r`, the nine words by which it keeps its turn memory `8 + r`, and its tensors have numbers from 16 on that leave `r` when divided by 8. -/
structure Calls where
  /-- The calls, one after another, by their numbers of rows. -/
  rows : List Nat
  /-- The bytes of one of the three buffers of a rank. -/
  size : Nat
  /-- Where the calls before have left the ranks: which buffer the first of these calls fills; and what the last call before it filled in the buffer behind that one and left to be emptied, in zero, one or two parts, by the bytes in each. -/
  turn : Nat
  parts : Nat
  due (i : Nat) : Nat
  /-- Where rank `r`'s process has mapped the buffers of rank `q`; and the multicast address, one for the buffers of all eight. -/
  buffer (r q : Nat) : Nat
  group (r : Nat) : Nat
  /-- Which memory call `j` uses on rank `r` for each tensor, and where that memory lies in its rank's addresses. -/
  tensor (j r : Nat) (x : Arr) : Nat
  place (m : Nat) : Nat

/-- The launches, by number: sixteen a call, first the eight pushes, then the eight norms. So launch `k` is one of rank `k % 8`'s. -/
def push (j r : Nat) : Nat := 16 * j + r
def norm (j r : Nat) : Nat := 16 * j + 8 + r

/-- A memory's `n` bytes from `off` start as the low `n` bytes of `v`. -/
def Starts (S : Launches) (m off n v : Nat) : Prop := ∀ b < n, (S.init m (off + b)).map Fin.val = some (v / 256 ^ b % 256)

section
variable (C : Calls)

/-- **A rank's nine words before the first call**: the buffer to fill, the one to empty, a buffer's bytes, the number of parts, four lengths and a count of the blocks that have read the turn. -/
def words : List Nat := [C.turn, (C.turn + 2) % 3, C.size, C.parts, C.due 0, C.due 1, 0, 0, 0]

/-- **Byte `b` of a rank's buffers is due to be emptied**: it lies at the head of one of the parts of the buffer behind the one to fill. -/
def Due (b : Nat) : Prop := ∃ i < C.parts, ((C.turn + 2) % 3 * C.parts + i) * (C.size / C.parts) ≤ b ∧ b < ((C.turn + 2) % 3 * C.parts + i) * (C.size / C.parts) + C.due i

/-- **The memories that a launch of rank `r` in call `j` maps**, for `n` rows, each with its address and its bytes: the eight ranks' buffers, the rank's words and its tensors. -/
def maps (j r n : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 8).map fun q => (q, C.buffer r q, 3 * C.size)) ++ (8 + r, C.place (8 + r), 36) :: arrs.map fun x => (C.tensor j r x, C.place (C.tensor j r x), x.size n)

/-! ## The contract -/

/-- **Launch `k`, one of rank `r`'s two in call `j`**, on `n` rows. Both get the same parameter. -/
structure Launch (k j r n : Nat) (g : Launched) : Prop where
  device : g.device = r
  /-- It comes after all that its rank launched before. Completed prerequisites order its start. For the others it has a grid wait. -/
  order : ∀ p, p ∈ g.prereqs ∨ p ∈ g.inFlight ↔ p < k ∧ p % 8 = r
  arch : g.ℓ.arch = Env.b300
  cluster : g.ℓ.cluster = (1, 1, 1)
  tensorMaps : g.ℓ.maps = []
  held : g.ℓ.allocs.map (fun A => (A.base, A.size)) = (maps C j r n).map (·.2)
  memories : ∀ i m, (maps C j r n)[i]? = some m → g.memory i = m.1
  /-- The same eight memories, each from its start, at one multicast address. The model numbers these mappings after the ordinary allocations. -/
  multicast : g.multi = List.replicate 8 (C.group r, 3 * C.size) ∧ ∀ q < 8, g.memory (g.ℓ.allocs.length + q) = q
  /-- The parameter: the tensors; every rank's buffers, all at once, and once more the rank's own; their bytes; how many ranks, and which this is; the rows and their length; what the norm adds under its root, 1e-6; what it adds to the weight, nothing; and the rank's words. -/
  written : (g.ℓ.arg 0).field 0 8 = C.place (C.tensor j r .output) ∧ (g.ℓ.arg 0).field 8 8 = C.place (C.tensor j r .prenormed)
  read : (g.ℓ.arg 0).field 16 8 = C.place (C.tensor j r .shard) ∧ (g.ℓ.arg 0).field 24 8 = C.place (C.tensor j r .residual) ∧
    (g.ℓ.arg 0).field 32 8 = C.place (C.tensor j r .gamma)
  buffers : (∀ q < 8, (g.ℓ.arg 0).field (40 + 8 * q) 8 = C.buffer r q) ∧ (g.ℓ.arg 0).field 552 8 = C.group r ∧ (g.ℓ.arg 0).field 560 8 = C.buffer r r ∧ (g.ℓ.arg 0).field 568 8 = 3 * C.size
  ranks : (g.ℓ.arg 0).field 576 4 = 8 ∧ (g.ℓ.arg 0).field 580 4 = r
  shape : (g.ℓ.arg 0).field 584 4 = n ∧ (g.ℓ.arg 0).field 588 4 = 7168
  epsilon : (g.ℓ.arg 0).field 592 4 = 0x358637BD ∧ (g.ℓ.arg 0).field 596 4 = 0
  turn : (g.ℓ.arg 0).field 640 8 = C.place (8 + r)

/-- **A stretch on the experts' workspace.** Each call has a push and a norm on every rank. At entry all previous uses have finished on all ranks. The common turn and remaining dirty prefixes are specified by `turns` and `empty`. -/
structure Contract (S : Launches) (ds : List KDecoded) : Prop where
  calls : C.rows ≠ [] ∧ S.launches.length = 16 * C.rows.length
  /-- From 75 rows on the host takes this text for the norm, one block a row; above 2,048 it sums in another way. -/
  rows : ∀ n ∈ C.rows, 75 ≤ n ∧ n ≤ 2048
  /-- Seven blocks of 128 threads for each row, a thread for 8 numbers. -/
  pushes : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∃ g, S.launches[push j r]? = some g ∧ ds[0]? = some g.d ∧ Launch C (push j r) j r n g ∧
    g.ℓ.grid = (n, 7, 1) ∧ g.ℓ.block = (128, 1, 1)
  /-- One block of 896 threads for each row, with room for three rows in shared memory. -/
  norms : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∃ g, S.launches[norm j r]? = some g ∧ ds[1]? = some g.d ∧ Launch C (norm j r) j r n g ∧
    g.ℓ.grid = (n, 1, 1) ∧ g.ℓ.block = (896, 1, 1) ∧ g.ℓ.dyn = 43008
  /-- A buffer has room for 2,048 rows twice. -/
  room : 2 * (2 * 7168 * 2048) ≤ C.size ∧ 32 ∣ C.size ∧ C.size < 2 ^ 32
  /-- And no tensor lies at address 0, which tells the norm that a result is not wanted. -/
  aligned : (∀ r q, 16 ∣ C.buffer r q) ∧ (∀ r, 16 ∣ C.group r) ∧ ∀ m, 16 ∣ C.place m ∧ C.place m ≠ 0
  /-- A rank's tensors are its own, and those of one call are five. A later call may use any of them again. -/
  tensors : ∀ j < C.rows.length, ∀ r < 8, (∀ x, 16 ≤ C.tensor j r x ∧ C.tensor j r x % 8 = r) ∧ ∀ x y, C.tensor j r x = C.tensor j r y → x = y
  /-- What a call reads holds numbers: they are there from the start, or a call before has written them. -/
  given : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∀ x, x.Read → ∀ b < x.size n, (S.init (C.tensor j r x) b).isSome ∨
    ∃ i m y, i < j ∧ C.rows[i]? = some m ∧ y.Written ∧ C.tensor i r y = C.tensor j r x ∧ b < y.size m
  /-- The calls before have left every rank in the same turn. -/
  turns : C.turn < 3 ∧ C.parts ≤ 2 ∧ (∀ i < C.parts, 16 ∣ C.due i ∧ C.due i ≤ C.size / C.parts) ∧
    ∀ r < 8, ∀ i v, (words C)[i]? = some v → Starts S (8 + r) (4 * i) 4 v
  /-- Every byte is initialized. Outside the portions due to be cleared, every 32-bit word holds the marker for an empty word. -/
  empty : ∀ r < 8, ∀ b < 3 * C.size, (S.init r b).isSome ∧ (b % 4 = 0 → ¬Due C b → Starts S r b 4 (2 ^ 31))

end

/-- The two texts. -/
def texts : List String := [text, normText]

/-- The host's calls, whatever they are. -/
def Hosted (S : Launches) (ds : List KDecoded) : Prop := ∃ C, Contract C S ds

/-! ## Four calls -/

/-- **Four calls of sizes that SGLang makes**, on a new workspace, with decode steps of 96 and of 80 rows, and a prefill of 2,048. The fourth uses the first one's slots again. Each process has mapped the eight ranks' buffers one behind another, at a place of its own, and the multicast address behind them. The last call reads as its residual stream what the call before it wrote, to show that the contract allows it (in SGLang a sum on the other workspace stands between). Every other tensor is new. -/
def sampleCalls : Calls where
  rows := [96, 2048, 96, 80]
  size := 59418624
  turn := 0
  parts := 0
  due _ := 0
  buffer r q := 0x7f0000000000 + 2 ^ 36 * r + 85 * 2 ^ 21 * q
  group r := 0x7f0000000000 + 2 ^ 36 * r + 85 * 2 ^ 21 * 8
  tensor j r x := if j = 3 ∧ x = .residual then 16 + 8 * (5 * 2 + Arr.prenormed.nth) + r else 16 + 8 * (5 * j + x.nth) + r
  place m := 0x7f8000000000 + 2 ^ 30 * m

/-- What the program starts from: buffers of -0.0, a turn not yet begun, inputs of zeros, and outputs that hold nothing yet. -/
def start (m b : Nat) : Option (Fin 256) :=
  if m < 8 then some (if b % 4 = 3 then 128 else 0)
  else if m < 16 then some (Fin.ofNat 256 ((words sampleCalls).getD (b / 4) 0 / 256 ^ (b % 4)))
  else if (m - 16) / 8 % 5 < 3 then some 0 else none

/-- The parameter, on `n` rows. -/
def param (C : Calls) (j r n : Nat) : Nat :=
  C.place (C.tensor j r .output) + 2 ^ (8 * 8) * C.place (C.tensor j r .prenormed) + 2 ^ (8 * 16) * C.place (C.tensor j r .shard) + 2 ^ (8 * 24) * C.place (C.tensor j r .residual) +
    2 ^ (8 * 32) * C.place (C.tensor j r .gamma) + ((List.range 8).map fun q => 2 ^ (8 * (40 + 8 * q)) * C.buffer r q).sum + 2 ^ (8 * 552) * C.group r + 2 ^ (8 * 560) * C.buffer r r + 2 ^ (8 * 568) * (3 * C.size) +
    2 ^ (8 * 576) * 8 + 2 ^ (8 * 580) * r + 2 ^ (8 * 584) * n + 2 ^ (8 * 588) * 7168 + 2 ^ (8 * 592) * 0x358637BD + 2 ^ (8 * 640) * C.place (8 + r)

/-- Launch `k` of the sample: the two texts by turns of eight. Every launch may start while those before it still run. -/
def sampleLaunch (p d : KDecoded) (k : Nat) : Launched :=
  let j := k / 16; let r := k % 8; let n := sampleCalls.rows.getD j 0
  let ms := maps sampleCalls j r n
  { d := if k % 16 < 8 then p else d
    device := r
    inFlight := (List.range k).filter (· % 8 = r)
    multi := List.replicate 8 (sampleCalls.group r, 3 * sampleCalls.size)
    memory := fun i => (ms[i]?).elim (i - ms.length) (·.1)
    ℓ := { grid := if k % 16 < 8 then (n, 7, 1) else (n, 1, 1), block := if k % 16 < 8 then (128, 1, 1) else (896, 1, 1), dyn := if k % 16 < 8 then 0 else 43008
           args := [param sampleCalls j r n], arch := Env.b300
           allocs := ms.map fun (m, b, z) => ⟨b, z, start m⟩
           leader := fun _ _ _ => 0, policy := fun _ => false } }

def sample (p d : KDecoded) : Launches where
  launches := (List.range 64).map (sampleLaunch p d)
  init := start

/-! That the contract holds of it. -/

theorem sample_at {p d : KDecoded} {k : Nat} (hk : k < 64) : (sample p d).launches[k]? = some (sampleLaunch p d k) := by
  simp [sample, List.getElem?_range hk]

theorem sample_tensors : ∀ j < 4, ∀ r < 8, let C := sampleCalls; let a := param C j r (C.rows.getD j 0)
    (a.field 0 8 = C.place (C.tensor j r .output) ∧ a.field 8 8 = C.place (C.tensor j r .prenormed)) ∧
      a.field 16 8 = C.place (C.tensor j r .shard) ∧ a.field 24 8 = C.place (C.tensor j r .residual) ∧ a.field 32 8 = C.place (C.tensor j r .gamma) := by decide +kernel

theorem sample_buffers : ∀ j < 4, ∀ r < 8, let C := sampleCalls; let a := param C j r (C.rows.getD j 0)
    (∀ q < 8, a.field (40 + 8 * q) 8 = C.buffer r q) ∧ a.field 552 8 = C.group r ∧ a.field 560 8 = C.buffer r r ∧ a.field 568 8 = 3 * C.size := by decide +kernel

theorem sample_numbers : ∀ j < 4, ∀ r < 8, let C := sampleCalls; let n := C.rows.getD j 0; let a := param C j r n
    (a.field 576 4 = 8 ∧ a.field 580 4 = r) ∧ (a.field 584 4 = n ∧ a.field 588 4 = 7168) ∧ (a.field 592 4 = 0x358637BD ∧ a.field 596 4 = 0) ∧
      a.field 640 8 = C.place (8 + r) := by decide +kernel

theorem sample_launch {p d : KDecoded} {k j r n : Nat} (hj : k / 16 = j) (hr : k % 8 = r) (hn : sampleCalls.rows[j]? = some n) :
    Launch sampleCalls k j r n (sampleLaunch p d k) := by
  subst hj hr
  have hn' : sampleCalls.rows.getD (k / 16) 0 = n := by rw [List.getD_eq_getElem?_getD, hn]; rfl
  have hj : k / 16 < 4 := (List.getElem?_eq_some_iff.1 hn).1
  have hr : k % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨h1, h2⟩ := sample_tensors _ hj _ hr
  obtain ⟨h4, h5, h6, h7⟩ := sample_numbers _ hj _ hr
  subst hn'
  exact { device := rfl, arch := rfl, cluster := rfl, tensorMaps := rfl
          order := fun p => by simp [sampleLaunch]
          held := by simp [sampleLaunch, Function.comp_def]
          memories := fun i m h => by simp only [sampleLaunch, h]; rfl
          multicast := ⟨rfl, fun q _ => by
            simp only [sampleLaunch, List.length_map, List.getElem?_eq_none (Nat.le_add_right _ q), Option.elim_none, Nat.add_sub_cancel_left]⟩
          written := h1, read := h2, buffers := sample_buffers _ hj _ hr, ranks := h4, shape := h5, epsilon := h6, turn := h7 }

theorem sample_contract (p d : KDecoded) : Contract sampleCalls (sample p d) [p, d] where
  calls := ⟨by decide, by simp [sample, sampleCalls]⟩
  rows := by decide
  pushes j n hn r hr := by
    have hj : j < 4 := (List.getElem?_eq_some_iff.1 hn).1
    have e : push j r / 16 = j ∧ push j r % 8 = r ∧ push j r % 16 < 8 := by unfold push; omega
    refine ⟨_, sample_at (by unfold push; omega), by simp [sampleLaunch, e.2.2], sample_launch e.1 e.2.1 hn, ?_⟩
    simp [sampleLaunch, e, List.getD_eq_getElem?_getD, hn]
  norms j n hn r hr := by
    have hj : j < 4 := (List.getElem?_eq_some_iff.1 hn).1
    have e : norm j r / 16 = j ∧ norm j r % 8 = r ∧ ¬norm j r % 16 < 8 := by unfold norm; omega
    refine ⟨_, sample_at (by unfold norm; omega), by simp [sampleLaunch, e.2.2], sample_launch e.1 e.2.1 hn, ?_⟩
    simp only [sampleLaunch, e, List.getD_eq_getElem?_getD, hn, ite_false, Option.getD_some, and_self]
  room := by decide
  aligned := ⟨fun r q => by show 16 ∣ 0x7f0000000000 + 2 ^ 36 * r + 85 * 2 ^ 21 * q; omega, fun r => by show 16 ∣ 0x7f0000000000 + 2 ^ 36 * r + 85 * 2 ^ 21 * 8; omega, fun m => by show 16 ∣ 0x7f8000000000 + 2 ^ 30 * m ∧ 0x7f8000000000 + 2 ^ 30 * m ≠ 0; omega⟩
  tensors j hj r hr := by
    refine ⟨fun x => ?_, fun x y h => ?_⟩
    · show 16 ≤ ite _ _ _ ∧ ite _ _ _ % 8 = r
      split <;> omega
    · have hj : j < 4 := hj
      clear * - h hj hr
      revert h
      interval_cases j <;> cases x <;> cases y <;> simp [sampleCalls, Arr.nth]
  given j n hn r hr x hx b hb := by
    have hj : j < 4 := (List.getElem?_eq_some_iff.1 hn).1
    by_cases h : j = 3 ∧ x = .residual
    · obtain ⟨rfl, rfl⟩ := h
      cases hn
      exact .inr ⟨2, 96, .prenormed, by decide, rfl, .inr rfl, rfl, lt_trans hb (by decide)⟩
    · left
      show (start (ite _ _ _) b).isSome
      rw [ite_eq_right h]
      have hx' : x.nth < 3 := by rcases hx with rfl | rfl | rfl <;> decide
      unfold start
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  turns := by
    refine ⟨by decide, by decide, fun i hi => absurd hi (Nat.not_lt_zero i), fun r hr i v hv b hb => ?_⟩
    have hi : i < 9 := (List.getElem?_eq_some_iff.1 hv).1
    show (start (8 + r) (4 * i + b)).map Fin.val = _
    unfold start
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (4 * i + b) / 4 = i by omega, show (4 * i + b) % 4 = b by omega, List.getD_eq_getElem?_getD, hv]
    rfl
  empty r hr b _ := by
    have e : ∀ b, start r b = some (if b % 4 = 3 then 128 else 0) := fun b => by unfold start; rw [ite_eq_left hr]
    refine ⟨by show (start r b).isSome; rw [e]; rfl, fun hb _ i hi => ?_⟩
    show (start r (b + i)).map Fin.val = _
    rw [e]
    interval_cases i <;> simp [hb, show (b + 1) % 4 = 1 by omega, show (b + 2) % 4 = 2 by omega, show (b + 3) % 4 = 3 by omega]

theorem texts_read : texts.mapM (decodeKernelText · (dependent := true)) = .ok [text.program, normText.program] := by
  simp only [texts, List.mapM_cons, List.mapM_nil, text.decoded, normText.decoded]; rfl

/-- The four calls with both actual decodes. The second check admits each multicast range as one extra allocation. The pairwise check allows their common address because all eight memories differ. -/
theorem sample_admits : (sample text.program normText.program).Admits [text.program, normText.program] := by
  let p := text.program
  let d := normText.program
  have checks : ∀ g ∈ (sample text.program normText.program).launches, g.ℓ.checkAdmits g.d = true ∧
      (∀ a ∈ g.multi, ({g.ℓ with allocs := g.ℓ.allocs ++ [⟨a.1, a.2, fun _ => none⟩]} : KLaunch).checkAdmits g.d = true) ∧
      (g.multi.zipIdx g.ℓ.allocs.length).Pairwise fun (a, i) (b, j) => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 ∨ a = b ∧ g.memory i ≠ g.memory j := by decide +kernel
  have hv : ∀ g ∈ [text.program, normText.program], ∀ v ∈ g.V.vars, v.space ≠ .global := by decide +kernel
  have at' : ∀ k g, (sample p d).launches[k]? = some g → k < 64 ∧ g = sampleLaunch p d k := fun k g h => by
    have hk : k < 64 := by simpa [sample] using (List.getElem?_eq_some_iff.1 h).1
    exact ⟨hk, (Option.some.inj ((sample_at hk).symm.trans h)).symm⟩
  refine ⟨by simp [sample], fun g hg => ?_, fun k g hk => ?_⟩
  · have hd : g.d ∈ [p, d] := by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hg
      obtain ⟨-, rfl⟩ := at' k g hk
      by_cases c : k % 16 < 8 <;> simp [sampleLaunch, c]
    obtain ⟨ha, hm, hw⟩ := checks g hg
    refine ⟨hd, KLaunch.admits_of_check ha, hv _ hd, fun i A hA => ?_, fun a m => KLaunch.admits_of_check (hm a m), hw⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hg
    obtain ⟨-, rfl⟩ := at' k g hk
    simp only [sampleLaunch, List.getElem?_map] at hA
    obtain ⟨m, h, rfl⟩ := Option.map_eq_some_iff.1 hA
    simp only [sample, sampleLaunch, h, Option.elim_some]
  · obtain ⟨-, rfl⟩ := at' k g hk
    refine ⟨fun p hp => absurd hp List.not_mem_nil, fun i hi => ?_⟩
    have hi : i < k ∧ i % 8 = k % 8 := by simpa [sampleLaunch] using hi
    refine ⟨hi.1, fun q hq => ?_⟩
    obtain ⟨-, rfl⟩ := at' i q hq
    refine ⟨hi.2, fun x hx => ?_⟩
    have hx : x < i ∧ x % 8 = i % 8 := by simpa [sampleLaunch] using hx
    simp [sampleLaunch]; omega

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.sample_contract
#print axioms Lachesis.AllReduce.sample_admits
