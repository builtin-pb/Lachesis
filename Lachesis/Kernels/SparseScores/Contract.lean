import Kernels.SparseScores.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# The scores by which DeepSeek-V3.2 picks what to attend to: text, contract and one call

Before each attention layer DeepSeek-V3.2 scores, for every token of a step, the tokens of its request up to itself, and attends to the 2,048 best. `kernel.ptx` computes the scores. A token `i` has 64 queries `q[i, h]` of 128 FP8 numbers and a weight `w[i, h]` for each; a token `j` to be scored has one key `key[j]`, 128 FP8 numbers as well. Each 32 of them have a scale, a power of two. The score is

    Σ over the 64 heads h of  w[i, h] · max(0, key[j] · q[i, h]).

One launch does this for `rows` tokens, which may belong to several requests. The keys of those requests lie one request after another in one array, and row `i` is scored against the keys from `first i` up to `last i`. Its scores stand from the start of its line of the output on.

`Contract` is what the host gives, `sample` a small launch, `Real.lean` one of vLLM's, and `claim` (`Claim.lean`) the theorem: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: the numbers, what the output held before, where the arrays are, and the pointer to a schedule, which this kernel does not read. The formula above says what the kernel is for; that the scores it leaves are these, or how near, is not claimed yet.
-/

namespace Lachesis.SparseScores
open Front

section
variable (k : KLaunch)

/-! ## The parameters -/

/-- The rows to score, the keys in the array, and the numbers that a line of the output holds. -/
def rows : Nat := k.arg 0
def keys : Nat := k.arg 1
def line : Nat := k.arg 2

/-- Where parameter `i` lies in memory, as a tensor map is named by its place. -/
def place (i : Nat) : Nat := paramGeneric + 2 ^ 18 * (i + 1)

/-- The arrays: the queries, row by row, 64 to a row; four scales for each query, a byte each; the keys; four scales for each key; the heads' weights, row by row, in bf16; the first and the last key of each row, a 32-bit number each; and the output, line by line, in bf16. -/
inductive Arr | query | queryScale | key | keyScale | weight | first | last | out
  deriving DecidableEq

/-- Where an array begins: three are given by their addresses, five by tensor maps. -/
def Arr.addr : Arr → Nat
  | first => k.arg 3 | last => k.arg 4 | out => k.arg 6
  | query => mapped 7 | queryScale => mapped 8 | key => mapped 9 | keyScale => mapped 10 | weight => mapped 11
where mapped (i : Nat) : Nat := ((k.maps.lookup (place i)).map (·.base)).getD 0

/-- An array's bytes. The keys' scales are rounded up to 16 bytes, the output to an even number of lines. -/
def Arr.size : Arr → Nat
  | query => 8192 * rows k | queryScale => 256 * rows k | key => 128 * keys k | keyScale => 16 * ((keys k + 3) / 4) | weight => 128 * rows k
  | first => 4 * rows k | last => 4 * rows k | out => 2 * (line k * (2 * ((rows k + 1) / 2)))

/-- **Row `i` is scored against the keys from `first i` up to `last i`**, the last not among them. -/
def first (i : Nat) : Nat := k.word (Arr.first.addr k + 4 * i)
def last (i : Nat) : Nat := k.word (Arr.last.addr k + 4 * i)

/-- The five maps, each at its parameter: 128 queries or 128 keys at a time, two rows of scales or weights, 128 scales of keys. -/
def five (query queryScale key keyScale weight : Nat) : List (Nat × Tmap) :=
  [(place 7, { base := query, axes := [⟨128, 1, 128, 1⟩, ⟨64 * rows k, 128, 128, 1⟩], span := 128, atom := 16 }),
    (place 8, { base := queryScale, axes := [⟨64, 4, 64, 1⟩, ⟨rows k, 256, 2, 1⟩], span := 16, atom := 16 }),
    (place 9, { base := key, axes := [⟨128, 1, 128, 1⟩, ⟨keys k, 128, 128, 1⟩], span := 128, atom := 16 }),
    (place 10, { base := keyScale, axes := [⟨4 * ((keys k + 3) / 4), 4, 128, 1⟩, ⟨1, 0, 1, 1⟩], span := 16, atom := 16 }),
    (place 11, { base := weight, axes := [⟨64, 2, 64, 1⟩, ⟨rows k, 128, 2, 1⟩], span := 16, atom := 16 })]

/-! ## The contract -/

/-- **What the host gives.** -/
structure Contract : Prop where
  /-- A B300; a block for each of its 148 processors, of 512 threads, each block by itself. -/
  arch : k.arch = Env.b300
  grid : k.grid = (148, 1, 1)
  block : k.block = (512, 1, 1)
  cluster : k.cluster = (1, 1, 1)
  /-- The shared memory that the kernel lays out itself. -/
  dyn : k.dyn = 203776
  /-- The sizes are `int`s, the number of queries among them, and so are the places that the kernel reckons with, up to 383 past the last key. -/
  rows : 0 < rows k ∧ 64 * rows k < 2 ^ 31
  keys : 0 < keys k ∧ keys k + 384 ≤ 2 ^ 31
  line : 0 < line k ∧ line k < 2 ^ 31
  /-- A row's keys are in the array, and its scores fit its line. -/
  spans : ∀ i < SparseScores.rows k, first k i ≤ last k i ∧ last k i ≤ SparseScores.keys k ∧ last k i - first k i ≤ SparseScores.line k
  /-- The maps, and no other. -/
  maps : k.maps = five k (Arr.query.addr k) (Arr.queryScale.addr k) (Arr.key.addr k) (Arr.keyScale.addr k) (Arr.weight.addr k)
  /-- The arrays are in memory: those of the maps at multiples of 16 bytes, the numbers of 32 bits at multiples of 4, the output at a multiple of 2. -/
  aligned : (∀ x ∈ [Arr.query, .queryScale, .key, .keyScale, .weight], 16 ∣ x.addr k) ∧ 4 ∣ Arr.first.addr k ∧ 4 ∣ Arr.last.addr k ∧ 2 ∣ Arr.out.addr k
  buffers : ∀ x : Arr, k.Buffer (x.addr k) (x.size k)
  /-- What belongs to the rows is written, and so is each key that some row is scored against, with its scale. -/
  written : ∀ x ∈ [Arr.query, .queryScale, .weight, .first, .last], k.Written (x.addr k) (x.size k)
  scored : ∀ i < SparseScores.rows k, ∀ j, first k i ≤ j → j < last k i → k.Written (Arr.key.addr k + 128 * j) 128 ∧ k.Written (Arr.keyScale.addr k + 4 * j) 4
  /-- None of them shares a byte with the output. -/
  apart : ∀ x : Arr, x ≠ .out → Apart (x.addr k) (x.size k) (Arr.out.addr k) (Arr.out.size k)

end

/-! ## A small launch -/

/-- Where a driver may put the eight arrays. -/
def spots : Arr → Nat
  | .query => 0x7fe940000000 | .queryScale => 0x7fe980000000 | .key => 0x7fe9c0000000 | .keyScale => 0x7fea00000000
  | .weight => 0x7fea40000000 | .first => 0x7fea80000000 | .last => 0x7feac0000000 | .out => 0x7feb00000000

/-- The bytes of an array of 32-bit numbers. -/
def numbers (f : Nat → Nat) (b : Nat) : Option (Fin 256) := some (Fin.ofNat 256 (f (b / 4) / 256 ^ (b % 4)))

/-- A launch of `m` rows and `n` keys, lines of `s`, with the spans `[a i, z i)`: every number of a query and of a key is 1, and so are the scales and the weights; the places behind the last key's scale, and the output, were never written. The bits that stand for a map are its number among the five. -/
def launch (m n s : Nat) (a z : Nat → Nat) : KLaunch :=
  let maps : List Tmap :=
    [{ base := spots .query, axes := [⟨128, 1, 128, 1⟩, ⟨64 * m, 128, 128, 1⟩], span := 128, atom := 16 },
      { base := spots .queryScale, axes := [⟨64, 4, 64, 1⟩, ⟨m, 256, 2, 1⟩], span := 16, atom := 16 },
      { base := spots .key, axes := [⟨128, 1, 128, 1⟩, ⟨n, 128, 128, 1⟩], span := 128, atom := 16 },
      { base := spots .keyScale, axes := [⟨4 * ((n + 3) / 4), 4, 128, 1⟩, ⟨1, 0, 1, 1⟩], span := 16, atom := 16 },
      { base := spots .weight, axes := [⟨64, 2, 64, 1⟩, ⟨m, 128, 2, 1⟩], span := 16, atom := 16 }]
  { grid := (148, 1, 1), block := (512, 1, 1), cluster := (1, 1, 1), dyn := 203776, arch := Env.b300, leader := fun _ _ _ => 0, policy := fun _ => false
    args := [m, n, s, spots .first, spots .last, 0, spots .out, 0, 1, 2, 3, 4]
    allocs := [⟨spots .query, 8192 * m, fun _ => some 0x38⟩, ⟨spots .queryScale, 256 * m, fun _ => some 0x7f⟩, ⟨spots .key, 128 * n, fun _ => some 0x38⟩,
      ⟨spots .keyScale, 16 * ((n + 3) / 4), fun b => if b < 4 * n then some 0x7f else none⟩, ⟨spots .weight, 128 * m, fun b => some (if b % 2 = 0 then 0x80 else 0x3f)⟩,
      ⟨spots .first, 4 * m, numbers a⟩, ⟨spots .last, 4 * m, numbers z⟩, ⟨spots .out, 2 * (s * (2 * ((m + 1) / 2))), fun _ => none⟩]
    maps := maps.zipIdx.map fun (t, i) => (place (7 + i), t)
    mapOf := fun x => maps[x]? }

theorem launch_addr (m n s : Nat) (a z : Nat → Nat) (x : Arr) : x.addr (launch m n s a z) = spots x := by cases x <;> rfl

/-- **The contract holds of such a launch** where the two arrays say `a` and `z` and these do as `spans` asks. -/
theorem launch_contract {m n s : Nat} {a z : Nat → Nat} (hm : 0 < m ∧ 64 * m ≤ 2 ^ 17) (hn : 0 < n ∧ n ≤ 2 ^ 17) (hs : 0 < s ∧ s ≤ 2 ^ 17)
    (e : ∀ i < m, first (launch m n s a z) i = a i ∧ last (launch m n s a z) i = z i) (h : ∀ i < m, a i ≤ z i ∧ z i ≤ n ∧ z i - a i ≤ s) :
    Contract (launch m n s a z) := by
  exact {
    arch := rfl, grid := rfl, block := rfl, cluster := rfl, dyn := rfl
    rows := ⟨hm.1, by change 64 * m < _; omega⟩, keys := ⟨hn.1, by change n + 384 ≤ _; omega⟩, line := ⟨hs.1, by change s < _; omega⟩
    spans := fun i hi => by rw [(e i hi).1, (e i hi).2]; exact h i hi
    maps := rfl
    aligned := by simp only [launch_addr]; decide
    buffers := fun x => by
      rw [launch_addr]
      cases x
      · exact ⟨_, .head _, le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.head _), le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), le_rfl, le_rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), le_rfl, le_rfl⟩
    written := fun x hx => by
      rw [launch_addr]
      cases x <;> simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, or_true] at hx
      · exact ⟨_, .head _, le_rfl, le_rfl, fun _ _ => rfl⟩
      · exact ⟨_, .tail _ (.head _), le_rfl, le_rfl, fun _ _ => rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), le_rfl, le_rfl, fun _ _ => rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), le_rfl, le_rfl, fun _ _ => rfl⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), le_rfl, le_rfl, fun _ _ => rfl⟩
    scored := fun i hi j _ hj => by
      rw [(e i hi).2] at hj
      have := (h i hi).2.1
      rw [launch_addr, launch_addr]
      refine ⟨⟨_, .tail _ (.tail _ (.head _)), Nat.le_add_right _ _, by change spots .key + 128 * j + 128 ≤ spots .key + 128 * n; omega, fun _ _ => rfl⟩,
        ⟨_, .tail _ (.tail _ (.tail _ (.head _))), Nat.le_add_right _ _, by change spots .keyScale + 4 * j + 4 ≤ spots .keyScale + 16 * ((n + 3) / 4); omega, fun b hb => ?_⟩⟩
      change (if spots .keyScale + 4 * j - spots .keyScale + b < 4 * n then some (0x7f : Fin 256) else none).isSome
      rw [ite_eq_left (by omega)]; rfl
    apart := fun x hx => by
      rw [launch_addr, launch_addr]
      left
      cases x <;> first | exact absurd rfl hx | (simp only [spots, Arr.size, rows, keys, KLaunch.arg, launch, List.getD_cons_zero, List.getD_cons_succ]; omega) }

/-- **Two requests**: the last 201 tokens of one of 1,033, whose first 832 are cached, and a whole one of 96. It is as small as shows the kernel at work; vLLM scores requests this short only in a step that also decodes. -/
def sample : KLaunch := launch 297 1129 1536 (fun i => if i < 201 then 0 else 1033) fun i => 833 + i

theorem sample_contract : Contract sample := launch_contract (by decide) (by decide) (by decide) (by decide +kernel) fun i hi => by split <;> omega

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.SparseScores
