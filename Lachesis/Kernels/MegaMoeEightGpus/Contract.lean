import Kernels.MegaMoeEightGpus.Text
import Front.Prog
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# A layer of experts on eight GPUs at once: the claim

`kernel.ptx` runs one mixture-of-experts layer of DeepSeek-V4-Pro on eight GPUs. Each GPU has 48 of the 384 experts and its own share of the tokens, at most 2,048 rows of 7,168 FP8 numbers. A row goes to six experts, on whatever GPUs these are, and to one expert that every GPU has for itself, the shared one. An expert multiplies its rows by a first matrix (6,144 by 7,168), turns the products into 3,072 numbers a row, gates times values, rounds these to FP8 with new scales, and multiplies them by a second matrix (7,168 by 3,072); a row's output is the sum of its experts' results, in bf16.

One launch on each GPU does all of it, and the eight **run at the same time and work in each other's memory**. Each rank (one GPU, one process) has a buffer that the seven others map too. A rank counts its rows for every expert and tells the expert's rank how many come, and which; the expert's rank then fetches each row out of its owner's buffer, and at the end stores the row's result into its owner's buffer again. Who has announced, stored and cleared is told by words in the buffers. Inside a rank 148 blocks, in pairs, share the work out among themselves at run time.

`Contract` is what the host gives, `sample` two calls of vLLM's, and `claim` (`Claim.lean`) what is proved: every program of calls that the contract admits is safe, and some run of it comes to its end. The program is not one launch but sixteen a call: before each rank's kernel, on the same stream, comes the launch that writes the rank's tokens into its buffer, for which `writer.ptx` stands. That launch has to be there. A peer reads those tokens, and nothing but this kernel's own announcement tells the peer that they are written; were they there from the start, a kernel that forgot to say so would pass. And there may be many calls, one after another, because a rank goes on to the next while others still end the last.

`host.md` names the host's line for each clause. What the contract does not name is free: tokens, scales and weights, which experts the rows go to, the matrices, where each process has mapped each buffer, what the outputs held before. What the layer computes is stated in `Layer.lean` and proved in `Results.lean`.
-/

namespace Lachesis.MegaMoeEightGpus
open Front

/-! ## A rank's buffer

At its head the words by which the ranks and the blocks work together. Then where each fetched row came from; the rank's own rows, as the launch before writes them; the shared expert's numbers between its products; the ring, 122,880 places for the rows that the rank's experts get, in tiles of 192; the numbers between their products; and the results, a copy of the rank's rows for each of the seven experts of a row. By byte offsets: -/
namespace At

def words : Nat := 155357952
/-- The rank's own rows: 17,280 have room. First the numbers; then a scale to each 32; the six experts of each row, 8 bytes each, and their weights; and the scales once more, in the order in which the tensor cores take the shared expert's. -/
def token : Nat := 165449472
def scale : Nat := 289312512
def expert : Nat := 293183232
def weight : Nat := 294012672
def sharedScale : Nat := 294427392
def sharedInner : Nat := 325393152
def sharedInnerScale : Nat := 378477312
/-- The ring. -/
def row : Nat := 391748352
def rowScale : Nat := 1272552192
def inner : Nat := 1493244672
def innerScale : Nat := 1870732032
/-- The end. -/
def size : Nat := 3699186432

end At

/-- **The words that are not zero after `c` calls**, by their offsets: two barriers of the blocks, whose top bit turns with each call; the ranks' barrier, a count of the calls and two signals, to each of which every rank adds one in one call and takes it away two calls later. -/
def after (c : Nat) : List (Nat × Nat) :=
  [(0, 2 ^ 31 * (c % 2)), (4, 2 ^ 31 * (c % 2)), (16, c % 2 ^ 32), (20, if c % 4 = 1 ∨ c % 4 = 2 then 8 else 0), (24, if c % 4 = 2 ∨ c % 4 = 3 then 8 else 0)]

/-! ## The program -/

/-- What the host knows of the calls beside what it passes. -/
structure Calls where
  /-- How many calls all ranks had ended on these buffers before the first of these. -/
  before : Nat
  /-- These calls, one after another, by the number of rows that each rank has. -/
  rows : List Nat
  /-- In call `j`, on rank `r`, the expert of row `i` at its place `p` of six, `2 ^ 64 - 1` for none. -/
  expert (j r i p : Nat) : Nat
  /-- Where rank `r`'s process has mapped the buffer of rank `q`. -/
  buffer (r q : Nat) : Nat

/-- The launches, by number: sixteen a call, first the eight writers, then the eight kernels. -/
def writer (j r : Nat) : Nat := 16 * j + r
def kernel (j r : Nat) : Nat := 16 * j + 8 + r

/-- What a rank had launched for the call before. -/
def earlier (j r : Nat) : List Nat := if j = 0 then [] else [writer (j - 1) r, kernel (j - 1) r]

/-- The program's memories, by number: the ranks' eight buffers, then what each launch alone uses, at most nine tensors. -/
def own (launch i : Nat) : Nat := 8 + 9 * launch + i

/-- What a writer copies into its rank's buffer, from `At.token` to `At.sharedInner`. -/
def source (j r : Nat) : Nat := own (writer j r) 0

/-- A memory's `n` bytes from `off` start as the number `v`. -/
def Starts (S : Launches) (m off n v : Nat) : Prop := ∀ b < n, (S.init m (off + b)).map Fin.val = some (v / 256 ^ b % 256)

/-! ## The tensor maps -/

/-- Lines of `width` bytes at `base`: `span` bytes of `box` lines at a time. -/
def lineMap (base width lines span box : Nat) : Tmap :=
  { base, axes := [⟨width, 1, span, 1⟩, ⟨lines, width, box, 1⟩], span, atom := 16 }

/-- Scales, four to a word: a word for each line and 128 columns, the lines of 128 columns together; `box` words at a time. -/
def scaleMap (base lines columns box : Nat) : Tmap :=
  { base, axes := [⟨lines, 4, box, 1⟩, ⟨columns, 4 * lines, 1, 1⟩], span := 16, atom := 16 }

/-- The shared expert's FP8 matrix of `n` rows by `m`, in halves of `n / 2` rows. -/
def sharedMap (base n m : Nat) : Tmap :=
  { base, axes := [⟨m, 1, 128, 1⟩, ⟨n / 2, m, 128, 1⟩, ⟨2, n / 2 * m, 1, 1⟩, ⟨1, n * m, 1, 1⟩], span := 128, atom := 16 }

/-- The 48 experts' FP4 matrices of `n` rows by `m`, sixteen numbers to 8 bytes, each of which a copy spreads over 16 bytes of shared memory. -/
def expertMap (base n m : Nat) : Tmap :=
  { base, axes := [⟨m / 16, 8, 8, 1⟩, ⟨n / 2, m / 2, 128, 1⟩, ⟨2, n / 2 * (m / 2), 1, 1⟩, ⟨48, n * (m / 2), 1, 1⟩], span := 128, atom := 16, pack := 16, pad := 8 }

/-- The tensors that a kernel uses beside the buffers. -/
inductive Arr | output | first | firstScale | second | secondScale | sharedFirst | sharedFirstScale | sharedSecond | sharedSecondScale
  deriving DecidableEq

def Arr.nth : Arr → Nat
  | output => 0 | first => 1 | firstScale => 2 | second => 3 | secondScale => 4 | sharedFirst => 5 | sharedFirstScale => 6 | sharedSecond => 7 | sharedSecondScale => 8

/-- A tensor's bytes, for `n` rows a rank. -/
def Arr.size (n : Nat) : Arr → Nat
  | output => 2 * 7168 * n
  | first => 48 * 6144 * 7168 / 2 | firstScale => 48 * 6144 * 7168 / 32 | second => 48 * 7168 * 3072 / 2 | secondScale => 48 * 7168 * 3072 / 32
  | sharedFirst => 6144 * 7168 | sharedFirstScale => 6144 * 7168 / 32 | sharedSecond => 7168 * 3072 | sharedSecondScale => 7168 * 3072 / 32

def arrs : List Arr := [.output, .first, .firstScale, .second, .secondScale, .sharedFirst, .sharedFirstScale, .sharedSecond, .sharedSecondScale]

/-- The eighteen maps, for the rank's own buffer at `b` and its tensors at `a`: nine for the experts, then nine for the shared one. -/
def eighteen (b : Nat) (a : Arr → Nat) : List Tmap :=
  [lineMap (b + At.row) 7168 122880 128 96, scaleMap (b + At.rowScale) 983040 56 256, expertMap (a .first) 6144 7168, scaleMap (a .firstScale) 6144 (56 * 48) 128,
    lineMap (b + At.inner) 3072 122880 64 32, lineMap (b + At.inner) 3072 122880 128 96, scaleMap (b + At.innerScale) 983040 24 256, expertMap (a .second) 7168 3072, scaleMap (a .secondScale) 7168 (24 * 48) 128,
    lineMap (b + At.token) 7168 17280 128 96, scaleMap (b + At.sharedScale) 138240 56 256, sharedMap (a .sharedFirst) 6144 7168, scaleMap (a .sharedFirstScale) 6144 56 128,
    lineMap (b + At.sharedInner) 3072 17280 64 32, lineMap (b + At.sharedInner) 3072 17280 128 96, scaleMap (b + At.sharedInnerScale) 138240 24 256, sharedMap (a .sharedSecond) 7168 3072, scaleMap (a .sharedSecondScale) 7168 24 128]

/-- The maps for an expert's last tile, 8, 16, ..., 88 rows high a block, for the four tensors that tiles are read from; 128 bytes apart in one parameter, with room for 14 to a tensor. -/
def low (b : Nat) : List (Nat × Tmap) :=
  [(At.row, 7168, 122880), (At.inner, 3072, 122880), (At.token, 7168, 17280), (At.sharedInner, 3072, 17280)].zipIdx.flatMap fun ((off, width, lines), t) =>
    (List.range 11).map fun q => (128 * (14 * t + q), lineMap (b + off) width lines 128 (8 * (q + 1)))

/-- Parameter `i`'s place. -/
def place (i : Nat) : Nat := paramGeneric + 2 ^ 18 * (i + 1)

/-- **Every map at its place**: the eighteen from the fifth parameter on, and the low ones in the 23rd. -/
def placed (b : Nat) (a : Arr → Nat) : List (Nat × Tmap) :=
  ((eighteen b a).zipIdx 4).map (fun (m, i) => (place i, m)) ++ (low b).map fun (off, m) => (place 22 + off, m)

/-! ## The contract -/

/-- Allocation `i` of a launch: its base. -/
def base (g : Launched) (i : Nat) : Nat := ((g.ℓ.allocs[i]?).map (·.base)).getD 0

/-- Where a kernel's tensor lies. -/
def Arr.addr (g : Launched) (x : Arr) : Nat := base g (8 + x.nth)

section
variable (C : Calls) (j r : Nat) (g : Launched)

/-- **Rank `r`'s writer of call `j`**: it stores `source j r` into the rank's buffer, from `At.token` to `At.sharedInner`, 8 bytes a thread. -/
structure Writes : Prop where
  device : g.device = r
  /-- It comes after what the rank launched for the call before. -/
  order : g.prereqs = earlier j r ∧ g.inFlight = []
  arch : g.ℓ.arch = Env.b300
  grid : g.ℓ.grid = (78098, 1, 1)
  block : g.ℓ.block = (256, 1, 1)
  cluster : g.ℓ.cluster = (1, 1, 1)
  maps : g.ℓ.maps = []
  tensors : g.ℓ.allocs.map (·.size) = [At.size, At.sharedInner - At.token]
  memories : g.memory 0 = r ∧ g.memory 1 = source j r
  multi : g.multi = []
  buffer : base g 0 = C.buffer r r
  aligned : 8 ∣ base g 1
  args : g.ℓ.args = [C.buffer r r + At.token, base g 1, (At.sharedInner - At.token) / 8]

/-- **Rank `r`'s kernel of call `j`**, on `n` rows. -/
structure Runs (n : Nat) : Prop where
  device : g.device = r
  /-- It may start while the writer still runs; the kernel waits for it. What the rank launched for the call before has ended. -/
  order : g.prereqs = earlier j r ∧ g.inFlight = [writer j r]
  /-- A block on each of a B300's 148 processors, 512 threads a block, in pairs. -/
  arch : g.ℓ.arch = Env.b300
  grid : g.ℓ.grid = (148, 1, 1)
  block : g.ℓ.block = (512, 1, 1)
  cluster : g.ℓ.cluster = (2, 1, 1)
  /-- The shared memory that the kernel lays out itself. -/
  dyn : g.ℓ.dyn = 229764
  /-- A step of at most 16,384 tokens gives a rank at most 2,048 rows. For these numbers of them the host takes tiles of 192, and so this text; for the others, other texts. -/
  rows : (938 ≤ n ∧ n ≤ 1429) ∨ (1924 ≤ n ∧ n ≤ 2048)
  /-- The ranks' buffers, each where this rank's process has mapped it, and nine tensors of the rank's own. -/
  tensors : g.ℓ.allocs.map (·.size) = List.replicate 8 At.size ++ arrs.map (Arr.size n)
  memories : ∀ i < 17, g.memory i = if i < 8 then i else own (kernel j r) (i - 8)
  multi : g.multi = []
  buffers : ∀ q < 8, base g q = C.buffer r q
  aligned : ∀ x : Arr, 16 ∣ x.addr g
  /-- The matrices are written. -/
  written : ∀ x : Arr, x ≠ .output → g.ℓ.Written (x.addr g) (x.size n)
  /-- The output's address; no statistics; the rows; and no normalization. -/
  output : g.ℓ.arg 0 = Arr.output.addr g
  statistics : g.ℓ.arg 1 = 0
  count : g.ℓ.arg 2 = n
  normalization : g.ℓ.arg 24 = 0 ∧ g.ℓ.arg 25 = 0
  /-- The rank's own buffer; what to add to an address in it for the same place in rank `q`'s, with room for 72 ranks; and which rank this is. -/
  peers : (g.ℓ.arg 3).field 0 8 = C.buffer r r ∧ (∀ q < 72, (g.ℓ.arg 3).field (8 * (q + 1)) 8 = if q < 8 then (C.buffer r q + 2 ^ 64 - C.buffer r r) % 2 ^ 64 else 0) ∧
    (g.ℓ.arg 3).field 584 4 = r
  /-- The maps, and no other. -/
  maps : g.ℓ.maps.Perm (placed (C.buffer r r) (Arr.addr g))

end

/-- **What the host gives**: the calls `C`, each of a writer and a kernel on every rank. -/
structure Contract (C : Calls) (S : Launches) (ds : List KDecoded) : Prop where
  calls : C.rows ≠ [] ∧ S.launches.length = 16 * C.rows.length
  /-- Each process has mapped a buffer where it had room, at a multiple of 128. -/
  mapped : ∀ r < 8, ∀ q < 8, 128 ∣ C.buffer r q
  /-- None lies in the last 8 GiB below `2 ^ 40`, where the front end begins the generic addresses of shared memory: a premise of ours, which a driver's own addresses, near `2 ^ 47`, meet. The kernel stores results at generic addresses that it reckons from a number it has loaded, and in the model such a load holds nothing back. -/
  clear : ∀ r < 8, ∀ q < 8, C.buffer r q + 2 ^ 33 ≤ 2 ^ 40 ∨ 2 ^ 40 ≤ C.buffer r q
  writers : ∀ j < C.rows.length, ∀ r < 8, ∃ g, S.launches[writer j r]? = some g ∧ ds[0]? = some g.d ∧ Writes C j r g
  kernels : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∃ g, S.launches[kernel j r]? = some g ∧ ds[1]? = some g.d ∧ Runs C j r g n
  /-- Every byte of a buffer holds some number, and its words are as the calls before left them. -/
  buffers : ∀ r < 8, (∀ b < At.size, (S.init r b).isSome) ∧ (∀ w ∈ after C.before, Starts S r w.1 4 w.2) ∧ ∀ b, 28 ≤ b → b < At.words → Starts S r b 1 0
  /-- So does every byte that a writer will store; among them each row's six experts, of the 384, or -1. -/
  sources : ∀ j < C.rows.length, ∀ r < 8, ∀ b < At.sharedInner - At.token, (S.init (source j r) b).isSome
  experts : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∀ i < n, ∀ p < 6, (C.expert j r i p < 384 ∨ C.expert j r i p = 2 ^ 64 - 1) ∧
    Starts S (source j r) (At.expert - At.token + 8 * (6 * i + p)) 8 (C.expert j r i p)

/-- No launch has a multimem address. -/
theorem Contract.plain {C : Calls} {S : Launches} {ds : List KDecoded} (h : Contract C S ds) (κ : Fin S.launches.length) : S.launches[κ].multi = [] := by
  have hj : κ.val / 16 < C.rows.length := by have := lt_of_lt_of_eq κ.isLt h.calls.2; omega
  by_cases hr : κ.val % 16 < 8
  · obtain ⟨g, hg, -, H⟩ := h.writers _ hj _ hr
    rw [show writer (κ.val / 16) (κ.val % 16) = κ.val by unfold writer; omega, List.getElem?_eq_getElem κ.isLt] at hg
    cases hg; exact H.multi
  · obtain ⟨g, hg, -, H⟩ := h.kernels _ _ (List.getElem?_eq_getElem hj) (κ.val % 16 - 8) (by omega)
    rw [show kernel (κ.val / 16) (κ.val % 16 - 8) = κ.val by unfold kernel; omega, List.getElem?_eq_getElem κ.isLt] at hg
    cases hg; exact H.multi

/-! ## Two calls -/

/-- Where a driver may put rank `q`'s buffer for rank `r`: each process its own first, so no two see one at the same address. -/
def view (r q : Nat) : Nat := 0x7f0000000000 + 2 ^ 32 * ((q + 8 - r) % 8)

/-- Where it may put a rank's nine tensors, or what a writer copies. -/
def spot (i : Nat) : Nat := 0x7f2000000000 + 2 ^ 32 * i

/-- Of every 17 rows one is padding; the others go to six experts, on several ranks. -/
def route (i p : Nat) : Nat := if i % 17 = 16 then 2 ^ 64 - 1 else (7 * i + 64 * p) % 384

/-- What the program starts from: the writers copy these experts, the outputs hold nothing yet, all else is zeros. -/
def start (m b : Nat) : Option (Fin 256) :=
  let k := (m - 8) / 9
  let o := b - (At.expert - At.token)
  if m < 8 ∨ (m - 8) % 9 ≠ 0 then some 0
  else if 8 ≤ k % 16 then none
  else if At.expert - At.token ≤ b ∧ b < At.expert - At.token + 8 * (6 * 2048) then some (Fin.ofNat 256 (route (o / 8 / 6) (o / 8 % 6) / 256 ^ (o % 8)))
  else some 0

/-- A launch's tensors, with the memories that they are. -/
def held (tensors : List (Nat × Nat × Nat)) : List Alloc := tensors.map fun (m, b, n) => ⟨b, n, start m⟩

def sampleWriter (w : KDecoded) (j r : Nat) : Launched where
  d := w
  device := r
  prereqs := earlier j r
  memory i := if i = 0 then r else source j r
  ℓ := { grid := (78098, 1, 1), block := (256, 1, 1), dyn := 0, arch := Env.b300
         args := [view r r + At.token, spot 0, (At.sharedInner - At.token) / 8]
         allocs := held [(r, view r r, At.size), (source j r, spot 0, At.sharedInner - At.token)]
         leader := fun _ _ _ => 0, policy := fun _ => false }

/-- The tensors of a kernel, and its maps; the bits that stand for a map are its number in the list. -/
def sampleMaps (r : Nat) : List (Nat × Tmap) := placed (view r r) fun x => spot x.nth
/-- The ranks' buffers as the host passes them: the rank's own; what to add to an address in it for the same place in each of the eight; which rank it is. -/
def table (r : Nat) : Nat :=
  view r r + ((List.range 8).map fun q => 2 ^ (64 * (q + 1)) * ((view r q + 2 ^ 64 - view r r) % 2 ^ 64)).sum + 2 ^ (8 * 584) * r

def sampleKernel (d : KDecoded) (j r : Nat) : Launched where
  d := d
  device := r
  prereqs := earlier j r
  inFlight := [writer j r]
  memory i := if i < 8 then i else own (kernel j r) (i - 8)
  ℓ := { grid := (148, 1, 1), block := (512, 1, 1), cluster := (2, 1, 1), dyn := 229764, arch := Env.b300
         args := [spot 0, 0, 2048, table r] ++
           List.range 18 ++ [((low (view r r)).zipIdx.map fun ((off, _), i) => 2 ^ (8 * off) * (i + 18)).sum] ++ [0, 0, 0]
         allocs := held (((List.range 8).map fun q => (q, view r q, At.size)) ++ arrs.map fun x => (own (kernel j r) x.nth, spot x.nth, x.size 2048))
         maps := sampleMaps r
         mapOf := fun x => ((sampleMaps r)[x]?).map (·.2)
         leader := fun _ _ _ => 0, policy := fun _ => false }

/-- **Two layers of a whole step of vLLM's with DeepSeek-V4-Pro**: 2,048 rows on each rank, the first calls on buffers of zeros. The numbers are all zeros. -/
def sample (w d : KDecoded) : Launches where
  launches := (List.range 2).flatMap fun j => (List.range 8).map (sampleWriter w j) ++ (List.range 8).map (sampleKernel d j)
  init := start

/-- What the host knows of them. -/
def sampleCalls : Calls := ⟨0, [2048, 2048], fun _ _ i p => route i p, view⟩

theorem writer_at {w d : KDecoded} {j r : Nat} (hj : j < 2) (hr : r < 8) : (sample w d).launches[writer j r]? = some (sampleWriter w j r) := by
  interval_cases j <;> interval_cases r <;> rfl

theorem kernel_at {w d : KDecoded} {j r : Nat} (hj : j < 2) (hr : r < 8) : (sample w d).launches[kernel j r]? = some (sampleKernel d j r) := by
  interval_cases j <;> interval_cases r <;> rfl

theorem sample_held (d : KDecoded) (j r : Nat) (x : Arr) : (sampleKernel d j r).ℓ.allocs[8 + x.nth]? = some ⟨spot x.nth, x.size 2048, start (own (kernel j r) x.nth)⟩ := by
  cases x <;> rfl

theorem sample_addr (d : KDecoded) (j r : Nat) (x : Arr) : x.addr (sampleKernel d j r) = spot x.nth := by
  unfold Arr.addr base
  rw [sample_held, Option.map_some, Option.getD_some]

theorem start_source {j r b : Nat} (hr : r < 8) : start (source j r) b =
    if At.expert - At.token ≤ b ∧ b < At.expert - At.token + 8 * (6 * 2048) then some (Fin.ofNat 256 (route ((b - (At.expert - At.token)) / 8 / 6) ((b - (At.expert - At.token)) / 8 % 6) / 256 ^ ((b - (At.expert - At.token)) % 8)))
    else some 0 := by
  unfold start source own writer
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sample_writes (w : KDecoded) (j : Nat) {r : Nat} : Writes sampleCalls j r (sampleWriter w j r) where
  device := rfl
  order := ⟨rfl, rfl⟩
  arch := rfl
  grid := rfl
  block := rfl
  cluster := rfl
  maps := rfl
  tensors := rfl
  memories := ⟨rfl, rfl⟩
  multi := rfl
  buffer := rfl
  aligned := by show 8 ∣ spot 0; decide +kernel
  args := rfl

theorem sample_runs (d : KDecoded) (j : Nat) {r : Nat} (hr : r < 8) : Runs sampleCalls j r (sampleKernel d j r) 2048 where
  device := rfl
  order := ⟨rfl, rfl⟩
  arch := rfl
  grid := rfl
  block := rfl
  cluster := rfl
  dyn := rfl
  rows := by decide
  tensors := rfl
  memories _ _ := rfl
  multi := rfl
  buffers q hq := by interval_cases q <;> rfl
  aligned x := by rw [sample_addr]; cases x <;> decide +kernel
  written x hx := by
    rw [sample_addr]
    refine ⟨_, List.mem_of_getElem? (sample_held d j r x), le_rfl, le_rfl, fun b _ => ?_⟩
    have : 0 < x.nth ∧ x.nth < 9 := by cases x <;> simp_all [Arr.nth]
    show (start _ _).isSome
    unfold start own
    rw [ite_eq_left (by omega)]; rfl
  output := (sample_addr d j r .output).symm
  statistics := rfl
  count := rfl
  normalization := ⟨rfl, rfl⟩
  peers := by
    show (table r).field 0 8 = view r r ∧ (∀ q < 72, (table r).field (8 * (q + 1)) 8 = if q < 8 then (view r q + 2 ^ 64 - view r r) % 2 ^ 64 else 0) ∧ (table r).field 584 4 = r
    interval_cases r <;> decide +kernel
  maps := by rw [show Arr.addr (sampleKernel d j r) = fun x => spot x.nth from funext (sample_addr d j r)]; exact .refl _

theorem sample_contract (w d : KDecoded) : Contract sampleCalls (sample w d) [w, d] where
  calls := ⟨by decide, rfl⟩
  mapped r hr q hq := by show 128 ∣ view r q; unfold view; omega
  clear r _ q _ := .inr (by show 2 ^ 40 ≤ view r q; unfold view; omega)
  writers j hj r hr := ⟨_, writer_at hj hr, rfl, sample_writes w j⟩
  kernels j n h r hr := by
    have hj : j < 2 := (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : n = 2048 := by interval_cases j <;> simpa [sampleCalls] using h.symm
    exact ⟨_, kernel_at hj hr, rfl, sample_runs d j hr⟩
  buffers r hr := by
    have zero : ∀ b, start r b = some 0 := fun b => by unfold start; rw [ite_eq_left (.inl hr)]
    refine ⟨fun b _ => by show (start r b).isSome; rw [zero]; rfl, fun p hp b hb => ?_, fun p _ _ b hb => ?_⟩
    · show (start r (p.1 + b)).map Fin.val = _
      simp only [after, sampleCalls, List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [zero]; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    · show (start r (p + b)).map Fin.val = _
      rw [zero]; simp
  sources j _ r hr b _ := by show (start (source j r) b).isSome; rw [start_source hr]; split <;> rfl
  experts j n h r hr i hi p hp := by
    have hj : j < 2 := (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : n = 2048 := by interval_cases j <;> simpa [sampleCalls] using h.symm
    refine ⟨by unfold sampleCalls route; dsimp only; split <;> omega, fun b hb => ?_⟩
    show (start (source j r) _).map Fin.val = some (route i p / 256 ^ b % 256)
    rw [start_source hr, ite_eq_left (by omega)]
    rw [show (At.expert - At.token + 8 * (6 * i + p) + b - (At.expert - At.token)) / 8 / 6 = i by omega, show (At.expert - At.token + 8 * (6 * i + p) + b - (At.expert - At.token)) / 8 % 6 = p by omega,
      show (At.expert - At.token + 8 * (6 * i + p) + b - (At.expert - At.token)) % 8 = b by omega]
    rfl

/-! ## The claim -/

/-- The two texts: the stand-in for what writes a rank's tokens, and the kernel. -/
def texts : List String := [writerText, text]

/-- The host's calls, whatever they are. -/
def Hosted (S : Launches) (ds : List KDecoded) : Prop := ∃ C, Contract C S ds

theorem texts_read : texts.mapM (decodeKernelText · (dependent := true)) = .ok [writerText.program, text.program] := by
  simp only [texts, List.mapM_cons, List.mapM_nil, writerText.decoded, text.decoded]; rfl

/-- What the sample asks of the decoded texts. -/
def fits : List KDecoded → Bool
  | [w, d] => (sample w d).launches.all (fun g => g.ℓ.checkAdmits g.d) && (w.V.vars ++ d.V.vars).all (·.space != .global)
  | _ => false

theorem fits_read : (Except.ok [writerText.program, text.program] : Except String (List KDecoded)).toOption.any fits = true := by decide +kernel

theorem held_init {l : List (Nat × Nat × Nat)} {i : Nat} {A : Alloc} (h : (held l)[i]? = some A) : ∃ p, l[i]? = some p ∧ A.init = start p.1 := by
  rw [held, List.getElem?_map] at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, hp, rfl⟩

theorem sample_admits : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ ∃ w d, ds = [w, d] ∧ (sample w d).Admits ds := by
  have h : (texts.mapM (decodeKernelText · (dependent := true))).toOption.any fits = true := by rw [texts_read]; exact fits_read
  cases e : texts.mapM (decodeKernelText · (dependent := true)) with
  | error _ => rw [e] at h; exact nomatch h
  | ok ds =>
    rw [e] at h
    match ds, h with
    | [w, d], h =>
      obtain ⟨ha, hv⟩ := Bool.and_eq_true_iff.1 (show fits [w, d] = true from h)
      rw [List.all_eq_true] at ha hv
      have hv : ∀ v ∈ w.V.vars ++ d.V.vars, v.space ≠ .global := fun v m => by simpa using hv v m
      have two : ∀ g ∈ (sample w d).launches, ∃ j < 2, ∃ r < 8, g = sampleWriter w j r ∨ g = sampleKernel d j r := fun g hg => by
        simp only [sample, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at hg
        obtain ⟨j, hj, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩⟩ := hg
        exacts [⟨j, hj, r, hr, .inl rfl⟩, ⟨j, hj, r, hr, .inr rfl⟩]
      refine ⟨_, rfl, w, d, rfl, by simp [sample, List.range_succ], fun g hg => ⟨?_, KLaunch.admits_of_check (ha g hg), ?_, fun i A hA => ?_, by obtain ⟨j, -, r, -, rfl | rfl⟩ := two g hg <;> simp [sampleWriter, sampleKernel]⟩, ?_⟩
      · obtain ⟨j, -, r, -, rfl | rfl⟩ := two g hg <;> simp [sampleWriter, sampleKernel]
      · obtain ⟨j, -, r, -, rfl | rfl⟩ := two g hg
        exacts [fun v m => hv v (List.mem_append_left _ m), fun v m => hv v (List.mem_append_right _ m)]
      · obtain ⟨j, -, r, -, rfl | rfl⟩ := two g hg <;> obtain ⟨p, hp, e⟩ := held_init hA <;> rw [e]
        · match i, hp with
          | 0, hp | 1, hp => cases hp; rfl
        · have hi : i < 17 := (List.getElem?_eq_some_iff.1 hp).1
          have hp' := congrArg (Option.map Prod.fst) hp
          rw [Option.map_some] at hp'
          have e : some p.1 = some (if i < 8 then i else own (kernel j r) (i - 8)) := by rw [← hp']; clear hp hp' e; interval_cases i <;> rfl
          exact congrArg start (Option.some.inj e)
      · intro k g hk
        have hk' : k < 32 := (List.getElem?_eq_some_iff.1 hk).1
        have near : ∀ p g', (sample w d).launches[p]? = some g' → g'.inFlight = (if p % 16 < 8 then [] else [p - 8]) ∧ g'.prereqs = (if p < 16 then [] else [p % 8, p % 8 + 8]) ∧ g'.device = p % 8 := fun p g' h => by
          have : p < 32 := (List.getElem?_eq_some_iff.1 h).1
          interval_cases p <;> cases h <;> exact ⟨rfl, rfl, rfl⟩
        obtain ⟨a, b, c⟩ := near k g hk
        rw [a, b, c]
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> split_ifs at hp ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        · refine ⟨by omega, fun q hq x hx => ?_⟩
          rw [(near p q hq).1] at hx
          split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          omega
        · refine ⟨by omega, fun q hq => ?_⟩
          obtain ⟨a, -, c⟩ := near p q hq
          rw [a, c, ite_eq_left (by omega)]
          exact ⟨by omega, List.nil_subset _⟩

end Lachesis.MegaMoeEightGpus
