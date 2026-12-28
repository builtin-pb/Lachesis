import Kernels.AllReduceSglOneFence.Text
import Front.Prog
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# SGLang's sum over eight GPUs: the contract

In a model split over eight GPUs (tensor parallel 8) every layer ends with sums: each GPU holds a summand of every number, and each needs the whole. For tensors of bf16 numbers of more than 8 and at most 16 MiB SGLang does this with kernels of its own, three launches on each of the eight ranks (one GPU, one process):

* `copy.ptx`, **the copy in**: the rank's summands go into its *workspace*, a memory that all eight processes have mapped;
* `kernel.ptx`, **the sum**: the ranks wait for each other, block by block. Then each rank takes an eighth of the numbers, adds them over all eight workspaces by one instruction, `multimem.ld_reduce`, and stores the sums into all eight by another, `multimem.st`: both name the *multicast address*, which stands for the same place in every workspace. Then the ranks wait for each other again;
* `copy.ptx` once more, **the copy out**: from the workspace to a new tensor.

The workspace is used by every call, and nothing in the host orders one rank's launches with another's. So the first wait must hand every rank's copy to all the others; the second one all sums, and besides it must keep the *next* call's copy in from overwriting a number that a slow peer has yet to add. Both waits are counted in one word of each rank: every other rank adds one to it before the sum and all eight add one after it, a rank goes on once enough have come, and at the end it takes fifteen away. (Its 32 blocks first meet in a second word, its own.) A count tells no names: a fast peer's arrival at the next wait may stand in for a slow peer's at this one. That all this is enough is what there is to prove.

So the program is **any number of calls, one after another, each with its own size**: 24 launches a call. `Contract` is what the host gives, `sample` three calls. `host.md` names the host's line for each clause, and the calls left out: sizes that 32 does not divide, and other launches between the calls. What the contract does not name is free: the numbers in the tensors and the workspaces, where each process has mapped each memory, and the order of the ranks. Each rank uses ordinary stream launches throughout.
-/

namespace Lachesis.AllReduceSglOneFence
open Front

/-! ## The program -/

/-- What the host knows of the calls. The program's memories have numbers: rank `r`'s workspace is memory `r`, the words on which it is waited for memory `8 + r`, and its tensors have numbers from 16 on that leave `r` when divided by 8. -/
structure Calls where
  /-- The calls, one after another, by the bytes of a tensor. -/
  sizes : List Nat
  /-- The bytes of a workspace; and how many blocks may wait for their like, each on 128 bytes of its own. -/
  room : Nat
  slots : Nat
  /-- Where rank `r`'s process has mapped the workspace of rank `q`, and `q`'s words; and the multicast address, one for the workspaces of all eight. -/
  work (r q : Nat) : Nat
  words (r q : Nat) : Nat
  group (r : Nat) : Nat
  /-- The memories of call `j`'s two tensors on rank `r`, and where a memory lies in its rank's addresses. -/
  input (j r : Nat) : Nat
  output (j r : Nat) : Nat
  place (m : Nat) : Nat

/-- The launches, by number: 24 a call, first the eight copies in, then the eight sums, then the eight copies out. So launch `k` is one of rank `k % 8`'s. -/
def copyIn (j r : Nat) : Nat := 24 * j + r
def reduce (j r : Nat) : Nat := 24 * j + 8 + r
def copyOut (j r : Nat) : Nat := 24 * j + 16 + r

/-- A memory's `n` bytes from `off` start as the number `v`. -/
def Starts (S : Launches) (m off n v : Nat) : Prop := ∀ b < n, (S.init m (off + b)).map Fin.val = some (v / 256 ^ b % 256)

section
variable (C : Calls)

/-- **The memories that a launch of rank `r` in call `j` maps**, for tensors of `n` bytes, each with its address and its bytes: the eight ranks' workspaces and words, and the rank's two tensors. -/
def maps (j r n : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 8).map fun q => (q, C.work r q, C.room)) ++ ((List.range 8).map fun q => (8 + q, C.words r q, 128 * C.slots)) ++
    [(C.input j r, C.place (C.input j r), n), (C.output j r, C.place (C.output j r), n)]

/-! ## The contract -/

/-- **Launch `k`, one of rank `r`'s three in call `j`**, whose tensors have `n` bytes. -/
structure Launch (k j r n : Nat) (g : Launched) : Prop where
  device : g.device = r
  /-- Ordinary launches in one stream per rank. -/
  ordinary : g.inFlight = []
  order : ∀ p, p ∈ g.prereqs ↔ p < k ∧ p % 8 = r
  arch : g.ℓ.arch = Env.b300
  cluster : g.ℓ.cluster = (1, 1, 1)
  tensorMaps : g.ℓ.maps = []
  held : g.ℓ.allocs.map (fun A => (A.base, A.size)) = (maps C j r n).map (·.2)
  /-- The multicast address names the eight workspaces at once. -/
  multicast : g.multi = List.replicate 8 (C.group r, C.room)
  memories : ∀ i m, ((maps C j r n).map (·.1) ++ List.range 8)[i]? = some m → g.memory i = m

/-- **A copy** of `n` bytes from address `src` to `dst`: a thread for 32 bytes, in blocks of 128. -/
structure Copy (n dst src : Nat) (ℓ : KLaunch) : Prop where
  grid : ℓ.grid = ((n / 32 + 127) / 128, 1, 1) ∧ ℓ.block = (128, 1, 1)
  arguments : ℓ.arg 0 = dst ∧ ℓ.arg 1 = src ∧ ℓ.arg 2 = n / 32

/-- **A sum** over the first `n` bytes of the workspaces, on rank `r`: 32 blocks of 512 threads, whatever the size. -/
structure Sum (r n : Nat) (ℓ : KLaunch) : Prop where
  grid : ℓ.grid = (32, 1, 1) ∧ ℓ.block = (512, 1, 1)
  /-- The parameter: the numbers in groups of eight, and which rank this is; every rank's words; the multicast address. -/
  shape : (ℓ.arg 0).field 8 4 = n / 16 ∧ (ℓ.arg 0).field 12 4 = r
  words : ∀ q < 8, (ℓ.arg 0).field (24 + 8 * q) 8 = C.words r q
  group : (ℓ.arg 0).field 160 8 = C.group r

/-- **What the host gives**: the calls `C`, each of two copies and a sum on every rank. -/
structure Contract (S : Launches) (ds : List KDecoded) : Prop where
  calls : C.sizes ≠ [] ∧ S.launches.length = 24 * C.sizes.length
  /-- Whole numbers of 32 bytes, which this copy needs, and room for them. -/
  sizes : ∀ n ∈ C.sizes, 0 < n ∧ 32 ∣ n ∧ n ≤ C.room ∧ n ≤ 2 ^ 27
  copiesIn : ∀ j n, C.sizes[j]? = some n → ∀ r < 8, ∃ g, S.launches[copyIn j r]? = some g ∧ ds[0]? = some g.d ∧ Launch C (copyIn j r) j r n g ∧
    Copy n (C.work r r) (C.place (C.input j r)) g.ℓ
  sums : ∀ j n, C.sizes[j]? = some n → ∀ r < 8, ∃ g, S.launches[reduce j r]? = some g ∧ ds[1]? = some g.d ∧ Launch C (reduce j r) j r n g ∧ Sum C r n g.ℓ
  copiesOut : ∀ j n, C.sizes[j]? = some n → ∀ r < 8, ∃ g, S.launches[copyOut j r]? = some g ∧ ds[0]? = some g.d ∧ Launch C (copyOut j r) j r n g ∧
    Copy n (C.place (C.output j r)) (C.work r r) g.ℓ
  /-- There are places for a sum's 32 blocks, though this sum uses two. -/
  slots : 32 ≤ C.slots
  aligned : (∀ r q, 1024 ∣ C.work r q ∧ 1024 ∣ C.words r q) ∧ (∀ r, 1024 ∣ C.group r) ∧ ∀ m, 32 ∣ C.place m
  /-- A rank's tensors are its own, and a call's output is not its input. A later call may use either again. -/
  tensors : ∀ j < C.sizes.length, ∀ r < 8, (∀ m ∈ [C.input j r, C.output j r], 16 ≤ m ∧ m % 8 = r) ∧ C.input j r ≠ C.output j r
  /-- What a call adds are numbers: they are there from the start, or a call before has written them. -/
  given : ∀ j n, C.sizes[j]? = some n → ∀ r < 8, ∀ b < n, (S.init (C.input j r) b).isSome ∨
    ∃ i m, i < j ∧ C.sizes[i]? = some m ∧ C.output i r = C.input j r ∧ b < m
  /-- Nobody owes an arrival, and none is left over: all words are zero, as they are made and as every call leaves them. -/
  still : ∀ r < 8, ∀ c < 32, Starts S (8 + r) (128 * c + 4) 4 0

end

/-- The two texts. -/
def texts : List String := [copyText, text]

/-- The host's calls, whatever they are. -/
def Hosted (S : Launches) (ds : List KDecoded) : Prop := ∃ C, Contract C S ds

/-! ## Three calls -/

/-- **Three calls that SGLang makes** for a model whose hidden size is 8,192, as Llama 3.3 70B's, on a new workspace of 16 MiB: decode steps of 1,024 tokens, of 600, and of 600 again. Each process has mapped the eight ranks' slabs one behind another, at a place of its own, and the multicast address behind them; a slab holds 32 MiB for smaller sums, the workspace, and words for 148 blocks. The last call adds what the call before it wrote, to show that the contract allows it; every other tensor is new. -/
def sampleCalls : Calls where
  sizes := [16777216, 9830400, 9830400]
  room := 2 ^ 24
  slots := 148
  work r q := 0x7f0000000000 + 2 ^ 36 * r + 2 ^ 26 * q + 2 ^ 25
  words r q := 0x7f0000000000 + 2 ^ 36 * r + 2 ^ 26 * q + 2 ^ 25 + 2 ^ 24
  group r := 0x7f0000000000 + 2 ^ 36 * r + 2 ^ 29 + 2 ^ 25
  input j r := if j = 2 then 16 + 8 * 3 + r else 16 + 8 * (2 * j) + r
  output j r := 16 + 8 * (2 * j + 1) + r
  place m := 0x7f8000000000 + 2 ^ 30 * m

/-- What the program starts from: workspaces that hold nothing yet, words of zero, inputs of zeros, and outputs that hold nothing yet. -/
def start (m _ : Nat) : Option (Fin 256) := if m < 8 then none else if m < 16 ∨ (m - 16) / 8 % 2 = 0 then some 0 else none

/-- The sum's parameter. The places that this kernel does not read, the output's address and the workspaces' own among them, are left 0. -/
def param (C : Calls) (r n : Nat) : Nat :=
  2 ^ (8 * 8) * (n / 16) + 2 ^ (8 * 12) * r + ((List.range 8).map fun q => 2 ^ (8 * (24 + 8 * q)) * C.words r q).sum + 2 ^ (8 * 160) * C.group r

/-- Launch `k` of the sample. Every launch starts after all earlier ones of the rank end. -/
def sampleLaunch (c d : KDecoded) (k : Nat) : Launched :=
  let C := sampleCalls; let j := k / 24; let r := k % 8; let n := C.sizes.getD j 0; let i := k % 24 / 8
  { d := if i = 1 then d else c
    device := r
    prereqs := (List.range k).filter (· % 8 = r)
    memory := fun i => (((maps C j r n).map (·.1) ++ List.range 8)[i]?).getD 0
    multi := List.replicate 8 (C.group r, C.room)
    ℓ := { grid := if i = 1 then (32, 1, 1) else ((n / 32 + 127) / 128, 1, 1), block := if i = 1 then (512, 1, 1) else (128, 1, 1), dyn := 0
           args := if i = 0 then [C.work r r, C.place (C.input j r), n / 32] else if i = 1 then [param C r n] else [C.place (C.output j r), C.work r r, n / 32]
           arch := Env.b300
           allocs := (maps C j r n).map fun (m, b, z) => ⟨b, z, start m⟩
           leader := fun _ _ _ => 0, policy := fun _ => false } }

def sample (c d : KDecoded) : Launches where
  launches := (List.range 72).map (sampleLaunch c d)
  init := start

/-! That the contract holds of it. -/

theorem sample_at {c d : KDecoded} {k : Nat} (hk : k < 72) : (sample c d).launches[k]? = some (sampleLaunch c d k) := by
  simp [sample, List.getElem?_range hk]

theorem sample_param : ∀ j < 3, ∀ r < 8, let C := sampleCalls; let n := C.sizes.getD j 0; let a := param C r n
    (a.field 8 4 = n / 16 ∧ a.field 12 4 = r) ∧ (∀ q < 8, a.field (24 + 8 * q) 8 = C.words r q) ∧ a.field 160 8 = C.group r := by decide +kernel

theorem sample_launch {c d : KDecoded} {k j r n : Nat} (hj : k / 24 = j) (hr : k % 8 = r) (hn : sampleCalls.sizes[j]? = some n) :
    Launch sampleCalls k j r n (sampleLaunch c d k) := by
  subst hj hr
  have hn' : sampleCalls.sizes.getD (k / 24) 0 = n := by rw [List.getD_eq_getElem?_getD, hn]; rfl
  subst hn'
  exact { device := rfl, arch := rfl, cluster := rfl, tensorMaps := rfl, multicast := rfl
          ordinary := rfl
          order := fun p => by simp [sampleLaunch]
          held := by simp [sampleLaunch, Function.comp_def]
          memories := fun i m h => by show (_[i]?).getD 0 = m; rw [h]; rfl }

theorem sample_contract (c d : KDecoded) : Contract sampleCalls (sample c d) [c, d] where
  calls := ⟨by decide, by simp [sample, sampleCalls]⟩
  sizes := by decide
  copiesIn j n hn r hr := by
    have hj : j < 3 := (List.getElem?_eq_some_iff.1 hn).1
    have e : copyIn j r / 24 = j ∧ copyIn j r % 8 = r ∧ copyIn j r % 24 / 8 = 0 := by unfold copyIn; omega
    refine ⟨_, sample_at (by unfold copyIn; omega), by simp [sampleLaunch, e], sample_launch e.1 e.2.1 hn, ?_, ?_⟩ <;>
      simp [sampleLaunch, e, List.getD_eq_getElem?_getD, hn, KLaunch.arg]
  sums j n hn r hr := by
    have hj : j < 3 := (List.getElem?_eq_some_iff.1 hn).1
    have e : reduce j r / 24 = j ∧ reduce j r % 8 = r ∧ reduce j r % 24 / 8 = 1 := by unfold reduce; omega
    have hn' : sampleCalls.sizes.getD j 0 = n := by rw [List.getD_eq_getElem?_getD, hn]; rfl
    have a : (sampleLaunch c d (reduce j r)).ℓ.arg 0 = param sampleCalls r n := by
      simp [sampleLaunch, e, KLaunch.arg, hn', -List.getD_eq_getElem?_getD]
      exact List.getD_cons_zero
    obtain ⟨h1, h2, h3⟩ := sample_param _ hj _ hr
    rw [hn'] at h1 h2 h3
    refine ⟨_, sample_at (by unfold reduce; omega), by simp [sampleLaunch, e], sample_launch e.1 e.2.1 hn, ?_, ?_, ?_, ?_⟩
    · simp [sampleLaunch, e]
    all_goals rwa [a]
  copiesOut j n hn r hr := by
    have hj : j < 3 := (List.getElem?_eq_some_iff.1 hn).1
    have e : copyOut j r / 24 = j ∧ copyOut j r % 8 = r ∧ copyOut j r % 24 / 8 = 2 := by unfold copyOut; omega
    refine ⟨_, sample_at (by unfold copyOut; omega), by simp [sampleLaunch, e], sample_launch e.1 e.2.1 hn, ?_, ?_⟩ <;>
      simp [sampleLaunch, e, List.getD_eq_getElem?_getD, hn, KLaunch.arg]
  slots := by decide
  aligned := by
    refine ⟨fun r q => ⟨?_, ?_⟩, fun r => ?_, fun m => ?_⟩ <;> simp only [sampleCalls] <;> omega
  tensors j hj r hr := by
    have hj : j < 3 := hj
    simp only [sampleCalls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    split <;> omega
  given j n hn r hr b hb := by
    have hj : j < 3 := (List.getElem?_eq_some_iff.1 hn).1
    by_cases h : j = 2
    · subst h
      cases hn
      exact .inr ⟨1, 9830400, by decide, rfl, rfl, hb⟩
    · left
      show (start (ite _ _ _) b).isSome
      rw [ite_eq_right h]
      unfold start
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  still r hr c _ b _ := by
    have h : start (8 + r) (128 * c + 4 + b) = some 0 := by unfold start; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    show (start (8 + r) (128 * c + 4 + b)).map Fin.val = _
    rw [h]; simp

/-- What the sample asks of the decoded texts. -/
def fits : List KDecoded → Bool
  | [c, d] => ((sample c d).launches.all fun g => g.ℓ.checkAdmits g.d &&
      ({ g.ℓ with allocs := g.ℓ.allocs ++ [⟨sampleCalls.group g.device, sampleCalls.room, fun _ => none⟩] } : KLaunch).checkAdmits g.d) &&
      (c.V.vars ++ d.V.vars).all (·.space != .global)
  | _ => false

theorem sample_admits : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ ∃ c d, ds = [c, d] ∧ (sample c d).Admits ds := by
  have h : (texts.mapM (decodeKernelText · (dependent := true))).toOption.any fits = true := by
    simp only [texts, List.mapM_cons, List.mapM_nil, text.decoded, copyText.decoded]; decide +kernel
  cases e : texts.mapM (decodeKernelText · (dependent := true)) with
  | error _ => rw [e] at h; exact nomatch h
  | ok ds =>
    rw [e] at h
    match ds, h with
    | [c, d], h =>
      obtain ⟨ha, hv⟩ := Bool.and_eq_true_iff.1 (show fits [c, d] = true from h)
      rw [List.all_eq_true] at ha hv
      have hv : ∀ v ∈ c.V.vars ++ d.V.vars, v.space ≠ .global := fun v m => by simpa using hv v m
      have at' : ∀ k g, (sample c d).launches[k]? = some g → k < 72 ∧ g = sampleLaunch c d k := fun k g h => by
        have hk : k < 72 := by simpa [sample] using (List.getElem?_eq_some_iff.1 h).1
        exact ⟨hk, (Option.some.inj ((sample_at hk).symm.trans h)).symm⟩
      refine ⟨_, rfl, c, d, rfl, by simp [sample], fun g hg => ?_, fun k g hk => ?_⟩
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (ha g hg)
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hg
        obtain ⟨-, rfl⟩ := at' k g hk
        have one : (sampleLaunch c d k).d ∈ [c, d] := by by_cases c : k % 24 / 8 = 1 <;> simp [sampleLaunch, c]
        refine ⟨one, KLaunch.admits_of_check h1, fun v m => hv v (List.mem_append.2 ?_), fun i A hA => ?_, fun p hp => ?_, ?_⟩
        · by_cases c : k % 24 / 8 = 1
          · exact .inr (by simpa [sampleLaunch, c] using m)
          · exact .inl (by simpa [sampleLaunch, c] using m)
        · change ((maps sampleCalls (k / 24) (k % 8) (sampleCalls.sizes.getD (k / 24) 0)).map fun m => (⟨m.2.1, m.2.2, start m.1⟩ : Alloc))[i]? = some A at hA
          rw [List.getElem?_map] at hA
          obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hA
          show start m.1 = start ((((maps _ _ _ _).map (·.1) ++ List.range 8)[i]?).getD 0)
          rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 hm).1), List.getElem?_map, hm]; rfl
        · obtain rfl := List.eq_of_mem_replicate hp
          exact KLaunch.admits_of_check h2
        · have hl : (sampleLaunch c d k).ℓ.allocs.length = 18 := by simp [sampleLaunch, maps]
          have hm : ∀ q < 8, (sampleLaunch c d k).memory (18 + q) = q := fun q hq => by
            show (((maps _ _ _ _).map (·.1) ++ List.range 8)[18 + q]?).getD 0 = q
            rw [List.getElem?_append_right (by simp [maps])]
            simp [maps, List.getElem?_range hq]
          rw [hl]
          show ((List.replicate 8 _).zipIdx 18).Pairwise _
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_zipIdx, List.length_replicate] at ha hb
          simp only [List.getElem_zipIdx, List.getElem_replicate]
          refine .inr (.inr ⟨trivial, ?_⟩)
          rw [hm a ha, hm b hb]; omega
      · obtain ⟨-, rfl⟩ := at' k g hk
        refine ⟨fun p hp => ?_, fun p hp => absurd hp List.not_mem_nil⟩
        have hp : p < k ∧ p % 8 = k % 8 := by simpa [sampleLaunch] using hp
        refine ⟨hp.1, fun q hq => ?_⟩
        obtain ⟨-, rfl⟩ := at' p q hq
        exact List.nil_subset _

end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.sample_contract
#print axioms Lachesis.AllReduceSglOneFence.sample_admits
