import Kernels.MegaMhc.Contract
import Kernels.MegaMhc.Text
import Proofs.Kit.Sample

/-! # A full step at driver addresses, twice on the same counter banks -/

namespace Lachesis.MegaMhc
open Front

private def spot (b : Buf) : Nat := 0x7f0000000000 + 2^30 * (buffers.idxOf b)

/-- `t` tokens of zero input, twenty passes, epsilon 1e-6, post scale 2, RMS scale 1. -/
def sample (t : Nat) : KLaunch :=
  let eps := 0x358637bd
  let mix := spot .scales + 2^64 * spot .bases + 2^128 * spot .newPre +
    2^192 * spot .newPost + 2^256 * spot .newComb + 2^320 * eps + 2^352 * eps +
    2^384 * 0x40000000 + 2^416 * eps + 2^448 * 20
  let norm := t + 2^64 * spot .weight + 2^128 * eps + 2^160 * 0x3f800000 +
    2^192 * spot .y + 2^256 * spot .y
  let ms := maps t spot
  { arch := Env.b300, grid := (148,1,1), block := (768,1,1), dyn := 227328
    args := (ms.map fun x => mapBits x.2) ++ [mix, norm, spot .scratch, spot .counters]
    allocs := buffers.map fun b =>
      ⟨spot b, b.bytes t, fun _ => if b ∈ Buf.counters :: inputs then some 0 else none⟩
    maps := ms, mapOf := mapOfBits, leader := fun _ _ _ => 0, policy := fun _ => false }

private def start (m : Nat) : Nat → Option (Fin 256) :=
  ((sample 8192).allocs[if m = 0 then 0 else (m-1) % 15 + 1]?).elim (fun _ => none) (·.init)

private def call (d : KDecoded) (j : Nat) : Launched :=
  { d, ℓ := sample 8192, memory := memory j, inFlight := List.range j }

/-- The second grid uses programmatic dependent launch. -/
def real : List KDecoded → Launches
  | [d] => ⟨[call d 0, call d 1], start⟩
  | _ => ⟨[], start⟩

private theorem listed (b : Buf) : b ∈ buffers := by cases b <;> decide

private theorem rows_eq : rows (sample 8192) = 8192 := by decide +kernel

private theorem addr_eq : Buf.addr (sample 8192) = spot := by
  funext b; cases b <;> decide +kernel

private theorem call_ok (d : KDecoded) (j : Nat) : Call (spot .counters) j (call d j) where
  device := ⟨rfl, rfl⟩
  stream i h := .inr (List.mem_range.2 h)
  ordinary := ⟨rfl, rfl⟩
  grid := ⟨rfl, rfl⟩
  block := ⟨rfl, rfl⟩
  tokens := by change 1 ≤ rows (sample 8192) ∧ rows (sample 8192) ≤ 2^20; rw [rows_eq]; decide
  layout := by
    change _ = buffers.map fun b => (Buf.addr (sample 8192) b, b.bytes (rows (sample 8192)))
    rw [rows_eq, addr_eq]; simp only [call, sample, List.map_map]; rfl
  aligned b := by
    change b.align ∣ Buf.addr (sample 8192) b
    rw [addr_eq]; cases b <;> decide +kernel
  written b h := by
    change (sample 8192).Written (Buf.addr (sample 8192) b) (b.bytes (rows (sample 8192)))
    rw [rows_eq, addr_eq]
    refine ⟨_, List.mem_map.2 ⟨b, listed b, rfl⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ => ?_⟩
    simp [h]
  tensors := by
    change (maps 8192 spot).Perm (maps (rows (sample 8192)) (Buf.addr (sample 8192)))
    rw [rows_eq, addr_eq]
  mix := by simp only [call, addr_eq]; decide +kernel
  norm := by simp only [call, addr_eq]; decide +kernel
  work := by simp only [call, addr_eq]; decide +kernel

private theorem start_init (j i : Nat) (A : Alloc) (h : (sample 8192).allocs[i]? = some A) :
    A.init = start (memory j i) := by
  have hi : i < 16 := (List.getElem?_eq_some_iff.1 h).1
  have e : (if memory j i = 0 then 0 else (memory j i - 1) % 15 + 1) = i := by
    unfold memory; split_ifs <;> omega
  unfold start; rw [e, h]; rfl

set_option maxRecDepth 100000 in
/-- **The contract admits the host's calls.** -/
theorem real_is : ∃ ds, [text].mapM (decodeKernelText · (dependent := true)) = .ok ds ∧
    (real ds).Admits ds ∧ Contract (real ds) ds := by
  have ha : (sample 8192).Admits text.program := KLaunch.admits_of_check (by decide +kernel)
  have hv : ∀ v ∈ text.program.V.vars, v.space ≠ .global := by decide +kernel
  have two : ∀ {j g}, (real [text.program]).launches[j]? = some g → j < 2 ∧ g = call text.program j := by
    intro j g h
    match j, h with
    | 0, h | 1, h => cases h; exact ⟨by decide, rfl⟩
  refine ⟨[text.program], by simp only [List.mapM_cons, List.mapM_nil, text.decoded]; rfl,
    ⟨by simp [real], fun g hg => ?_, fun j g h => ?_⟩,
    fun b _ => rfl, spot .counters, fun j g h => (two h).2 ▸ call_ok _ j⟩
  · obtain ⟨j, h⟩ := List.mem_iff_getElem?.1 hg
    obtain ⟨-, rfl⟩ := two h
    exact ⟨.head _, ha, hv, start_init j, by simp [call], by simp [call]⟩
  · obtain ⟨-, rfl⟩ := two h
    refine ⟨by simp [call], fun p hp => ?_⟩
    have hp := List.mem_range.1 hp
    refine ⟨hp, fun q hq => ?_⟩
    obtain ⟨-, rfl⟩ := two hq
    exact ⟨rfl, fun x hx => List.mem_range.2 ((List.mem_range.1 hx).trans hp)⟩

end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.real_is
