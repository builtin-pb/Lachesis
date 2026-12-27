import Kernels.GatedDelta.Contract
import Kernels.GatedDelta.Text
import Proofs.Kit.Sample

namespace Lachesis.GatedDelta
open Front

/-- Five prompts of 45, 129, 66, 260 and 93 tokens. Two resume in place. Block zero processes (0,0) and (4,20), so its walk includes a change of task, a fully padded chunk and a partially padded chunk. Arrays are 16 MiB apart, starting at 0x7f0000000000. The input constants are bf16 1/16 for Q and K, 1/4 for V, and f32 1 for g, 1/2 for β and 1/32 for the state. -/
def sample : KLaunch :=
  let atBase (i : Nat) := 0x7f0000000000 + i * 2 ^ 24
  let tensor (i n : Nat) := atBase i + n * 2 ^ 64
  let pool := tensor 7 128 + 128 * 2 ^ 96 + 6 * 2 ^ 128 + 128 * 2 ^ 192 +
    16384 * 2 ^ 256 + 32768 * 2 ^ 320 + 557056 * 2 ^ 384
  let ms := fourMaps (atBase 0) (atBase 1) (atBase 2) (atBase 5) 593
  let desc (i : Fin 4) := mapBits ms[i.val].2
  let repeated (i n w x : Nat) : Alloc :=
    ⟨atBase i, n, fun j => some (Fin.ofNat 256 (x / 256 ^ (j % w)))⟩
  let ints (i : Nat) (xs : List Nat) : Alloc :=
    ⟨atBase i, 4 * xs.length, fun j => some (Fin.ofNat 256 (xs.getD (j / 4) 0 / 256 ^ (j % 4)))⟩
  { grid := (148, 1, 1), block := (384, 1, 1), cluster := (1, 1, 1), dyn := 226304, arch := Env.b300
    leader := fun _ _ _ => 0, policy := fun _ => false, maps := ms, mapOf := mapOfBits
    args := [0, 0, 0, 0, 0, desc 0, 593, desc 1, 593, desc 2, 593, tensor 3 593, tensor 4 593, desc 3, 593,
      tensor 6 6, pool, pool, tensor 8 5, tensor 9 5, 0, 0x3db504f3, 5, 160, 0x2019999999a00000005, 0x4010000000100000020,
      tensor 0 593, tensor 1 593, tensor 2 593, tensor 5 593, atBase 10]
    allocs := [repeated 0 (593 * 4096) 2 0x3d80, repeated 1 (593 * 4096) 2 0x3d80,
      repeated 2 (593 * 8192) 2 0x3e80, repeated 3 (593 * 128) 4 0x3f800000, repeated 4 (593 * 128) 4 0x3f000000,
      ⟨atBase 5, 593 * 8192, fun _ => none⟩, ints 6 [0, 45, 174, 240, 500, 593],
      repeated 7 (4 * 6 * 557056) 4 0x3d000000, ints 8 [0xffffffff, 2, 0xffffffff, 0xffffffff, 5],
      ints 9 [1, 2, 3, 4, 5], ⟨atBase 10, 148 * 512, fun _ => none⟩] }

set_option maxHeartbeats 2000000 in
theorem sample_contract : Contract sample where
  arch := rfl
  grid := by decide +kernel
  block := rfl
  cluster := rfl
  dyn := rfl
  batch := by decide +kernel
  first := by decide +kernel
  rising := by decide +kernel
  height := by decide +kernel
  room := by decide +kernel
  tiles := by decide +kernel
  dividers := by unfold Divides; decide +kernel
  mma := by decide +kernel
  maps := by decide +kernel
  encoded n hn p hp := by
    let resize (q : Nat × Tmap) := (q.1, { q.2 with axes := q.2.axes.modify 1 fun a => { a with size := n + 1 } })
    have e : GatedDelta.maps sample (n + 1) = (GatedDelta.maps sample 593).map resize := rfl
    rw [e] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have h : ∀ q ∈ GatedDelta.maps sample 593, mapOfBits (mapBits q.2) = some q.2 := by decide +kernel
    have hlt : n + 1 < 4294967296 := Nat.lt_of_le_of_lt hn (by decide +kernel : T sample < 2 ^ 32)
    apply mapOfBits_set (f := .dim 1) (v := n + 1) (h _ hq)
    simp [Tmap.set, resize, Nat.mod_eq_of_lt hlt]
  pool := by decide +kernel
  pitch := by decide +kernel
  indices := by decide +kernel
  distinct := by decide +kernel
  aligned x := by cases x <;> decide +kernel
  outputs := by unfold KLaunch.Buffer; decide +kernel
  written x hx := by
    refine ⟨_, List.getElem_mem (l := sample.allocs) (n := x.ctorIdx) (by clear hx; cases x <;> decide +kernel), ?_, ?_, ?_⟩
    · cases x <;> decide +kernel
    · cases x <;> decide +kernel
    · cases x <;> first | contradiction | exact fun _ _ => rfl
  resumed b hb hr := by
    have h : ∀ i < B sample, readSlot sample i ≠ 0xffffffff → readSlot sample i = 2 ∨ readSlot sample i = 5 := by decide +kernel
    rcases h b hb hr with e | e <;> rw [e] <;>
      exact ⟨_, List.getElem_mem (l := sample.allocs) (n := 7) (by decide), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  apart x hx y hne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases y <;> first | exact absurd rfl hne | unfold Apart; decide +kernel

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d ∧
    d.warned.unfused = 0 ∧ d.warned.guardedUni = 0 :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel), by decide +kernel⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.sample_admits
#print axioms Lachesis.GatedDelta.sample_contract
