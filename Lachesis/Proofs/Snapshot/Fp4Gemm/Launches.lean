import Front.Litmus
import Proofs.Snapshot.Fp4Gemm.Decode.Program
import Proofs.Snapshot.Shared.Decode.Parse
import Proofs.Kit.Admits
import Proofs.Kit.Launch

/-! # Three launches the contract admits

vLLM's for Llama-3.1-70B's linear layers in NVFP4 (hidden size 8192, MLP size 28672, 64 query and 8 key-value heads of 128)
on a device of 148 SMs, so at most 74 clusters: `qkv_proj` (`N = 10240`, `K = 8192`) at 8192 tokens, the index entry's
captured size, its 1280 tiles in turns on 74 clusters; `gate_up_proj` (`N = 57344`, `K = 8192`) at 2048 tokens; and `down_proj`
(`N = 8192`, `K = 28672`) at 3000 tokens, whose last tile is part padding. FlashInfer's formula picks this kernel for each. -/

namespace Lachesis.Fp4
open Front

/-- `A`, `B`, their scale factors, `out` (its bytes leftover) and `alpha`. -/
def buffers (m n k : Nat) : List Alloc :=
  [⟨1 * 2 ^ 34, m * (k / 2), fun _ => some 0⟩, ⟨2 * 2 ^ 34, n * (k / 2), fun _ => some 0⟩,
    ⟨3 * 2 ^ 34, 512 * (tiles m 128 * tiles k 64), fun _ => some 0⟩,
    ⟨4 * 2 ^ 34, 512 * (tiles n 128 * tiles k 64), fun _ => some 0⟩, ⟨5 * 2 ^ 34, 2 * m * n, fun _ => none⟩,
    ⟨6 * 2 ^ 34, 4, fun _ => some 0⟩]

/-- An argument from the numbers at its byte offsets. -/
def pack (ws : List (Nat × Nat)) : Nat := (ws.map fun p => p.2 * 2 ^ (8 * p.1)).sum

/-- The 21 arguments in the host's order, the shapes and the compiled-in layouts among them, which the kernel never loads
but for `K` in the fourth; the maps as the bits the launch reads them in (`mapBits`, `mapOfBits`). -/
def arguments (m n k : Nat) : List Nat :=
  let pair (x y : Nat) := pack [(0, x), (4, y)]
  let by_ (t : Nat) := pack [(0, t), (4, (divider t).1), (8, (divider t).2.1), (9, (divider t).2.2)]
  let sched := [tiles m 128, tiles n 256, by_ (tiles m 256), by_ (tiles n 256)]
  [0, 0, mapBits (numbers (1 * 2 ^ 34) m k), pair m k, mapBits (numbers (2 * 2 ^ 34) n k), pair n k,
    mapBits (factors (3 * 2 ^ 34) m k), pair (tiles m 128) (tiles k 64), mapBits (factors (4 * 2 ^ 34) n k),
    pair (tiles n 128) (tiles k 64), mapBits (output (5 * 2 ^ 34) m n), pair m n] ++ sched ++ sched ++ [6 * 2 ^ 34]

/-- **vLLM's launch** for `m × n × k`. -/
def launch (m n k : Nat) : KLaunch :=
  { grid := (2, 1, min (tiles m 256 * tiles n 256) 74), block := (192, 1, 1), cluster := (2, 1, 1), dyn := 228352,
    args := arguments m n k, allocs := buffers m n k, mapOf := mapOfBits,
    maps := [(paramGeneric + 786432, numbers (1 * 2 ^ 34) m k), (paramGeneric + 1310720, numbers (2 * 2 ^ 34) n k),
      (paramGeneric + 1835008, factors (3 * 2 ^ 34) m k), (paramGeneric + 2359296, factors (4 * 2 ^ 34) n k),
      (paramGeneric + 2883584, output (5 * 2 ^ 34) m n)] }

/-- The decode's parameters (addresses and sizes). -/
def slots : List (Nat × Nat) :=
  [(262144, 12), (524288, 12), (786432, 128), (1048576, 8), (1310720, 128), (1572864, 8), (1835008, 128), (2097152, 8),
    (2359296, 128), (2621440, 8), (2883584, 128), (3145728, 8), (3407872, 4), (3670016, 4), (3932160, 12), (4194304, 12),
    (4456448, 4), (4718592, 4), (4980736, 12), (5242880, 12), (5505024, 8)]

set_option maxRecDepth 100000 in
/-- The decode's parameters, that it declares no `.global` variable, its directives and pairing. -/
theorem declared : (program.params.map fun q => (q.base, q.size), (program.V.vars.filter (·.space == .global)).isEmpty, program.dirs,
    program.peers) = (slots, true, [.reqntid (192, 1, 1), .minnctapersm 1], true) := by
  by_reduction

/-- Allocations pairwise disjoint as a list are disjoint by index (`KLaunch.Admits`). -/
theorem launch_disjoint {ℓ : KLaunch}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) (k k' : Nat)
    (A A' : Alloc) (hk : ℓ.allocs[k]? = some A) (hk' : ℓ.allocs[k']? = some A') (hne : k ≠ k') :
    A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base := by
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hk'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.1 hpw k k' hk1 hk2 h
  · exact (List.pairwise_iff_getElem.1 hpw k' k hk2 hk1 h).symm

/-- A byte of an allocation among disjoint ones is named at its offset in it. -/
theorem launch_allocLoc {ℓ : KLaunch}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {i : Nat} {A : Alloc}
    (hA : ℓ.allocs[i]? = some A) {a n : Nat} (hlo : A.base ≤ a) (hhi : a + n ≤ A.base + A.size) :
    ∀ j < n, ℓ.allocLoc 1 (a + j) = some (.heap i (a + j - A.base)) := fun j hj =>
  allocLoc_eq ℓ hA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun k A' hk hne => launch_disjoint hpw k i A' A hk hA hne

/-- An allocation whose bytes all start as numbers holds values. -/
theorem launch_held {ℓ : KLaunch} {d : KDecoded} {x : Nat × Nat} (i : Nat)
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {A : Alloc}
    (hA : ℓ.allocs[i]? = some A) (hi : ∀ b, (A.init b).isSome) (hx : x = (A.base, A.size)) : Held ℓ d x := fun j hj => by
  subst hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hi j)
  simp [launch_allocLoc hpw hA (Nat.le_refl _) (Nat.le_refl _) j hj, KLaunch.init, Loc.init, hA, hv]

/-- **The contract admits the three launches.** -/
theorem launches : ∀ s ∈ [(8192, 10240, 8192), (2048, 57344, 8192), (3000, 8192, 28672)], Contract (launch s.1 s.2.1 s.2.2) program := by
  have h := declared
  generalize program = d at h ⊢
  simp only [Prod.mk.injEq] at h
  obtain ⟨hp, hg, hdirs, hpeers⟩ := h
  have hpar : ∀ i b, (slots.map (·.1))[i]? = some b → param d i = paramGeneric + b := by
    intro i b h
    rw [← hp] at h
    simp only [List.map_map, List.getElem?_map, Option.map_eq_some_iff, Function.comp] at h
    obtain ⟨q, hq, rfl⟩ := h
    simp [param, hq]
  have hlen : d.params.length = 21 := by simpa [slots] using congrArg List.length hp
  -- one argument per parameter, within its bytes
  have hargs : ∀ args : List Nat, ((slots.zip args).all fun p => p.2 < 256 ^ p.1.2) = true →
      ∀ p x, (p, x) ∈ d.params.zip args → x < 256 ^ p.size := by
    intro args h p x hx
    rw [← hp, List.all_eq_true] at h
    simpa using h ((p.base, p.size), x) (by
      rw [List.zip_map_left]; exact List.mem_map.2 ⟨(p, x), hx, rfl⟩)
  have hmap : ∀ (args : List Nat) (i b s x : Nat), slots[i]? = some (b, s) → args[i]? = some x →
      ∃ q, (q, x) ∈ d.params.zip args ∧ q.base = b ∧ q.size = s := by
    intro args i b s x hb hx
    rw [← hp, List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨q, hq, he⟩ := hb
    simp only [Prod.mk.injEq] at he
    exact ⟨q, List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zip_eq_some, hq, hx]⟩, he.1, he.2⟩
  -- an allocation below the shared window holds no declared variable's byte: the decode declares no `.global` one
  have hoff : ∀ ℓ : KLaunch, (∀ A ∈ ℓ.allocs, A.base + A.size ≤ sharedGeneric) → ∀ A ∈ ℓ.allocs, ∀ c t n,
      A.base ≤ n → n < A.base + A.size → (d.vars ℓ.dyn).locateIn ℓ.clusters c t .generic 1 n = none :=
    fun ℓ hlow A hA c t n _ h => KDecoded.locateIn_low hg (h.trans_le (hlow A hA)) _ c t 1
  have h2 := hpar 2 _ rfl
  have h4 := hpar 4 _ rfl
  have h6 := hpar 6 _ rfl
  have h8 := hpar 8 _ rfl
  have h10 := hpar 10 _ rfl
  have ts : ∀ m n k, tensor (launch m n k) d 2 = 1 * 2 ^ 34 ∧ tensor (launch m n k) d 4 = 2 * 2 ^ 34 ∧ tensor (launch m n k) d 6 = 3 * 2 ^ 34 ∧
      tensor (launch m n k) d 8 = 4 * 2 ^ 34 ∧ tensor (launch m n k) d 10 = 5 * 2 ^ 34 := fun _ _ _ => by
    simp [tensor, h2, h4, h6, h8, h10, launch, List.lookup, numbers, factors, output, paramGeneric]
  intro s hs'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl <;> dsimp only <;>
  · refine ⟨74, ⟨by decide +kernel, by decide, by rw [hlen]; rfl, hargs _ (by decide +kernel), by decide,
      launch_disjoint (by decide), hoff _ (by decide), by decide, fun p hp => ?_, by rw [hdirs, hpeers]; decide +kernel⟩,
      rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
    · simp only [launch, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨q, hq, hb, hs⟩ := hmap (arguments _ _ _) 2 _ _ _ rfl rfl
        exact ⟨by decide, ⟨q, _, hq, by rw [hb], by rw [hb, hs], by rw [hb]; decide +kernel⟩, by decide +kernel⟩
      · obtain ⟨q, hq, hb, hs⟩ := hmap (arguments _ _ _) 4 _ _ _ rfl rfl
        exact ⟨by decide, ⟨q, _, hq, by rw [hb], by rw [hb, hs], by rw [hb]; decide +kernel⟩, by decide +kernel⟩
      · obtain ⟨q, hq, hb, hs⟩ := hmap (arguments _ _ _) 6 _ _ _ rfl rfl
        exact ⟨by decide, ⟨q, _, hq, by rw [hb], by rw [hb, hs], by rw [hb]; decide +kernel⟩, by decide +kernel⟩
      · obtain ⟨q, hq, hb, hs⟩ := hmap (arguments _ _ _) 8 _ _ _ rfl rfl
        exact ⟨by decide, ⟨q, _, hq, by rw [hb], by rw [hb, hs], by rw [hb]; decide +kernel⟩, by decide +kernel⟩
      · obtain ⟨q, hq, hb, hs⟩ := hmap (arguments _ _ _) 10 _ _ _ rfl rfl
        exact ⟨by decide, ⟨q, _, hq, by rw [hb], by rw [hb, hs], by rw [hb]; decide +kernel⟩, by decide +kernel⟩
    · rw [(ts _ _ _).1, (ts _ _ _).2.1, (ts _ _ _).2.2.1, (ts _ _ _).2.2.2.1, (ts _ _ _).2.2.2.2]
      simp only [List.map_cons, List.map_nil, h2, h4, h6, h8, h10]
      decide +kernel
    · unfold loaded
      rw [(ts _ _ _).1, (ts _ _ _).2.1, (ts _ _ _).2.2.1, (ts _ _ _).2.2.2.1]
      refine ⟨by decide, by decide, by decide +kernel, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact launch_held 0 (by decide) rfl (fun _ => rfl) (by decide +kernel)
      · exact launch_held 1 (by decide) rfl (fun _ => rfl) (by decide +kernel)
      · exact launch_held 2 (by decide) rfl (fun _ => rfl) (by decide +kernel)
      · exact launch_held 3 (by decide) rfl (fun _ => rfl) (by decide +kernel)
      · exact launch_held 5 (by decide) rfl (fun _ => rfl) (by decide +kernel)
    · unfold loaded written
      rw [(ts _ _ _).1, (ts _ _ _).2.1, (ts _ _ _).2.2.1, (ts _ _ _).2.2.2.1, (ts _ _ _).2.2.2.2]
      refine ⟨fun j hj => ?_, by decide +kernel⟩
      rw [launch_allocLoc (by decide) (i := 4) rfl (by decide) (by decide +kernel) j hj]; rfl

theorem inhabited : ∃ ℓ, Contract ℓ program := ⟨_, launches _ List.mem_cons_self⟩

end Lachesis.Fp4
