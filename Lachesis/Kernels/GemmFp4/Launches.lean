import Kernels.GemmFp4.Contract
import Proofs.Kit.Sample

/-! # Three launches the contract admits

On a device with 148 SMs and 74 clusters these include the indexed projection at 8192 tokens
(`N = 10240`, `K = 8192`), a wider projection at 2048 tokens (`N = 57344`, `K = 8192`) and a
projection with padding in the last tile at 3000 tokens (`N = 8192`, `K = 28672`). The examples
establish that the contract holds. The host chooses the tactic. -/

namespace Lachesis.GemmFp4
open Front

/-- `A`, `B`, their scale factors, `out` (its bytes leftover) and `alpha`. -/
def buffers (m n k : Nat) : List Alloc :=
  [⟨1 * 2 ^ 45, m * (k / 2), fun _ => some 0⟩, ⟨2 * 2 ^ 45, n * (k / 2), fun _ => some 0⟩,
    ⟨3 * 2 ^ 45, 512 * (tiles m 128 * tiles k 64), fun _ => some 0⟩,
    ⟨4 * 2 ^ 45, 512 * (tiles n 128 * tiles k 64), fun _ => some 0⟩, ⟨5 * 2 ^ 45, 2 * m * n, fun _ => none⟩,
    ⟨6 * 2 ^ 45, 4, fun _ => some 0⟩]

/-- An argument from the numbers at its byte offsets. -/
def pack (ws : List (Nat × Nat)) : Nat := (ws.map fun p => p.2 * 2 ^ (8 * p.1)).sum

/-- The 21 arguments in the host's order, the shapes and the compiled-in layouts among them, which the kernel never loads
but for `K` in the fourth; the maps as the bits the launch reads them in (`mapBits`, `mapOfBits`). -/
def arguments (m n k : Nat) : List Nat :=
  let pair (x y : Nat) := pack [(0, x), (4, y)]
  let by_ (t : Nat) := pack [(0, t), (4, (divider t).1), (8, (divider t).2.1), (9, (divider t).2.2)]
  let sched := [tiles m 128, tiles n 256, by_ (tiles m 256), by_ (tiles n 256)]
  [0, 0, mapBits (numbers (1 * 2 ^ 45) m k), pair m k, mapBits (numbers (2 * 2 ^ 45) n k), pair n k,
    mapBits (factors (3 * 2 ^ 45) m k), pair (tiles m 128) (tiles k 64), mapBits (factors (4 * 2 ^ 45) n k),
    pair (tiles n 128) (tiles k 64), mapBits (output (5 * 2 ^ 45) m n), pair m n] ++ sched ++ sched ++ [6 * 2 ^ 45]

/-- **vLLM's launch** for `m × n × k`. -/
def launch (m n k : Nat) : KLaunch :=
  { grid := (2, 1, min (tiles m 256 * tiles n 256) 74), block := (192, 1, 1), cluster := (2, 1, 1), dyn := 228352,
    args := arguments m n k, allocs := buffers m n k, mapOf := mapOfBits,
    arch := Env.b300, leader := fun _ _ _ => 0, policy := fun _ => false,
    maps := [(paramGeneric + 786432, numbers (1 * 2 ^ 45) m k), (paramGeneric + 1310720, numbers (2 * 2 ^ 45) n k),
      (paramGeneric + 1835008, factors (3 * 2 ^ 45) m k), (paramGeneric + 2359296, factors (4 * 2 ^ 45) n k),
      (paramGeneric + 2883584, output (5 * 2 ^ 45) m n)] }

private theorem located {ℓ : KLaunch} {d : KDecoded} (h : ℓ.Admits d) (i : Nat) {A : Alloc} (a : ℓ.allocs[i]? = some A)
    {p n : Nat} (lo : A.base ≤ p) (hi : p + n ≤ A.base + A.size) {j : Nat} (hj : j < n) :
    ℓ.allocLoc 1 (p + j) = some (.heap i (p + j - A.base)) :=
  allocLoc_eq ℓ a (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun k B b ne => h.apart k i B A b a ne

private theorem held {ℓ : KLaunch} {d : KDecoded} (h : ℓ.Admits d) (i : Nat) {A : Alloc}
    (a : ℓ.allocs[i]? = some A) (hi : ∀ b, (A.init b).isSome) {x : Nat × Nat} (hx : x = (A.base, A.size)) :
    ∀ j < x.2, (ℓ.allocLoc 1 (x.1 + j)).any (ℓ.init d · != .leftover) := by
  subst x
  intro j hj
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hi j)
  simp [located h i a (le_refl _) (le_refl _) hj, KLaunch.init, Loc.init, a, hv]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem launches : ∀ s ∈ [(8192, 10240, 8192), (2048, 57344, 8192), (3000, 8192, 28672)],
    let ℓ := launch s.1 s.2.1 s.2.2
    ℓ.Admits text.program ∧ Contract ℓ text.program ∧ Settled ℓ text.program := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  have both {k : KLaunch} (checked : k.checkAdmits text.program = true)
      (f : k.Admits text.program → Contract k text.program ∧ Settled k text.program) :
      k.Admits text.program ∧ Contract k text.program ∧ Settled k text.program :=
    let a := KLaunch.admits_of_check checked
    ⟨a, f a⟩
  have get : ∀ ℓ : KLaunch, Settled ℓ text.program → ∀ x ∈ loaded ℓ text.program, ∀ j < x.2, (ℓ.allocLoc 1 (x.1+j)).isSome := by
    intro ℓ settled x hx j hj
    have on := settled x hx j hj
    cases e : ℓ.allocLoc 1 (x.1+j) <;> first | rfl | rw [e] at on; cases on

  rcases hs with rfl | rfl | rfl <;> dsimp only <;> refine both (by decide +kernel) fun ha => ?_
  all_goals
      refine (fun settled => ⟨⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, ⟨74, by decide +kernel⟩,
        by decide +kernel, by decide +kernel, by decide +kernel, get _ settled, ?_, by unfold Apart; decide +kernel⟩, settled⟩) ?_
      · intro x hx
        simp only [loaded, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact held ha 0 rfl (fun _ => rfl) (by decide +kernel)
        · exact held ha 1 rfl (fun _ => rfl) (by decide +kernel)
        · exact held ha 2 rfl (fun _ => rfl) (by decide +kernel)
        · exact held ha 3 rfl (fun _ => rfl) (by decide +kernel)
        · exact held ha 5 rfl (fun _ => rfl) (by decide +kernel)
      · intro j hj
        rw [located ha 4 rfl (by decide +kernel) (by decide +kernel) hj]
        rfl

end Lachesis.GemmFp4
