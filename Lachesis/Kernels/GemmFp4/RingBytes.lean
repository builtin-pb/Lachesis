import Kernels.GemmFp4.SumsBoxes
import Kernels.GemmFp4.CellsSpan
import Kernels.GemmFp4.LedgerTurns
/-! # The five input buffers in each pipeline stage -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
def Stage.Input (ℓ : KLaunch) (n : Nat) : Prop := ∃ x ∈ loaded ℓ text.program, x.1 ≤ n ∧ n < x.1 + x.2
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u o q j N : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

/-- The buffer that a load fills at stage `g`, and its length. -/
def slab (g : Nat) : Nat → Nat × Nat
  | 244 => (bufA g,16384) | 253 => (bufB g,16384) | 266 => (bufSA g,2048) | 278 => (bufSB g,2048) | _ => (bufSB g + 2048,2048)

theorem slab_spans {g : Nat} (hj : j < (slab g q).2) : Spans g ((slab g q).1 + j) 1 := by
  unfold slab at *; unfold Spans; split at hj <;> dsimp only at * <;> omega

/-- Each byte of a stage is one load's. -/
theorem slab_cover {g : Nat} (at_ : Spans g o 1) : ∃ q ∈ ships, ∃ j < (slab g q).2, o = (slab g q).1 + j := by
  rcases at_ with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨244,by decide,o - bufA g,by simp only [slab]; omega,by simp only [slab]; omega⟩
  · exact ⟨253,by decide,o - bufB g,by simp only [slab]; omega,by simp only [slab]; omega⟩
  · exact ⟨266,by decide,o - bufSA g,by simp only [slab]; omega,by simp only [slab]; omega⟩
  · by_cases h : o < bufSB g + 2048
    · exact ⟨278,by decide,o - bufSB g,by simp only [slab]; omega,by simp only [slab]; omega⟩
    · exact ⟨288,by decide,o - (bufSB g + 2048),by simp only [slab]; omega,by simp only [slab]; omega⟩

theorem slab_one {g q q' j j' : Nat} (hg : g < 5) (hq : q ∈ ships) (hq' : q' ∈ ships) (hj : j < (slab g q).2) (hj' : j' < (slab g q').2)
    (e : (slab g q).1 + j = (slab g q').1 + j') : q = q' := by
  have all : ∀ q ∈ ships, q = 244 ∨ q = 253 ∨ q = 266 ∨ q = 278 ∨ q = 288 := by decide
  rcases all q hq with rfl | rfl | rfl | rfl | rfl <;> rcases all q' hq' with rfl | rfl | rfl | rfl | rfl <;> first
    | rfl
    | (exfalso; simp only [slab,bufA,bufB,bufSA,bufSB] at hj hj' e; omega)

/-! ## The boxes of a step -/

/-- The tensors' addresses that the load of line `q` brings, in step `n` of cluster `z`, to the buffer of the CTA of rank `h`, place by place. -/
noncomputable def brought (ℓ : KLaunch) (z h n q j : Nat) : Option Nat :=
  let k := n % steps ℓ
  let row := tileOf ℓ z (n / steps ℓ) % high ℓ
  let col := tileOf ℓ z (n / steps ℓ) / high ℓ % wide ℓ
  match q with
  | 244 => numberAt (tensor ℓ text.program 2) (M ℓ) (K ℓ) (128 * k) (256 * row + 128 * h) j
  | 253 => numberAt (tensor ℓ text.program 4) (GemmFp4.N ℓ) (K ℓ) (128 * k) (256 * col + 128 * h) j
  | 266 => factorAt (tensor ℓ text.program 6) (M ℓ) (K ℓ) (4 * k) (2 * row + h) j
  | 278 => factorAt (tensor ℓ text.program 8) (GemmFp4.N ℓ) (K ℓ) (4 * k) (2 * col) j
  | _ => factorAt (tensor ℓ text.program 8) (GemmFp4.N ℓ) (K ℓ) (4 * k) (2 * col + 1) j

theorem tile_lt (h : Contract ℓ text.program) (t : Thread ℓ) (n : Nat) : 256 * (tileOf ℓ (pair t) n % high ℓ) + 256 ≤ 2^31 ∧ 256 * (tileOf ℓ (pair t) n / high ℓ % wide ℓ) + 256 ≤ 2^31 := by
  have row : tileOf ℓ (pair t) n % high ℓ < high ℓ := Nat.mod_lt _ (by have := h.sizes; unfold high tiles; omega)
  have col : tileOf ℓ (pair t) n / high ℓ % wide ℓ < wide ℓ := Nat.mod_lt _ (by have := h.sizes; unfold wide tiles; omega)
  have := h.sizes; have := h.small
  generalize tileOf ℓ (pair t) n % high ℓ = a at row ⊢
  generalize tileOf ℓ (pair t) n / high ℓ % wide ℓ = b at col ⊢
  unfold high tiles at row; unfold wide tiles at col
  omega

theorem step_small (h : Contract ℓ text.program) {k : Nat} (hk : k < steps ℓ) : 256 * k < 2^31 := by
  have := h.small.1; unfold steps tiles at hk; omega

/-- The call of a load, with the tensor's byte for each place of its buffer. -/
theorem load_lays (h : Contract ℓ text.program) (hq : q ∈ ships) {y : Nat → Nat} : ∃ cast a tile m, callAt t (inStep ℓ N q) y = load cast (rank t) (N % 5) (slab (N % 5) q).1 a tile ∧
    (Eₜ).tmap a = some m ∧
    Lays m (tile.map (toInt 32)) (place (rank t) (slab (N % 5) q).1) (slab (N % 5) q).2 (brought ℓ (pair t) (rank t) N q) := by
  have maps := h.maps'
  have pos := steps_pos h
  have hk : N % steps ℓ < steps ℓ := Nat.mod_lt _ pos
  have ks := step_small h hk
  have ts := tile_lt h t (N / steps ℓ)
  have rk := rank_lt t
  suffices ∃ cast a tile m, callAt t (inStep ℓ N q) y = load cast (rank t) ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5) (slab ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5) q).1 a tile ∧
      (Eₜ).tmap a = some m ∧ Lays m (tile.map (toInt 32)) (place (rank t) (slab (N % 5) q).1) (slab (N % 5) q).2 (brought ℓ (pair t) (rank t) N q) by
    rwa [Nat.div_add_mod'] at this
  -- the maps' elements are 4-bit numbers, so a box whose first coordinate is `256·k` begins at byte `128·k` (`Tmap.pack`)
  have num {b rows y dst : Nat} (hy : y < 2^31) (al : dst % 1024 = 0) : Lays (numbers b rows (K ℓ)) ([256 * (N % steps ℓ),y].map (toInt 32))
      (place (rank t) dst) 16384 (numberAt b rows (K ℓ) (128 * (N % steps ℓ)) y) := by
    rw [List.map_cons,List.map_cons,List.map_nil,toInt_small ks,toInt_small hy,show 256 * (N % steps ℓ) = 2 * (128 * (N % steps ℓ)) by ring]
    exact (numbers_lays (by unfold place; omega)).congr fun _ => number_at
  have fac {b rows z dst : Nat} (hz : z < 2^31) (al : dst % 128 = 0) : Lays (factors b rows (K ℓ)) ([0,4 * (N % steps ℓ),z].map (toInt 32))
      (place (rank t) dst) 2048 (factorAt b rows (K ℓ) (4 * (N % steps ℓ)) z) := by
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_nil,toInt_small (show 0 < 2^31 by decide),toInt_small (by omega),toInt_small hz]
    exact (factors_lays (by unfold place; omega)).congr fun _ => factor_at
  have all : ∀ q ∈ ships, q = 244 ∨ q = 253 ∨ q = 266 ∨ q = 278 ∨ q = 288 := by decide
  rcases all q hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,_,rfl,maps.1,(num (by dsimp only [inStep]; omega) (by simp only [slab,bufA]; omega))⟩
  · exact ⟨_,_,_,_,rfl,maps.2.1,(num (by dsimp only [inStep]; omega) (by simp only [slab,bufB]; omega))⟩
  · exact ⟨_,_,_,_,rfl,maps.2.2.1,(fac (by dsimp only [inStep]; omega) (by simp only [slab,bufSA]; omega))⟩
  · exact ⟨_,_,_,_,rfl,maps.2.2.2.1,(fac (by dsimp only [inStep]; omega) (by simp only [slab,bufSB]; omega))⟩
  · exact ⟨_,_,_,_,rfl,maps.2.2.2.1,(fac (by dsimp only [inStep]; omega) (by simp only [slab,bufSB]; omega))⟩

theorem numberAt_in {base rows K x y j : Nat} (e : numberAt base rows K x y j = some g) : base ≤ g ∧ g < base + rows * (K / 2) := by
  unfold numberAt at e
  split at e
  · rename_i ok
    cases e
    have := Nat.mul_le_mul_left (K / 2) (show y + j / 128 + 1 ≤ rows from ok.1)
    rw [Nat.mul_succ,Nat.mul_comm _ rows] at this
    omega
  · cases e

theorem factorAt_in {base rows K y z j : Nat} (e : factorAt base rows K y z j = some g) : base ≤ g ∧ g < base + 512 * (tiles rows 128 * tiles K 64) := by
  unfold factorAt at e
  split at e
  · rename_i ok
    cases e
    have := Nat.mul_le_mul_left (tiles K 64) (show z + 1 ≤ tiles rows 128 from ok.2)
    rw [Nat.mul_succ,Nat.mul_comm _ (tiles rows 128)] at this
    omega
  · cases e

/-- What a box brings is an input's. -/
theorem brought_input {z n' : Nat} (e : brought ℓ z n' N q j = some g) : Stage.Input ℓ g := by
  unfold brought at e
  dsimp only at e
  split at e
  · exact ⟨_,by simp only [loaded]; exact .head _,numberAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.head _),numberAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.tail _ (.head _)),factorAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.tail _ (.tail _ (.head _))),factorAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.tail _ (.tail _ (.head _))),factorAt_in e⟩


end Lachesis.GemmFp4
