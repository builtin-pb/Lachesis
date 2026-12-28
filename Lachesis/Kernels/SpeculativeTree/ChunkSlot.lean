import Kernels.SpeculativeTree.FinePhaseFetch
import Kernels.SpeculativeTree.FineProposals

/-! # Shared cells of the final CTA

A flag occupies one byte. Every other cell is a 32-bit word. The low
scratch words change purpose at several barriers. The writer is unique
in value, even where all lanes publish the same warp sum. -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open CoarseStage (crossing limit plane best pref)
open FinalShared (dynName scalarName planeName)
variable {S : Launches} {x : Batch} {b i j k p v y : Nat} {t u : S.Thread}

inductive Cell where
  | copy (s c : Nat)
  | scalar (s : Nat)
  | word (offset : Nat)
  | flag (lane : Nat)

namespace Cell
def fp (t : S.Thread) : Cell → List Location
  | .copy s c => FinalShared.bytes t (planeName s) (4*c)
  | .scalar s => FinalShared.bytes t (scalarName s) 0
  | .word o => FinalShared.bytes t dynName o
  | .flag i => byte t i

def Valid : Cell → Prop
  | .copy s _ | .scalar s => s < 3
  | .word o => o%4 = 0 ∧ (o < 1024 ∨ 2048 ≤ o)
  | .flag i => i < 1024

variable {d a : Cell} {l : Location}

theorem part (h : l ∈ d.fp t) : ∃ nm o,
    l = (some t.1.val,.byte nm (some (t.2.1.val,none)) o) := by
  cases d <;> obtain ⟨_,_,rfl⟩ := AllReduce.sharedBytes.mem.mp h <;> exact ⟨_,_,rfl⟩

theorem block (h : l ∈ d.fp t) (g : l ∈ a.fp u) :
    t.1 = u.1 ∧ t.2.1.val = u.2.1.val := by
  obtain ⟨_,_,rfl⟩ := part h
  obtain ⟨_,_,eq⟩ := part g
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq] at eq
  exact ⟨Fin.ext eq.1,eq.2.2.1.1⟩

theorem eq (hk : t.1 = u.1) (hb : t.2.1.val = u.2.1.val) (d : Cell) :
    d.fp t = d.fp u := by
  cases d <;> simp only [fp,FinalShared.bytes,byte,hk,hb]

private theorem inject {i j : Nat} (hi : i < 3) (hj : j < 3) :
    planeName i ≠ scalarName j ∧ (planeName i = planeName j → i = j) ∧
      (scalarName i = scalarName j → i = j) ∧
      planeName i ≠ dynName ∧ scalarName i ≠ dynName := by
  interval_cases i <;> interval_cases j <;> decide +kernel

theorem unique (hd : d.Valid) (ha : a.Valid) (h : l ∈ d.fp t) (g : l ∈ a.fp u) : d = a := by
  cases d <;> cases a <;> simp only [Valid] at hd ha <;>
    obtain ⟨_,_,rfl⟩ := AllReduce.sharedBytes.mem.mp h <;>
    obtain ⟨_,_,e⟩ := AllReduce.sharedBytes.mem.mp g <;>
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at e
  · rw [(inject hd ha).2.1 e.2.1]; congr 1; omega
  · exact ((inject hd ha).1 e.2.1).elim
  · exact ((inject hd hd).2.2.2.1 e.2.1).elim
  · exact ((inject hd hd).2.2.2.1 e.2.1).elim
  · exact ((inject ha hd).1 e.2.1.symm).elim
  · rw [(inject hd ha).2.2.1 e.2.1]
  · exact ((inject hd hd).2.2.2.2 e.2.1).elim
  · exact ((inject hd hd).2.2.2.2 e.2.1).elim
  · exact ((inject ha ha).2.2.2.1 e.2.1.symm).elim
  · exact ((inject ha ha).2.2.2.2 e.2.1.symm).elim
  · congr 1; omega
  · omega
  · exact ((inject ha ha).2.2.2.1 e.2.1.symm).elim
  · exact ((inject ha ha).2.2.2.2 e.2.1.symm).elim
  · omega
  · congr 1; omega

end Cell

/-- Ordinary writes, with the phase counted before the next barrier. -/
inductive Put (x : Batch) (b y : Nat) : Nat → Cell → Nat → Prop
  | copy {s c} (hs : s < 3) (hc : c < x.chunks) : Put x b y 0 (.copy s c) (plane x b s c)
  | scaled : Put x b y 1 (.scalar 0) y
  | aggregate : Put x b y 1 (.scalar 1) (pref x b (limit x b))
  | selected : Put x b y 1 (.scalar 2) ((crossing x b).getD (2^32-1))
  | init : Put x b y 1 (.word 2048) x.vocab
  | previous : Put x b y 1 (.word 2052) (best x b (limit x b))
  | sum {c w} (hc : crossing x b = some c) (hw : w < 32) :
      Put x b y 2 (.word (32+4*w)) (warpSum x b c w)
  | total {c} (hc : crossing x b = some c) :
      Put x b y 3 (.word 2060) (chunkSum (Chunk.weights x b) c)
  | warp {c w} (hc : crossing x b = some c) (hw : w < 32) :
      Put x b y 4 (.word (4*w)) (warps x b c w)
  | carry {c w} (hc : crossing x b = some c) (hw : w < 32) :
      Put x b y 5 (.word (4*w)) (down (warps x b c) 5 w)
  | flag {c u : Nat} (hc : crossing x b = some c) (hu : u < 1024) :
      Put x b y 6 (.flag u) (back x b c u)
  | latest {c w} (hc : crossing x b = some c) (miss : index x b = x.vocab) (hw : w < 32) :
      Put x b y 9 (.word (32+4*w)) (warpLatest x b c w)
  | maximum {c} (hc : crossing x b = some c) (miss : index x b = x.vocab) :
      Put x b y 10 (.word 2052) (best x b (c+1))

variable {d : Cell}

theorem Put.valid (h : Put x b y p d v) : d.Valid := by
  cases h <;> simp [Cell.Valid] <;> omega

theorem Put.unique {a e : Cell} (h : Put x b y p a i) (g : Put x b y p e j)
    (eq : a = e) : i = j := by
  cases h <;> cases g <;> grind

theorem Put.fits {ℓ : KLaunch} (hx : x.Inputs ℓ) (hy : y < 2^32)
    (h : Put x b y p d v) : v < 2 ^ (8 * (d.fp t).length) := by
  have hv := hx.chunks.2.2.2
  have hn := hx.chunks.2.1
  cases h with
  | copy hs _ => exact CoarseStage.plane_lt hv _ _ hs _
  | scaled => exact hy
  | aggregate => exact lt_of_le_of_lt (CoarseStage.pref_le ..) (by decide : 0x7f800000 < 2^32)
  | selected =>
    change (crossing x b).getD (2^32-1) < 2^32
    cases hc : crossing x b with
    | none => decide
    | some c => exact (CoarseStage.crossing_lt hc).trans_le (by omega)
  | init => exact lt_of_le_of_lt hv (by decide : 2097152 < 2^32)
  | previous => change best x b (limit x b) < 2^32; have := best_cases x b (limit x b); omega
  | sum => exact lt_of_le_of_lt (Chunk.balanced_le (Chunk.residual_le _ _ _) _ _) (by decide : 0x7f800000 < 2^32)
  | total => exact lt_of_le_of_lt (Chunk.chunkSum_le ..) (by decide : 0x7f800000 < 2^32)
  | warp => exact lt_of_le_of_lt (warps_le ..) (by decide : 0x7f800000 < 2^32)
  | carry => exact lt_of_le_of_lt (down_le (warps_le _ _ _) _ _) (by decide : 0x7f800000 < 2^32)
  | flag => exact back_lt ..
  | @latest c w hc _ hw =>
    have := CoarseStage.crossing_lt hc
    exact latest_small x b (by omega) (by omega)
  | @maximum c =>
    change best x b (c+1) < 2^32
    have := best_cases x b (c+1)
    omega

end Lachesis.SpeculativeTree.Fine
