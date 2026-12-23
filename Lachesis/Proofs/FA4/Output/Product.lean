import Proofs.FA4.Output.Recorded
import Proofs.FA4.Output.Issue
import Proofs.FA4.Output.Operand
import Proofs.FA4.Output.Tensor
import Proofs.Kit.Value.Chain

/-! # From a multiply's actual unit accesses to its scalar arguments -/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Staging (Batch Consume)
open Lachesis.Float (f16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j n row col pos w : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}

/-- The `j`-th product writes this word to a cell of its destination.
The offset of the cell in the packed value is also its footprint index. -/
abbrev AccWord (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (b : Block ℓ c) := (Matrix.timeline f G c).word G c b

/-- The exact D15 score after `n` reduction pieces, including the
accumulator rounding between instructions. Q stays in its slot for the
tile. K is the key batch for this block. -/
def scoreBits (d : KDecoded) (b : Block ℓ c) (row col : Nat) : Nat → Option Nat :=
  Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
    (inputWord (ℓ := ℓ) d ⟨b.tile,0,.q b.g,b.hg,rfl⟩ c row)
    (inputWord (ℓ := ℓ) d ⟨b.tile,b.z,.kv false,b.hz⟩ c col) 0

theorem Values.score_finite (hv : Values f16 ℓ d) (b : Block ℓ c) (row col : Nat) (hj : j ≤ 8) :
    ∃ n, scoreBits d b row col j = some n ∧
      (f32.ex false n).fin = true ∧ |val f32 n| ≤ (j : ℝ)*2^36 := by
  unfold scoreBits val
  rw [show (2:ℝ)^36 = (16:Nat)*2^32 by norm_num]
  apply Numerics.chain_finite (f:=f16) (k:=16) (by decide) (by omega)
  · exact fun _ _ => .half (hv.finite 5 (by simp) _)
  · exact fun _ _ => .half (hv.finite 6 (by simp) _)

namespace History

variable (H : History d f G)
include H

theorem staged (hv : TileShape ℓ d) (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul false j)
    (ho : ownAt runs t n 0 0 = some (.issue (mmaIssue (Matrix.product (keys ℓ) (b.mul false j)))))
    {a : Batch ℓ} {v : Val} (ha : a.i = b.tile)
    (hu : a.used ⟨false,b.g,j⟩ b.z)
    (hb : (r.unit[0]?).bind (·[pos]?) = some
      ⟨tileBytes t.1 (kMajor a.base j) false,.read .weak (.feed .src) v⟩)
    (hrow : row < 128) :
    ∀ k < 16, v.part 16 (16*row+k) = some (inputWord d a c row (16*j+k)) := by
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr hb ho
  have hin : inTile (kMajor a.base j) false a.base := by
    unfold Batch.base
    rcases hu with ⟨h,-⟩ | ⟨h,-⟩ <;> rw [h]
    · exact q_in_tile b.hg hj
    · exact k_in_tile (Nat.mod_lt _ (by decide)) hj
  have hc : Consume f G t a ⟨false,b.g,j⟩ b.z i e := by
    refine ⟨by rw [ha,ht.cta]; exact b.ht,ht.warp,ht.wins,b.hz,b.hg,hj,hu,
      ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,?_,hi⟩,
       ⟨by simp [Exec.issueOf,he],?_⟩,.unit_read he⟩,?_,_,_,he⟩
    · rw [ha]; exact hp
    · rw [Exec.asyncOp,hi,b.at_mul false hj,ha]
    · intro l hl
      exact inTile.mem (c := t.1) hin (by simpa only [Exec.In,Exec.fp,he] using hl)
  intro k hk
  rw [← ht.cta]
  exact H.operand hv hc he hj hrow hk

#print axioms staged

end History

#print axioms Values.score_finite

end Lachesis.FA4.Out
