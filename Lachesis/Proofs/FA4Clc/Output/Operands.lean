import Proofs.FA4Clc.Output.Products
import Proofs.FA4Clc.Output.Load
import Proofs.FA4.Output.PV.Transpose

/-! # The staged bf16 operands, including the column layout of V -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {z j n i row col h a v : Nat}
  {t : Thread ℓ} {r : StepOut Loc} {o : Bool} {X Y : Nat → Nat}

open FA4.Matrix (Engine mmaIssue left right reads dest)
open FA4.Out (AccAt OperandAt Piece Prefix word16)
open Lachesis.Float (f32 bf16)
variable {u k pos off : Nat} {m : Input.Batch w} {A : Val} {tr : Bool}

open Input (Batch Consume)
open FA4.Matrix (tileBytes kMajor nMajor inTile)
open FA4.Out (initByte address transpose_byte)
open Lachesis.FA4Clc.Proof.Matrix (timeline)

def BatchValue (m : Batch w) (d : KDecoded) (i h a r k : Nat) : Nat :=
  match m.addr d i h a r k with
  | some addr => initByte ℓ d addr + 256 * initByte ℓ d (addr+1)
  | none => 0

private theorem query_value (hi : i = 256*(i/256)+128*b.g+row) :
    BatchValue (Batch.query b) d i h a row k = word16 ℓ d 5 [k,i,h,a] := by
  have eq : (Batch.query b).origin i + row = (i:Int) := by
    change (↑(256*(i/256)+128*b.g):Int) + row = _; omega
  simp only [BatchValue,Input.Batch.addr,eq,address,Int.natCast_nonneg,ite_true,Int.toNat_natCast]
  rfl

private theorem pair_value (hr : row < 128) (hz : b.z < visits ℓ i) :
    BatchValue (Batch.pair b o) d i h a row k =
      loaded ℓ d i (6+o.toNat) (128*(visits ℓ i-1-b.z)+row) k h a := by
  have origin : (Batch.pair b o).origin i = 128*(keyBlocks ℓ (i/256)-1-(b.z:Int)) := rfl
  unfold loaded
  split
  · have eq : (Batch.pair b o).origin i + row = ((128*(visits ℓ i-1-b.z)+row : Nat):Int) := by
      unfold visits at hz ⊢; omega
    simp only [BatchValue,Input.Batch.addr,eq,address,Int.natCast_nonneg,ite_true,Int.toNat_natCast]
    rfl
  have hn : ¬ 0 ≤ (Batch.pair b o).origin i + row := by omega
  simp only [BatchValue,Input.Batch.addr,address,ite_eq_right hn]
  cases FA4.mapAt ℓ d (Batch.pair b o).src.idx <;> rfl

namespace TileRun
variable (H : TileRun w f tape G)
include H

private theorem staged (U : (timeline w f G).Recorded w.home f G b o u t n r (b.product o u))
    (R : AtRow w m.i i h a) (use : m.used b o) (fits : inTile off tr m.base)
    (get : OperandAt r pos (tileBytes t.1 off tr) .src A)
    {slot : Nat}
    (index : ∀ q < 2, (tileBytes t.1 off tr)[2*slot+q]? =
      (tileBytes t.1 (kMajor m.base j) false)[32*row+2*k+q]?)
    (hj : j < 8) (hr : row < 128) (hk : k < 16) :
    A.part 16 slot = some (BatchValue m d i h a row (16*j+k)) := by
  obtain ⟨e,y,he,hy⟩ := H.matrix.events.unit_read U.hit get U.own
  have read : Consume f G t m b o u y e := by
    refine ⟨Fin.ext U.engine.cta,U.engine.warp,U.engine.wins,U.bound,use,
      ⟨⟨n,_,(List.getElem?_eq_some_iff.mp U.hit).1,U.point,hy⟩,
       ⟨by simp [Exec.issueOf,he],by rw [Exec.asyncOp,hy]⟩,.unit_read he⟩,?_,_,_,he⟩
    intro l hl
    exact inTile.mem (c:=t.1) fits (by simpa only [Exec.In,Exec.fp,he] using hl)
  exact H.sample R read he index hj hr hk

theorem qk (R : AtRow w b.tile i h a) (hr : row < 128)
    (hi : i = 256*(i/256)+128*b.g+row) (hc : col < 128)
    (hv : scoreBits ℓ d i (128*(visits ℓ i-1-b.z)+col) h a 8 = some v) :
    Result f G b false row col v := by
  have hz : b.z < visits ℓ i := by rw [← H.visits_eq R]; exact b.hz
  refine H.multiply (X:=fun k => word16 ℓ d 5 [k,i,h,a])
    (Y:=fun k => loaded ℓ d i 6 (128*(visits ℓ i-1-b.z)+col) k h a) (z:=0) hr hc ?_ ?_ ?_ hv
  · intro t j n r A U hA k hk
    rw [← query_value hi]
    exact H.staged U (m:=Batch.query b) R (.inl ⟨rfl,rfl⟩) (FA4.Matrix.q_in_tile b.hg U.bound)
      (pos:=0) hA (fun q _ => by rw [show 2*(16*row+k) = 32*row+2*k by omega]; rfl) U.bound hr hk
  · intro t j n r B U hB k hk
    rw [show (6 : Nat) = 6+false.toNat from rfl,← pair_value (b:=b) (o:=false) hc hz]
    exact H.staged U (m:=Batch.pair b false) R (.inr rfl)
      (FA4.Matrix.k_in_tile (Nat.mod_lt _ (by decide)) U.bound) (pos:=1) hB
      (fun q _ => by rw [show 2*(16*col+k) = 32*col+2*k by omega]; rfl) U.bound hc hk
  rintro _ _ _ _ _ rfl
  rfl

theorem value (R : AtRow w b.tile i h a) (hc : col < 128)
    (U : (timeline w f G).Recorded w.home f G b true j t n r (b.product true j))
    (get : OperandAt r 1 (right t.1 (b.product true j)) .src A) (hk : k < 16) :
    A.part 16 (16*col+k) = some
      (loaded ℓ d i 7 (128*(visits ℓ i-1-b.z)+(16*j+k)) col h a) := by
  have hz : b.z < visits ℓ i := by rw [← H.visits_eq R]; exact b.hz
  have hs := Nat.mod_lt (2*b.phase+1) (by decide : 0 < 3)
  have hj := U.bound
  have hv := H.staged U (m:=Batch.pair b true) R (.inr rfl) (FA4.Matrix.v_in_tile hs hj)
    (pos:=1) get (slot:=16*col+k) (j:=col/16) (row:=16*j+k) (k:=col%16) (fun q hq => by
      rw [show 2*(16*col+k) = 32*col+2*k by omega]
      exact transpose_byte t.1 hs hj hc hk hq) (by omega) (by omega) (by omega)
  rw [Nat.div_add_mod,pair_value (by omega) hz] at hv
  exact hv

#print axioms qk
#print axioms value
end TileRun
end Lachesis.FA4Clc.Proof
