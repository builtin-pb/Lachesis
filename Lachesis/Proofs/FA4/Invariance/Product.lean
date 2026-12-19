import Proofs.FA4.Invariance.Weights

/-!
# The PV word of a visit

Evaluate the existing stream with the last PV chain equality retained
alongside the writer. This uses the range argument of the accuracy
proof even at an intermediate visit, where the accumulator is needed
as an input to the next correction.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Online (Column Frame Stream Boundary)

private def Product (a : Column) (z : Nat) (s : Row) (w : Nat) : Prop :=
  ∃ p : Nat → Nat, (∀ k < 128, ∃ y,
    (AluOp.fcvt (.flt f32) a.fmt 2 1 .rn false false false).gives
      [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧ p k = bits y (16*(k%2)) 16) ∧
    Numerics.chain (Numerics.dot ⟨.tc,a.fmt,a.fmt,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      p (fun k => a.V (a.start z+k)) (s.O a.e) 8 = some w

variable {a : Column} {z m l w : Nat} {s : Row} {W : Nat → Prop}

private theorem retain (body : Frame a z s W) :
    Frame a z s (fun w => W w ∧ Product a z s w) := by
  obtain ⟨p,hc,hp⟩ := body.product
  exact { body with product := ⟨p,hc,fun w h => ⟨hp w h,p,hc,h⟩⟩ }

private theorem with_product (stream : Stream a z s W) :
    Stream a z s (fun w => W w ∧ Product a z s w) := by
  cases stream with
  | first body init => exact .first (retain body) init
  | next prev body link carry => exact .next prev (retain body) link carry

private theorem bounds (bd : Boundary a (z+1) (a.start z) m l w)
    (hz : z < a.B) (act : a.start z < a.n) :
    |val f32 w| ≤ 2^45 ∧ (z+1 = a.B → 1/2 ≤ val f32 l ∧ val f32 l ≤ 2^29) := by
  obtain ⟨ref,steps⟩ := bd.active act
  refine ⟨(steps.bounds (hz.trans_le a.count) a.budget.1 a.budget.2 a.nonneg a.magnitude.2 a.bound).2.2,?_⟩
  intro last
  rw [show a.start z = 0 by unfold Column.start; omega,last] at steps
  exact (row_bound steps a.cover a.count a.budget.1 a.budget.2 a.magnitude.1 a.magnitude.2 a.bound
    ref.approx rfl rfl rfl).1

namespace Track

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {φ : Nat → List Nat → Nat} {i h b e k : Nat}

theorem product (a : Track d φ G i h b) (he : e < 128) :
    ∃ p : Nat → Nat, ∃ w,
      (∀ k < 128, ∃ y, Softmax.convert.gives [a.s.P32 (2*(k/2)+1),a.s.P32 (2*(k/2))] y ∧
        p k = bits y (16*(k%2)) 16) ∧
      Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
        p (fun k => word16 ℓ d 7 [e,128*(keys ℓ-1-a.B.z)+k,h,b]) (a.s.O e) 8 = some w ∧
      a.written e w ∧ (f32.ex false w).fin = true ∧ |val f32 w| ≤ 2^45 ∧
      (f32.ex false a.s.sum).fin = true ∧
      (a.B.z+1 = keys ℓ → 1/2 ≤ val f32 a.s.sum ∧ val f32 a.s.sum ≤ 2^29) := by
  have stream := a.inv.stream a.H a.hv a.page rfl a.hi he le_rfl a.budget
    (M := 2^15) (.inr (by norm_num)) le_rfl (fun _ _ => a.hv.magnitude _)
  obtain ⟨w,⟨hw,p,hp,hchain⟩,bd⟩ := (with_product stream).eval
  obtain ⟨h₁,h₂⟩ := bounds bd a.B.hz (Softmax.active a.hv.toTileShape a.B)
  refine ⟨p,w,hp,?_,hw,bd.numerator,h₁,bd.denominator,h₂⟩
  simpa only [TileInputs.problem,Column.start,a.hh,a.hb] using hchain

theorem converted (a : Track d φ G i h b) {p : Nat → Nat} (hk : k < 128)
    (hc : ∃ y, Softmax.convert.gives [a.s.P32 (2*(k/2)+1),a.s.P32 (2*(k/2))] y ∧
      p k = bits y (16*(k%2)) 16) :
    (f16.ex false (p k)).fin = true ∧ (¬128*(keys ℓ-1-a.B.z)+k < seqK ℓ → p k = 0) := by
  obtain ⟨hf,hl,hu,hz⟩ := a.prob hk
  refine ⟨(half_converted.probability (P:=a.s.P32) (j:=k) hc hf hl hu).1.fin,?_⟩
  intro ht
  obtain ⟨y,hy,he⟩ := hc
  rw [he]
  apply (Float.half_words hy).2 (by omega : k%2 < 2)
  rw [show (if k%2 = 0 then a.s.P32 (2*(k/2)) else a.s.P32 (2*(k/2)+1)) = a.s.P32 k by
    split <;> congr 1 <;> omega,hz ht]
  rfl

#print axioms product
#print axioms converted

end Track

end Lachesis.FA4.Out.Exact
