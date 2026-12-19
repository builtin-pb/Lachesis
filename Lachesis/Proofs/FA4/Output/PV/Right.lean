import Proofs.FA4.Output.PV.Transpose
import Proofs.FA4.Output.Product

/-! # Reading the V column through its staged tensor boxes -/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix
open Staging (Batch Consume)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j col n : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc} {B : Val}

theorem value_input (H : History d f G) (hv : TileShape ℓ d) (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul true j)
    (ho : ownAt runs t n 0 0 = some (.issue (mmaIssue (Matrix.product (keys ℓ) (b.mul true j)))))
    (hb : (r.unit[0]?).bind (·[1]?) = some
      ⟨right t.1 (Matrix.product (keys ℓ) (b.mul true j)),.read .weak (.feed .src) B⟩)
    (hcol : col < 128) :
    ∀ k < 16, B.part 16 (16*col+k) = some
      (word16 ℓ d 7 [col,128*(keys ℓ-1-b.z)+(16*j+k),
        head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]) := by
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr hb ho
  rw [b.at_mul true hj] at he hi
  let V : Batch ℓ := ⟨b.tile,b.z,.kv true,b.hz⟩
  change G.ev e = .unit i ⟨tileBytes t.1 (nMajor V.base j) true,.read .weak (.feed .src) B⟩ at he
  have hslot := Nat.mod_lt (2*(b.tile*keys ℓ+b.z)+1) (by decide : 0 < 3)
  have hc : Consume f G t V ⟨true,b.g,j⟩ b.z i e := by
    refine ⟨by rw [ht.cta]; exact b.ht,ht.warp,ht.wins,b.hz,b.hg,hj,.inr ⟨rfl,rfl⟩,
      ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,
       ⟨by simp [Exec.issueOf,he],by rw [Exec.asyncOp,hi]⟩,.unit_read he⟩,?_,_,_,he⟩
    intro l hl
    exact inTile.mem (c := t.1) (v_in_tile hslot hj) (by simp only [Exec.In,Exec.fp,he] at hl; exact hl)
  intro k hk
  have index (q : Nat) (hq : q < 2) :
      (tileBytes t.1 (nMajor V.base j) true)[2*(16*col+k)+q]? =
        (tileBytes t.1 (kMajor V.base (col/16)) false)[32*(16*j+k)+2*(col%16)+q]? := by
    rw [show 2*(16*col+k) = 32*col+2*k by omega]
    exact transpose_byte t.1 hslot hj hcol hk hq
  have hv' := H.sample_half hv hc he index (by omega) (by omega) (by omega)
  rw [Nat.div_add_mod] at hv'
  rw [ht.cta] at hv'
  exact hv'

#print axioms value_input

end Lachesis.FA4.Out.History
