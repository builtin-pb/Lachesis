import Proofs.FA4.Output.Reduce
import Proofs.FA4.Output.Result

/-! # The QK reduction, by induction on its piece index -/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Float (f16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j row col w : Nat} {b : Block ℓ c} {t : Thread ℓ}
  (H : History d f G)

include H

/-- At every prefix the cell is the chain of measured dot products on the
launch words. The induction hypothesis is used at the C operand only. -/
theorem score_piece (hv : TileShape ℓ d) (ht : Engine f c t)
    (hrow : row < 128) (hcol : col < 128) (hj : j < 8)
    (h : scoreBits d b row col (j+1) = some w) : AccWord f G b false j row col w := by
  let Q : Staging.Batch ℓ := ⟨b.tile,0,.q b.g,b.hg,rfl⟩
  let K : Staging.Batch ℓ := ⟨b.tile,b.z,.kv false,b.hz⟩
  let W := fun j => AccWord f G b false j row col
  refine Out.reduce (W:=W) (fmt:=f16) (a:=inputWord d Q c row) (b:=inputWord d K c col) (c:=0)
    (j:=j+1) hrow hcol ?_ hj h
  intro k hk v prev
  have hm := ht.mul b false hk
  obtain ⟨n,hn,hp⟩ := H.reached (H.matrix.matrix.required (.inl hm))
  have hr := List.getElem?_eq_getElem hn
  let x := Matrix.product (keys ℓ) (b.mul false k)
  have U := H.recorded ht hk hr hp
  have issue := U.own
  obtain ⟨u,u',d₀,a₀,b₀,id₀,en,cs,hx,hs⟩ := H.qk_step ht hk hr hp
  refine ⟨(ℓ.prog d).env t,_,x,t.1,U.record,?_,?_,?_,?_,?_,?_,
    ⟨u,u',d₀,a₀,b₀,none,id₀,en,cs,hx,hs⟩,?_,?_,?_,
    fun _ hw _ he => U.emits (H.facts c) hw hrow hcol he⟩
  · change (ℓ.env d t.1 t.2).pair = none
    simp [KLaunch.env,Front.threadEnv,(single_of H.book.input.decode).2]
  · unfold x; rw [b.at_mul false hk]; rfl
  · unfold x; rw [b.at_mul false hk]; rfl
  · unfold x; rw [b.at_mul false hk]; rfl
  · unfold x; rw [b.at_mul false hk]; rfl
  · unfold x
    rw [b.at_mul false hk]
    change HEq (Mma.arith _ ℓ.arch) _
    rw [H.book.input.contract.arch]
    dsimp [Mma.arith, Part.op, qk]
    rw [show MmaKind.f16.k = 16 by decide]
    rfl
  · intro A ha
    unfold x at ha
    rw [b.at_mul false hk] at ha
    exact H.staged hv ht hk hr hp issue (a:=Q) rfl (.inl ⟨rfl,rfl⟩) (pos:=0) (v:=A) ha hrow
  · intro B hb
    unfold x at hb
    rw [b.at_mul false hk] at hb
    exact H.staged hv ht hk hr hp issue (a:=K) rfl (.inr ⟨rfl,rfl⟩) (pos:=1) (v:=B) hb hcol
  · apply U.carry (H.facts c) H.valid hrow hcol prev
    rintro rfl
    rw [b.at_mul false hk]
    rfl

#print axioms score_piece

end Lachesis.FA4.Out.History
