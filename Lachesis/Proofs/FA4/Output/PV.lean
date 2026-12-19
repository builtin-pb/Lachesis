import Proofs.FA4.Output.Invariant
import Proofs.FA4.Output.Reduce
import Proofs.FA4.Output.Packed
import Proofs.FA4.Output.PV.Pack
import Proofs.FA4.Output.PV.Right
import Proofs.FA4.Output.PV.Issue

/-!
# A row of the executed PV

The two operands read the same key coordinate down the reduction.
Induct on its length, using the earlier cell only for C. The conclusion
is conditional on the measured dot having a result, so no finiteness
assumption on an intermediate O word enters the execution argument.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Float (f16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row}

theorem Invariant.pv (h : Invariant b f G x s) (H : History d f G) (hv : TileShape ℓ d)
    {col : Nat} (hc : col < 128) :
    ∃ p : Nat → Nat, (∀ k < 128, ∃ y,
      Softmax.convert.gives [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧
      p k = y / 2^(16*(k%2)) % 2^16) ∧
    ∀ w, Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] []) p
      (fun k => word16 ℓ d 7 [col,128*(keys ℓ-1-b.z)+k,
        head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]) (s.O col) 8 = some w →
      AccWord f G b true 7 (t.2.val%128) col w := by
  obtain ⟨_,_,v,hv'⟩ := h.softmax
  have supply : (Matrix.timeline f G c).Packed c G b t Softmax.convert s.P32 :=
    fun _ hk => hv'.pack v H h.lane hk
  obtain ⟨p,hp,readP⟩ := supply.left (H.facts c) H.valid
  refine ⟨p,hp,?_⟩
  let row := t.2.val%128
  let V := fun k => word16 ℓ d 7 [col,128*(keys ℓ-1-b.z)+k,
    head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]
  let W := fun j => AccWord f G b true j row col
  have hr : row < 128 := Nat.mod_lt _ (by decide)
  obtain ⟨u,ht⟩ := H.matrix.engine h.lane.cta
  suffices ∀ j < 8, ∀ v, Prefix W (s.O col) j v → Piece f16 p V row col j v (W j) from
    fun _ hw => Out.reduce (j:=8) hr hc this le_rfl hw
  intro j hj v prev
  have hm := ht.mul b true hj
  obtain ⟨n,hn,hpos⟩ := H.reached (H.matrix.matrix.required (.inl hm))
  have rec₀ := List.getElem?_eq_getElem hn
  let m := Matrix.product (keys ℓ) (b.mul true j)
  have U := H.recorded ht hj rec₀ hpos
  obtain ⟨q,q',d₀,a₀,b₀,id₀,en,cs,hx,hs⟩ := H.pv_step ht hj rec₀ hpos
  refine ⟨(ℓ.prog d).env u,_,m,u.1,U.record,?_,?_,?_,?_,?_,?_,
    ⟨q,q',d₀,a₀,b₀,some (8*j),id₀,en,cs,hx,hs⟩,?_,?_,?_,
    fun _ hd _ he => U.emits (H.facts c) hd hr hc he⟩
  · change (ℓ.env d u.1 u.2).pair = none
    simp [KLaunch.env,Front.threadEnv,(single_of H.book.input.decode).2]
  · unfold m; rw [b.at_mul true hj]; rfl
  · unfold m; rw [b.at_mul true hj]; rfl
  · unfold m; rw [b.at_mul true hj]; rfl
  · unfold m; rw [b.at_mul true hj]; rfl
  · unfold m
    rw [b.at_mul true hj]
    change HEq (Mma.arith _ ℓ.arch) _
    rw [H.book.input.contract.arch]
    dsimp [Mma.arith, Part.op, Matrix.pv]
    rw [show MmaKind.f16.k = 16 by decide]
    rfl
  · intro A ha
    have ht : m.aTmem := by unfold m; rw [b.at_mul true hj]; rfl
    rw [ite_eq_left ht] at ha
    exact readP U (by rw [b.at_mul true hj]; rfl) ht ha
  · exact fun _ hb => H.value_input hv ht hj rec₀ hpos U.own hb hc
  · apply U.carry (H.facts c) H.valid hr hc prev
    exact h.accumulator.first U (by rw [b.at_mul true hj]; rfl) hc

#print axioms Invariant.pv

end Lachesis.FA4.Out
