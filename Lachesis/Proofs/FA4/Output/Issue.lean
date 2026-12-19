import Proofs.FA4.Output.Accumulator
import Proofs.Kit.Value.Access
import Proofs.Kit.Value.Multiply

/-! # Recovering the chosen QK arithmetic from a checked path

The safety trace keeps the footprints of a product. The book also keeps
the operands of the matrix port at that point, and the step that produced
the record. Recover those two facts on the same path.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.Flow Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j n : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}
  (H : History d f G)

include H

theorem qk_step (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul false j) :
    let e := (ℓ.prog d).env t
    ∃ v v' u x y z h cs, e.mmaOf v .f16 u 0 x none y z [] none h =
        some (Matrix.product (keys ℓ) (b.mul false j)) ∧
      Instr.step e v (.mma .f16 u 0 x none y z [] none h) cs = some (r,v') := by
  obtain ⟨s,l,pc,call,base,v,v',hs,hi,_,hm,hp',_,hf,he,hv,-⟩ :=
    (H.book.check Cut.Labels.matrix).step hr
  have eq := hp'.symm.trans hp
  obtain rfl := (observed hi hm).prod ((multiply_iff hs).mpr (eq.symm ▸ ht.mul b false hj))
  let a : Part := ⟨false,b.g,j⟩
  have hc : Part.ofPC pc = a := by
    rw [show pc = a.pc (keys ℓ) b.z from congrArg Point.pc eq]
    exact Part.ofPC_pc b.hg hj _ _
  have hper : Cut.period t.2 = 6 := by have := ht.warp; unfold Cut.period; split_ifs <;> omega
  have h₁ : s.o = b.tile+1 := congrArg Point.outer eq
  have h₂ : s.j = b.z := congrArg Point.inner eq
  have slot : 2 * ((b.tile*keys ℓ + b.z)%6)%3 = a.slot (keys ℓ) b.tile b.z := by
    simp only [Part.slot,a,Bool.toNat_false,Nat.add_zero]
    omega
  simp only [Option.map_some,productCall,hc,show a.isPV = false from rfl,Bool.false_eq_true,
    ↓reduceIte,Call.eval,List.map_cons,List.map_nil,Term.eval,Cut.Slice.frame,hper,h₁,h₂,
    Nat.add_sub_cancel,slot] at he
  obtain ⟨u,x,y,z,h,cs,hx,hstep⟩ := Seen.mma he hf hv
  refine ⟨v,v',u,x,y,z,h,cs,?_,hstep⟩
  have hd : 128*b.g % 2^32 = 128*b.g := Nat.mod_eq_of_lt (by have := b.hg; omega)
  have hid : IDesc.of 136314896 = some (Matrix.shape false) := rfl
  have bit (u : Bool) : (u.toNat != 0) = u := by cases u <;> rfl
  rw [b.at_mul false hj,hx]
  simp only [Env.mmaOf,tmemAt_zero_row,TState.val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    List.mapM_nil,Part.op,a,Bool.false_eq_true,↓reduceIte,qk,hid,bit,Nat.add_zero,hd]
  rfl

#print axioms qk_step

end Lachesis.FA4.Out.History
