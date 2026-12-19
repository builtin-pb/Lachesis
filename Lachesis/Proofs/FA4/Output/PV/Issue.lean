import Proofs.FA4.Output.Issue

/-! # Argument values of PV on the winning lane

A PV for key block z is issued in iteration z+1. This both puts V one
slot after K and makes the first PV carry depend on the frame's first bit.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.Flow Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j n : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}

theorem pv_step (H : History d f G) (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul true j) :
    let e := (ℓ.prog d).env t
    ∃ v v' u x y z h cs, e.mmaOf v .f16 u 0 x (some (8*j)) y z [] none h =
        some (Matrix.product (keys ℓ) (b.mul true j)) ∧
      Instr.step e v (.mma .f16 u 0 x (some (8*j)) y z [] none h) cs = some (r,v') := by
  obtain ⟨s,l,pc,call,base,v,v',hs,hi,_,hm,hp',_,hf,he,hv,-⟩ :=
    (H.book.check Cut.Labels.matrix).step hr
  have eq := hp'.symm.trans hp
  obtain rfl := (observed hi hm).prod ((multiply_iff hs).mpr (eq.symm ▸ ht.mul b true hj))
  let a : Part := ⟨true,b.g,j⟩
  have hc : Part.ofPC pc = a := by
    rw [show pc = a.pc (keys ℓ) b.z from congrArg Point.pc eq]
    exact Part.ofPC_pc b.hg hj _ _
  have hper : Cut.period t.2 = 6 := by have := ht.warp; unfold Cut.period; split_ifs <;> omega
  have h₁ : s.o = b.tile+1 := congrArg Point.outer eq
  have h₂ : s.j = b.z+1 := congrArg Point.inner eq
  have slot : (2 * ((b.tile*keys ℓ + (b.z+1))%6)+5)%3 = a.slot (keys ℓ) b.tile b.z := by
    simp only [Part.slot,a,Bool.toNat_true]
    omega
  have first : (!(b.z+1 == 1)) = (b.z != 0) := by rw [Bool.eq_iff_iff]; simp
  simp only [Option.map_some,productCall,hc,show a.isPV = true from rfl,
    ↓reduceIte,Call.eval,List.map_cons,List.map_nil,Term.eval,Cut.Slice.frame,hper,h₁,h₂,
    Nat.add_sub_cancel,slot,ht.warp,beq_self_eq_true,Bool.true_and,first] at he
  obtain ⟨u,x,y,z,h,cs,hx,hstep⟩ := Seen.mma he hf hv
  refine ⟨v,v',u,x,y,z,h,cs,?_,hstep⟩
  have hd : (256+128*b.g+0) % 2^32 = 256+128*b.g := Nat.mod_eq_of_lt (by have := b.hg; omega)
  have ha : (64+128*b.g+8*j) % 2^32 = 64+128*b.g+8*j :=
    Nat.mod_eq_of_lt (by have := b.hg; omega)
  have hid : IDesc.of 136380432 = some (Matrix.shape true) := rfl
  have bit (u : Bool) : (u.toNat != 0) = u := by cases u <;> rfl
  rw [b.at_mul true hj,hx]
  simp only [Env.mmaOf,tmemAt_zero_row,TState.val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    List.mapM_nil,Part.op,a,↓reduceIte,pv,hid,bit,ha,hd]
  rfl

#print axioms pv_step

end Lachesis.FA4.Out.History
