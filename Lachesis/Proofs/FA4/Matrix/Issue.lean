import Proofs.Kit.Matrix.Port
import Proofs.FA4.Matrix.Inspect

/-! # Decoding the checked arguments of a multiply -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front Lachesis.Flow
open Cut (Slice)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s : Slice} {pc : Nat} {w : Bool}
  {v : State} {ρ : Valuation} {e : Env Nat Loc} {i : Instr Nat} {ds : List Nat}

private theorem bit (b : Bool) : (b.toNat != 0) = b := by cases b <;> rfl

private theorem product_inst (ht : multiplyAt ℓ t w (s.pos pc))
    (hm : Matches e v i ((productCall (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) pc).eval ρ) ds) :
    ∃ u a aT b q en, i = .mma .f16 u 0 a aT b q [] none en ∧
      e.mmaOf v .f16 u 0 a aT b q [] none en = some (product (keys ℓ) (s.pos pc)) := by
  obtain ⟨_,ht,_,_,hg,hj,_,hp⟩ := ht
  dsimp only [Slice.pos] at hg hj
  have hper : Cut.period t.2 = 6 := by unfold Cut.period; split_ifs <;> omega
  have h := hm.matrix
  cases hv : (Part.ofPC pc).isPV <;>
    simp only [productCall,hv,Bool.false_eq_true,↓reduceIte,Call.eval,List.map_cons,List.map_nil,
      Term.eval,mapM_head,Slice.frame,hper,ht,beq_self_eq_true,Bool.true_and] at h <;>
    obtain ⟨u,a,b,q,en,rfl,hu,ha,hb,hq,hen,_⟩ := h
  · refine ⟨u,a,none,b,q,en,rfl,?_⟩
    have hl : 2 * (((s.o-1)*keys ℓ + s.j)%6)%3 = 2 * ((s.o-1)*keys ℓ + s.j)%3 := by omega
    have hd : (128 * (Part.ofPC pc).half) % 2^32 = 128 * (Part.ofPC pc).half :=
      Nat.mod_eq_of_lt (by omega)
    have hi : IDesc.of 136314896 = some (shape false) := by rfl
    simp only [Env.mmaOf,tmemAt_zero_row,hu,ha,hb,hq,hen,List.mapM_nil,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,product,Slice.pos,key,Part.op,Part.slot,hv,Bool.false_eq_true,↓reduceIte,
      Bool.toNat_false,Nat.sub_zero,qk,hi,hd,bit,hl,Nat.add_zero]
    rfl
  · refine ⟨u,a,some (8*(Part.ofPC pc).j),b,q,en,rfl,?_⟩
    have hz : 0 < s.j := by
      have h := congrArg Point.inner hp
      simp only [Slice.pos,Part.site,key,hv,Bool.toNat_true] at h
      omega
    have hl : (2 * (((s.o-1)*keys ℓ + s.j)%6)+5)%3 =
        (2 * ((s.o-1)*keys ℓ + (s.j-1)) + 1)%3 := by omega
    have hf : (!(s.j == 1)) = (s.j-1 != 0) := by rw [Bool.eq_iff_iff]; simp; omega
    have hd : (256 + 128 * (Part.ofPC pc).half + 0) % 2^32 = 256 + 128 * (Part.ofPC pc).half :=
      Nat.mod_eq_of_lt (by omega)
    have hA : (64+128*(Part.ofPC pc).half+8*(Part.ofPC pc).j) % 2^32 =
        64+128*(Part.ofPC pc).half+8*(Part.ofPC pc).j := Nat.mod_eq_of_lt (by omega)
    have hi : IDesc.of 136380432 = some (shape true) := by rfl
    simp only [Env.mmaOf,tmemAt_zero_row,hu,ha,hb,hq,hen,List.mapM_nil,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,product,Slice.pos,key,Part.op,Part.slot,hv,↓reduceIte,Bool.toNat_true,pv,
      hi,hd,hA,bit,hl,hf]
    rfl

theorem product_step (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (ht : multiplyAt ℓ t w (s.pos pc)) (hf : v.fault = false)
    (hs : Seen ((ℓ.prog d).env t) v
      (some ((productCall (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) pc).eval ρ))) :
    Yields ((ℓ.prog d).env t) v (Records ℓ t w (s.pos pc)) := by
  apply Seen.yields hf hs
  intro i ds hm
  obtain ⟨u,a,aT,b,q,en,rfl,hx⟩ := product_inst ht hm
  change (ℓ.env d t.1 t.2).mmaOf v _ _ _ _ _ _ _ _ _ _ = _ at hx
  refine ⟨ht.2.2.2.some hd hc hx,?_⟩
  rintro _ _ ⟨cs,he⟩ _
  exact .inl ⟨ht,(ht.2.2.2.record hd hc hx he).2⟩

end Lachesis.FA4.Matrix
