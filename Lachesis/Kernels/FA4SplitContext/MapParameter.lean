import Kernels.FA4SplitContext.PrepareParams
import Kernels.FA4SplitContext.TileEntry
import Kernels.FA4SplitContext.MapEdits

/-! # The host argument really is a decoding of the initial V map

Decoding a map at the parameter address is not enough. The entire
128-byte number used by the ordinary loads must also decode to it. -/
namespace Lachesis.FA4SplitContext.Tile
open Front

set_option maxRecDepth 12000 in
private theorem params :
    (List.range forward.program.params.length).all (fun i =>
      let v := argVar forward.program i
      v.base == 2^18*(i+1) && v.size ≤ 2^18) = true := by decide +kernel

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  (H : History c S p f a)

include H in
theorem initial_map :
    f.ℓ.arg 11 < 2^1024 ∧ f.ℓ.mapOf (f.ℓ.arg 11) = some (c.view .v c.keys) := by
  have ha : f.ℓ.Admits f.d :=
    (H.accepts.2.1 f (by rw [H.launches]; simp)).2.1
  have hm := ha.maps (paramGeneric + 2^18*12, c.view .v c.keys) (by
    rw [H.contract.maps]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  obtain ⟨q,n,mem,lo,hi,read⟩ := hm.2.1
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_zip] at he
  have hq : f.d.params[j]? = some q := by
    rw [List.getElem?_eq_getElem (h := (by rw [List.length_zip] at hj; omega : j < f.d.params.length))]
    exact congrArg some (congrArg Prod.fst he)
  have arg : n = f.ℓ.arg j := by
    simp only [KLaunch.arg,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (h := (by rw [List.length_zip] at hj; omega : j < f.ℓ.args.length)),
      Option.getD_some]
    exact (congrArg Prod.snd he).symm
  have hq' := hq
  rw [kernel H] at hq'
  have eq := List.all_eq_true.mp params j
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hq').1)
  simp only [argVar,hq',Option.getD_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at eq
  dsimp only at lo hi read
  obtain rfl : j = 11 := by omega
  have size : q.size = 128 := by cases hq'; rfl
  have field := KLaunch.field_arg ha hq
  rw [size,Nat.field,pow_zero,Nat.div_one] at field
  have pow : (2:Nat)^1024 = 256^128 := by rw [show (256:Nat) = 2^8 by decide,← pow_mul]
  rw [arg, show paramGeneric + 2^18*12 - paramGeneric - q.base = 0 by omega,
    bits,Nat.mul_zero,pow_zero,Nat.div_one,pow,field] at read
  refine ⟨?_,read⟩
  rw [pow]
  exact field ▸ Nat.mod_lt _ (by decide)

#print axioms initial_map
end Lachesis.FA4SplitContext.Tile
