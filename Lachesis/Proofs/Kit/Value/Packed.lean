import Proofs.Kit.Step

/-!
# Projecting packed arithmetic

PTX computes each element separately. If any element is an unspecified
NaN then `AluOp.unspec` checks every element of the supplied word.
Otherwise `AluOp.apply` packs the determined results. Either way the
slice is a value of the same scalar operation, with the same modifiers.
-/

namespace Lachesis

theorem bits_cat {k i a b : Nat} (hi : i < 2) (ha : a < 2^k) (hb : b < 2^k) :
    bits (cat k b a) (k*i) k = if i = 0 then a else b := by
  rw [bits,cat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mul_one,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt ha,zero_add,
      Nat.mod_eq_of_lt hb]
    rfl

namespace Float

theorem packed_lane {o : Arith} {m : Mode} {xs : List Nat} {k i w : Nat} {ftz sat : Bool}
    (hg : (AluOp.flt o f32 k m ftz sat).gives xs w) (hi : i < k) :
    (AluOp.flt o f32 1 m ftz sat).gives (xs.map (fun v => bits v (32*i) 32)) (bits w (32*i) 32) := by
  let out := fun j =>
    let x := o.eval m (xs.map fun v => f32.ex ftz (v / 2 ^ (32*j)))
    f32.round m ftz false (if sat then x.sat else x)
  let es := (List.range k).map out
  have he : es[i]? = some (out i) := by simp [es,hi]
  have hb : (AluOp.flt o f32 k m ftz sat).lanes xs = some (f32,es) := by
    simp only [AluOp.lanes,show f32.bits = 32 from rfl,Nat.mul_comm _ 32]; rfl
  have hs : (AluOp.flt o f32 1 m ftz sat).lanes (xs.map (fun v => bits v (32*i) 32)) =
      some (f32,[out i]) := by
    simp [show f32.bits = 32 from rfl,bits,Function.comp_def,out,f32_ex_mod,-Nat.reducePow]
  simp only [AluOp.gives,AluOp.unspec,AluOp.apply,hb,show f32.bits = 32 from rfl] at hg
  simp only [AluOp.gives,AluOp.unspec,AluOp.apply,hs,show f32.bits = 32 from rfl]
  by_cases ha : es.all (·.isSome) = true
  · rw [ite_eq_left ha] at hg
    have hi' := List.all_eq_true.mp ha (out i) (List.mem_of_getElem? he)
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp hi'
    let ws := es.map (·.getD (f32.canon * 2 ^ f32.low))
    have hws : ∀ v ∈ ws, v < 2^32 := by
      intro v hv
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he'
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ha (out j) he')
      rw [hr]
      exact f32_round_lt hr
    have hw := bits_pack ws hws i n (by simp [ws,he,hn])
    simp only [ws,List.foldr_map] at hw
    replace hg := beq_iff_eq.mp hg
    simpa [hn,hg] using hw
  · rw [ite_eq_right ha] at hg
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hg
    have hv := hg.2 (out i,i) (List.mem_zipIdx_iff_getElem?.mpr he)
    have hl : bits w (32*i) 32 < 2^32 := Nat.mod_lt _ (by decide : 0 < 2^32)
    cases hn : out i <;>
      simp [hn,Nat.mul_comm i 32] at hv ⊢
    · simpa [bits,Nat.mod_mod] using And.intro hl hv
    exact hv

#print axioms packed_lane

end Float

end Lachesis
