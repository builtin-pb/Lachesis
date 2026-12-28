import Kernels.FA4Backward.Main.ComputeValueExchange
import Kernels.FA4Backward.Main.LoadReadRows

/-! # The transposed dS input of one dQ instruction

The two passes consume the lower and upper 128 keys in order.
Within a pass the sixteen neighboring key rows become the sixteen
terms of a dot product. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Exec
open FA4Causal (spot sm)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {u : S.Thread} {H : History S} {o e : H.E}
  {v : Val} {T : Table} {acc : Bool} {turn a q i r : Nat}

/-- Convert any row packet to the term-wise premise of
`PairedLayout.outs`. This applies to the TMA operands as well. -/
theorem packet_parts {f : Nat → Nat}
    (entry : ∃ x, v.part 256 r = some x ∧ ∀ z < 16, bits x (16*z) 16 = f z) :
    ∀ z < 16, v.part 16 (16*r+z) = some (f z) := by
  obtain ⟨x,num,word⟩ := entry
  cases v <;> try contradiction
  cases Option.some.inj num
  intro z hz
  rw [← word z hz]
  simp only [Val.part,bits]
  rw [bits_mod _ 256 (16*z) 16 (by omega),Nat.div_div_eq_div_mul,← pow_add,
    show 256*r+16*z = 16*(16*r+z) by omega]

theorem transpose_packet (h : Active D u) (hi : i < 8)
    (read : H.X.ev e = .unit o ⟨(Product.dq u q i acc).rows a,.read .weak (.feed .src) v⟩)
    (src : Spilled H e (block u+a) (181248+16384*q) (fun n => n/16 = i)
      (derivative T D u turn a q))
    (hr : r < 64) :
    ∃ x, v.part 256 r = some x ∧ ∀ z < 16, bits x (16*z) 16 =
      derivative T D u turn a q (16*i+z) r := by
  let f := fun j z => derivative T D u turn a q (16*i+z) j
  refine Load.packet (f:=f) read Load.shared_length ?_ ?_ hr
  · intro j hj z hz b hb
    let l : Place := (some 1,sm (block u+a) (181248+16384*q+spot (16*i+z) j b))
    obtain ⟨w,k,edge,atW,val⟩ := (src (16*i+z) (by omega) (by omega) j hj).2 b hb
    have here : ((Product.dq u q i acc).rows a)[2*(16*j+z)+b]? = some l := by
      change (sharedFp u a 64 (fun r z y => 181248+spot (128*q+16*i+z) r y))[2*(16*j+z)+b]? = some l
      rw [sharedFp_get hj hz hb,h.launch,Nat.add_assoc (128*q),spot_group hj hb,
        ← Nat.add_assoc 181248]
    refine ⟨w,l,k,edge,?_,atW,?_,val⟩
    · rw [fp_unit read]
      change (((Product.dq u q i acc).rows a).map _)[2*(16*j+z)+b]? = _
      rw [List.getElem?_map,here,Option.map_some]
      exact congrArg some (Launches.byte_own (by simp [FA4Causal.sm_eq]))
    rw [H.graph.space]
    simp [l,Launches.prog,D.ls,FA4Causal.sm_eq,Vars.spaceOf,Space.bits]
  intro j hj z hz
  exact (src (16*i+z) (by omega) (by omega) j hj).1

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.transpose_packet
#print axioms Lachesis.Backward.Main.Compute.packet_parts
