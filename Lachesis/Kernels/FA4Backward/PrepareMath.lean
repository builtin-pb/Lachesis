import Kernels.FA4Backward.Accounting

/-! # From the preprocess register values to a prepared row

Keep each lane's own rounded result at every shuffle. The last two rows
reverse the order of the addends. Commutativity of the permitted results
does not say that two lanes choose identical NaN payloads. -/

namespace Lachesis.Backward.Prepared
open Front
open FA4Causal (G negInf)
open Lachesis.Float (Ex Fmt f32)
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 1024
set_option maxHeartbeats 800000

private theorem exact_comm (a b : Ex) : a.add .rn b = b.add .rn a := by
  cases a <;> cases b <;> try rfl
  · rename_i s t; cases s <;> cases t <;> rfl
  · rename_i s n d q t r f p
    cases s <;> cases t <;> simp [Ex.add,min_comm,Int.add_comm,Nat.mul_comm]

theorem add_comm {x y z : Nat} (h : G .add [x,y] z) : G .add [y,x] z := by
  let o := AluOp.flt .add f32 1 .rn false false
  have he : o.lanes [y,x] = o.lanes [x,y] := by
    simp only [o,AluOp.lanes,List.map_cons,List.map_nil,Float.Arith.eval]
    congr 2
    apply List.map_congr_left
    intro i _
    rw [exact_comm]
  unfold o at he
  simpa only [G,AluOp.gives,AluOp.unspec,AluOp.apply,he] using h

private theorem negInf_of_ex {x : Nat} (hx : x < 2^32)
    (h : f32.ex false x = .inf true) : x = negInf := by
  let v := f32.model x
  have hv : v.toNatBits = x := by
    change x / 2 ^ 0 % 2^32 = x
    simpa only [pow_zero,Nat.div_one] using Nat.mod_eq_of_lt hx
  have hfields : v.signBit = true ∧ v.isInfinite = true := by
    unfold v
    cases hn : (f32.model x).isNaN <;> cases hi : (f32.model x).isInfinite <;>
      cases hs : (f32.model x).signBit <;> simp [Fmt.ex,Fmt.decode,hn,hi,hs] at h ⊢
  obtain ⟨hs,hi⟩ := hfields
  change (v.expField == 255 && v.fracField == 0) = true at hi
  simp only [Bool.and_eq_true,beq_iff_eq] at hi
  have he := congrArg Model.toNatBits (Model.ofFields_signBit_expField_fracField v)
  rw [hs,hi.1,hi.2,hv] at he
  exact he.symm

/-- PCs 567–569. The unordered comparison is true on every NaN.
Only the single word for −∞ selects positive zero. -/
theorem log_of_trace {x u p w : Nat} (hx : x < 2^32)
    (hmul : G .mul [x,0x3fb8aa3b] u)
    (hcmp : (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).gives [x,negInf] p = true)
    (hsel : AluOp.selp.gives [u,0,p] w = true) :
    if x = negInf then w = 0 else G .mul [x,0x3fb8aa3b] w := by
  have hp : p = if (Float.Rel.mk true false true true).holds
      ((f32.ex false x).cmp (.inf true)) then 1 else 0 := beq_iff_eq.mp hcmp
  have hw : w = if p = 0 then 0 else u := beq_iff_eq.mp hsel
  split
  · subst x
    have hp0 : p = 0 := hp
    rw [hw,hp0,ite_eq_left rfl]
  next hne =>
    have hp1 : p = 1 := by
      rw [hp]
      cases he : f32.ex false x with
      | inf s =>
        cases s
        · rfl
        · exact (hne (negInf_of_ex hx he)).elim
      | _ => rfl
    rw [hw,hp1]
    exact hmul

private theorem fits (b : Nat → Nat) (hb : ∀ j, b j < 256) (n : Nat) :
    ((List.range n).map fun i => b i * 256 ^ i).sum < 256 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, pow_succ, Nat.mul_comm (b n)]
    have h := Nat.mul_le_mul_left (256^n) (hb n)
    rw [Nat.mul_succ] at h
    omega

private theorem default_lt {u : Nat} (x : Option Nat) (hu : 0 < u)
    (h : ∀ b, x = some b → b < u) : x.getD 0 < u := by
  cases x with
  | none => exact hu
  | some b => exact h b rfl

theorem word_lt (a : KLaunch) (p : Nat) : a.word p < 2^32 := by
  unfold KLaunch.word
  rw [show (2:Nat)^32 = 256^4 by decide]
  apply default_lt _ (by decide)
  intro w hw
  obtain ⟨A,_,rfl⟩ := Option.map_eq_some_iff.mp hw
  refine fits (fun i => ((A.init (p - A.base + i)).map Fin.val).getD 0) ?_ 4
  intro j
  apply default_lt _ (by decide)
  intro b hb
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  exact v.isLt

/-- One row of the decoded preprocess. `lane z t` is the accumulator after
`t` mixed FMAs in lane `z`, `stage s z` the word after `s` shuffles and adds.
The output lane is zero within its group of sixteen. -/
theorem of_trace {c : Call} {a : KLaunch} {T : Table} {b h i live u p : Nat}
    (lane stage : Nat → Nat → Nat)
    (hzero : ∀ z < 16, AluOp.mov.gives [0] (lane z 0) = true)
    (hfma : ∀ z < 16, ∀ t < 8, ∃ o g,
      Widen (input c a .o b h i (8*z+t)) o ∧ Widen (input c a .g b h i (8*z+t)) g ∧
      G .fma [o,g,lane z t] (lane z (t+1)))
    (hstart : ∀ z < 16, stage 0 z = lane z 8)
    (hadd : ∀ s < 4, ∀ z < 16,
      G .add (if i%32/4 < 6 then [stage s (z ^^^ 2^s),stage s z]
             else [stage s z,stage s (z ^^^ 2^s)]) (stage (s+1) z))
    (hlive : live ≠ 0)
    (hdot : AluOp.selp.gives [stage 4 0,0,live] (T.dot b h i) = true)
    (hmul : G .mul [savedLog c a b h i,0x3fb8aa3b] u)
    (hcmp : (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).gives
      [savedLog c a b h i,negInf] p = true)
    (hsel : AluOp.selp.gives [u,0,p] (T.log₂ b h i) = true) : Prepared c a T b h i := by
  refine ⟨log_of_trace (word_lt a _) hmul hcmp hsel,lane,stage,?_,?_,?_⟩
  · intro z hz
    exact ⟨beq_iff_eq.mp (show (lane z 0 == 0) = true from hzero z hz),hstart z hz,hfma z hz⟩
  · intro s hs z hz
    have op := hadd s hs z hz
    split at op
    · exact op
    · exact add_comm op
  · have hw : T.dot b h i = if live = 0 then 0 else stage 4 0 := beq_iff_eq.mp hdot
    rw [hw,ite_eq_right hlive]

end Lachesis.Backward.Prepared

#print axioms Lachesis.Backward.Prepared.of_trace
