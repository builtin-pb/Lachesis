import Kernels.MoeDispatch.Combine.Row
import Kernels.MoeDispatch.Combine.Destinations
import Kernels.MoeDispatch.Stage.Read

/-! # Reading the contributing rows and writing the rounded result -/

namespace Lachesis.Dispatch.Combine
open Front Exec Exchange
open Lachesis.Float (bf16 f32)

variable {S : Launches} {C : Calls} {H : History S C} {route : Router} {F : Flags H}
    {j : Nat} {count : Nat → Nat → Nat} {slot : Nat → Nat → Nat → Nat}
    (R : Replay H route) (ready : H.Ready) (done : Exited H) (heard : AfterBar F)
    (W : RowWrites F) (U : Fences F) (K : Exchange.Clock H) (E : Expert.Private H)
    (plansE : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (hj : j < C.count)
    (counts : ∀ q < 8, CountReads H j q (fun r => count r q))
    (into : ∀ r < 8, ∀ q < 8, ∀ i < C.rows j r, visits C j r i q → slot r q i < count r q)
    (mapped : ∀ r < 8, ∀ i < C.rows j r, (route j r i).Matches C j r i slot)

include R ready done heard W U K E plansE plansT hj counts into mapped in
theorem Replay.returned :
    ∀ r < 8, ∀ q < 8, ∀ i < C.rows j r, visits C j r i q → ∀ b < rowBytes,
    let off := returnRow C j r (slot r q i) + b
    let addr := At.contributions C.capacity + off
    ∃ e u, ¬H.X.IsInit e ∧ H.X.launchAt e = launch j (if C.direct j q then 3 else 4) q ∧
      puts H.X e q addr (C.data (localMem j q 4) off).val ∧ H.X.ctaOf u = (launch j 5 r,i) ∧
      H.X.rf e (byte q addr) u ∧ H.X.Cause e u := by
  intro r hr q hq i hi visit b hb
  unfold rowBytes at hb
  have ha : b/16 < 896 := by omega
  have hw : b/4%4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨v,p⟩ := R.computed ready done heard hj hr hi ha
  obtain ⟨k,hk,peer,ticket⟩ := (mapped r hr i hi).includes visit
  obtain ⟨t,e,l,idx,cta,ev,arr⟩ := p.read k hk _ hw
  rw [row,peer,ticket] at ev
  rw [peer] at arr
  obtain ⟨w,ni,at_,put,rf,cause⟩ := W.returned U K E plansE plansT (counts q hq) hj hq hr
    (into r hr q hq i hi visit) ha hw idx ev arr (b%4) (Nat.mod_lt _ (by decide))
  have eq : returnRow C j r (slot r q i) + 16*(b/16) + (b/4%4)*4 + b%4 =
      returnRow C j r (slot r q i) + b := by omega
  rw [eq] at put rf
  exact ⟨w,e,ni,at_,put,cta,rf,cause⟩

private theorem half (x p : Nat) :
    bits x (8*p) 16 = bits x (8*p) 8 + 256*bits x (8*(p+1)) 8 := by
  unfold bits
  rw [half_bytes,Nat.pow_mul,Nat.pow_mul]
  rfl

include R W U K E plansE plansT hj counts into mapped in
private theorem input_column {r i a w : Nat} {v : Vector} (hr : r < 8) (hi : i < C.rows j r)
    (ha : a < 896) (hw : w < 4) (p : Computed F (route j r i).compact j r i a v)
    (d : Nat) (hd : d+1 < 4) :
    column (route j r i).compact.count
        (matrix (route j r i).compact.count v.input) w (8*d) =
      ((List.range 8).filterMap (owner C j r i)).eraseDups.map fun q =>
        let off := returnRow C j r (slot r q i) + (16*a+w*4+d)
        let data := C.data (localMem j q 4)
        (data off).val + 256 * (data (off+1)).val := by
  have m := mapped r hr i hi
  rw [column,←m.compacted,List.map_map]
  apply List.map_congr_left
  intro k h
  have hk := List.mem_range.mp h
  have hq := ((Routes.compact_valid
    (R.answers.valid _ hj _ hr i)).bounds k hk).1
  obtain ⟨visit,ticket⟩ := m.visit hk
  obtain ⟨t,e,l,idx,_,ev,arr⟩ := p.read k hk w hw
  rw [row,ticket] at ev
  obtain ⟨y,num,lim,parts⟩ := W.parts U K E plansE plansT (counts _ hq) hj hq hr
    (into r hr _ hq i hi visit) ha hw idx ev arr
  rw [matrix,ite_eq_left hk,reply,num,Val.loaded,Nat.mod_eq_of_lt lim]
  rw [half,parts d (by omega),parts (d+1) hd]
  simp only [Function.comp_apply,Nat.add_assoc]

include R ready done heard W U K E plansE plansT hj counts into mapped in
theorem Replay.combined (scope : H.OutputOnly) :
    ∀ r < 8, ∀ i < C.rows j r,
    let ranks := ((List.range 8).filterMap (owner C j r i)).eraseDups
    let inputs := fun b => ranks.map fun q =>
      let off := returnRow C j r (slot r q i) + b
      let data := C.data (localMem j q 4)
      (data off).val + 256 * (data (off+1)).val
    ∀ w < rowBytes / 4, ∃ lo hi v,
      combineSum (inputs (4*w)) lo ∧ combineSum (inputs (4*w+2)) hi ∧
      (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives [hi,lo] v ∧
      ∀ b < 4, let off := i * rowBytes + 4*w + b
               let m := localMem j r 6
               ∃ e, ¬H.X.IsInit e ∧ H.X.ctaOf e = (launch j 5 r,i) ∧
                 puts H.X e m off (bits v (8*b) 8) ∧
                 ∀ f, ¬H.X.IsInit f → H.X.Writes f → H.X.In f (byte m off) → f = e := by
  intro r hr i hi ranks inputs w hw
  unfold rowBytes at hw
  have ha : w/4 < 896 := by omega
  have hb : w%4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨v,p⟩ := R.computed ready done heard hj hr hi ha
  obtain ⟨lo,high,ls,hs,pack⟩ := p.sums _ hb
  have col := input_column R W U K E plansE plansT hj counts into mapped hr hi ha hb p
  have low := col 0 (by decide)
  have top := col 2 (by decide)
  have eq : 16*(w/4)+(w%4)*4 = 4*w := by omega
  rw [eq] at low top
  refine ⟨lo,high,v.out (w%4),?_,?_,pack,?_⟩
  · rwa [← show column _ _ _ 0 = inputs (4*w) from low]
  · rwa [← show column _ _ _ 16 = inputs (4*w+2) from top]
  intro b hb'
  obtain ⟨e,ni,cta,put⟩ := p.write _ hb b hb'
  rw [show i*rowBytes+16*(w/4)+(w%4)*4+b = i*rowBytes+4*w+b by omega] at put
  refine ⟨e,ni,cta,put,?_⟩
  intro f nf wr mem
  obtain ⟨we,_,get,_⟩ := put
  exact R.output_once ready scope hj hr nf (.inr wr) mem ni (.inr we) (List.mem_of_getElem? get)

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.returned
#print axioms Lachesis.Dispatch.Combine.Replay.combined
