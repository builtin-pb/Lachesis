import Kernels.FA4SplitContext.SoftConfined
import Kernels.FA4SplitContext.SoftLapse
import Kernels.FA4SplitContext.Stall

/-! # A waiting lane rules out the next return

If all 128 returns of phase m were present, the partner warp's
acknowledgement would carry the lane's own named arrival m. That
arrival follows this very wake. -/
namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {t : S.Thread} {i m u : Nat} {v : Val}

theorem participated (A : Order H t.2.1.val u) (rules : (plan H t.2.1.val u).Rules H.X)
    (ht : t.1.val=1) (hw : t.2.2.val/128=u)
    (filled : (plan H t.2.1.val u).Filled none m) :
    ∃ i e v, sequence H t 2 [row t.2.1.val u (sub t)] i=m ∧
      Stage H t i 2 [row t.2.1.val u (sub t)] (bar v) e := by
  have seats : (sub t).val*32 < ((plan H t.2.1.val u).mode none m).slots := by
    rw [bell_slots]; omega
  obtain ⟨a,sent⟩ := filled _ seats
  obtain ⟨g,same,q,wait,_⟩ := A.sent sent
  obtain rfl : g=sub t := Fin.ext (by omega)
  have low : t.2.2.val%32 < ((plan H t.2.1.val u).mode (some (sub t)) m).slots := by
    change _ < 64
    omega
  have received := ((rules.good H.ok q).wait (w:=some (sub t)) (m:=m+1) wait).reached
  obtain ⟨e,posted,_⟩ := received m (by omega) _ low
  obtain ⟨s,i,v,lane,subS,seatS,num,stage⟩ := posted
  have same : s.2.2.val/32%4=t.2.2.val/32%4 := congrArg Fin.val subS
  have := A.half
  unfold seat at seatS
  have who : s=t := by
    rcases lane with ⟨hs,hx,hg⟩ | ⟨hs,hx,hg⟩ <;>
      exact Combine.same_thread (hs.trans ht.symm) hx
        (by split_ifs at seatS <;> omega)
  subst s
  exact ⟨i,e,v,num,stage⟩

theorem denied_return (C : Certified σ.H) (A : Order σ.H t.2.1.val u)
    (rules : (plan σ.H t.2.1.val u).Rules σ.H.X)
    (ht : t.1.val=1) (hw : t.2.2.val/128=u)
    (wait : σ.X.WaitsAt σ.D b)
    (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨bell t.2.1.val u, listen m v⟩))
    (num : sequence σ.H t 1 (bell t.2.1.val u) i = m) :
    ¬ (plan σ.H t.2.1.val u).Filled none m := by
  intro full
  have small : t.2.2.val < 256 := by have := A.half; omega
  obtain ⟨j,e,w,eq,bar⟩ := participated A rules ht hw full
  obtain ⟨B,owner⟩ := live_block σ.H (gate_live C ht small bar)
  obtain ⟨z,P,good⟩ := C.active ht small B owner
  have pos := (extent B σ.H.contract).1
  subst u
  obtain ⟨bound,pt⟩ := bar.at_position (indexed_bar _) good (gates ht small pos) eq
  have lt := wake_lt_gate (t:=t) (p:=p) (f:=f) bound
  have size' : m < size B+2 := by omega
  obtain ⟨le,r,hr,⟨_,v',rfl⟩,_⟩ := pt.prior lt (wake_get pos size')
  obtain ⟨q,Q⟩ := earlier_stage (k:=1) (fp:=bell t.2.1.val (stage t.2.2.val))
    (op:=listen m v') bar.event (.inl le) hr rfl
  have at_ := (wakes small pos).number size' (prior_step pt lt)
  have prior : i < j := by
    by_contra! before
    exact (Q.earlier rfl (lt_of_lt_of_le le before)).ne (at_.trans num.symm)
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have later := Prog.po_own ro ev (σ.hp.own_iff.mp bar.event) (.inl prior)
  exact wait.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property later)

end Lachesis.FA4SplitContext.Soft.Link
#print axioms Lachesis.FA4SplitContext.Soft.Link.denied_return
