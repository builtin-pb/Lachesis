import Kernels.FA4Backward.Main.ForwardGate
import Kernels.FA4Backward.Main.ForwardEnd

/-! # The second appearance of barrier 5

At the penultimate instruction in both consumer roles an arrive
discharges their obligation. Issuer lanes synchronize after returning
the permits. Only the issuer lanes wait for the whole CTA. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Warp Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j pc : Nat} {w : Bool} {a : Act}

def atClose (D : Setup S) (t : S.Thread) :=
  if warp t = 12 then atStop D t + 1 else (actions D t).length - 2

private theorem touches (h : Active D t) :
    ¬ Handle.Outside t (.barrier t pc 5 416 w) := by
  let u : Told := ⟨fun _ => .num 0,fun _ _ => .num 0,fun _ => none⟩
  let r := sync t 0 pc 5 false u (counted t 5 416 w u) (ArgOk 5 u.ins)
  have sh : shape t (.barrier t pc 5 416 w) 0 r :=
    ⟨⟨u,rfl⟩,checks (simple_counted u) (fun _ => rfl)⟩
  have pass : r.fails = false := (sync_pass (simple_counted u)).mpr rfl
  exact fun no => Handle.bar_not_avoid h sh pass (no 0 _ sh)

private theorem consumer (h : Active D t) (lt : warp t < 12) :
    ∃ pc m n, actions D t = ((prologue D t ++ [firstAction t]) ++
      (.barrier t pc 5 416 true :: m)) ++ [.barrier t n 5 416 false,fixed exitRecord] ∧
      ∀ a ∈ m, Handle.Outside t a := by
  by_cases low : warp t < 4
  · refine ⟨2880,Reduce.middle D t,3161,?_,Reduce.outside h⟩
    rw [actions,role,ite_eq_left low,Reduce.program_eq]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨1614,Compute.between D t,2876,?_,Compute.outside h⟩
  rw [actions,role,ite_eq_right low,ite_eq_left lt,Compute.program_eq]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem issuer (D : Setup S) (hw : warp t = 12) :
    actions D t = (((prologue D t ++ [firstAction t]) ++ Issuer.start t) ++
      Issuer.leg D t) ++ (Issuer.close t ++ [fixed exitRecord]) := by
  rw [issuer_path D hw,Issuer.program]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem closing (h : Active D t) (st : Seat t 5) :
    ∃ w, Tag D t 5 (atClose D t) w := by
  have bound : tid t < 416 := st.high
  by_cases hw : warp t = 12
  · refine ⟨true,nofun,1596,?_⟩
    rw [atClose,ite_eq_left hw]
    exact close_at D hw 1

  obtain ⟨_,_,pc,eq,_⟩ := consumer h (by unfold warp at *; omega)
  refine ⟨false,fun _ => rfl,pc,?_⟩
  rw [atClose,ite_eq_right hw,eq,List.length_append,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel,Nat.sub_self]
  rfl

theorem close_slot (h : Active D t) (st : Seat t 5) :
    slot D t (atClose D t) + (if warp t = 12 then 3 else 1) =
      ((actions D t).filterMap point).length := by
  have bound : tid t < 416 := st.high
  by_cases hw : warp t = 12
  · let pre := ((prologue D t ++ [firstAction t]) ++ Issuer.start t) ++
      Issuer.leg D t
    have eq : actions D t = (pre ++ [Act.relinquish t]) ++ (Issuer.close t |>.tail) ++
        [fixed exitRecord] := by
      rw [issuer D hw]
      simp only [pre,List.append_assoc]
      rfl
    have len : (pre ++ [Act.relinquish t]).length = atClose D t := by
      simp only [atClose,hw,↓reduceIte,pre,List.length_append,List.length_singleton,
        atStop,atTake]
      rfl
    rw [slot,eq,List.append_assoc,← len,List.take_left,ite_eq_left hw]
    simp only [List.filterMap_append,List.length_append]
    rfl
  obtain ⟨_,_,_,eq,_⟩ := consumer h (by unfold warp at *; omega)
  rw [slot,atClose,ite_eq_right hw,ite_eq_right hw,eq,List.length_append]

  simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel]
  rw [List.take_left]
  simp only [List.filterMap_append,List.length_append]
  rfl

theorem distinct (h : Active D t) (st : Seat t 5) :
    atGate D t < atClose D t := by
  have limit : tid t < 416 := st.high
  by_cases hw : warp t = 12
  · rw [atGate,atClose,ite_eq_left hw,ite_eq_left hw,atStop]
    omega
  obtain ⟨_,_,_,eq,_⟩ := consumer h (by unfold warp at *; omega)
  rw [atGate,atClose,ite_eq_right hw,ite_eq_right hw,atTake,eq]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem no_mid_issuer (h : Active D t) (hw : warp t = 12)
    (lt : atGate D t < i) (hi : i < atClose D t) (tag : Tag D t 5 i w) : False := by
  rw [atGate,ite_eq_left hw] at lt
  rw [atClose,ite_eq_left hw] at hi
  obtain ⟨pc,ha⟩ := tag.2
  have ne : i ≠ atStop D t := by
    intro eq
    have hr := close_at D hw 0
    rw [Nat.add_zero,← eq,ha] at hr
    have bad := congrArg (Option.bind · point) hr
    cases bad
  let left := (prologue D t ++ [firstAction t]) ++ Issuer.start t
  have len : left.length = atTake D t + 3 := by
    simp only [left,List.length_append,List.length_singleton,atTake]
    rfl
  by_cases pre : i < left.length

  · have eq : i = atTake D t + 2 := by omega
    rw [issuer_path D hw,eq,atTake,List.getElem?_append_right (by omega),
      show (prologue D t).length+1+2-(prologue D t).length = 3 by omega] at ha
    cases ha
  have inMid : i < (left ++ Issuer.leg D t).length := by
    rw [List.length_append,len,← atStop]; omega
  rw [issuer D hw,List.getElem?_append_left inMid,List.getElem?_append_right
    (show left.length ≤ i by omega)] at ha
  have mem := List.mem_of_getElem? ha
  exact touches h ((Issuer.leg_basic h _ mem).outside h)

theorem phase_close (h : Active D t) (st : Seat t 5) :
    phase D t 5 (atClose D t) = 1 := by
  have first := gate_at D st
  have lo := first.lt (distinct h st)
  rw [phase_gate] at lo
  by_contra ne
  have eq : phase D t 5 (atClose D t) = phase D t 5 (atClose D t) - 1 + 1 := by omega
  obtain ⟨i,hi,⟨w,tag⟩,atI⟩ := previous eq
  have lt : atGate D t < i := by
    have start := phase_gate D t
    rcases lt_trichotomy (atGate D t) i with hit|rfl|bad
    · exact hit
    · omega
    have := tag.lt bad
    omega
  by_cases hw : warp t = 12
  · exact no_mid_issuer h hw lt hi tag

  have limit : tid t < 416 := st.high
  obtain ⟨head,m,pc,seq,no⟩ := consumer h (by unfold warp at *; omega)
  rw [atGate,ite_eq_right hw,atTake] at lt
  rw [atClose,ite_eq_right hw,seq,List.length_append] at hi
  simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel] at hi
  obtain ⟨p,ha⟩ := tag.2
  rw [seq,List.getElem?_append_left hi,List.getElem?_append_right (by simp; omega)] at ha
  have d : i-(prologue D t ++ [firstAction t]).length =
      i-(prologue D t).length-2+1 := by simp; omega
  rw [d,List.getElem?_cons_succ] at ha
  exact touches h (no _ (List.mem_of_getElem? ha))

theorem close_done (h : Active D t) (before : σ.Earlier 1) (st : Seat t 5)
    (prior : ∀ u, Active D u → Seat u 5 → ∀ j < atClose D u, ¬ Pending σ D u j) :
    ¬ Pending σ D t (atClose D t) := by
  obtain ⟨_,tg⟩ := closing h st
  apply barrier_ready h before st tg
  · intro u hu _ su
    obtain ⟨_,g⟩ := closing hu su
    exact ⟨_,_,g,(phase_close hu su).trans (phase_close h st).symm⟩
  intro u hu _ su j w tag eq v hv same n a x ha pt sync
  obtain ⟨_,gu⟩ := closing hu su
  have atJ := tag.unique gu (eq.trans ((phase_close h st).trans (phase_close hu su).symm))
  subst j

  have sv : Seat v 5 := by
    have lt : tid u < 416 := su.high
    have hw := same.2.2
    unfold warp at hw
    exact ⟨by decide,Nat.zero_le _,show tid v < 416 by omega⟩
  obtain ⟨_,_,pc,atC⟩ := closing hv sv
  have agree : (actions D u).filterMap point = (actions D v).filterMap point :=
    Main.agree D same
  have su' := close_slot hu su
  rw [agree,same.2.2] at su'
  have se := Nat.add_right_cancel (su'.trans (close_slot hv sv).symm)
  obtain rfl := slot_unique ha pt atC rfl (sync.trans se)
  exact prior v hv sv

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.close_done
