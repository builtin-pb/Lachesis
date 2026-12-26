import Kernels.GemmFp4.Ready

/-! # Sources of the byte passed between the two leaders -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {ℓ : KLaunch} {t u : Thread ℓ} {C : Stall ℓ} {c d : Slot} {i j k m n p : Nat}
  {e f : {x // C.D x}} (a : ℓ.Admits text.program) (h : Contract ℓ text.program)

theorem same_leader (lane : t.2.val = 0) (lead : u.2.val = 0)
    (side : rank t = rank u) (same : pair t = pair u) : t = u := by
  unfold pair at same; unfold rank at side
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (lane.trans lead.symm))

theorem byte_zero (ini : C.H.IsInit e) (loc : C.H.In e (.hand p)) :
    C.H.fp e = [.hand p] ∧ C.H.wv e = .num 0 := by
  obtain ⟨l,v,ev⟩ := ini
  obtain rfl : .hand p = l := by simpa [Exec.In,fp,ev] using loc
  rw [Exec.fp,ev,wv,ev,C.window.events.initial_value ev]
  exact ⟨rfl,rfl⟩

include a h

theorem byte_write (wr : C.H.Writes e) (loc : C.H.In e (.hand p)) (real : ¬C.H.IsInit e) :
    ∃ (u : Thread ℓ) (m : Nat) (d : Slot) (n : Nat), u.2.val = 0 ∧ p = 2 * pair u ∧
      (tape u (wins ℓ u))[m]? = some d ∧ d.spot = grantAt ∧
      C.H.ev e = .own u (u,m) (if rank u = 1 then 4 else 5)
        (.acc ⟨[.hand p],.write (.strong .relaxed .cluster) n⟩) ∧
      (rank u = 1 → n = 0) ∧ (rank u = 0 → n % 256 = 1) ∧
      ∀ f n', C.H.ev f = .own u (u,m) (if rank u = 1 then 4 else 5)
        (.acc ⟨[.hand p],.write (.strong .relaxed .cluster) n'⟩) → e = f := by
  obtain ⟨t,i,r,x,row,g,stage,ev⟩ := (writers h a C.run.issued C.window C.admitted).pass _ _ wr real loc
  obtain ⟨b,put,_,fit⟩ := g.stages h
  rw [h.even t] at put
  have eq := (List.cons.inj (Option.some.inj (stage.symm.trans put))).1
  subst x
  obtain rfl : p = 2 * pair t := by simpa [Exec.In,fp,ev,Ev.fp] using loc
  have touch : Touch r (.hand (2 * pair t)) true :=
    Touch.own (k := if rank t = 1 then 4 else 5) (j := 0)
      (b := ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) (if rank t = 1 then 0 else b+1)⟩)
      (by rw [put]; rfl) (by simp)
  obtain ⟨d,slot,op,_,_,mark,pc,_⟩ := C.window.touched h a C.run C.admitted (C.window.past ev) row touch
  have line : d.spot.pc = 643 := by
    obtain ⟨g',a',b',site⟩ := mark
    have ok : Static.lines (fun p gi => match gi.2 with | .alloc .. => p == 643 | _ => true) 0 text.program.body := by by_reduction
    rw [← pc]
    simpa using Static.lines.get ok site
  obtain ⟨zero,spot⟩ := (steps_iff (by rw [line]; decide)).mp
      (show Made t (wins ℓ t) d.spot from ⟨_,List.mem_of_getElem? slot,op,rfl⟩)
  have head : d.spot = grantAt := by
    rcases spot with e|e|e
    · exact e
    all_goals simp [e,farewell] at line
  have lead := g.lead
  rw [h.leads t zero,decide_eq_true_eq] at lead
  refine ⟨t,i,d,_,lead,rfl,slot,head,ev,fun odd => by rw [ite_eq_left odd],?_,?_⟩
  · intro even
    have := fit.resolve_right fun odd => by omega
    unfold unitCols at this
    rw [ite_eq_right (show rank t ≠ 1 by omega)]
    omega
  intro f y post
  obtain ⟨name,inj,_,named,_⟩ := C.window.events
  obtain ⟨i',j,idx,nm,at_⟩ := Prog.own_name named ev
  obtain ⟨i'',j',idx',nm',at'⟩ := Prog.own_name named post
  cases idx; cases idx'
  rw [ownAt,row,Option.bind_some,put] at at_ at'
  cases j <;> cases j' <;> first | exact inj (nm.trans nm'.symm) | simp at at_ at'

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.byte_write
