import Kernels.GemmFp4.Sooner
import Kernels.GemmFp4.Payers

/-! # Passing a warp election requires every lane to have reached it -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
open Flow (Term Valuation State Took)

/-- The election before a line that only the elected lane passes with a call. -/
def elections : List (Nat × Nat) := [(602,596),(232,228),(244,236),(253,245),(266,255),(278,268),(288,279),(631,627),(616,609)]
theorem Role.Ok.elected {r : Role} (ok : r.Ok) : (r.legs.logs.all fun l => elections.all fun (a,b) =>
    !(l.log.any fun x => x.pc == a && x.op.isSome) || l.log.any fun x => x.pc == b && x.op.any (·.mask.isSome)) = true := by by_roles ok

variable {ℓ : KLaunch}

/-- The election before a payment. -/
theorem election_at {t : Thread ℓ} {win : Bool} {c : Slot} (hc : c ∈ tape t win) (op : c.op.isSome) {q : Nat} (line : (c.spot.pc,q) ∈ elections) :
    ∃ c' ∈ tape t win, c'.meets ∧ c'.spot = { c.spot with pc := q } := by
  /- In one leg after the other: where it has the payment, it has the election. -/
  have go {l : Leg} (hl : l ∈ (role t win).legs.logs) (place : Nat → Spot) (same : ∀ n, (place n).pc = n ∧ { place n with pc := q } = place q)
      (h : ∃ a ∈ l.log, a.op = c.op ∧ c.spot = place a.pc) : ∃ b ∈ l.log, b.op.any (·.mask.isSome) ∧ { c.spot with pc := q } = place b.pc := by
    obtain ⟨a,ha,eq,at_⟩ := h
    have := List.all_eq_true.mp (List.all_eq_true.mp (Contract.kind_role t win).elected l hl) _ line
    simp only [Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at this
    obtain ⟨b,hb,pb,mask⟩ := this.resolve_left fun no => by
      have := List.any_eq_false.mp no a ha
      simp [eq,op,at_,same] at this
    exact ⟨b,hb,mask,by rw [at_,(same _).2,pb]⟩
  have back := on_tape (t := t) (win := win) (P := fun c' => c'.meets ∧ c'.spot = { c.spot with pc := q })
    (Q := fun l place => ∃ b ∈ l.log, b.op.any (·.mask.isSome) ∧ { c.spot with pc := q } = place b.pc) fun _ => by
      simp only [Leg.slots,List.mem_map]
      exact ⟨fun ⟨_,⟨a,ha,e⟩,m,at_⟩ => ⟨a,ha,by subst e; exact m,by subst e; exact at_.symm⟩,fun ⟨a,ha,m,at_⟩ => ⟨_,⟨a,ha,rfl⟩,m,at_.symm⟩⟩
  exact back.mpr ((tape_iff.mp ⟨c,hc,rfl,rfl⟩).imp (go (by simp [Legs.logs]) _ fun _ => ⟨rfl,rfl⟩) (Or.imp
    (fun ⟨i,hi,h⟩ => ⟨i,hi,h.imp (go (by simp [Legs.logs]) (⟨1,i,0,0,·⟩) fun _ => ⟨rfl,rfl⟩) (Or.imp
      (fun ⟨k,hk,h⟩ => ⟨k,hk,go (by unfold Role.bodyLeg; split_ifs <;> simp [Legs.logs]) (⟨1,i,1,k,·⟩) (fun _ => ⟨rfl,rfl⟩) h⟩)
      (go (by split_ifs <;> simp [Legs.logs]) (⟨1,i,2,0,·⟩) fun _ => ⟨rfl,rfl⟩))⟩)
    (go (by simp [Legs.logs]) (farewell t) fun _ => ⟨rfl,rfl⟩)))

variable {C : Stall ℓ} {live : Thread ℓ → Nat}
  {t s : Thread ℓ} {i j k m n u : Nat} {r : StepOut Loc} {c : Slot} {p q : Spot}

theorem Word.Real.off {w : Word} (real : w.Real ℓ) : w.off + 8 ≤ 228352 ∧ w.off % 8 = 0 := by
  cases w with
  | full | empty => simp only [Word.Real] at real; simp only [Word.off,full',empty']; omega
  | accFull => exact (by decide : 80 + 8 ≤ 228352 ∧ 80 % 8 = 0)
  | accEmpty => exact (by decide : 88 + 8 ≤ 228352 ∧ 88 % 8 = 0)
  | paired => exact (by decide : 96 + 8 ≤ 228352 ∧ 96 % 8 = 0)

/-- Thread `t` has come to place `p`. -/
def Come (live : Thread ℓ → Nat) (t : Thread ℓ) (p : Spot) : Prop :=
  ∃ (m : Nat) (c : Slot), m ≤ live t ∧ (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧ c.spot = p

theorem Come.lt {c : Slot} (h : Come live t p) (hc : (tape t (wins ℓ t))[m]? = some c) (lt : c.spot < p) : m < live t := by
  obtain ⟨m',c',le,hc',_,rfl⟩ := h
  exact ((sorted_index (tape_sorted t (wins ℓ t)) hc hc').1.mp lt).trans_le le

theorem Come.made (h : Come live t p) : Made t (wins ℓ t) p := by
  obtain ⟨m,c,_,hc,op,e⟩ := h
  exact ⟨c,List.mem_of_getElem? hc,op,e⟩

namespace Stall
variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

theorem mates (lt : m < C.stop t) (hc : (tape t (wins ℓ t))[m]? = some c) (meets : c.meets)
    (cta : s.1.val = t.1.val) (warp : s.2.val/32 = t.2.val/32) : Come C.stop s c.spot := by
  obtain ⟨st,z,r,row,v,at_,ok,clock,_⟩ := C.returned a h lt hc
  obtain ⟨k,_,sm,x,ar,_⟩ := first_arrival at_ v meets (.inl ok)
  have own : ownAt C.runs t m k 1 = some (.acc ⟨[.meet t.1 (t.2.val/32) full st.meets],.rmw sm .rendezvousArrive none x⟩) := by
    rw [ownAt,row]; exact ar
  obtain ⟨_,_,_,fp,eq⟩ := ownAt_step (meet_apart rfl) C.run.issued.1 own (by simp)
  obtain ⟨pre,_,ord,told,post,shape,⟨ct,wp,count⟩,_⟩ :=
    meet_word no_meet fp ((eq (by simp)).1 own) List.mem_cons_self
  have wait : ownAt C.runs t m (pre.length+1) 0 = some (.acc ⟨[.meet t.1 (t.2.val/32) full st.meets],
      .read (if ord then .strong .acquire .cta else .weak)
        (.wait (.reached (((ℓ.prog text.program).env t).peers full))) (told.own 1)⟩) := by
    apply (eq (by simp)).2
    rw [shape,List.append_assoc,List.getElem?_append_right (Nat.le_succ _),show pre.length.succ - pre.length = 1 by omega]
    simp [syncEvs,env_meet,count]
  obtain ⟨_,event⟩ := C.window.done lt wait
  obtain ⟨_,_,_,_,⟨i,_,_,_,ev,j,o,ins,other⟩,_⟩ :=
    joined (meet_apart rfl) C.run.issued.1 C.window.events C.window.covered C.admitted event cta warp
      (by exact (by decide : ∀ n : Fin 32, full.testBit n.val) _)
  obtain ⟨r',row',met⟩ := Option.bind_eq_some_iff.mp other
  obtain ⟨d,slot,st',z',valid,site,clock'⟩ : ∃ (d : Slot), (tape s (wins ℓ s))[i]? = some d ∧
      ∃ st' z', Valid ((ℓ.prog text.program).env s) st' r' z' ∧ d.At ((ℓ.prog text.program).env s) st' ∧
        st'.meets = (beats ((tape s (wins ℓ s)).take i)).length := by
    rcases (C.window.past ev).eq_or_lt with rfl|earlier
    · obtain ⟨_,d,u,w⟩ := (C.at_front a h s).resolve_left fun e => (List.getElem?_eq_some_iff.mp row').1.ne e.1
      obtain ⟨_,_,_,_,_,_,_,s',z',row,_,cl,val,site,_⟩ := w.wait
      obtain rfl := Option.some.inj (row'.symm.trans row)
      exact ⟨d,w.here,_,_,val,site,cl⟩
    obtain ⟨d,hit⟩ : ∃ d, (tape s (wins ℓ s))[i]? = some d := by
      have len : i < (tape s (wins ℓ s)).length := by
        rcases C.at_front a h s with ⟨_,e⟩|⟨_,d,_,w⟩
        · exact earlier.trans_eq e
        exact earlier.trans (List.getElem?_eq_some_iff.mp w.here).1
      exact ⟨_,List.getElem?_eq_getElem len⟩
    obtain ⟨_,_,_,rw',val,site,_,cl,_⟩ := C.returned a h earlier hit
    obtain rfl := Option.some.inj (row'.symm.trans rw')
    exact ⟨d,hit,_,_,val,site,cl⟩
  have mr : MeetR r' (.meet t.1 (t.2.val/32) full st.meets) o ins := ⟨_,j,met⟩
  obtain ⟨_,_,id⟩ := (next_meets (.inl valid)).2 _ _ _ mr
  have md : d.meets := by
    have yes := (next_meets (.inl valid)).1
    rw [slot_meets site valid,ite_eq_left (show ∃ _ _ _, _ from ⟨_,_,_,mr⟩)] at yes
    cases e : d.meets <;> simp [e] at yes ⊢
  have beat := beat_at hc meets
  rw [beats_eq (win' := wins ℓ s) cta.symm warp.symm,← clock,(Loc.meet.inj id).2.2.2,clock',beat_at slot md] at beat
  exact ⟨i,d,C.window.past ev,slot,by cases e : d.op <;> simp [Slot.meets,e] at md ⊢,Option.some.inj beat⟩

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.mates
