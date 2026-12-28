import Kernels.FA4Backward.Main.Issuer

/-! # Reading the control operands from a successful prefix

Both the site and the actual register assignment matter. The first
offer identifies the PC via Warp.stepFacts. The replies in the record
are those handed to Instr.step, including lane zero's word. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {s z : State}
  {x p m d a b : Nat} {o : Offer} {ins : Offers} {l : Place}

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem offered (step : Valid (S.prog.env t) s r z) (meet : MeetR r l o ins) :
    s.pc = o.site := by
  obtain ⟨_,_,_,facts⟩ := stepFacts step
  exact (facts.meet _ _ _ meet).2.2.2.1.symm

theorem received (h : Active D t) (step : Valid (S.prog.env t) s r z)
    (hp : Nat.blt p 3164 = true)
    (hc : backward.line p = (none,.shfl .idx d b (.reg a) (.imm 0) (.imm 31) (.imm full)))
    (ne : d ≠ b) (lt : x < 2^32)
    (seen : shape t (.broadcast p x) m r) (yes : answer t (.broadcast p x) r) :
    s.pc = p ∧ z.pc = p+1 ∧ z.regs d = some x := by
  obtain ⟨u,rfl⟩ := seen
  have site : s.pc = p := offered step (o:=⟨p,x%2^32⟩) ⟨0,0,shuffle_head⟩
  have code : (S.prog.env t).code[s.pc]? =
      some (none,.shfl .idx d b (.reg a) (.imm 0) (.imm 31) (.imm full)) := by
    rw [site,h.text.code hp,hc]
  obtain ⟨v,c,act⟩ := took code rfl step
  let i : Instr Reg := .shfl .idx d b (.reg a) (.imm 0) (.imm 31) (.imm full)
  cases val : s.regs a with
  | none =>
    simp [Instr.step,TState.val,val] at act
  | some y =>
    have actual : Instr.step (S.prog.env t) s v c i =
        meetStep (S.prog.env t) s i (y%2^32) false v c []
          ((v.ins 0).map fun o => (s.set d o.arg).set b 1) := by
      simp only [i,Instr.step,TState.val,val,Option.bind_eq_bind,Option.bind_some,idx_zero]
      rfl
    change Instr.step (S.prog.env t) s v c i = _ at act
    rw [actual] at act
    obtain ⟨_,record,next⟩ := meetStep_read act
    have first : ∃ l o, ((shuffleRecord (S:=S) t m p x 0 u).own[0]?).bind (·[0]?) =
        some (.meet l o v.ins) ∧ o.site = s.pc := by
      rw [← record]
      simp only [Bool.and_true]
      cases good : MeetOk s v.ins <;> cases got : v.ins 0 <;>
        exact ⟨_,_,rfl,rfl⟩
    obtain ⟨l,o,head,eq⟩ := first
    have all (j : Fin 32) : v.ins j = some ⟨s.pc,x⟩ := by
      have value := yes _ rfl l o v.ins head j
      rwa [eq,Nat.mod_eq_of_lt lt] at value
    have good : MeetOk s v.ins = true := by
      simp only [MeetOk,Offers.all,List.all_eq_true]
      intro j _
      simp [all]
    simp only [good,Bool.and_true,↓reduceIte,all,Option.map_some] at next
    rw [← next]
    refine ⟨site,congrArg (·+1) site,?_⟩
    simp [TState.adv,TState.set,ne]

theorem visible (v : Val) : ¬Quiet t (handleRead t v) := by
  rintro (eq|⟨_,st,eq,reads⟩)
  · cases eq
  obtain rfl := (List.cons.inj eq).1
  obtain ⟨var,_,off,w,u,atRead⟩ := reads _ (List.mem_singleton_self _)
  have hit : (some 1,FA4Causal.sm (block t) 288) ∈ sharedBytes (block t) 288 4 :=
    mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  change (some 1,FA4Causal.sm (block t) 288) ∈
    (Ev.acc ⟨sharedBytes (block t) 288 4,.read .weak .ret v⟩).fp at hit
  rw [atRead] at hit
  simp [Fields.read,Ev.fp,History.paramBytes,FA4Causal.sm_eq] at hit

theorem nonquiet (h : Active D t) (step : Valid (S.prog.env t) s r z)
    (pc : s.pc = 763) (reg : s.regs 32 = some (base t)) : ¬Quiet t r := by
  have code : (S.prog.env t).code[s.pc]? =
      some (none,.ld .weak (.sp .shared) 4 [654] (.disp 32 32 288)) := by
    rw [pc,h.text.code rfl]
    rfl
  obtain ⟨u,v,act⟩ := took code rfl step
  have addr : s.val (S.prog.env t) (.disp 32 32 288) = some (base t+288) :=
    h.shared_disp (p:=0) reg rfl (by decide)
  have mem := h.shared_elems (p:=288) (k:=4) (n:=1)
    (by decide) (by decide) rfl rfl
  simp only [Instr.step,loadStep,addr,Option.bind_eq_bind,Option.bind_some,
    List.length_cons,List.length_nil,mem] at act
  have eq : r = handleRead t (u.own 0) :=
    (Prod.mk.inj (Option.some.inj act)).1.symm
  exact eq.symm ▸ visible _

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.received
#print axioms Lachesis.Backward.Main.Handle.nonquiet
