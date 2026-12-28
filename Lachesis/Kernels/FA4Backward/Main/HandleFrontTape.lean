import Kernels.FA4Backward.Main.HandleFrontLog
import Kernels.FA4Backward.Main.HandleFrontRead
import Proofs.Kit.Flow.Tape
import Proofs.Kit.Ordinary

/-! # A tape ending at the issuer's control load

Extract a valid tape only up to the control load. Arbitrary issued
steps after it stay in Issues. A successful path in the action log
also identifies the shuffle and barrier sites on the tape. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {n i j p m : Nat} {acts : List Act} {a : Act}
  {r : Record} {s z : State} {ins : Offers} {l : Place} {o : Offer}

theorem Earlier.entry (prev : Earlier H t acts pos j) (le : j ≤ acts.length)
    (lt : i < pos j)
    (hit : (H.runs t)[i]? = some r) :
    (Quiet t r ∨ ∃ b k u, u < j ∧ pos u = i ∧ acts[u]? = some b ∧
      shape t b k r ∧ answer t b r) ∧ r.fails = false := by
  rcases prev.cover _ lt _ hit with quiet|⟨u,hu,eq⟩
  · exact ⟨.inl quiet,quiet.passes⟩
  have small := hu.trans_le le
  obtain ⟨k,r',hr,hs,yes,pass⟩ := prev.seen u hu _ (List.getElem?_eq_getElem small)
  rw [eq,hit] at hr
  cases hr
  exact ⟨.inr ⟨_,k,u,hu,eq,List.getElem?_eq_getElem small,hs,yes⟩,pass⟩

private theorem validPrefix {env : Env Reg Place} {rs : List Record}
    (h : Issues env s rs z) (pass : ∀ r ∈ rs, r.fails = false) : Run env s rs z := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨y,step,tail⟩ := h
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp pass
    exact ⟨y,step.resolve_right (fun fail => by rw [fail.fail] at good; cases good),
      ih tail rest⟩

theorem Cut.tape (c : Cut D H t n) :
    ∃ x : Tape (S.prog.env t) ((H.runs t).take n), ∃ y z v,
      Valid (S.prog.env t) (x.st n) (handleRead t v) y ∧
      Issues (S.prog.env t) y ((H.runs t).drop (n+1)) z := by
  obtain ⟨pos,_,endAt,prev⟩ := c.prior
  obtain ⟨v,hit⟩ := c.read
  obtain ⟨z,iss⟩ := H.issued.1 t
  obtain ⟨s,y,pre,step,tail⟩ := History.issues_at iss hit
  have len : ((H.runs t).take n).length = n := by
    rw [List.length_take,Nat.min_eq_left (List.getElem?_eq_some_iff.mp hit).1.le]
  have pass : ∀ r ∈ (H.runs t).take n, r.fails = false := by
    intro r hr
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
    have lt := (List.getElem?_eq_some_iff.mp hi).1.trans_eq len
    rw [List.getElem?_take_of_lt lt] at hi
    exact (prev.entry le_rfl (lt.trans_eq endAt.symm) hi).2
  obtain ⟨x,e⟩ := of_run (validPrefix pre pass)
  rw [len] at e
  refine ⟨x,y,z,v,?_,tail⟩
  rw [e]
  exact step.resolve_right (fun bad => Bool.false_ne_true bad.fail)

private def other (p : Nat) : Act → Bool
  | .check q .. | .broadcast q .. => q != p
  | _ => true

private theorem away (hs : shape t a m r) (meet : MeetR r l o ins)
    (diff : other p a) : o.site ≠ p := by
  cases a with
  | handle =>
    obtain ⟨_,rfl⟩ := hs
    obtain ⟨st,hst,he⟩ := meet.mem
    obtain rfl := List.mem_singleton.mp hst
    simp at he
  | localStep => exact (hs.2 _ _ _ meet).elim
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    rw [(Slots.offer meet).2.1]
    exact bne_iff_ne.mp diff
  | check =>
    rw [(hs.2.offer meet).2]
    exact bne_iff_ne.mp diff

private theorem different (h : Active D t) {op : Instr Reg}
    (step : Valid (S.prog.env t) s r z)
    (hp : Nat.blt p 3164 = true) (line : backward.line p = (none,op))
    (mask : op.mask.isSome)
    (hr : (H.runs t)[i]? = some r)
    (prev : Earlier H t (front D t) pos (front D t).length)
    (lt : i < pos (front D t).length)
    (safe : ∀ j < (front D t).length, pos j = i → ∀ a, (front D t)[j]? = some a → other p a) :
    s.pc ≠ p := by
  intro eq
  obtain ⟨_,_,code,facts⟩ := stepFacts step
  rw [eq,h.text.code hp,line] at code
  cases code
  obtain ⟨_,_,meet⟩ := facts.fires rfl mask
  rcases (prev.entry le_rfl lt hr).1 with quiet|⟨a,m,j,hj,atJ,ha,hs,_⟩
  · exact quiet.noMeet meet
  exact away hs meet (safe j hj atJ _ ha) ((offered step meet).symm.trans eq)

open Init in
private theorem earlier762 (D : Setup S) (t : S.Thread) (hw : warp t = 12) :
    (granted D t).all (other 762) := by
  have reg : regPC (tid t/128) = 133 := by
    unfold warp at hw
    rw [show tid t/128 = 3 by omega]
    rfl
  by_cases e : lane t = leader D t <;>
    simp [granted,prologue,headerActs,loader,Init.program,Init.init,Init.meeting,picked,gate,hw,e,fixed,elect,together,firstAction,
      Act.alloc,Alloc.request,reg,other]

variable (prev : Earlier H t (front D t) pos (front D t).length)
  (mono : StrictMono pos)
include prev mono

theorem Earlier.before_bar (h : Active D t) (hw : warp t = 12)
    (step : Valid (S.prog.env t) s r z)
    (hr : (H.runs t)[i]? = some r)
    (lt : i < pos (granted D t).length) : s.pc ≠ 762 := by
  have sub : (granted D t).length < (front D t).length := by simp [front]
  refine different h (op:=.bar (.imm 5) (.imm 416) .sync) step rfl rfl rfl
    hr prev (lt.trans (mono sub)) ?_
  intro j _ eq a ha
  have small := mono.lt_iff_lt.mp (eq.trans_lt lt)
  rw [front,List.getElem?_append_left small] at ha
  exact List.all_eq_true.mp (earlier762 D t hw) _ (List.mem_of_getElem? ha)

theorem Earlier.before_role (h : Active D t) (step : Valid (S.prog.env t) s r z)
    (hr : (H.runs t)[i]? = some r) (lt : i < pos 3) : s.pc ≠ 29 := by
  have sub : 3 < (front D t).length := by
    simp [front,granted,prologue,headerActs]
  refine different h (op:=.shfl .idx 38 39 (.reg 36) (.imm 0) (.imm 31) (.imm full))
    step rfl rfl rfl hr prev (lt.trans (mono sub)) ?_
  intro j _ eq a ha
  have small := mono.lt_iff_lt.mp (eq.trans_lt lt)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    simp [front,granted,prologue,headerActs] at ha <;> subst a <;> rfl

omit mono in
theorem Earlier.valid
    (x : Tape (S.prog.env t) ((H.runs t).take n))
    (endAt : pos (front D t).length = n)
    (hit : (H.runs t)[i]? = some r) (lt : i < n) :
    Valid (S.prog.env t) (x.st i) r (x.st (i+1)) ∧ r.fails = false :=
  ⟨x.step (by rwa [List.getElem?_take_of_lt lt]),
    (prev.entry le_rfl (lt.trans_eq endAt.symm) hit).2⟩

omit mono in
theorem Earlier.line
    (x : Tape (S.prog.env t) ((H.runs t).take n))
    (endAt : pos (front D t).length = n) (len : n ≤ (H.runs t).length)
    (lt : i < n) :
    ∃ q, (H.runs t)[i]? = some q ∧
      Valid (S.prog.env t) (x.st i) q (x.st (i+1)) ∧ q.fails = false := by
  have hit := List.getElem?_eq_getElem (lt.trans_le len)
  exact ⟨_,hit,prev.valid x endAt hit lt⟩

omit prev mono in
private theorem base_step (h : Active D t) (step : Valid (S.prog.env t) s r z)
    (pass : r.fails = false)
    (w : s.regs 32 = some (base t)) (lo : 26 ≤ s.pc) (hi : s.pc < 29) :
    z.regs 32 = some (base t) ∧ 26 ≤ z.pc ∧ z.pc ≤ 29 := by
  obtain ⟨g,i,code,facts⟩ := stepFacts step
  have pc := facts.pc pass
  rcases (show s.pc = 26 ∨ s.pc = 27 ∨ s.pc = 28 by omega) with eq|eq|eq <;>
    rw [eq,h.text.code rfl] at code <;> cases code <;>
    have next : z.pc = s.pc+1 := (Option.some.inj pc).symm <;>
    exact ⟨(facts.regs 32 (by decide +kernel)).trans w,by omega,by omega⟩

theorem Earlier.reached (h : Active D t) (hw : warp t = 12)
    (x : Tape (S.prog.env t) ((H.runs t).take n))
    (endAt : pos (front D t).length = n) (len : n ≤ (H.runs t).length) :
    (x.st (pos 3+1)).pc = 30 ∧ (x.st (pos 3+1)).regs 32 = some (base t) ∧
    (x.st (pos 3+1)).regs 38 = some 12 := by
  have lt : 3 < (front D t).length := by
    simp [front,granted,prologue,headerActs]
  have one : 1 < (front D t).length := by omega
  obtain ⟨m,r,hr,hs,yes,_⟩ := prev.seen 1 one (.broadcast 25 (base t)) rfl
  have step := (prev.valid x endAt hr ((mono one).trans_eq endAt)).1
  obtain ⟨_,first,window⟩ := received h step rfl rfl (by decide) h.base_lt hs yes
  have link : pos 1 + 1 ≤ pos 3 := mono (by decide)
  have bridge (i : Nat) (lo : pos 1+1 ≤ i) (hi : i ≤ pos 3) :
      (x.st i).regs 32 = some (base t) ∧ 26 ≤ (x.st i).pc ∧ (x.st i).pc ≤ 29 := by
    induction i,lo using Nat.le_induction with
    | base => exact ⟨window,by omega,by omega⟩
    | succ i lo ih =>
      have small : i < pos 3 := hi
      obtain ⟨b,hb,v,q⟩ := prev.line x endAt len (small.trans ((mono lt).trans_eq endAt))
      obtain ⟨w,low,high⟩ := ih small.le
      have ne := prev.before_role mono h v hb small
      exact base_step h v q w low (by omega)
  have base32 := (bridge _ link le_rfl).1
  obtain ⟨k,q,hq,shape',yes',_⟩ := prev.seen 3 lt (.broadcast 29 (warp t)) rfl
  have role := (prev.valid x endAt hq ((mono lt).trans_eq endAt)).1
  rw [hw] at shape' yes'
  obtain ⟨site,at30,reg⟩ := received h role rfl rfl (by decide) (by decide) shape' yes'
  obtain ⟨_,_,code,facts⟩ := stepFacts role
  rw [site,h.text.code rfl] at code
  cases code
  exact ⟨at30,(facts.regs 32 (by decide +kernel)).trans base32,reg⟩

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Earlier.reached
#print axioms Lachesis.Backward.Main.Handle.Cut.tape
