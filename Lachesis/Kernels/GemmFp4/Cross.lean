import Kernels.GemmFp4.Entrance
import Kernels.GemmFp4.Grant

/-! # The first barrier 2 in an issued history

Every lane reaching that barrier is among the first 160. Lane zero
has successfully executed the allocation. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {t : Thread ℓ} {ps : List (StepOut Loc)}
  {x : Flow.Tape ((ℓ.prog text.program).env t) ps}
  {s z : State} {r : StepOut Loc}
local notation "T" => tape t (wins ℓ t)
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem at_barrier (site : s.pc = 378 ∨ s.pc = 644)
    (v : Valid Eₜ s r z) : Took Eₜ s (.bar (.imm 2) (.imm 160) .sync) r z := by
  have at_ : (Eₜ).code[s.pc]? = some (none,.bar (.imm 2) (.imm 160) .sync) := by
    rcases site with e|e <;> rw [e]
    · exact site378
    exact site644
  rw [Valid,at_] at v
  exact ((post_of_step v).resolve_right (by rintro ⟨no,_⟩; cases no)).2

theorem lane_zero (h : Contract ℓ text.program) (zero : t.2.val = 0) : (Eₜ).leads := by
  change (ℓ.env text.program t.1.val t.2.val).leads = true
  rw [Env.leads, KLaunch.env_lanes,Env.lane,decide_eq_true_eq,zero]
  change _ = some (0 : Fin 32)
  rw [h.threads]
  decide

private theorem loader_misses {c : Slot} (hc : c ∈ T) (five : kind t = 5) :
    c.spot.pc ≠ 378 ∧ c.spot.pc ≠ 644 := by
  have each {r : Role} (ok : r.Ok) :
      (r.w != 5 || r.legs.logs.all fun l => l.log.all fun a => a.pc != 378 && a.pc != 644) = true := by
    refine Role.Ok.all (f := fun r => r.w != 5 || r.legs.logs.all fun l => l.log.all fun a => a.pc != 378 && a.pc != 644) ok ?_
    by_computation
  have check := each (Contract.kind_role t (wins ℓ t))
  rw [show (role t (wins ℓ t)).w = 5 from five,bne_self_eq_false,Bool.false_or] at check
  obtain ⟨l,_,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  simp only [Entry.slot,(S.one a.pc).1]
  simpa only [Bool.and_eq_true,bne_iff_ne] using
    List.all_eq_true.mp (List.all_eq_true.mp check _ (S.one a.pc).2.2.2.2.2) _ ha

variable (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
  (early : Early t (x.st ps.length).meets) (ans : Answers 0 t (wins ℓ t) x)
include h a ans

theorem prior_slot {m : Nat} (lt : m < ps.length) (read : ps[m]? = some r) :
    ∃ c, (T)[m]? = some c ∧ c.At Eₜ (x.st m) ∧ r.fails = false ∧
      (c.op = none ∧ r = ⟨[],[]⟩ ∨ Took Eₜ (x.st m) (callAt t c.spot (data (x.st m))) r (x.st (m+1))) := by
  have step := slot_steps h a t (wins ℓ t) x ans
  have hit := List.getElem?_eq_getElem (lt.trans_le (thread_checked h a t _ x ans).1)
  have path := follows h a t (wins ℓ t) x
  have here := path.1 m _ hit fun j hj b hb => by
    rw [Nat.zero_add]
    exact (step j (hj.trans lt).le b hb).2 (hj.trans lt)
  rw [Nat.zero_add] at here
  obtain ⟨_,eq,v,ok,_⟩ := (step _ lt.le _ hit).2 lt
  cases eq.symm.trans read
  refine ⟨_,hit,here,ok,?_⟩
  rcases tape_call h a (List.mem_of_getElem? hit) with no|yes
  · have none' := here.2
    simp only [no] at none'
    exact .inl ⟨no,none'.2 _ _ v⟩
  exact .inr ((call_facts h a (List.mem_of_getElem? hit) here (yes _)).2 _ read)

include early in
theorem earlier_no_gate {m : Nat} (lt : m < ps.length) :
    (x.st m).pc ≠ 378 ∧ (x.st m).pc ≠ 644 := by
  have step := slot_steps h a t (wins ℓ t) x ans
  have hit := List.getElem?_eq_getElem (lt.trans_le (thread_checked h a t _ x ans).1)
  by_contra! bad
  have bad : (x.st m).pc = 378 ∨ (x.st m).pc = 644 := by omega
  have v := x.step (List.getElem?_eq_getElem lt)
  obtain ⟨_,_,took⟩ := at_barrier bad v
  have away := Early.away h a early lt hit (fun j hj b hb =>
    (step j (hj.trans lt).le b hb).2 (hj.trans lt)) v (instr_facts (g := none) rfl took).meets
  exact bad.elim away.1 away.2

theorem next_slot (v : Valid Eₜ (x.st ps.length) r z) :
    ∃ c, (T)[ps.length]? = some c ∧ c.At Eₜ (x.st ps.length) := by
  have path := follows h a t (wins ℓ t) x
  have step := slot_steps h a t (wins ℓ t) x ans
  have prior : ∀ m < ps.length, ∀ b, (T)[m]? = some b → b.Good x m :=
    fun m lt b hit => (step _ lt.le _ hit).2 lt
  have len := (thread_checked h a t _ x ans).1
  have lt : ps.length < (T).length := by
    refine len.lt_of_ne fun eq => ?_
    have last := path.2 fun m b hit => by
      rw [Nat.zero_add]
      exact prior m (by rw [eq]; exact (List.getElem?_eq_some_iff.mp hit).choose) b hit
    rw [Nat.zero_add,← eq] at last
    have end' : Exited Eₜ (x.st ps.length) := List.getElem?_eq_none last.ge
    unfold Exited at end'
    rw [Valid,end'] at v
    exact v
  have now := List.getElem?_eq_getElem lt
  have at_ := path.1 _ _ now (by simpa only [Nat.zero_add] using prior)
  rw [Nat.zero_add] at at_
  exact ⟨_,now,at_⟩

include early in
theorem reached_gate (site : (x.st ps.length).pc = 378 ∨ (x.st ps.length).pc = 644)
    (v : Valid Eₜ (x.st ps.length) r z) :
    kind t ≠ 5 ∧ (x.st ps.length).pc = (role t true).gate ∧
    FitsFields (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0) (role t true).stands (x.st ps.length) ∧
    (t.2.val = 0 → ∃ j < ps.length, ∃ r, ps[j]? = some r ∧ Grant t r) := by
  have step := slot_steps h a t (wins ℓ t) x ans
  have prior : ∀ m < ps.length, ∀ b, (T)[m]? = some b → b.Good x m :=
    fun m lt b hit => (step _ lt.le _ hit).2 lt
  obtain ⟨head,now,at_⟩ := next_slot h a ans v
  have bad : ∀ c : Slot, (T)[ps.length]? = some c → c.spot.pc ≠ 378 ∧ c.spot.pc ≠ 644 → False := by
    intro c hit avoid
    cases hit.symm.trans now
    rw [← show (x.st ps.length).pc = head.spot.pc from at_.1] at avoid
    exact site.elim avoid.1 avoid.2
  have ne : kind t ≠ 5 := fun five => bad _ now (loader_misses (List.mem_of_getElem? now) five)
  obtain ⟨n,c,hit,spot,_,low,alloc,gate⟩ := gate_at h a t (wins ℓ t) ne
  have eq : n = ps.length := by
    rcases lt_trichotomy n ps.length with l|e|g
    · have away := earlier_no_gate h a early ans l
      obtain ⟨pc,_⟩ := gate x x.start fun m hm => prior _ (hm.trans l)
      rw [pc,Role.gate] at away
      split at away <;> omega
    · exact e
    exact (bad _ now (low _ g _ now)).elim
  subst n
  obtain ⟨pc,fit⟩ := gate x x.start prior
  refine ⟨ne,pc,fit,fun zero => ?_⟩
  obtain ⟨j,hj,b,hb,at643,op⟩ := alloc (by simp [kind,zero])
  have read := List.getElem?_eq_getElem hj
  obtain ⟨b',hit',_,ok,no|yes⟩ := prior_slot h a ans hj read
  · cases hb.symm.trans hit'
    rw [no.1] at op
    cases op
  cases hb.symm.trans hit'
  unfold callAt at yes
  rw [at643] at yes
  exact ⟨j,hj,_,read,lane_zero h zero,ok,_,_,yes⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.reached_gate
