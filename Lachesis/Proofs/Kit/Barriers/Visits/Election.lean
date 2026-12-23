import Proofs.Kit.Warp.Election
import Proofs.Kit.Warp.Later
import Proofs.Kit.Flow.Silent

/-!
# Successful elections, before proving that no meeting can fault

Count a failed meeting on crossing it. A continuation through a failed
line preserves both the count and the previous election result. At the
ordinal of another lane's successful election, this lane cannot fault
because the entire instance agrees on its site.
The membership of the offers follows from Met. An election used here
has already passed MeetOk. Its site is consequently fixed for everyone
offering at that word, even the lane offering the selected argument.
-/

namespace Lachesis.Warp

open Front Flow Prog

variable {d : KDecoded} {ℓ : KLaunch}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {c w m n x y : Nat} {ins : Offers} {l : Loc}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s s' : State} {r : StepOut Loc}

private structure Pick (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (l : Loc) (y : Nat) : Prop where
  result : ∃ t o z, MeetIn (runs t) l o z ∧ electedLane z = some y
  site : ∀ {t o z}, MeetIn (runs t) l o z →
    ∃ g i, d.body[o.site]? = some (g,i) ∧ isElect i ∧ z.all (·.site == o.site) = true

private theorem elected (hm : (ℓ.prog d).Met runs)
    {g a b mask mt} {i : Nat} (hr : (runs t)[i]? = some r)
    (hc : d.body[s.pc]? = some (g,.elect a b mask))
    (step : Instr.step ((ℓ.prog d).env t) s (.elect a b mask) (mt,x) = some (r,s'))
    (live : s'.fault = false) :
    ∃ y, Pick (ℓ := ℓ) d runs (.meet t.1 (t.2.val/32) s.meets) y ∧ s'.elected = some y ∧
      s'.regs = ((s.set a y).set b (if y = t.2.val%32 then 1 else 0)).regs := by
  simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := step
  split at h <;> cases h
  case isFalse => contradiction
  rename_i ok
  have ok' := (Bool.and_eq_true _ _).mp ok |>.1
  have record : ownAt runs t i 0 0 = some (.meet (.meet t.1 (t.2.val/32) s.meets) ⟨s.pc,x⟩ mt.1) := by
    rw [ownAt,hr]; rfl
  have first : ∃ y, electedLane mt.1 = some y := by
    obtain ⟨q,u,hu⟩ := met_own hm (meetIn_of_ownAt record)
    cases he : electedLane mt.1 with
    | some y => exact ⟨y,rfl⟩
    | none =>
      have := List.findSome?_eq_none_iff.mp he q (List.mem_finRange q)
      simp [hu] at this
  obtain ⟨y,hy⟩ := first
  refine ⟨y,⟨⟨t,_,_,meetIn_of_ownAt record,hy⟩,?_⟩,?_⟩
  · intro u o z h
    obtain ⟨j,k,p,hp⟩ := ownAt_of_meetIn h
    have has := (hm _ _ _ _ _ _ _ record _ o).mpr ⟨u,j,k,p,z,hp,rfl⟩
    have atSite := List.all_eq_true.mp ok' _ (List.mem_finRange ((ℓ.prog d).env u).lane)
    rw [has] at atSite
    have he : o.site = s.pc := by simpa using atSite
    refine ⟨_,_,he.symm ▸ hc,rfl,?_⟩
    rw [he,met_eq hm h (meetIn_of_ownAt record)]
    exact ok'
  · unfold electedLane at hy
    simp only [hy,Option.getD_some]
    exact ⟨rfl,rfl⟩

private abbrev Issued (env : Env Reg Loc) (a : State) (r : StepOut Loc) (b : State) :=
  Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b

variable (hr : ∀ t, Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
  (hm : (ℓ.prog d).Met runs)

include hr hm in
private theorem Pick.supplier
    (p : Pick (ℓ := ℓ) d runs (.meet c w m) x) :
    x < 32 ∧ ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = c ∧ t.2.val / 32 = w ∧
      ∃ i s, RunBy (Issued ((ℓ.prog d).env t)) ((ℓ.prog d).env t).start ((runs t).take i) s ∧
        s.fault = false ∧ s.meets = m ∧ (s.elected = none ∨ s.elected = some x) := by
  obtain ⟨t,o,z,hz,hx⟩ := p.result
  obtain ⟨q,_,hq⟩ := List.exists_of_findSome?_eq_some hx
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨i,k,j,hi⟩ := ownAt_of_meetIn hz
  obtain ⟨v,n,a,b,z',he,_⟩ := (hm _ _ _ _ _ _ _ hi q u).mp hu
  obtain ⟨g,I,hc,hel,-⟩ := p.site (meetIn_of_ownAt he)
  obtain ⟨r,hri,hj⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨s,s',pre,hv⟩ := valid_prefix (hr v).choose_spec hri
  rcases hv with hv | ⟨_,rfl,_⟩
  case inr => simp at hj
  obtain ⟨live,g',I',hc',facts⟩ := stepFacts hv
  have hm : MeetR r (.meet c w m) u z' := ⟨a,b,hj⟩
  obtain ⟨_,hg,hl,hp,_⟩ := facts.meet _ _ _ hm
  rw [env_meet,Loc.meet.injEq] at hl
  rw [hp,← env_code (d := d) v,hc'] at hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hc)
  obtain ⟨dst,pred,mask,rfl⟩ : ∃ a b mask, I' = .elect a b mask := by
    cases I' <;> simp_all [isElect]
  obtain ⟨⟨mt,y⟩,hs⟩ := took hc' hg live hv
  have h := elect_facts hs
  rw [h.2.2.2.1 _ _ _ hm]
  exact ⟨h.1,v,hl.1.symm,hl.2.1.symm,n,s,pre,live,hl.2.2.symm,h.2.1⟩

include hm in
private theorem Pick.after
    (p : Pick (ℓ := ℓ) d runs (.meet c w m) x)
    (seen : ∀ j, j < n → m ≤ j → ∀ y, Pick (ℓ := ℓ) d runs (.meet c w j) y → x = y)
    (ct : t.1.val = c) (wp : t.2.val / 32 = w)
    {rs : List (StepOut Loc)} (run : RunBy (Issued ((ℓ.prog d).env t)) s rs s')
    (sub : ∀ r ∈ rs, r ∈ runs t) (le : s'.meets + s'.fault.toNat ≤ n)
    (start : m < s.meets + s.fault.toNat → s.elected = some x) :
    m < s'.meets + s'.fault.toNat → s'.elected = some x := by
  induction rs generalizing s with
  | nil => subst run; exact start
  | cons r rs ih =>
    obtain ⟨z,hv,tail⟩ := run
    have hz := (later_meets tail).1.trans le
    apply ih tail (fun a ha => sub _ (List.mem_cons_of_mem _ ha))
    intro past
    rcases hv with hv | ⟨_,_,hp⟩
    case inr =>
      rw [hp.1] at past ⊢
      simp [TState.clearFault] at past ⊢
      exact start past
    obtain ⟨hf,g,I,hc,facts⟩ := stepFacts hv
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (sub r List.mem_cons_self)
    simp only [hf,Bool.toNat_false,Nat.add_zero] at start
    cases ok : z.fault
    case true =>
      rw [fault_state hv ok] at past ⊢
      simp only [Bool.toNat_true] at past
      by_cases h : m < s.meets
      · exact start h
      have pos : s.meets = m := by omega
      obtain ⟨g',I',v,z',code,_,⟨k,j,hj⟩,_,bad⟩ := step_fault hv ok
      have here : ownAt runs t i k j = some (.meet (.meet c w m) ⟨s.pc,v⟩ z') := by
        simpa [ownAt,hi,env_meet,ct,wp,pos] using hj
      obtain ⟨_,_,eq,el,good⟩ := p.site (meetIn_of_ownAt here)
      rw [← env_code (d := d) t,code] at eq
      cases eq
      obtain ⟨a,b,mask,rfl⟩ : ∃ a b mask, I' = .elect a b mask := by cases I' <;> simp [isElect] at el ⊢
      have yes : MeetOk s z' = true := good
      simp [Failed,yes,checkedI,needsLane] at bad
    simp only [ok,Bool.toNat_false,Nat.add_zero] at hz past
    have next := facts.meets ok
    by_cases electedHere : g.eval ((ℓ.prog d).env t) s = some true ∧ isElect I
    · obtain ⟨hg,hel⟩ := electedHere
      obtain ⟨a,b,mask,rfl⟩ : ∃ a b mask, I = .elect a b mask := by cases I <;> simp [isElect] at hel ⊢
      obtain ⟨⟨mt,y⟩,step⟩ := took hc hg hf hv
      obtain ⟨v,pv,ev,_⟩ := elected hm hi hc step ok
      rw [ct,wp] at pv
      simp only [hg,show (Instr.elect a b mask).mask.isSome = true from rfl,
        and_self,ite_true] at next
      rw [ev,seen _ (by omega) (by omega) _ pv]
    have skipped : g.eval ((ℓ.prog d).env t) s ≠ some true ∨ isElect I = false := by
      by_cases e : g.eval ((ℓ.prog d).env t) s = some true
      · exact .inr (by simpa [e] using electedHere)
      exact .inl e
    rw [facts.elected ok skipped]
    apply start
    split at next
    · rename_i here
      by_contra pre
      have pos : s.meets = m := by omega
      obtain ⟨o,z,⟨k,j,hj⟩⟩ := facts.fires here.1 here.2
      have meet : ownAt runs t i k j = some (.meet (.meet c w m) o z) := by
        simpa [ownAt,hi,env_meet,ct,wp,pos] using hj
      obtain ⟨_,_,eq,el,-⟩ := p.site (meetIn_of_ownAt meet)
      rw [(facts.meet _ _ _ ⟨k,j,hj⟩).2.2.2.1,← env_code (d := d) t,hc] at eq
      cases eq
      exact electedHere ⟨here.1,el⟩
    omega

include hr hm in
private theorem Pick.same
    (p : Pick (ℓ := ℓ) d runs (.meet c w m) x) (le : m ≤ n)
    (q : Pick (ℓ := ℓ) d runs (.meet c w n) y) : x = y := by
  induction n using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases le.eq_or_lt with rfl | lt
    · obtain ⟨_,_,_,h₁,e₁⟩ := p.result
      obtain ⟨_,_,_,h₂,e₂⟩ := q.result
      rw [met_eq hm h₁ h₂,e₂] at e₁
      exact (Option.some.inj e₁).symm
    obtain ⟨_,u,ct,wp,i,s,run,live,count,prev⟩ := q.supplier hr hm
    have ex := p.after hm (n := n) (fun j hj le z r => ih j hj le r) ct wp run
      (fun _ h => List.mem_of_mem_take h) (by simp [live,count])
      (fun h => (Nat.not_lt_zero _ h).elim) (by simpa only [live, Bool.toNat_false, Nat.add_zero, count] using lt)
    rw [ex] at prev
    exact Option.some.inj (prev.resolve_left (by simp))

include hr hm in
/-- All successful elections agree, even on a speculative suffix of a
proposed hang or across faults of other instructions during the check
for undefined behavior. -/
theorem issued_winners :
    ∃ win : Nat → Nat → Fin 32, Elections ℓ d runs
      (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val) := by
  have choose (c w : Nat) : ∃ q : Fin 32,
      ∀ m x, Pick (ℓ := ℓ) d runs (.meet c w m) x → x = q.val := by
    by_cases found : ∃ m x, Pick (ℓ := ℓ) d runs (.meet c w m) x
    · obtain ⟨m,x,p⟩ := found
      refine ⟨⟨x,(p.supplier hr hm).1⟩,?_⟩
      intro n y r
      rcases le_total m n with mn | nm
      · exact (p.same hr hm mn r).symm
      · exact r.same hr hm nm p
    · exact ⟨0,fun m x p => (found ⟨m,x,p⟩).elim⟩
  choose win good using choose
  refine ⟨win,?_⟩
  rintro t i s s' r g a b mask ⟨mt,x⟩ hi hc step live
  obtain ⟨y,p,hy,regs⟩ := elected hm hi hc step live
  obtain rfl := good _ _ _ _ p
  let q := win t.1 (t.2.val/32)
  refine ⟨q.val,q.isLt,hy,?_,?_⟩
  · exact beq_iff_eq.trans eq_comm
  · simp only [beq_iff_eq]
    rw [regs]
    change _ = ((s.set a q.val).set b (if t.2.val%32 = q.val then 1 else 0)).regs
    split_ifs <;> first | rfl | grind

theorem live_winners (h : (ℓ.prog d).Runs runs) :
    ∃ win : Nat → Nat → Fin 32, Elections ℓ d runs
      (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val) :=
  issued_winners h.later h.2.1

#print axioms issued_winners

end Lachesis.Warp
