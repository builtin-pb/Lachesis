import Proofs.Snapshot.Fp4Gemm.Static.Tape
import Proofs.Snapshot.Shared.Project.Divergence
import Proofs.Snapshot.Shared.Project.Shuffle

/-! # A warp whose lanes hold the same tape of meetings never fails one

The lanes of a warp need not pass the same lines, but where their tapes list the same meetings with the same operands, each
meeting finds every lane at its line. Lanes are compared at a meeting's number, not at a record: below that number all
lanes are on their tapes, so what any of them offers there is what its tape says. -/
namespace Lachesis.Static
open Flow Warp Project Front

/-- An operand that is a number. -/
def fixed : Src Nat → Bool | .imm _ => true | _ => false

/-- A call that meets the warp, with nothing left to read: what it offers is the same in every state. -/
def firm : Instr Nat → Bool
  | .shfl .idx _ _ a (.imm 0) (.imm 31) (.imm 4294967295) => fixed a
  | .elect _ _ (.imm 4294967295) | .tcWait _ | .relinquish | .cluArrive _ | .cluWait => true
  | .bar a n .sync | .alloc a n | .dealloc a n => fixed a && fixed n
  | .tcLd _ _ _ a _ _ => fixed a
  | _ => false

theorem firm.arg {L : Type} {e e' : Env Nat L} {s s' : State} {i : Instr Nat} (h : firm i) : argOf e s i = argOf e' s' i := by
  have at' {a : Src Nat} (h : fixed a) : s.val e a = s'.val e' a := by cases a <;> first | rfl | cases h
  unfold firm at h
  split at h <;> try simp only [Bool.and_eq_true] at h
  · simp only [argOf,at' h]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [argOf,TState.barId,at' h.1]
  · simp only [argOf,at' h.1,at' h.2]
  · simp only [argOf,at' h.1,at' h.2]
  · simp only [argOf,at' h]
  · cases h

/-- Whether a slot meets the warp. -/
def Slot.meets (c : Slot) : Bool := c.op.any (·.mask.isSome)

/-- Two slots that meet with one call. -/
def Slot.Matches (c c' : Slot) : Prop := c.spot.pc = c'.spot.pc ∧ ∃ i, firm i ∧ ∀ s, (∃ j, c.op = some j ∧ made j c.ρ s = some i) ∧
  ∃ j, c'.op = some j ∧ made j c'.ρ s = some i

/-- How many slots meet before the `m`-th. -/
def tally (τ : List Slot) (m : Nat) : Nat := (τ.take m).countP Slot.meets

theorem tally_succ {τ : List Slot} {m : Nat} {c : Slot} (h : τ[m]? = some c) : tally τ (m+1) = tally τ m + c.meets.toNat := by
  rw [tally,List.take_add_one,h,List.countP_append,tally]
  cases e : c.meets <;> simp [e]

theorem tally_mono {τ : List Slot} {m n : Nat} (h : m ≤ n) : tally τ m ≤ tally τ n := by
  unfold tally
  exact List.Sublist.countP_le (List.take_sublist_take_left h)

/-- The `n`-th meeting of a tape. -/
theorem tally_find {τ : List Slot} {n : Nat} {c : Slot} (h : (τ.filter Slot.meets)[n]? = some c) :
    ∃ m, τ[m]? = some c ∧ tally τ m = n ∧ c.meets := by
  induction τ generalizing n with
  | nil => simp at h
  | cons a τ ih =>
    by_cases ha : a.meets
    · rw [List.filter_cons_of_pos ha] at h
      cases n with
      | zero => cases h; exact ⟨0,rfl,rfl,ha⟩
      | succ n =>
        obtain ⟨m,hm,ht,hc⟩ := ih (by simpa using h)
        exact ⟨m+1,by simpa using hm,by simp only [tally,List.take_succ_cons,List.countP_cons_of_pos ha]; simp only [tally] at ht; omega,hc⟩
    · rw [List.filter_cons_of_neg ha] at h
      obtain ⟨m,hm,ht,hc⟩ := ih h
      exact ⟨m+1,by simpa using hm,by simp only [tally,List.take_succ_cons,List.countP_cons_of_neg ha]; exact ht,hc⟩

theorem tally_at {τ : List Slot} {m : Nat} {c : Slot} (h : τ[m]? = some c) (hc : c.meets) : (τ.filter Slot.meets)[tally τ m]? = some c := by
  induction τ generalizing m with
  | nil => simp at h
  | cons a τ ih =>
    cases m with
    | zero => cases h; simp [tally,List.filter_cons_of_pos hc]
    | succ m =>
      have := ih (by simpa using h)
      by_cases ha : a.meets
      · rw [List.filter_cons_of_pos ha]; simpa [tally,List.countP_cons_of_pos ha] using this
      · rw [List.filter_cons_of_neg ha]; simpa [tally,List.countP_cons_of_neg ha] using this

/-- A lane the elections of the warp can still pick. -/
def Eligible (s : State) : Prop := ∃ z < 32, s.elected = none ∨ s.elected = some z

/-- A slot's call at a state, with numbers for operands. -/
def Slot.call (c : Slot) (s : State) : Option (Instr Nat) := c.op.bind (made · c.ρ s)

/-- A shuffle that sends the first lane's value. -/
def spread : Instr Nat → Bool | .shfl .. => true | _ => false

section
variable {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State} {r : StepOut L} {c : Slot} {i : Instr Nat}

theorem Slot.call_meets (h : c.call s = some i) : i.mask.isSome = c.meets := by
  obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Slot.meets,hj,Option.any_some]; exact carry_mask h

omit [DecidableEq L] in
/-- The step of a slot without a call, and of one with a call. -/
theorem Slot.At.steps (h : c.At e s) (v : Valid e s r z) : (c.call s = none ∧ c.meets = false ∧ r = ⟨[],[]⟩) ∨
    ∃ i, c.call s = some i ∧ Took e s i r z := by
  obtain ⟨_,_,body⟩ := h
  cases hop : c.op with
  | none =>
    simp only [hop] at body
    exact .inl ⟨by simp [Slot.call,hop],by simp [Slot.meets,hop],body.2 _ _ v⟩
  | some j =>
    simp only [hop] at body
    obtain ⟨_,i,_,hi,steps⟩ := body
    exact .inr ⟨i,by simp [Slot.call,hop,hi],(steps _ _).mp v⟩

/-- A slot that does not meet does not fail. -/
theorem Slot.At.calm (h : c.At e s) (v : Valid e s r z) (quiet : c.meets = false) : z.fault = false := by
  by_contra bad
  rw [Bool.not_eq_false] at bad
  rcases h.steps v with ⟨_,_,rfl⟩ | ⟨i,hi,n,step⟩
  · obtain ⟨_,_,_,_,_,_,⟨k,j,m⟩,_⟩ := step_fault v bad
    simp at m
  · obtain ⟨_,_,_,mask,_⟩ := instr_fault v.fault step bad
    rw [Slot.call_meets hi,quiet] at mask; cases mask

theorem Slot.At.counts (h : c.At e s) (v : Valid e s r z) (ok : z.fault = false) : z.meets = s.meets + c.meets.toNat := by
  rcases h.steps v with ⟨_,none',rfl⟩ | ⟨i,hi,n,step⟩
  · obtain ⟨_,g,i,site,f⟩ := stepFacts v
    rw [f.meets ok,none']
    by_cases fire : g.eval e s = some true ∧ i.mask.isSome
    · obtain ⟨o,ins,k,j,h⟩ := f.fires fire.1 fire.2
      simp at h
    · rw [ite_eq_right fire]; rfl
  · rw [(instr_facts (g := none) rfl step).meets ok,← Slot.call_meets hi]
    cases i.mask.isSome <;> simp [Guard.eval]

/-- What a slot offers. -/
theorem Slot.At.offers (h : c.At e s) (v : Valid e s r z) {l : L} {o : Offer} {ins : Offers} (m : MeetR r l o ins) :
    c.meets ∧ l = e.meet s.meets ∧ o.site = c.spot.pc ∧ ∃ i, c.call s = some i ∧ (checkedI i → argOf e s i = some o.arg) := by
  rcases h.steps v with ⟨_,_,rfl⟩ | ⟨i,hi,n,step⟩
  · obtain ⟨k,j,m⟩ := m; simp at m
  obtain ⟨a,_,b,d,f⟩ := (instr_facts (g := none) rfl step).meet _ _ _ m
  exact ⟨(Slot.call_meets hi).symm.trans a,b,d.trans h.1,i,hi,f⟩

theorem Slot.At.fires (h : c.At e s) (v : Valid e s r z) (yes : c.meets) : ∃ o ins, MeetR r (e.meet s.meets) o ins := by
  rcases h.steps v with ⟨_,no,_⟩ | ⟨i,hi,n,step⟩
  · rw [no] at yes; cases yes
  exact (instr_facts (g := none) rfl step).fires rfl ((Slot.call_meets hi).trans yes)

omit [DecidableEq L] in
/-- The first lane's value goes to all. -/
theorem spreads {x p a : Nat} (h : Took e s (.shfl .idx x p (.imm a) (.imm 0) (.imm 31) (.imm 4294967295)) r z) (hf : s.fault = false) :
    ∃ ins v, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet s.meets) ⟨s.pc,a % 2^32⟩ ins) ∧
      (MeetOk s ins → (r.own[1]?).bind (·[0]?) = some (.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached e.peers)) v⟩) ∧
        (ins 0 = none → z.fault = true) ∧ ∀ o, ins 0 = some o → z.fault = false ∧ z.elected = s.elected ∧
          (x ≠ p → z.regs x = some o.arg) ∧ z.regs p = some 1) := by
  obtain ⟨⟨ins,v,b⟩,h⟩ := h
  have source : shflSrc .idx e.lane 0 31 = (0,true) := shflSrc_idx_last (b := 0) rfl rfl
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,meetStep,Instr.mask,source,Option.pure_def,
    Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,_,h⟩ := h
  refine ⟨ins,b,?_⟩
  by_cases all : MeetOk s ins
  · simp only [all,Bool.and_self,ite_true] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    refine ⟨rfl,fun _ => ⟨rfl,fun none => by simp [none],fun o got => ?_⟩⟩
    refine ⟨by simp [got,hf,TState.adv,TState.set],by simp [got,TState.adv,TState.set],fun ne => by simp [got,TState.adv,TState.set,ne],
      by simp [got,TState.adv,TState.set]⟩
  · simp only [Bool.not_eq_true] at all
    simp only [all,Bool.and_true,Bool.false_eq_true,ite_false] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨rfl,fun yes => Bool.noConfusion (all.symm.trans yes)⟩
end

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}

/-- What is asked of the slots before `bound` in every thread's run, meetings aside. -/
structure Lines (x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)) (tape : Fin ℓ.nctas × Fin ℓ.nthreads → List Slot)
    (bound : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) : Prop where
  first : ∀ t, ((x t).st 0).meets = 0 ∧ Eligible ((x t).st 0)
  live : ∀ t, bound t ≤ (runs t).length
  inside : ∀ t, bound t ≤ (tape t).length
  follows : ∀ t, ∃ Q, Follows (x t) 0 (tape t) Q
  /-- A slot steps when its thread comes to it. -/
  ready : ∀ t m (c : Slot), m < bound t → (tape t)[m]? = some c →
    (∀ m' < m, ∀ a : Slot, (tape t)[m']? = some a → a.Good (x t) m') → c.At ((ℓ.prog d).env t) ((x t).st m) →
    Eligible ((x t).st m) → Ready ((ℓ.prog d).env t) ((x t).st m)
  /-- Its outcome is as said, unless it is a shuffle. -/
  told : ∀ t m (c : Slot) r, m < bound t → (tape t)[m]? = some c →
    (∀ m' < m, ∀ a : Slot, (tape t)[m']? = some a → a.Good (x t) m') → c.At ((ℓ.prog d).env t) ((x t).st m) →
    (runs t)[m]? = some r → Valid ((ℓ.prog d).env t) ((x t).st m) r ((x t).st (m+1)) → ((x t).st (m+1)).fault = false →
    (∀ i, c.call ((x t).st m) = some i → spread i = false → Said (Instr.dsts i) c.reply c.ρ ((x t).st (m+1)) ∧
      (isElect i → Eligible ((x t).st (m+1))))

/-- What is asked of the meetings before `bound`. -/
structure Meets (x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)) (tape : Fin ℓ.nctas × Fin ℓ.nthreads → List Slot)
    (bound : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) : Prop where
  met : (ℓ.prog d).Met runs
  /-- The lanes of a warp meet at the same lines with the same operands. -/
  same : ∀ t t' : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = t'.1.val → t.2.val / 32 = t'.2.val / 32 → ∀ (n : Nat) (c : Slot),
    ((tape t).filter Slot.meets)[n]? = some c → ∃ c' : Slot, ((tape t').filter Slot.meets)[n]? = some c' ∧ c.Matches c'
  /-- A shuffle leaves what the lanes offer. -/
  moved : ∀ t, ∀ c ∈ tape t, ∀ x p a u v w s, c.call s = some (.shfl .idx x p (.imm a) u v w) → x ≠ p ∧
    ∀ z : State, z.regs x = some (a % 2^32) → z.regs p = some 1 → Said [x,p] c.reply c.ρ z
  /-- An offer to one of these meetings was made by a lane that had come that far. -/
  reach : ∀ t m (c : Slot), m < bound t → (tape t)[m]? = some c → c.meets → ∀ t' : Fin ℓ.nctas × Fin ℓ.nthreads,
    t.1.val = t'.1.val → t.2.val / 32 = t'.2.val / 32 → ∀ i r o ins, (runs t')[i]? = some r →
    ((x t').st i).meets = tally (tape t) m → MeetR r (((ℓ.prog d).env t').meet ((x t').st i).meets) o ins →
    ∀ r₀ o₀ ins₀, (runs t)[m]? = some r₀ → MeetR r₀ (((ℓ.prog d).env t).meet (tally (tape t) m)) o₀ ins₀ →
      i ≤ bound t' ∨ ∃ m' < bound t', ∃ c' : Slot, (tape t')[m']? = some c' ∧ c'.meets ∧ tally (tape t') m' = tally (tape t) m
  /-- A shuffle's source has come, where the wait returned. -/
  source : ∀ t m, m < bound t → ∀ l o ins, ownAt runs t m 0 0 = some (.meet l o ins) →
    (∃ v, ownAt runs t m 1 0 = some (.acc ⟨[l],.read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩)) →
    (ins 0 = none → ((x t).st (m+1)).fault = true) → (ins 0).isSome

variable {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)} {tape : Fin ℓ.nctas × Fin ℓ.nthreads → List Slot}
  {bound : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}

/-- An offer is a valid record's. -/
theorem offer_valid {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} {i : Nat} {r : StepOut L} {l : L} {o : Offer} {ins : Offers}
    (row : rs[i]? = some r) (m : MeetR r l o ins) : Valid e (x.st i) r (x.st (i+1)) := by
  rcases x.step row with v | ⟨_,rfl,_⟩
  · exact v
  obtain ⟨k,j,m⟩ := m; simp at m

/-- **The lanes of a warp agree.** Before `bound` every record is its slot's. -/
theorem Lines.good (L : Lines x tape bound) (M : Meets x tape bound) :
    ∀ t m (c : Slot), m < bound t → (tape t)[m]? = some c → c.Good (x t) m := by
  have on (t) (m) (c : Slot) (hm : (tape t)[m]? = some c) (prior : ∀ m' < m, ∀ a : Slot, (tape t)[m']? = some a → a.Good (x t) m') :
      c.At ((ℓ.prog d).env t) ((x t).st m) := by
    obtain ⟨Q,f⟩ := L.follows t
    have := f.1 m c hm (by simpa using prior)
    simpa using this
  -- on a stretch of good slots the count is the tape's
  have here (t) (m) (hm : m ≤ bound t) (prior : ∀ m' < m, ∀ a : Slot, (tape t)[m']? = some a → a.Good (x t) m') :
      ((x t).st m).meets = tally (tape t) m ∧ Eligible ((x t).st m) := by
    induction m with
    | zero => exact L.first t
    | succ m ih =>
      obtain ⟨c,hc⟩ : ∃ c, (tape t)[m]? = some c := ⟨_,List.getElem?_eq_getElem (by have := L.inside t; omega)⟩
      have pre : ∀ m' < m, ∀ a : Slot, (tape t)[m']? = some a → a.Good (x t) m' := fun m' h => prior m' (by omega)
      obtain ⟨a,b⟩ := ih (by omega) pre
      have at' := on t m c hc pre
      obtain ⟨r,row,v,ok,-⟩ := prior m (by omega) c hc
      refine ⟨by rw [at'.counts v ok,a,tally_succ hc],?_⟩
      rcases at'.steps v with ⟨hn,quiet,_⟩ | ⟨i,hi,n,step⟩
      · obtain ⟨_,g,i,site,f⟩ := stepFacts v
        have : g.eval ((ℓ.prog d).env t) ((x t).st m) ≠ some true ∨ isElect i = false := by
          by_contra! both
          obtain ⟨fire,el⟩ := both
          have mask : i.mask.isSome := by cases i <;> first | rfl | (simp [isElect] at el)
          have up := f.meets ok
          rw [at'.counts v ok,quiet,ite_eq_left ⟨fire,mask⟩] at up
          simp at up
        have := f.elected ok this
        unfold Eligible; rw [this]; exact b
      · by_cases el : isElect i
        · exact (L.told t m c r (by omega) hc pre at' row v ok i hi (by cases i <;> first | rfl | (simp [isElect] at el))).2 el
        have := (instr_facts (g := none) rfl step).elected ok (.inr (by simpa using el))
        unfold Eligible; rw [this]; exact b
  suffices S : ∀ n t m (c : Slot), m < bound t → (tape t)[m]? = some c → tally (tape t) (m+1) ≤ n → c.Good (x t) m from
    fun t m c hb hm => S _ t m c hb hm le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro t m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c hb hm le
  have prior : ∀ m' < m, ∀ a : Slot, (tape t)[m']? = some a → a.Good (x t) m' :=
    fun m' lt a ha => ih m' lt a (by omega) ha ((tally_mono (by omega)).trans le)
  have at' := on t m c hm prior
  obtain ⟨count,elig⟩ := here t m hb.le prior
  obtain ⟨r,row⟩ : ∃ r, (runs t)[m]? = some r := ⟨_,List.getElem?_eq_getElem (hb.trans_le (L.live t))⟩
  have v := (L.ready t m c hb hm prior at' elig).valid ((x t).step row)
  have say := L.told t m c r hb hm prior at' row v
  by_cases meet : c.meets
  swap
  · have ok := at'.calm v (by simpa using meet)
    refine ⟨_,row,v,ok,fun i hi => (say ok i hi ?_).1⟩
    have := Slot.call_meets hi
    cases i <;> first | rfl | (simp only [meet] at this; cases this)
  -- the call, the same in every lane
  obtain ⟨c₀,h₀,_,i,hard,all⟩ := M.same t t rfl rfl _ _ (tally_at hm meet)
  have hi : c.call ((x t).st m) = some i := by
    obtain ⟨⟨j,hj,h⟩,_⟩ := all ((x t).st m)
    simp [Slot.call,hj,h]
  have took' : Took ((ℓ.prog d).env t) ((x t).st m) i r ((x t).st (m+1)) := by
    rcases at'.steps v with ⟨no,_⟩ | ⟨i',hi',step⟩
    · rw [hi] at no; cases no
    · obtain rfl := Option.some.inj (hi.symm.trans hi'); exact step
  have offered : ∀ l o ins, MeetR r l o ins → ∀ q o', ins q = some o' →
      o'.site = c.spot.pc ∧ (checkedI i → argOf ((ℓ.prog d).env t) ((x t).st m) i = some o'.arg) := by
    intro l o ins mine q o' got
    obtain ⟨_,rfl,_,_⟩ := at'.offers v mine
    have own' := mine
    obtain ⟨k,j,mine⟩ := mine
    obtain ⟨t',i',k',j',y,ev,_⟩ := (M.met t m k j _ o ins (by simp only [ownAt,row,Option.bind_some]; exact mine) q o').mp got
    obtain ⟨r',row',ev⟩ := Option.bind_eq_some_iff.mp ev
    have theirs : MeetR r' (((ℓ.prog d).env t).meet ((x t).st m).meets) o' y := ⟨k',j',ev⟩
    have v' := offer_valid (x := x t') row' theirs
    obtain ⟨_,_,_,_,facts⟩ := stepFacts v'
    obtain ⟨_,_,loc,_⟩ := facts.meet _ _ _ theirs
    have same : ((ℓ.prog d).env t').meet ((x t').st i').meets = ((ℓ.prog d).env t).meet ((x t).st m).meets := loc.symm
    rw [Warp.env_meet,Warp.env_meet] at loc
    obtain ⟨cta,warp,meets⟩ := Loc.meet.inj loc
    rw [← same] at theirs
    obtain ⟨c₂,h₂,pc₂,i₂,firm₂,both⟩ := M.same t t' cta warp _ _ (tally_at hm meet)
    obtain ⟨m₂,hm₂,tal₂,meet₂⟩ := tally_find h₂
    -- the lane's `n`-th meeting is the one it offers
    have pre₂ : ∀ m' < m₂, m' < bound t' → ∀ a : Slot, (tape t')[m']? = some a → a.Good (x t') m' := fun m' lt lb a ha =>
      IH (tally (tape t) m) (by rw [tally_succ hm,meet] at le; simp at le; omega) t' m' a lb ha
        ((tally_mono (by omega)).trans tal₂.le)
    have far := M.reach t m c hb hm meet t' cta warp i' r' o' y row' (by rw [← meets,count]) theirs r o ins row (count ▸ own')
    have at₂ : i' = m₂ := by
      have near : i' ≤ bound t' ∨ m₂ < bound t' := far.imp id fun ⟨m',lb,c',hc',mc',tm'⟩ => by
        have : m' = m₂ := by
          rcases lt_trichotomy m' m₂ with lt | eq | gt
          · have := tally_mono (τ := tape t') (show m'+1 ≤ m₂ from lt)
            rw [tally_succ hc',mc'] at this; simp at this; omega
          · exact eq
          · have := tally_mono (τ := tape t') (show m₂+1 ≤ m' from gt)
            rw [tally_succ hm₂,meet₂] at this; simp at this; omega
        omega
      rcases lt_trichotomy i' m₂ with lt | eq | gt
      · have lb : i' ≤ bound t' := by omega
        obtain ⟨c₃,hc₃⟩ : ∃ c, (tape t')[i']? = some c :=
          ⟨_,List.getElem?_eq_getElem (lt.trans (List.getElem?_eq_some_iff.mp hm₂).1)⟩
        have good := fun m' (l : m' < i') => pre₂ m' (by omega) (by omega)
        have three := (on t' i' c₃ hc₃ good).offers v' theirs
        have := (here t' i' lb good).1
        have up := tally_mono (τ := tape t') (show i'+1 ≤ m₂ from lt)
        rw [tally_succ hc₃,three.1] at up; simp at up; omega
      · exact eq
      · have lb : m₂ < bound t' := by omega
        have good := fun m' (l : m' < m₂) => pre₂ m' l (by omega)
        have two := on t' m₂ c₂ hm₂ good
        obtain ⟨cnt,el⟩ := here t' m₂ lb.le good
        have live := (List.getElem?_eq_some_iff.mp row').1
        have row₂ := List.getElem?_eq_getElem (show m₂ < (runs t').length by omega)
        have v₂ := (L.ready t' m₂ c₂ lb hm₂ good two el).valid ((x t').step row₂)
        obtain ⟨_,_,off⟩ := two.fires v₂ meet₂
        have up := ((valid_meets v₂).2 _ _ _ off).2
        have mono := Trace.counts (x := x t') (show m₂+1 ≤ i' from gt) live.le
        simp only [Trace.issuedCount,v'.fault,Bool.toNat_false,Nat.add_zero] at mono
        omega
    subst at₂
    have good : ∀ m' < i', ∀ a : Slot, (tape t')[m']? = some a → a.Good (x t') m' := fun m' l => pre₂ m' l (by
      rcases far with far | ⟨m',lb,c',hc',mc',tm'⟩
      · omega
      · have : ¬m' < i' := fun lt => by
          have := tally_mono (τ := tape t') (show m'+1 ≤ i' from lt)
          rw [tally_succ hc',mc'] at this; simp at this; omega
        by_contra! no
        omega)
    obtain ⟨_,_,site,i₃,hi₃,arg⟩ := (on t' i' c₂ hm₂ good).offers v' theirs
    refine ⟨site.trans pc₂.symm,fun ck => ?_⟩
    obtain ⟨⟨j₁,hj₁,h₁⟩,j₂,hj₂,h₂⟩ := both ((x t).st m)
    obtain ⟨_,j₃,hj₃,h₃⟩ := both ((x t').st i')
    obtain rfl : i₂ = i := Option.some.inj ((show c.call ((x t).st m) = some i₂ by simp [Slot.call,hj₁,h₁]).symm.trans hi)
    obtain rfl : i₂ = i₃ := Option.some.inj ((show c₂.call ((x t').st i') = some i₂ by simp [Slot.call,hj₃,h₃]).symm.trans hi₃)
    rw [firm.arg firm₂,arg ck]
  have here' := on t m c hm prior
  have site : ((x t).st m).pc = c.spot.pc := here'.1
  -- so the meeting does not fail
  have agreed : ∀ l o ins, MeetR r l o ins → MeetOk ((x t).st m) ins := fun l o ins mine => by
    unfold MeetOk Offers.all
    refine List.all_eq_true.mpr fun q _ => ?_
    cases got : ins q with
    | none => rfl
    | some o' => simp [(offered l o ins mine q o' got).1,site]
  by_cases sp : spread i
  · -- a shuffle: the first lane's value, which is every lane's
    obtain ⟨y,p,a,rfl⟩ : ∃ y p a, i = .shfl .idx y p (.imm a) (.imm 0) (.imm 31) (.imm 4294967295) := by
      unfold firm at hard
      split at hard <;> first | cases sp | skip
      · rename_i a; cases a <;> first | exact ⟨_,_,_,rfl⟩ | cases hard
      · cases hard
    obtain ⟨ins,w,meeting,then'⟩ := spreads took' at'.2.1
    obtain ⟨wait,none',some'⟩ := then' (agreed _ _ ins ⟨0,0,meeting⟩)
    have mine : ownAt runs t m 0 0 = some (.meet (((ℓ.prog d).env t).meet ((x t).st m).meets) ⟨((x t).st m).pc,a % 2^32⟩ ins) := by simp only [ownAt,row,Option.bind_some]; exact meeting
    obtain ⟨o,got⟩ := Option.isSome_iff_exists.mp (M.source t m hb _ _ ins mine ⟨w,by simp only [ownAt,row,Option.bind_some]; exact wait⟩ none')
    obtain ⟨ok,_,val,yes⟩ := some' o got
    obtain ⟨ne,said⟩ := M.moved t c (List.mem_of_getElem? hm) _ _ _ _ _ _ _ hi
    have arg := (offered _ _ ins ⟨0,0,meeting⟩ 0 o got).2 rfl
    simp only [argOf,TState.val,Option.map_some,Option.some.injEq] at arg
    refine ⟨_,row,v,ok,fun i' hi' => ?_⟩
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    exact said _ (by rw [val ne,arg]) yes
  · have ok : ((x t).st (m+1)).fault = false := by
      by_contra bad
      rw [Bool.not_eq_false] at bad
      obtain ⟨n₀,step⟩ := took'
      obtain ⟨_,v₀,ins,_,mine,arg,failed⟩ := instr_fault at'.2.1 step bad
      rcases failed with mis | ⟨ck,mis⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨⟨need,_⟩,_⟩
      · exact Bool.noConfusion (mis.symm.trans (agreed _ _ ins mine))
      · have : ArgOk v₀ ins := by
          unfold ArgOk Offers.all
          refine List.all_eq_true.mpr fun q _ => ?_
          cases got : ins q with
          | none => rfl
          | some o' => simp [Option.some.inj (((offered _ _ ins mine q o' got).2 ck).symm.trans (arg ck))]
        exact Bool.noConfusion (mis.symm.trans this)
      · cases hard
      · cases hard
      · cases i <;> first | exact sp rfl | (cases need; done) | cases hard
    exact ⟨_,row,v,ok,fun i' hi' => (say ok i' hi' (by
      obtain rfl := Option.some.inj (hi.symm.trans hi'); simpa using sp)).1⟩

end Lachesis.Static
