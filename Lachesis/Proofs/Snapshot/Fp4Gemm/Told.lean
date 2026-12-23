import Proofs.Snapshot.Fp4Gemm.Kept
import Proofs.Snapshot.Fp4Gemm.View

/-! # Every record is its slot's

A launch's threads, seen through an admitted execution, pass their tapes. What it rests on beside the tapes themselves: that
each call has a step (`Steps`), that the parameters hold what the host passed (`Fetches`), and that the loads of Tensor
Memory's address return it. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {E : Type}

/-- Each call has a step from the state its thread makes it in. -/
def Steps (ℓ : KLaunch) : Prop := ∀ {t : Thread ℓ} {win : Bool} {m : Nat} {c : Slot} {s : State}, (tape t win)[m]? = some c →
  c.op ≠ none → Eligible s → Holds' (tape t win) m s → Flow.Can ((ℓ.prog program).env t) s (callAt t c.spot (data s))

/-- The lines that load Tensor Memory's address. -/
def handles : List Nat := [379,645]

/-- A parameter's load returns what the host passed. -/
def Fetches {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View ℓ runs G) : Prop :=
  ∀ {t : Thread ℓ} {win : Bool} {m : Nat} {c : Slot} {r : StepOut Loc} {w k ds a}, c ∈ tape t win →
    c.call ((v.run t).st m) = some (.ld w (.sp .param) k ds (.imm a)) → ((v.run t).st m).pc = c.spot.pc → (runs t)[m]? = some r →
    Flow.Took ((ℓ.prog program).env t) ((v.run t).st m) (.ld w (.sp .param) k ds (.imm a)) r ((v.run t).st (m+1)) →
    (∀ j ev, ownAt runs t m 0 j = some ev → ∃ e, v.name e = .own t m 0 j) →
    Said ds (Role.param' c.spot.pc) c.ρ ((v.run t).st (m+1))

section
set_option maxRecDepth 100000
/-- An election of the table is the line's own. -/
theorem vote_line {ℓ : KLaunch} {rank tid z i k p d q : Nat} {x : Nat → Nat} {m : Src Nat} (h : call ℓ rank tid z i k x p = .elect d q m) :
    m = .imm 4294967295 ∧ ∃ g, program.body[p]? = some (g,.elect d q (.imm 4294967295)) := by
  revert h
  by_lines intro h; cases h <;> exact ⟨rfl,none,by by_reduction⟩
end

/-- A shuffle writes two registers and sends a word. -/
theorem share_word {r : Role} {tid z i k p d q a : Nat} {x : Nat → Nat} {u v w : Src Nat} (h : Ranges ℓ r tid z) (small : tileOf ℓ z i < 2^25)
    (e : call ℓ r.rank tid z i k x p = .shfl .idx d q (.imm a) u v w) : d ≠ q ∧ a < 2^32 := by
  have hr := h.role.1
  have ht := h.thread
  obtain ⟨h0,h1⟩ := h.high
  obtain ⟨w0,w1⟩ := h.wide
  have cr := h.crowds
  have next : tileOf ℓ z (i+1) = tileOf ℓ z i + crowd ℓ := by simp only [tileOf]; rw [Nat.add_mul]; omega
  have a0 := Nat.mod_lt (tileOf ℓ z i) h0
  have a1 := Nat.mod_lt (tileOf ℓ z (i+1)) h0
  have b0 := Nat.mod_lt (tileOf ℓ z i / high ℓ) w0
  have b1 := Nat.mod_lt (tileOf ℓ z (i+1) / high ℓ) w0
  have c0 := (Nat.div_le_self (tileOf ℓ z i / high ℓ) (wide ℓ)).trans (Nat.div_le_self _ _)
  have c1 := (Nat.div_le_self (tileOf ℓ z (i+1) / high ℓ) (wide ℓ)).trans (Nat.div_le_self _ _)
  revert e
  by_lines intro e; cases e <;> refine ⟨by decide,?_⟩ <;> (try unfold place) <;> (try split_ifs) <;> omega

/-- The loads of the table. -/
theorem load_line {rank tid z i k p k' : Nat} {sp : Win} {ds : List Nat} {a : Src Nat} {o : Strength Rd} {x : Nat → Nat}
    (h : call ℓ rank tid z i k x p = .ld o sp k' ds a) :
    (sp = .sp .param ∧ ∃ n, a = .imm n) ∨ p = 157 ∨ p ∈ handles ∧ ∃ d ∈ [345,593], ds = [d] := by
  revert h
  by_lines
    intro h; cases h <;> first
      | exact .inl ⟨rfl,_,rfl⟩
      | exact .inr (.inl rfl)
      | exact .inr (.inr ⟨by decide,345,by decide,rfl⟩)
      | exact .inr (.inr ⟨by decide,593,by decide,rfl⟩)

/-- The loads of Tensor Memory's address among the first records return 0, where the records before them are their slots'. -/
def Handled {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View ℓ runs G) (bound : Thread ℓ → Nat)
    (wins : Thread ℓ → Bool) : Prop := ∀ t m (c : Slot), m < bound t → (tape t (wins t))[m]? = some c → c.op.isSome → c.spot.pc ∈ handles →
  (∀ m' < m, ∀ a : Slot, (tape t (wins t))[m']? = some a → a.Good (v.run t) m') →
  ∀ d, d ∈ [345,593] → (∃ w sp k a, c.call ((v.run t).st m) = some (.ld w sp k [d] a)) → ((v.run t).st (m+1)).regs d = some 0

/-- The records before `bound`, as far as they are asked to be known. -/
structure Known {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View ℓ runs G)
    (wins : Thread ℓ → Bool) (bound : Thread ℓ → Nat) : Prop where
  won : Elections ℓ program runs wins
  live : ∀ t, bound t ≤ (runs t).length
  inside : ∀ t, bound t ≤ (tape t (wins t)).length
  /-- The loads of parameters are in the execution. -/
  whole : ∀ t m, m < bound t → ∀ j ev, ownAt runs t m 0 j = some ev → ∃ e, v.name e = .own t m 0 j
  handle : Handled v bound wins
  reach : ∀ t m (c : Slot), m < bound t → (tape t (wins t))[m]? = some c → c.meets → ∀ t' : Thread ℓ,
    t.1.val = t'.1.val → t.2.val / 32 = t'.2.val / 32 → ∀ i r o ins, (runs t')[i]? = some r →
    ((v.run t').st i).meets = tally (tape t (wins t)) m → MeetR r (((ℓ.prog program).env t').meet ((v.run t').st i).meets) o ins →
    ∀ r₀ o₀ ins₀, (runs t)[m]? = some r₀ → MeetR r₀ (((ℓ.prog program).env t).meet (tally (tape t (wins t)) m)) o₀ ins₀ →
      i ≤ bound t' ∨ ∃ m' < bound t', ∃ c' : Slot, (tape t' (wins t'))[m']? = some c' ∧ c'.meets ∧
        tally (tape t' (wins t')) m' = tally (tape t (wins t)) m
  source : ∀ t m, m < bound t → ∀ l o ins, ownAt runs t m 0 0 = some (.meet l o ins) →
    (∃ w, ownAt runs t m 1 0 = some (.acc ⟨[l],.read .weak (.wait (.reached ((ℓ.prog program).env t).peers)) w⟩)) →
    (ins 0 = none → ((v.run t).st (m+1)).fault = true) → (ins 0).isSome

variable {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View ℓ runs G}
  {wins : Thread ℓ → Bool} {bound : Thread ℓ → Nat}

theorem said_nil {ds : List Nat} {ρ : Valuation} {s : State} : Said ds [] ρ s := fun _ _ _ _ h => by simp at h
theorem said_cons {d : Nat} {ds : List Nat} {x : Option Term} {xs : List (Option Term)} {ρ : Valuation} {s : State}
    (here : ∀ t, x = some t → s.regs d = some (t.eval ρ)) (rest : Said ds xs ρ s) : Said (d :: ds) (x :: xs) ρ s
  | 0, _, t, hd, ht => by cases hd; exact here t (by simpa using ht)
  | k+1, _, _, hd, ht => rest k _ _ (by simpa using hd) (by simpa using ht)

theorem follows (h : Host ℓ) (v : View ℓ runs G) (t : Thread ℓ) (win : Bool) :
    Follows (v.run t) 0 (tape t win) fun s => s.pc = program.body.length ∧ s.fault = false :=
  (h.ranges t win).follows (v.run t) rfl (h.window t).symm (by rw [v.start]; exact h.start t win)

theorem at_slot (h : Host ℓ) (v : View ℓ runs G) (t : Thread ℓ) (win : Bool) {m : Nat} {c : Slot} (hc : (tape t win)[m]? = some c)
    (prior : ∀ m' < m, ∀ a : Slot, (tape t win)[m']? = some a → a.Good (v.run t) m') :
    c.At ((ℓ.prog program).env t) ((v.run t).st m) := by
  have := (follows h v t win).1 m c hc (by simpa using prior)
  simpa using this

/-- An election of a call is one of its slot, and so is a shuffle. -/
theorem made_kind {j : Instr Term} {ρ : Valuation} {s : State} {i : Instr Nat} (h : made j ρ s = some i) :
    (isElect i → ∃ d q a, j = .elect d q a) ∧ ((∃ md x p a u v w, i = .shfl md x p a u v w) → ∃ d q a b e f, j = .shfl .idx d q a b e f) := by
  unfold made at h
  revert h
  fun_cases carry (Term.eval ρ) (shut ρ s) j <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); (try subst_vars)
  all_goals first
    | exact ⟨fun _ => ⟨_,_,_,rfl⟩,fun ⟨_,_,_,_,_,_,_,e⟩ => by cases e⟩
    | exact ⟨fun el => (by cases el),fun _ => ⟨_,_,_,_,_,_,rfl⟩⟩
    | exact ⟨fun el => (by cases el),fun ⟨_,_,_,_,_,_,_,e⟩ => by cases e⟩

/-- What a call that is no shuffle leaves is what its slot says. -/
theorem Known.said (K : Known v wins bound) (n : Reckoned) (h : Host ℓ) (fetch : Fetches v) {t : Thread ℓ} {m : Nat} {c : Slot} {r : StepOut Loc}
    (hb : m < bound t) (hc : (tape t (wins t))[m]? = some c)
    (prior : ∀ m' < m, ∀ a : Slot, (tape t (wins t))[m']? = some a → a.Good (v.run t) m')
    (at' : c.At ((ℓ.prog program).env t) ((v.run t).st m)) (row : (runs t)[m]? = some r)
    (valid : Valid ((ℓ.prog program).env t) ((v.run t).st m) r ((v.run t).st (m+1))) (ok : ((v.run t).st (m+1)).fault = false)
    {i : Instr Nat} (hi : c.call ((v.run t).st m) = some i) (sp : spread i = false) :
    Said (Instr.dsts i) c.reply c.ρ ((v.run t).st (m+1)) ∧ (isElect i → Eligible ((v.run t).st (m+1))) := by
  have mem := List.mem_of_getElem? hc
  obtain ⟨j,hj,hm⟩ := Option.bind_eq_some_iff.mp hi
  have reply := tape_reply mem
  rw [hj,Option.map_some,Option.getD_some] at reply
  have run : Flow.Took ((ℓ.prog program).env t) ((v.run t).st m) i r ((v.run t).st (m+1)) := by
    rcases at'.steps valid with ⟨no,_⟩ | ⟨i',hi',run⟩
    · rw [hi] at no; cases no
    · obtain rfl := Option.some.inj (hi.symm.trans hi'); exact run
  have table := Option.some.inj (hi.symm.trans ((tape_call n h mem).resolve_left (by rw [hj]; simp) _))
  have none' (e : c.reply = []) : Said (Instr.dsts i) c.reply c.ρ ((v.run t).st (m+1)) := by
    rw [e]; exact said_nil
  rw [reply] at none' ⊢
  cases j with
  | shfl md d q a b e f =>
    unfold made at hm
    clear table
    cases md <;> simp only [carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at hm
    cases_type* And Exists; subst_vars; cases sp
  | elect d q a =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨m₀,_,rfl⟩ := hm
    obtain ⟨rfl,g,line⟩ := vote_line table.symm
    obtain ⟨ch,step⟩ := run
    obtain ⟨y,hy,el,_,regs⟩ := K.won row (by rw [at'.1]; exact line) step ok
    refine ⟨said_cons nofun (said_cons (fun t' ht => ?_) said_nil),fun _ => ⟨y,hy,.inr el⟩⟩
    cases ht
    rw [regs]
    simp only [Warp.set_regs,ite_true,role]
    cases wins t <;> rfl
  | mapa d a b =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨a',ha,b',hb',rfl⟩ := hm
    refine ⟨?_,fun el => by cases el⟩
    unfold Role.reply at none' ⊢
    split at none' <;> rename_i eq <;> try cases eq
    · cases ha; cases hb'
      obtain ⟨⟨⟩,step⟩ := run
      simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at step
      obtain ⟨y,hy,_,hz⟩ := step
      refine said_cons (fun t' ht => ?_) said_nil
      have two : ((ℓ.prog program).env t).mapa = mapaOf 2 := by
        change mapaOf (PTX.vol ℓ.cluster) = _
        rw [h.cluster]; rfl
      rw [two] at hy
      simp only [Term.eval] at hy
      rw [hy,Option.map_some,Option.some.injEq] at ht
      subst ht
      rw [← hz]; simp [TState.adv,TState.set,Term.eval]
    · exact none' rfl
  | ld o sp' k ds a =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨a',_,rfl⟩ := hm
    refine ⟨?_,fun el => by cases el⟩
    have ev0 := K.whole t m hb
    rcases load_line table.symm with ⟨rfl,n₀,rfl⟩ | line | ⟨line,d,hd,eq⟩
    · exact fetch mem hi at'.1 row run ev0
    · have : Role.reply (role t (wins t)) c.spot.pc (.ld o sp' k ds a) = [] := by rw [line]; rfl
      rw [this] at none' ⊢; exact none' rfl
    · have val := K.handle t m c hb hc (by rw [hj]; rfl) line prior d hd ⟨_,_,_,_,by rw [hi,← eq]⟩
      have one : Role.reply (role t (wins t)) c.spot.pc (.ld o sp' k ds a) = [some (.lit 0)] := by
        simp only [handles,List.mem_cons,List.not_mem_nil,or_false] at line
        rcases line with e | e <;> rw [e] <;> rfl
      rw [one,Instr.dsts,eq]
      exact said_cons (fun _ ht => by cases ht; exact val) said_nil
  | _ => exact ⟨none' rfl,fun el => by obtain ⟨_,_,_,e⟩ := (made_kind hm).1 el; cases e⟩

/-- **Before `bound` every record is its slot's.** -/
theorem Known.good (K : Known v wins bound) (n : Reckoned) (h : Host ℓ) (steps : Steps ℓ) (fetch : Fetches v) :
    ∀ t m (c : Slot), m < bound t → (tape t (wins t))[m]? = some c → c.Good (v.run t) m := by
  refine Lines.good (x := v.run) (tape := fun t => tape t (wins t)) (bound := bound) ⟨fun t => ?_,K.live,K.inside,fun t => ⟨_,follows h v t (wins t)⟩,?_,?_⟩
    ⟨v.met,?_,?_,K.reach,K.source⟩
  · rw [v.start]; exact ⟨rfl,0,by decide,.inl rfl⟩
  · intro t m c hb hc prior at' el
    have hold := holds n h (v.run t) (v.start t) (fun m c hc prior => at_slot h v t (wins t) hc prior) (hb.le.trans (K.inside t)) prior
    obtain ⟨_,_,body⟩ := id at'
    cases op : c.op with
    | none => simp only [op] at body; exact body.1
    | some j =>
      simp only [op] at body
      obtain ⟨_,i,_,hi,stepsOf⟩ := body
      have table := (tape_call n h (List.mem_of_getElem? hc)).resolve_left (by simp [op]) ((v.run t).st m)
      have call : c.call ((v.run t).st m) = some i := by simp [Slot.call,op,hi]
      obtain rfl := Option.some.inj (call.symm.trans table)
      obtain ⟨ch,r,z,step⟩ := steps hc (by simp [op]) el hold
      exact ⟨r,z,(stepsOf r z).mpr ⟨ch,step⟩⟩
  · intro t m c r hb hc prior at' row valid ok i hi sp
    exact K.said n h fetch hb hc prior at' row valid ok hi sp
  · intro t t' cta warp m c hc
    obtain ⟨c',hc',_,mt⟩ := same_beats (win' := wins t') n h cta warp m c hc
    exact ⟨c',hc',mt⟩
  · intro t c mem x p a u w w' s hi
    have table := Option.some.inj (hi.symm.trans ((tape_call n h mem).resolve_left (by rintro no; simp [Slot.call,no] at hi) s))
    have small := tile_small h t (tape_turn mem)
    obtain ⟨ne,lt⟩ := share_word (h.ranges t (wins t)) small table.symm
    refine ⟨ne,fun z hx hp => ?_⟩
    obtain ⟨j,hj,hm⟩ := Option.bind_eq_some_iff.mp hi
    have reply := tape_reply mem
    rw [hj,Option.map_some,Option.getD_some] at reply
    rw [reply]
    clear table
    have odd (e : (role t (wins t)).reply c.spot.pc j = []) : Said [x,p] ((role t (wins t)).reply c.spot.pc j) c.ρ z := by
      rw [e]; exact said_nil
    obtain ⟨d,q,a₀,b₀,e₀,f₀,rfl⟩ := (made_kind hm).2 ⟨_,_,_,_,_,_,_,rfl⟩
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Instr.shfl.injEq] at hm
    obtain ⟨a₁,ha,_,_,_,_,_,_,_,rfl,rfl,rfl,_⟩ := hm
    cases a₀ with
    | reg t₀ =>
      simp only [shut,Option.some.injEq,Src.imm.injEq] at ha
      exact said_cons (fun _ ht => by cases ht; rw [hx,ha,Nat.mod_eq_of_lt lt]) (said_cons (fun _ ht => by cases ht; exact hp) said_nil)
    | _ => exact odd rfl

end Lachesis.Fp4
