import Proofs.Snapshot.Fp4Gemm.Fetch
import Proofs.Snapshot.Fp4Gemm.Ready
import Proofs.Snapshot.Fp4Gemm.ByRoles

/-! # Every call has its step

The cluster barrier's six halves stand in the head, in order (`half_at`), so each comes at the count it needs; and the loaders' cache
policy is made in the head. With that every call of a tape has a step (`steps_all`). A record whose predecessors are their slots' is what
its own slot's call leaves (`Told.slot`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

/-- The lines of the cluster barrier's halves, in the order a thread passes them. -/
def halfLines : List Nat := [97,98,115,116,125,156]

/-- They are the head's, and no other leg has a half. -/
theorem Role.Ok.halves {r : Role} (ok : r.Ok) : (((r.legs.head.log.filter fun a => a.op.any isHalf).map (·.pc) == halfLines) &&
    r.legs.logs.tail.all fun l => l.log.all fun a => !(a.op.any isHalf)) = true := by by_roles ok

/-- The loaders' cache policy is used past the head, which creates it at line 189. -/
theorem Role.Ok.policies {r : Role} (ok : r.Ok) : ((r.legs.head.log.all fun a => !([256,265,278,290,300].contains a.pc)) &&
    ((r.legs.head.log.any fun a => a.pc == 189) || r.legs.logs.all fun l => l.log.all fun a => !([256,265,278,290,300].contains a.pc))) = true := by
  by_roles ok

/-- The `i`-th element of a filtered list, and where it stood. -/
theorem filter_at {p : Slot → Bool} {τ : List Slot} {i : Nat} {c : Slot} :
    (τ.filter p)[i]? = some c ↔ p c ∧ ∃ m, τ[m]? = some c ∧ (τ.take m).countP p = i := by
  induction τ generalizing i with
  | nil => simp
  | cons a τ ih =>
    rw [← Nat.or_exists_add_one (p := fun m => (a :: τ)[m]? = some c ∧ ((a :: τ).take m).countP p = i)]
    by_cases ha : p a <;> cases i <;> simp [ha,ih]
    · rintro rfl; exact ha
    · exact fun yes e => (ha (e ▸ yes)).elim

/-- A tape is its head and slots of later parts. -/
theorem tape_split (t : Thread ℓ) (win : Bool) : ∃ rest, tape t win =
    (role t win).legs.head.slots (⟨0,0,0,0,·⟩) ((role t win).config false true false) (rho ℓ (role t win).rank (role t win).w t.2.val (pair t) 0 0) ++ rest ∧
    ∀ c ∈ rest, 0 < c.spot.part := by
  have P := (Host.kind_role t win).placed ℓ t.2.val (pair t)
  refine ⟨(List.range (turns ℓ (pair t))).flatMap ((role t win).nest ℓ t.2.val (pair t)).turn ++ ((role t win).nest ℓ t.2.val (pair t)).tail,
    by rw [← List.append_assoc]; rfl,fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
    rcases Nest.mem_turn.mp hc with hc | ⟨k,_,hc⟩ | hc
    · rw [P.before i c hc]; exact Nat.one_pos
    · rw [P.body i k c hc]; exact Nat.one_pos
    · rw [P.after i c hc]; exact Nat.one_pos
  · rw [P.tail c hc]; decide

/-- A slot of the first part is an entry of the head. -/
theorem head_slot {c : Slot} (hc : c ∈ tape t win) (part : c.spot.part = 0) :
    ∃ a ∈ (role t win).legs.head.log, c.spot = ⟨0,0,0,0,a.pc⟩ ∧ c.op = a.op := by
  obtain ⟨l,place,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  cases S <;> first | exact ⟨a,ha,rfl,rfl⟩ | cases part

/-- An entry of the head is a slot of the tape. -/
theorem head_has {b : Entry} (hb : b ∈ (role t win).legs.head.log) :
    ∃ (m : Nat) (c : Slot), (tape t win)[m]? = some c ∧ c.spot = ⟨0,0,0,0,b.pc⟩ ∧ c.op = b.op := by
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp (Nest.mem_tape.mpr (.inl (List.mem_map.mpr ⟨b,hb,rfl⟩)) :
    b.slot (⟨0,0,0,0,·⟩) ((role t win).config false true false) (rho ℓ (role t win).rank (role t win).w t.2.val (pair t) 0 0) ∈ tape t win)
  exact ⟨m,_,hm,rfl,rfl⟩

/-- **The cluster barrier's halves on a tape**: the head's six lines, in order. -/
theorem half_at {i : Nat} {p : Spot} : (halfLines.map (⟨0,0,0,0,·⟩))[i]? = some p ↔
    ∃ m c, (tape t win)[m]? = some c ∧ half c ∧ rounds (tape t win) m = i ∧ c.spot = p := by
  obtain ⟨rest,eq,later⟩ := tape_split t win
  have ok := (Host.kind_role t win).halves
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  have none' : rest.filter half = [] := by
    refine List.filter_eq_nil_iff.mpr fun a ha => ?_
    have part := later a ha
    obtain ⟨l,place,S,b,hb,_,_,_,rfl⟩ := tape_slot (t := t) (win := win) (by rw [eq]; exact List.mem_append_right _ ha)
    have hl : l ∈ (role t win).legs.logs.tail := by cases S <;> first | (simp [Legs.logs]; done) | cases part
    simpa [half,Entry.slot] using List.all_eq_true.mp (List.all_eq_true.mp ok.2 l hl) b hb
  have all : ((tape t win).filter half).map (·.spot) = halfLines.map (⟨0,0,0,0,·⟩) := by
    rw [eq,List.filter_append,none',List.append_nil,← ok.1,Leg.slots,List.filter_map,List.map_map,List.map_map]; rfl
  rw [← all,List.getElem?_map,Option.map_eq_some_iff]
  simp only [filter_at,rounds]
  exact ⟨fun ⟨c,⟨yes,m,hm,n⟩,e⟩ => ⟨m,c,hm,yes,n,e⟩,fun ⟨m,c,hm,yes,n,e⟩ => ⟨c,⟨yes,m,hm,n⟩,e⟩⟩

theorem half_op {c : Slot} (yes : half c) : c.op.isSome := by cases e : c.op <;> simp [half,e] at yes ⊢

/-- The slot at a half's place is that half. -/
theorem half_here {m i q : Nat} {c : Slot} (line : halfLines[i]? = some q) (hc : (tape t win)[m]? = some c) (spot : c.spot = ⟨0,0,0,0,q⟩) :
    half c ∧ rounds (tape t win) m = i := by
  obtain ⟨m',c',hc',yes,count,spot'⟩ := half_at.mp (show (halfLines.map fun q => (⟨0,0,0,0,q⟩ : Spot))[i]? = _ by rw [List.getElem?_map,line]; rfl)
  obtain rfl := (sorted_index (tape_sorted t win) hc hc').2.mp (spot.trans spot'.symm)
  cases hc.symm.trans hc'
  exact ⟨yes,count⟩

/-- The half a thread comes to is its line's. -/
theorem half_round {m : Nat} {c : Slot} (hc : (tape t win)[m]? = some c) (yes : half c) :
    halfLines[rounds (tape t win) m]? = some c.spot.pc := by
  have := half_at.mpr ⟨m,c,hc,yes,rfl,rfl⟩
  rw [List.getElem?_map] at this
  obtain ⟨q,hq,e⟩ := Option.map_eq_some_iff.mp this
  rw [hq,← e]

/-- An arrival is at an even count of halves, a wait at an odd one. -/
theorem half_even {m : Nat} {c : Slot} (hc : (tape t win)[m]? = some c) (yes : half c) :
    c.spot.pc ∈ [97,115,125] ↔ rounds (tape t win) m % 2 = 0 := by
  have at' := half_round hc yes
  have lt : rounds (tape t win) m < 6 := (List.getElem?_eq_some_iff.mp at').1
  interval_cases rounds (tape t win) m <;> rw [← Option.some.inj at'] <;> decide

theorem policy_line {rank tid z i k p a : Nat} {x : Nat → Nat} (h : call ℓ rank tid z i k x p = .policy (.imm a)) :
    p ∈ [256,265,278,290,300] ∧ a = x 176 ∨ a = 0 := by
  revert h
  unfold call
  split_ifs <;> first | unfold prologue | unfold loader | unfold multiplier | unfold epilogue
  all_goals split <;> intro h <;> cases h <;> first | exact .inr rfl | exact .inl ⟨by decide,rfl⟩

theorem half_line {rank tid z i k p : Nat} {x : Nat → Nat} : (∀ o, call ℓ rank tid z i k x p = .cluArrive o → p ∈ [97,115,125]) ∧
    (call ℓ rank tid z i k x p = .cluWait → p ∉ [97,115,125]) := by
  constructor
  · unfold call
    split_ifs <;> first | unfold prologue | unfold loader | unfold multiplier | unfold epilogue
    all_goals split <;> intro _ h <;> cases h <;> decide
  · intro h mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> cases h

/-- A slot with a call makes the table's. -/
theorem call_line {c : Slot} (n : Reckoned) (h : Host ℓ) (hc : c ∈ tape t win) (some' : c.op.isSome) (s : State) :
    c.call s = some (callAt t c.spot (data s)) :=
  (tape_call n h hc).resolve_left (by rintro no; simp [no] at some') s

/-- A slot's record, valid, is of the table's call. -/
theorem slot_took (n : Reckoned) (h : Host ℓ) {rs : List (StepOut Loc)} {X : Trace ((ℓ.prog program).env t) rs} {r : StepOut Loc}
    (hc : (tape t win)[m]? = some c) (some' : c.op.isSome) (at' : c.At ((ℓ.prog program).env t) (X.st m)) (valid : Valid ((ℓ.prog program).env t) (X.st m) r (X.st (m+1))) :
    Took ((ℓ.prog program).env t) (X.st m) (callAt t c.spot (data (X.st m))) r (X.st (m+1)) := by
  rcases at'.steps valid with ⟨no,_⟩ | ⟨i,hi,run⟩
  · rw [call_line n h (List.mem_of_getElem? hc) some'] at no; cases no
  · rw [call_line n h (List.mem_of_getElem? hc) some'] at hi; cases hi; exact run

/-- A half's call is one. -/
theorem half_of {c : Slot} {s : State} {i : Instr Nat} (call : c.call s = some i) (yes : isHalf i = true) : half c := by
  have := call_half call
  cases q : half c <;> cases i <;> simp_all [isHalf,Project.Defined.halves]

/-- **Every call has its step.** -/
theorem steps_all (n : Reckoned) (h : Host ℓ) : Steps ℓ := by
  intro t win m c s hc op el hold
  have mem := List.mem_of_getElem? hc
  have call := (tape_call n h mem).resolve_left op s
  refine can h mem el ?_
  have even (yes : isHalf (callAt t c.spot (data s)) = true) := half_even hc (half_of call yes)
  rw [← hold.clu] at even
  cases e : callAt t c.spot (data s) with
  | policy a =>
    cases a with
    | imm a =>
      rcases policy_line e with ⟨line,rfl⟩ | rfl
      · have ok := (Host.kind_role t win).policies
        simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true,
          List.contains_iff_mem] at ok
        obtain ⟨l,hl,a,ha,_,pc⟩ := tape_leg mem
        obtain ⟨b,hb,made⟩ := ok.2.resolve_right fun no => no l hl a ha (pc ▸ line)
        obtain ⟨q,d,hd,sd,_⟩ := head_has hb
        have late : d.spot < c.spot := by
          rw [sd,Spot.lt_def]
          refine .inl (Nat.pos_of_ne_zero fun part => ?_)
          obtain ⟨a,ha,at',_⟩ := head_slot mem part
          rw [at'] at line; exact ok.1 a ha line
        obtain ⟨n₀,val,pol⟩ := hold.made ⟨q,(sorted_index (tape_sorted t win) hd hc).1.mp late,d,hd,by rw [sd]; exact made⟩
        simp only [Fit,data,val,Option.getD_some]; exact pol
      · exact hold.policies _ (by decide)
    | _ => trivial
  | cluArrive o => exact (even (by rw [e]; rfl)).mp (half_line.1 o e)
  | cluWait => exact Nat.mod_two_ne_zero.mp ((even (by rw [e]; rfl)).not.mp (half_line.2 e))
  | _ => trivial

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View ℓ runs G} {wins : Thread ℓ → Bool}

/-- A thread's records before the `k`-th are its slots'. -/
def Told (v : View ℓ runs G) (wins : Thread ℓ → Bool) (s : Thread ℓ) (k : Nat) : Prop :=
  ∀ m < k, ∀ a : Slot, (tape s (wins s))[m]? = some a → a.Good (v.run s) m

/-- A thread whose records before one are known has not passed its tape there. -/
theorem Told.inside (T : Told v wins s k) (h : Host ℓ) (live : k < (runs s).length) : k < (tape s (wins s)).length := by
  by_contra! out
  obtain ⟨pc,_⟩ := (follows h v s (wins s)).2 fun m a ha => by
    rw [Nat.zero_add]; exact T m ((List.getElem?_eq_some_iff.mp ha).1.trans_le out) a ha
  rw [Nat.zero_add] at pc
  obtain ⟨_,_,site,_⟩ := Issued.frame ((v.run s).step (List.getElem?_eq_getElem (out.trans_lt live)))
  rw [pc] at site
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp (show program.body[program.body.length]? = _ from site)).1

/-- A record that shows something, all before it known, is a calling slot's. -/
theorem Told.slot (T : Told v wins s k) (n : Reckoned) (h : Host ℓ) (row : (runs s)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) :
    ∃ c, (tape s (wins s))[k]? = some c ∧ c.op.isSome ∧ ((v.run s).st k).pc = c.spot.pc ∧ ((v.run s).st k).fault = false ∧
      Took ((ℓ.prog program).env s) ((v.run s).st k) (callAt s c.spot (data ((v.run s).st k))) r ((v.run s).st (k+1)) := by
  obtain ⟨c,hc⟩ : ∃ c, (tape s (wins s))[k]? = some c := ⟨_,List.getElem?_eq_getElem (T.inside h (List.getElem?_eq_some_iff.mp row).1)⟩
  have at' := at_slot h v s (wins s) hc T
  have valid : Valid ((ℓ.prog program).env s) ((v.run s).st k) r ((v.run s).st (k+1)) := by
    rcases (v.run s).step row with ok | ⟨_,no,_⟩
    · exact ok
    · exact (ne no).elim
  have some' : c.op.isSome := by
    cases op : c.op with
    | some _ => rfl
    | none =>
      rcases at'.steps valid with ⟨_,_,no⟩ | ⟨i,hi,_⟩
      · exact (ne no).elim
      · simp [Slot.call,op] at hi
  exact ⟨c,hc,some',at'.1,at'.2.1,slot_took n h hc some' at' valid⟩

end Lachesis.Fp4
