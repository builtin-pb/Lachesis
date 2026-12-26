import Kernels.GemmFp4.Foot
import Proofs.Kit.Warp.Slots

/-! # The arguments in the first 23 instructions

The same prefix serves all sixteen control paths. Each parameter load can step, and the
returned values in the issued history give precisely the constants used in the walk. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Term Valuation State Took)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

/-- The loads of parameters: line, bytes of a word, registers, the parameter and the offset in it. -/
private def fetches : List (Nat × Nat × List Nat × Nat × Nat) := [(0,1,[8],0,2),(3,1,[11,12],0,0),(6,4,[15],0,8),(7,4,[16],0,4),
  (9,4,[18],3,4),(14,4,[23],12,0),(15,4,[24],13,0),(16,1,[25,26],14,8),(17,4,[27],14,4),(18,4,[28],14,0),(19,1,[29,30],15,8),
  (20,4,[31],15,4),(21,4,[32],15,0),(22,8,[33],20,0)]


private def first (n : Nat) : Static.Entry :=
  ⟨n,(fetches.find? (·.1 == n)).map fun (_,k,ds,q,o) =>
    .ld .weak (.sp .param) k (ds.map .lit) (.reg (.lit (262144*(q+1)+o)))⟩

private theorem common {r : Role} (ok : r.Ok) : r.legs.head.log.take 23 = (List.range 23).map first := by
  refine Role.Ok.each (P := fun r => r.legs.head.log.take 23 = (List.range 23).map first) ?_ ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro win <;> cases win <;> by_reduction

private theorem sites : fetches.all (fun (p,k,ds,i,o) =>
    text.program.body[p]? == some (none,.ld .weak (.sp .param) k ds (.imm (262144*(i+1)+o))) &&
      decide ((ds.length = 1 ∨ ds.length = 2) ∧ o < 262144)) = true := by by_reduction

private theorem layout : Warp.slots 262144 text.program = true := by by_reduction

variable {ℓ : KLaunch} {t : Thread ℓ} {d : KDecoded}

/-- Part of a zero word is zero. -/
private theorem word_zero {i n k : Nat} (z : word ℓ i n k = 0) {m l : Nat} (lo : n ≤ m) (hi : m + l ≤ n + k) : word ℓ i m l = 0 := by
  unfold word bits at z ⊢
  apply Nat.eq_of_testBit_eq
  intro b
  have := congrArg (Nat.testBit · (8*(m-n)+b)) z
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.zero_testBit,Bool.and_eq_false_iff,decide_eq_false_iff_not] at this ⊢
  by_cases small : b < 8*l
  · right
    rw [show b + 8*m = 8*(m-n)+b + 8*n by omega]
    exact this.resolve_left (by omega)
  exact .inl small


private theorem said (h : Contract ℓ d) {p k q o m : Nat} {ds : List Nat} (at_ : (p,k,ds,q,o) ∈ fetches)
    (hm' : m < ds.length) (a b u z : Nat) :
    Flow.Fits (rho ℓ a b u z 0 0) (Role.param' p)[m]?.join (word ℓ q (o+m*k) k) := by
  obtain ⟨zero,hm,hn,div⟩ := h.words
  obtain ⟨d1,m1,a1,b1⟩ := div _ (.head _)
  obtain ⟨d2,m2,a2,b2⟩ := div _ (.tail _ (.head _))
  have z {m l : Nat} (hi : m + l ≤ 12) : word ℓ 0 m l = 0 := word_zero zero (Nat.zero_le _) (by omega)

  simp only [Flow.Fits]
  intro tm hv
  clear * - at_ hv hm' hm hn d1 m1 a1 b1 d2 m2 a2 b2 z
  simp only [fetches,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at at_
  rcases at_ with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e <;>
    rcases m with _ | _ | m <;>
    simp only [Role.param',List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.join_some,
      Option.join_none,Option.mem_def,Option.some.injEq,reduceCtorEq,Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at hv ⊢ <;>
    subst tm <;> symm <;> first | exact z (by decide) | assumption | rfl

private theorem load (h : d = text.program) (ha : ℓ.Admits d) (contract : Contract ℓ d)
    {s : State} {p k q o : Nat} {ds : List Nat} (at_ : (p,k,ds,q,o) ∈ fetches)
    (pc : s.pc = p) (a b u z : Nat) :
    let i := Instr.ld .weak (.sp .param) k ds (.imm (262144*(q+1)+o))
    (∃ r y, Took ((ℓ.prog d).env t) s i r y) ∧
    ∀ r y, ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s r → Took ((ℓ.prog d).env t) s i r y →
      r.fails = false ∧ Static.Results (rho ℓ a b u z 0 0) s y i.dsts (replies i.dsts (Role.param' p)) := by
  have ok := List.all_eq_true.mp sites _ at_
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨site,len,small⟩ := ok
  rw [← h,← pc] at site
  have good : Warp.slots 262144 d := h.symm ▸ layout
  have distinct : (d.V.vars.map (·.name)).Nodup := by subst d; decide +kernel
  constructor
  · obtain ⟨ls,eq⟩ := Option.isSome_iff_exists.mp (slot_footprint (t := t) good site)
    let told : Told := ⟨fun _ => .num 0,fun _ _ => .num 0,fun _ => none⟩
    let pick : Pick := ⟨fun _ => 0,fun _ _ _ => none⟩
    simp only [Took,Instr.step,loadStep,TState.val,Option.bind_eq_bind,Option.bind_some,eq,Option.pure_def]
    exact ⟨_,_,told,pick,rfl⟩
  rintro r y agree ⟨told,pick,step⟩
  have fits (m : Nat) (lt : m < ds.length) : Flow.Fits (rho ℓ a b u z 0 0) (Role.param' p)[m]?.join
      ((told.own m).loaded k (pick.num m)) := by
    rw [slot_load good ha distinct agree site step lt,show (262144*(q+1)+o)/262144-1 = q by omega,
      show (262144*(q+1)+o)%262144 = o by omega]
    have e := said contract at_ lt a b u z
    rw [word,bits,show 2^(8*(o+m*k)) = 256^(o+m*k) by rw [Nat.pow_mul],show 2^(8*k) = 256^k by rw [Nat.pow_mul]] at e
    exact e
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at step
  obtain ⟨_,_,ls,_,rfl,rfl⟩ := step
  constructor
  · exact Bool.eq_false_iff.mpr fun bad => by
      obtain ⟨st,hst,mem⟩ := StepOut.fails_iff.mp bad
      obtain rfl := List.mem_singleton.mp hst
      obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
      cases eq
  intro bank hold
  rcases ds with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩
  · simp at len
  · exact hold.set (fits 0 (by simp)) x
  · exact (hold.set (fits 0 (by simp)) x).set (fits 1 (by simp)) y
  · simp at len

private theorem head_slot {win : Bool} {n : Nat} (lt : n < 23) :
    (tape t win)[n]? = some ((first n).slot (⟨0,0,0,0,·⟩)
      ((role t win).config false true false) (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0)) := by
  have head := common (Contract.kind_role t win)
  have len : n < (role t win).legs.head.log.length := by
    have eq := congrArg List.length head
    simp only [List.length_take,List.length_map,List.length_range] at eq
    omega
  have hn := congrArg (fun xs => xs[n]?) head
  simp only [List.getElem?_take_of_lt lt,List.getElem?_map,List.getElem?_range lt,Option.map_some] at hn
  unfold tape Nest.tape
  rw [List.getElem?_append_left (by simp only [List.length_append,Role.nest,Leg.slots,List.length_map]; omega),
      List.getElem?_append_left (by simpa only [Role.nest,Leg.slots,List.length_map] using len)]
  simp only [Role.nest,Leg.slots,List.getElem?_map,hn,Option.map_some]
  rfl

theorem after_inputs (ha : ℓ.Admits text.program) (h : Contract ℓ text.program)
    {issued : Thread ℓ → List (StepOut Loc)}
    {rs : List (StepOut Loc)} (sub : rs <+: issued t)
    (args : ∀ {i s r s'}, i < rs.length → (issued t)[i]? = some r → Valid ((ℓ.prog text.program).env t) s r s' →
      ParamOk (paramVal text.program ℓ) ((ℓ.prog text.program).env t) s r)
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs} {win : Bool}
    (after : Answers 23 t win x) : Answers 0 t win x := by
  intro n _ hn c hit prev at_
  by_cases late : 23 ≤ n
  · exact after n late hn c hit prev at_
  have eq := Option.some.inj (hit.symm.trans (head_slot (Nat.lt_of_not_ge late)))
  subst c
  intro i hi
  cases found : fetches.find? (·.1 == n) with
  | none => simp [Entry.slot,first,found] at hi
  | some p =>
    obtain ⟨line,k,ds,q,o⟩ := p
    have eq : line = n := by simpa using List.find?_some found
    subst line
    have member := List.mem_of_find?_eq_some found
    let j : Instr Nat := .ld .weak (.sp .param) k ds (.imm (262144*(q+1)+o))
    have hj : j = i := by
      simp only [Entry.slot,first,found,Option.map_some,Option.bind_some,made,carry,shut,
        Option.bind_eq_bind,Option.pure_def,Option.some.injEq,List.map_map,Function.comp_def,Term.eval] at hi
      have self : ds.map (fun n => n) = ds := List.map_id _
      rw [self] at hi
      exact hi
    subst i
    have pc : (x.st n).pc = n := at_.1
    obtain ⟨can,sound⟩ := load (t := t) rfl ha h member pc (rank t) (kind t) t.2.val (pair t)
    refine ⟨can, fun r read => ?_⟩
    obtain ⟨tail,ext⟩ := sub
    have lt := (List.getElem?_eq_some_iff.mp read).1
    have here : (issued t)[n]? = some r := by rwa [← ext,List.getElem?_append_left lt]
    have step := x.step read
    have took : Took ((ℓ.prog text.program).env t) (x.st n) j r (x.st (n+1)) := by
      have site := (List.all_eq_true.mp sites _ member)
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at site
      rw [Valid,env_code,pc,site.1] at step
      exact step
    have ok := sound r _ (args lt here step) took
    simp only [Entry.slot,first,found,Option.map_some,Option.getD_some,Role.config,Role.reply]
    exact ok

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.after_inputs
