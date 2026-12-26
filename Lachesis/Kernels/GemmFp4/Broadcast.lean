import Kernels.GemmFp4.Kept
import Kernels.GemmFp4.Bulk

/-! # Shuffles and elections on the sixteen paths -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State Took)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

/-- What a call leaves is what the role says of its line. -/
theorem tape_reply {c : Slot} (hc : c ∈ tape t win) : c.reply = (c.op.map ((role t win).reply c.spot.pc)).getD [] := by
  obtain ⟨_,_,S,a,_,_,_,_,rfl⟩ := tape_slot hc
  simp only [Entry.slot,(S.one a.pc).1,Role.config]

theorem tape_turn {c : Slot} (hc : c ∈ tape t win) : c.spot.i ≤ turns ℓ (pair t) := by
  obtain ⟨_,_,S,a,_,_,_,_,rfl⟩ := tape_slot hc
  obtain ⟨_,turn,_,le,_⟩ := S.one a.pc
  exact turn.trans_le le

private theorem elect_mask {rank tid z i k p d q : Nat} {x : Nat → Nat} {m : Src Nat}
    (h : call ℓ rank tid z i k x p = .elect d q m) : m = .imm full := by
  revert h
  by_lines intro h; cases h
  all_goals rfl

private theorem share_word {r : Role} {tid z i k p d q : Nat} {x : Nat → Nat} {a u v w : Src Nat}
    (h : Ranges ℓ r tid z) (small : tileOf ℓ z i < 2^25)
    (e : call ℓ r.rank tid z i k x p = .shfl .idx d q a u v w) :
    ∃ b, a = .imm b ∧ u = .imm 0 ∧ v = .imm 31 ∧ w = .imm full ∧ b < 2^32 := by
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
  by_lines
    intro e
    cases e
  all_goals
    refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
    try unfold place
    try split_ifs
    all_goals omega

private theorem two {ρ : Valuation} {s z : State} {a p v b : Nat} {vs : List Flow.Value}
    (regs : z.regs = ((s.set a v).set p b).regs)
    (one : Flow.Fits ρ vs[0]?.join v) (two : Flow.Fits ρ vs[1]?.join b) :
    Static.Results ρ s z [a,p] (replies [a,p] vs) := by
  intro bank hold d w get
  rw [regs]
  exact ((hold.set one a).set two p) get

private theorem past_head {n : Nat} {win : Bool} {rs : List (StepOut Loc)}
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (le : n ≤ (tape t win).length)
    (past : ∀ m < n, ∀ a, (tape t win)[m]? = some a → a.Good x m) :
    min n 23 ≤ (x.st n).pc := by
  have jumps : (text.program.body.all fun gi => match gi.2 with
    | .bra p => decide (23 ≤ p)
    | .brx .. => false
    | _ => true) = true := by by_reduction
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨_,_,v,ok,_⟩ := past n (by omega) _ (List.getElem?_eq_getElem le)
    have last := ih (by omega) fun m lt => past m (by omega)
    obtain ⟨g,i,site,facts⟩ := Warp.stepFacts v
    change text.program.body[(x.st n).pc]? = some (g,i) at site
    have safe := List.all_eq_true.mp jumps _ (List.mem_of_getElem? site)
    dsimp only at safe
    have pc := facts.pc ok
    unfold Warp.nextPc at pc
    split at pc <;> try contradiction
    · have := Option.some.inj pc; simp only [decide_eq_true_eq] at safe; omega
    · have eq := Option.some.inj pc
      rw [← eq]
      exact (min_le_right _ 23).trans (show 23 ≤ text.program.body.length by decide +kernel)
    · have := Option.some.inj pc; omega

private theorem runtime {rank tid z i k p n : Nat} {f : Nat → Nat} {sp : Win}
    {ds : List Reg} {addr : Src Reg} {o : Strength Rd} (late : 23 ≤ p)
    (site : call ℓ rank tid z i k f p = .ld o sp n ds addr) : sp ≠ .sp .param := by
  revert site
  by_lines intro site; cases site
  all_goals first | omega | intro h; cases h

private def indirect : Instr Term → Bool
  | .elect .. | .shfl .. | .mapa .. | .bar .. | .tcWait .. | .policy .. | .cluWait | .cluArrive ..
  | .alloc .. | .dealloc .. | .relinquish | .tcLd .. | .ld .. | .cpBulk .. => true
  | _ => false

private theorem indirect_of {j : Instr Term} {i : Instr Reg} {ρ : Valuation} {s : State}
    (eq : made j ρ s = some i) (no : ¬direct i = true) : indirect j := by
  unfold made at eq
  revert eq
  fun_cases carry (Term.eval ρ) (shut ρ s) j <;> intro eq <;> try rfl
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at eq
  all_goals try cases_type* And Exists
  all_goals subst_vars
  all_goals exact (no rfl).elim

theorem after_exchange (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    {issued : Thread ℓ → List (StepOut Loc)} (hi : (ℓ.prog text.program).Issued issued)
    {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ha : X.Admitted)
    {rs : List (StepOut Loc)} (sub : rs <+: issued t) (le : rs.length ≤ stop t) (same : Agreed issued t rs.length)
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs} (rest : ∀ n, 23 ≤ n → n ≤ rs.length →
      ∀ c, (tape t (wins ℓ t))[n]? = some c →
      (∀ m < n, ∀ b, (tape t (wins ℓ t))[m]? = some b → b.Good x m) →
      c.At ((ℓ.prog text.program).env t) (x.st n) → Handle t rs n c) :
    Answers 23 t (wins ℓ t) x := by
  intro n start hn c hit prev at_ i made_i
  have mem := List.mem_of_getElem? hit
  obtain ⟨j,hj,hm⟩ := Option.bind_eq_some_iff.mp made_i
  by_cases local_step : direct (callAt t c.spot (data (x.st n))) = true
  · exact direct_answer h a mem at_ (tape_reply mem) local_step i made_i
  have handle := rest n start hn c hit prev at_
  have reply := tape_reply mem
  rw [hj,Option.map_some,Option.getD_some] at reply
  obtain ⟨table,took⟩ := call_facts h a mem at_ made_i
  have here {r} (read : rs[n]? = some r) : (issued t)[n]? = some r := by
    obtain ⟨_,e⟩ := sub
    rwa [← e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  rw [table] at local_step
  have kinds := indirect_of hm local_step
  cases j <;> try contradiction
  case mapa d u v => exact map_answer h a mem at_ hj reply _ made_i
  case ld o sp k ds u =>
    have pc := past_head (List.getElem?_eq_some_iff.mp hit).1.le prev
    rw [min_eq_right start,show (x.st n).pc = c.spot.pc from at_.1] at pc
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨arg,_,rfl⟩ := hm
    exact scalar_answer h a mem at_ hj (runtime pc table) reply handle _ made_i
  case cpBulk dw sw dst src span mb cm g =>
    cases span <;> try contradiction
    case tile css =>
      cases css with
      | nil => contradiction
      | cons cs rest =>
        cases rest <;> try contradiction
        simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
        obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hm
        obtain ⟨⟨told,pick,r,z,step⟩,next⟩ := copy_step (s := x.st n) h a
          (fun site => (strip_at h mem (.inr site)).2) table
        refine ⟨⟨r,z,told,pick,step⟩,fun r read => ?_⟩
        obtain ⟨ok,regs⟩ := next _ _ (took _ read)
        rw [reply]
        refine ⟨ok,fun bank hold d w get => ?_⟩
        rw [regs]
        exact hold get
  case tcLd sh pk ds u o g =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨arg,_,rfl⟩ := hm
    rw [reply]
    exact strip_load h same sub mem table took
  case' relinquish => simp only [made,carry,Option.some.injEq] at hm; cases hm
  case' alloc | dealloc =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨_,_,_,_,rfl⟩ := hm
  case alloc | dealloc | relinquish =>
    obtain ⟨can,done⟩ := allocated h same sub table took rfl
    refine ⟨can,fun r read => ?_⟩
    obtain ⟨ok,regs⟩ := done _ read
    rw [reply]
    refine ⟨ok,fun bank hold d w get => ?_⟩
    rw [regs]
    exact hold get
  all_goals clear made_i; rw [reply]
  case policy u =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨arg,_,rfl⟩ := hm
    have pol := (kept (List.getElem?_eq_some_iff.mp hit).1.le prev).1
    obtain ⟨can,reply⟩ := policy_step table pol rfl
    refine ⟨can,fun r read => ?_⟩
    obtain ⟨ok,regs⟩ := reply _ _ (took _ read)
    refine ⟨ok,fun bank hold d w get => ?_⟩
    rw [regs]
    exact hold get
  case cluWait | cluArrive =>
    simp only [made,carry,Option.some.injEq] at hm
    cases hm
    have round := phase mem hj at_.1 (kept (List.getElem?_eq_some_iff.mp hit).1.le prev).2
    refine ⟨cluster_can ?_,fun r read => ?_⟩
    · first | exact .inr ⟨rfl,round⟩ | exact .inl ⟨_,rfl,round⟩
    obtain ⟨ok,regs⟩ := cluster_done same (List.getElem?_eq_some_iff.mp read).choose
      (here read) (by first | exact .inr ⟨rfl,round⟩ | exact .inl ⟨_,rfl,round⟩) (took _ read)
    refine ⟨ok,fun bank hold d w get => ?_⟩
    rw [regs]
    exact hold get
  case tcWait b =>
    simp only [made,carry,Option.some.injEq] at hm
    cases hm
    refine ⟨tcwait_can,fun r read => ?_⟩
    obtain ⟨ok,regs⟩ := tcwait_done same (List.getElem?_eq_some_iff.mp read).choose
      (here read) (took _ read)
    refine ⟨ok,fun bank hold d w get => ?_⟩
    rw [regs]
    exact hold get
  case bar u v f =>
    cases f <;> simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,reduceCtorEq] at hm
    obtain ⟨arg,_,count,_,rfl⟩ := hm
    obtain ⟨x',m,rfl,rfl,id,pos,size,many⟩ := bar_line table
    refine ⟨sync_can id pos size many,fun r read => ?_⟩
    obtain ⟨ok,regs⟩ := sync_done same (List.getElem?_eq_some_iff.mp read).choose
      (here read) id pos size many (took _ read)
    refine ⟨ok,fun bank hold d w get => ?_⟩
    rw [regs]
    exact hold get
  case elect d p m =>
    simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨mask,_,rfl⟩ := hm
    obtain rfl := elect_mask table
    refine ⟨elect_can h,fun r read => ?_⟩
    obtain ⟨ok,regs⟩ := elect_step rfl h hi hx ha le same (List.getElem?_eq_some_iff.mp read).choose
      (here read) (took _ read)
    exact ⟨ok,two regs (Flow.fits_unknown _ _) (Flow.fits_term.mpr rfl)⟩
  case shfl md d p src b e mask =>
    cases md <;> simp only [made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at hm
    obtain ⟨arg,hs,u,_,v,_,w,_,rfl⟩ := hm
    obtain ⟨b,rfl,rfl,rfl,rfl,small⟩ := share_word (h.ranges a t (wins ℓ t))
      (tile_small h a t (tape_turn mem)) table
    refine ⟨shuffle_can,fun r read => ?_⟩
    obtain ⟨ok,regs⟩ := shuffle_step rfl h hi hx ha le same (List.getElem?_eq_some_iff.mp read).choose
      (here read) (took _ read)
    refine ⟨ok,two regs ?_ ?_⟩
    · cases src <;> try exact Flow.fits_unknown _ _
      simp only [shut,Option.some.injEq,Src.imm.injEq] at hs
      exact Flow.fits_term.mpr (hs.trans (Nat.mod_eq_of_lt small).symm)
    · cases src <;> first | exact Flow.fits_unknown _ _ | exact Flow.fits_term.mpr rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.after_exchange
