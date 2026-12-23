import Proofs.Kit.Barriers.Visits.Release
import Proofs.Kit.Loops

/-!
# A single allocator warp, with no touch before a grant

Both properties concern only paths through the original body. They
also apply when the final meeting fails.
-/

namespace Lachesis.Flow.Barriers

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j : Nat}
  {g g' : Guard Nat} {z : Instr Nat} {x n : Src Nat}
  {a : Permissions} {open_ prior : Std.HashSet Nat}

structure Allocations (issuer : Nat) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) : Prop where
  owner : ∀ {t i g z}, i < (runs t).length → d.body[((tape t).st i).pc]? = some (g,z) →
    Guard.eval ((ℓ.prog d).env t) ((tape t).st i) g = some true →
    allocator z → t.2.val / 32 = issuer
  first : ∀ {t i g x n}, i < (runs t).length → d.body[((tape t).st i).pc]? = some (g,.alloc x n) →
    Guard.eval ((ℓ.prog d).env t) ((tape t).st i) g = some true →
    ∀ {j g' z}, j < i → d.body[((tape t).st j).pc]? = some (g',z) → allocator z → False

theorem Permissions.allocations (pass : (a.watch open_ prior).Passes tape)
    (ok : afterAllocator.closed d.body prior) : Allocations a.issuer tape := by
  constructor
  · intro t i g z lt line take active
    have selected : ((a.watch open_ prior).request z).isNone = false := by
      cases z <;> first | contradiction | rfl
    obtain ⟨_,_,allow⟩ := pass lt line take selected
    simp only [watch,active,ite_true,Bool.and_eq_true,beq_iff_eq] at allow
    exact allow.1
  intro t i g x n lt line take j g' z before priorLine start
  have mark := Since.along ok (tape t) before lt priorLine start (fun _ _ _ => rfl)
  obtain ⟨_,_,allow⟩ := pass lt line take rfl
  simp [watch,allocator,Std.HashSet.mem_iff_contains.mp mark] at allow

theorem full_leader (hw : ℓ.nthreads % 32 = 0) :
    ((ℓ.prog d).env t).leads = true ↔ t.2.val % 32 = 0 := by
  have hf : (List.finRange 32).find? (fun k => (ℓ.env d t.1 t.2).lanes.testBit k.val) = some 0 := by
    rw [KLaunch.env_lanes]
    rw [List.filter_eq_self.2 (by
      intro k hk
      apply decide_eq_true
      have := List.mem_range.mp hk
      have := t.2.isLt
      omega)]
    decide
  change (ℓ.env d t.1 t.2).leads = true ↔ _
  rw [Env.leads,hf]
  simp [Env.lane,KLaunch.env,threadEnv,Fin.ext_iff]
  exact eq_comm

end Lachesis.Flow.Barriers

/-! ## Only a resource's own instructions can touch its word -/

namespace Lachesis.Flow.Barriers

open Front Warp

private theorem erase_resources {env : Env Nat Loc} {s : State} {i : Instr Nat}
    {ch : Lachesis.Choice i} {alloc wg : Option Loc}
    (other : allocator i → alloc = env.alloc) (group : i = .setmaxnreg → wg = env.wg) :
    Instr.step {env with alloc, wg} s i ch = Instr.step env s i ch := by
  cases i <;> try (first | rfl | (rw [other rfl]; rfl) | (rw [group rfl]; rfl))
  all_goals
    have val : TState.val (R := Reg) {env with alloc, wg} = TState.val env := by
      funext s x; cases x <;> rfl
    have bytes : Env.bytes (R := Reg) {env with alloc, wg} = Env.bytes env := rfl
    simp only [Instr.step,iter,val,Cond.loop_congr val,bytes]
    try rfl

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {s s' : State} {z : Instr Nat} {c g : Nat}

def Misses (r : StepOut Loc) (l : Loc) :=
  (∀ {k j : Nat} {a : Access Loc Empty .thread},
    (r.own[k]?).bind (·[j]?) = some (.acc a) → l ∉ a.fp) ∧
  ∀ {i j : Nat} {a : Access Loc Nat .unit}, (r.unit[i]?).bind (·[j]?) = some a → l ∉ a.fp

private theorem misses {l : Loc} {alloc wg : Option Loc} (unpaired : d.paired = false)
    (off : windowLoc l = false)
    (nobar : ∀ x y, l ≠ .bar x y) (noround : ∀ x y, l ≠ .cround x y)
    (nomeet : ∀ x y z, l ≠ .meet x y z) (al : alloc ≠ some l) (gr : wg ≠ some l)
    (other : allocator z → alloc = ((ℓ.prog d).env t).alloc)
    (group : z = .setmaxnreg → wg = ((ℓ.prog d).env t).wg)
    (ht : Took ((ℓ.prog d).env t) s z r s') : Misses r l := by
  obtain ⟨ch,h⟩ := ht
  let e := (ℓ.prog d).env t
  have hf := instr_fp (env := {e with alloc, wg})
    ((erase_resources (env := e) (s := s) (ch := ch) other group).trans h)
  have miss : ∀ wr, ¬Placed {e with alloc, wg} z wr l := by
    rintro wr (⟨_,_,_,hit,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨_,peer,_⟩)
    rotate_right
    · cases peer.symm.trans (env_pair unpaired t)
    · exact Bool.false_ne_true (off.symm.trans (located (ℓ := ℓ) (d := d) (t := t) hit))
    · exact nobar _ _ he
    · exact noround _ _ he
    · exact al he
    exact gr he
  constructor
  · intro k j a ha hl
    obtain ⟨_,_,_,_,_,_,he,_⟩ := hf.meetAt miss ha hl
    exact nomeet _ _ _ he.symm
  intro i j a ha hl
  obtain ⟨us,hs,hy⟩ := bind_getElem_mem ha
  exact miss _ (hf.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hy) _ hl)

theorem other_than_allocator (unpaired : d.paired = false) (other : allocator z = false)
    (ht : Took ((ℓ.prog d).env t) s z r s') : Misses r (.alloc c) := by
  refine misses (alloc := none) (wg := some (.wg t.1 (t.2.val/128))) unpaired rfl
    ?_ ?_ ?_ ?_ ?_ (fun h => (Bool.false_ne_true (other.symm.trans h)).elim) (fun _ => rfl) ht
  all_goals simp

theorem other_than_group (unpaired : d.paired = false) (other : z ≠ .setmaxnreg)
    (ht : Took ((ℓ.prog d).env t) s z r s') : Misses r (.wg c g) := by
  refine misses (alloc := some (.alloc t.1)) (wg := none) unpaired rfl
    ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun h => (other h).elim) ht
  all_goals simp

end Lachesis.Flow.Barriers

/-!
## The stages after a single-CTA allocation's rendezvous

The addresses and contents are left symbolic. Only the first lane
uses the allocator and must have a valid grant. The test for room at
the first grant works for every legal size.
-/

namespace Lachesis.Flow.Barriers

open Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {s s' : State} {z : Instr Nat} {c i j k n : Nat} {x y : Src Nat}

theorem room_for {x k : Nat} (h : nUnits x = some k) : Val.commonRoom [.tmem TmemState.init] k := by
  unfold nUnits at h
  split at h
  next sizes =>
    cases h
    simp at sizes
    rcases sizes with rfl|rfl|rfl|rfl|rfl <;> decide
  contradiction

def GrantStages (e : Env Nat Loc) (s : State) (c : Nat) (r : StepOut Loc) (x a : Nat) (fp : List Loc) :=
  ∃ mt b k cs v u w w', nUnits x = some k ∧
    (e.leads → Val.fits v b k ∧ e.span (32*b) 128 (32*k) = some cs) ∧
    r.own = syncEvs e s (Nat.pair x a) false mt ++ ((if e.leads then
      [[.acc ⟨[.alloc c],.rmw .weak (.alloc b k) (some (.wait (.room k))) v⟩],
       [.acc ⟨cs,.rmw .weak (.alloc b k) none u⟩],
       [.acc ⟨fp,.write .weak (32*b)⟩],
       [.acc ⟨[e.meet s.meets],.rmw .weak .rendezvousArrive none w⟩]]
      else []) ++ [[.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached (e.peers+1))) w'⟩]])

def Grant (e : Env Nat Loc) (s : State) (c : Nat) (r : StepOut Loc) (addr size : Src Nat) :=
  ∃ x a fp, s.val e addr = some a ∧ s.val e size = some x ∧ e.bytes (.sp .shared) 4 4 a = some fp ∧
    GrantStages e s c r x a fp

theorem taken {e : Env Nat Loc} {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev Loc)))}
    {after : List (List (Ev Loc))}
    (step : tcStep e s z x mt rest after = some (r,s')) :
    r.unit = [] ∧ (AccessOrLive r s' → ∃ rs, (if e.leads then rest () else some []) = some rs ∧
      r.own = syncEvs e s x false mt ++ (rs ++ after)) := by
  obtain ⟨rs,hrs,⟨_,rfl,_⟩|⟨_,rfl,rfl⟩⟩ := tcStep_cases step
  · exact ⟨rfl,fun _ => ⟨_,hrs,rfl⟩⟩
  refine ⟨rfl,?_⟩
  rintro (bad | ⟨(_|k),(_|j),b,h⟩) <;> simp_all [meetEv]

theorem grant_of (unpaired : d.paired = false) (ht : Took ((ℓ.prog d).env t) s (.alloc x y) r s') :
    r.unit = [] ∧ (AccessOrLive r s' → Grant ((ℓ.prog d).env t) s t.1 r x y) := by
  obtain ⟨⟨mt,v,b,u,w,w',pv,blk⟩,step⟩ := ht
  have pair := env_pair unpaired t
  have sides : ((ℓ.prog d).env t).sides = some [.own] := by simp [Env.sides,pair]
  simp [Instr.step,sides,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    pair,Side.own,Option.bind_eq_some_iff] at step
  obtain ⟨a,hs,k,hk,l,hl,fp,hf,step⟩ := step
  refine ⟨(taken step).1,?_⟩
  intro live
  obtain ⟨rs,hrs,h⟩ := (taken step).2 live
  by_cases lead : ((ℓ.prog d).env t).leads = true
  · simp only [lead,ite_true,Option.bind_eq_some_iff,Option.some.injEq] at hrs
    obtain ⟨⟨⟩,hg,_,hcs,rfl⟩ := hrs
    obtain ⟨cs,hcells,rfl⟩ := hcs
    exact ⟨a,l,fp,hl,hs,hf,mt,b,k,cs,v,u,w,w',hk,
      fun _ => ⟨(Option.guard_eq_some' _).mp hg,hcells⟩,by simpa [lead] using h⟩
  simp [lead] at hrs
  subst rs
  exact ⟨a,l,fp,hl,hs,hf,mt,b,k,[],v,u,w,w',hk,fun h => (lead h).elim,by simpa [lead] using h⟩

end Lachesis.Flow.Barriers

/-! ## The last rendezvous is at count 33 and the extra arrival is late -/

namespace Lachesis.Flow.Barriers

open Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {s s' : State} {z : Instr Nat} {c i j k n : Nat} {x y : Src Nat}

theorem Grant.count {fp sm v} (hw : ℓ.nthreads % 32 = 0)
    (grant : Grant ((ℓ.prog d).env t) s t.1 r x y)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.read sm (.wait (.reached n)) v⟩))
    (late : n ≠ 32) : 1 < k ∧ n = 33 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,shape⟩ := grant
  have whole := peers (d := d) hw t
  rw [shape] at hit
  rcases k with _|_|k
  · rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
  · cases j <;> simp [syncEvs,whole] at hit
    exact (late hit.2.2.1.symm).elim
  refine ⟨by omega,?_⟩
  obtain ⟨st,stage,element⟩ := bind_getElem_mem hit
  have mem := List.mem_of_getElem? element
  simp only [syncEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ] at stage
  have which := List.mem_of_getElem? stage
  split at which <;> simp [whole] at which
  · rcases which with rfl|rfl|rfl|rfl|rfl <;> simp at mem
    exact mem.2.2.1
  subst st
  simp at mem
  exact mem.2.2.1

theorem Grant.arrive (grant : Grant ((ℓ.prog d).env t) s t.1 r x y) (lead : ((ℓ.prog d).env t).leads) :
    ∃ w, (r.own[5]?).bind (·[0]?) = some (.acc
      ⟨[((ℓ.prog d).env t).meet s.meets],.rmw .weak .rendezvousArrive none w⟩) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,_,_,_,shape⟩ := grant
  exact ⟨w,by rw [shape,ite_eq_left lead]; rfl⟩

theorem Grant.block {a : Access Loc Empty .thread} (grant : Grant ((ℓ.prog d).env t) s t.1 r x y)
    (lead : ((ℓ.prog d).env t).leads) (lo : 2 ≤ k) (hi : k < 5)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc a))
    (block : a.op.blocks) : Loc.alloc t.1 ∈ a.fp := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,shape⟩ := grant
  rw [shape,ite_eq_left lead] at hit
  interval_cases k <;> cases j <;> simp [syncEvs] at hit
  all_goals subst a; first | exact List.mem_singleton_self _ | contradiction

end Lachesis.Flow.Barriers
