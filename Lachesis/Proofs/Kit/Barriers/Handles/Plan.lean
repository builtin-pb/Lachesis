import Proofs.Kit.Barriers.Access.Isolation
import Proofs.Kit.Barriers.Visits.Single
import Proofs.Kit.Barriers.Visits.Release
import Proofs.Kit.Barriers.Dispatch.Mailbox

/-!
# A shared interval used only at nominated sites

Check disjointness independently of work, except where an application
provides its own proof for a particular role and PC. A successful
check says nothing about what occurs at such an exception.
-/

namespace Lachesis.Flow.Barriers

open Front Exec.Protocol

structure Interval where
  first : Nat
  bytes : Nat
  client : Nat → Nat → Bool

namespace Interval

variable (a : Interval)

def band : Band := ⟨a.first,a.first+a.bytes,.unassigned⟩

def audit : Watch :=
  {Band.audit [a.band] with
    allow r p line vs := a.client r p || a.band.allow line vs}

variable {Q : Type} [DecidableEq Q] {ℓ : KLaunch} {d : KDecoded} {s : Description Q}
  {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {r : StepOut Loc}

/-- Other roles and sites have no thread or asynchronous access,
including on the final step. -/
theorem untouched (block : Blocks s d ℓ v finish) (ready : s.Evidence d g)
    (passes : a.audit.Passes tape) (atI : (runs t)[i]? = some r)
    (outside : a.client (t.2.val/32) ((tape t).st i).pc = false)
    (c b : Nat) (inside : let base := (s.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base
      a.first ≤ base+b ∧ base+b < a.first+a.bytes) :
    let loc := Loc.byte v (some (c,none)) b
    (∀ st ∈ r.own, ∀ x, .acc x ∈ st → loc ∉ x.fp) ∧
      ∀ u ∈ r.unit, ∀ x ∈ u, loc ∉ x.fp := by
  let mark : Marked ℓ d t.1.val t.2.val :=
    ⟨a.band,v,_,block.single,block.unpaired,(block.entry (fun _ _ => 0) t).2.2.2.1,c,b,inside⟩
  have step := (tape t).step atI
  obtain ⟨_,h,z,line,_⟩ := Warp.stepFacts step
  obtain ⟨u,ok⟩ := ready.supports (List.mem_of_getElem? line)
  unfold Valid at step
  rw [line] at step
  rcases post_of_step step with ⟨guard,action⟩|⟨_,rfl,_⟩
  swap
  · simp
  have fit : mark.Fits (h,z) r := by
    apply Marked.inspected (block.addressed (fun _ _ => 0) t) ok _ action
    intro active
    obtain ⟨vs,val,allow⟩ := passes (List.getElem?_eq_some_iff.mp atI).1 line guard active
    exact ⟨_,val,(Bool.or_eq_true_iff.mp allow).resolve_left (by simp [outside])⟩
  constructor
  · intro st hs x hx mem
    rcases fit.1 st hs x hx mem with ⟨bad,_⟩|⟨bad,_⟩ <;> cases bad
  intro st hs x hx mem
  rcases fit.2 st hs x hx mem with ⟨bad,_⟩|⟨bad,_⟩ <;> cases bad

end Interval

end Lachesis.Flow.Barriers

/-!
## A single allocation returned in a shared word

Nominated sites, in program order. Every taken branch in the issuing
warp must preserve their order and every exit must pass them.
Check the live interval of the register that holds the returned base.
-/

namespace Lachesis.Flow.Barriers

structure GrantSlot where
  issuer : Nat
  address : Nat
  columns : Nat
  grant : Nat
  barrier : Nat
  read : Nat
  permit : Nat
  free : Nat
  dst : Nat
  deriving Repr

namespace GrantSlot

variable (a : GrantSlot)

def slot : Interval :=
  ⟨a.address,4,fun r p => r == a.issuer && (p == a.grant || p == a.read)⟩

def sites := [a.grant,a.barrier,a.read,a.permit,a.free]

def shape (code : List Line) : Bool :=
  (a.grant < a.barrier && a.barrier < a.read && a.read < a.permit && a.permit < a.free) &&
  (code[a.grant]?.any fun z => z matches (none,.alloc ..)) &&
  (code[a.barrier]?.any fun z => z matches (none,.bar _ _ .sync)) &&
  (code[a.read]?.any fun z => match z with
    | (none,.ld .weak (.sp .shared) 4 [r] _) => r == a.dst
    | _ => false) &&
  (code[a.permit]?.any fun z => z matches (none,.relinquish)) &&
  (code[a.free]?.any fun z => match z with
    | (none,.dealloc (.reg r) _) => r == a.dst
    | _ => false) &&
  (code.zipIdx.all fun (z,p) =>
    p ≤ a.read || a.free ≤ p || !(Warp.writesOf z.2).contains a.dst)

def sources : Instr Nat → Option (List (Src Nat))
  | .alloc x n => some [x,n]
  | .dealloc _ n => some [n]
  | .ld _ (.sp .shared) _ _ x => some [x]
  | .relinquish | .bra .. | .exit => some []
  | _ => none

def parameters (r p : Nat) (z : Instr Nat) (args : List Nat) : Bool :=
  match z with
  | .alloc .. => r == a.issuer && p == a.grant && args == [a.address,a.columns]
  | .dealloc .. => r == a.issuer && p == a.free && args == [a.columns]
  | .relinquish => r == a.issuer && p == a.permit
  | .ld .. => r != a.issuer || p != a.read || args == [a.address]
  | _ => true

def watch (n : Nat) : Watch where
  sources := sources
  allow r p z args := a.parameters r p z.2 args &&
    (r != a.issuer || a.sites.all fun q => decide (q < dest n p z.2 ↔ q ≤ p))

def check {Q : Type} (s : Description Q) (code : List Line) (fuel n : Nat) :=
  a.shape code && (a.watch code.length).sweep s.crew code fuel s.control n &&
    a.slot.audit.sweep s.crew code fuel s.control n

/-- An optional candidate for a warp with one lifetime.
Only the checked result is needed by the proofs. -/
def find (code : List Line) (issuer address columns : Nat) : Option GrantSlot := do
  let rows := code.zipIdx
  let (_,p) ← rows.find? fun z => z.1.2 matches .alloc ..
  let some (_,q) := rows.find? fun z => p < z.2 && (z.1.2 matches .bar _ _ .sync) | none
  let some ((_,.ld _ _ _ [x] _),r) := rows.find? fun z =>
      q < z.2 && (z.1.2 matches .ld _ (.sp .shared) 4 [_] _) | none
  let (_,s) ← rows.find? fun z => z.1.2 matches .relinquish
  let (_,t) ← rows.find? fun z => z.1.2 matches .dealloc ..
  return ⟨issuer,address,columns,p,q,r,s,t,x⟩

end GrantSlot

end Lachesis.Flow.Barriers

/-! ## The lines and register lifetime certified by the handle check -/

namespace Lachesis.Flow.Barriers.GrantSlot

open Front Exec.Protocol

section

structure Program (a : GrantSlot) (code : List Line) : Prop where
  order : a.grant < a.barrier ∧ a.barrier < a.read ∧ a.read < a.permit ∧ a.permit < a.free
  issue : ∃ x n, code[a.grant]? = some (none,.alloc x n)
  sync : ∃ id n, code[a.barrier]? = some (none,.bar id n .sync)
  value : ∃ x, code[a.read]? = some (none,.ld .weak (.sp .shared) 4 [a.dst] x)
  drop : code[a.permit]? = some (none,.relinquish)
  release : ∃ y, code[a.free]? = some (none,.dealloc (.reg a.dst) y)
  preserved : ∀ {p g z}, code[p]? = some (g,z) → a.read < p → p < a.free → a.dst ∉ Warp.writesOf z

variable {a : GrantSlot} {code : List Line}

theorem program (test : a.shape code) : a.Program code := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h,i⟩,j⟩,k⟩,give⟩,bar⟩,read⟩,permit⟩,free⟩,frame⟩ := test
  refine ⟨⟨h,i,j,k⟩,?_,?_,?_,?_,?_,?_⟩
  · cases l : code[a.grant]? with
    | none => simp [l] at give
    | some x =>
      simp only [l,Option.any_some] at give
      split at give
      · exact ⟨_,_,rfl⟩
      contradiction
  · cases l : code[a.barrier]? with
    | none => simp [l] at bar
    | some x =>
      simp only [l,Option.any_some] at bar
      split at bar
      · exact ⟨_,_,rfl⟩
      contradiction
  · cases l : code[a.read]? with
    | none => simp [l] at read
    | some x =>
      simp only [l,Option.any_some] at read
      split at read
      · have eq := beq_iff_eq.mp read
        rw [←eq]
        exact ⟨_,rfl⟩
      contradiction
  · cases l : code[a.permit]? with
    | none => simp [l] at permit
    | some x =>
      simp only [l,Option.any_some] at permit
      split at permit
      · rfl
      contradiction
  · cases l : code[a.free]? with
    | none => simp [l] at free
    | some x =>
      simp only [l,Option.any_some] at free
      split at free
      · have eq := beq_iff_eq.mp free
        rw [←eq]
        exact ⟨_,rfl⟩
      contradiction
  intro p g z line left right
  have fresh := List.all_eq_true.mp frame _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  simpa [left.not_ge,right.not_ge] using fresh

theorem found {r loc n : Nat} (test : find code r loc n = some a) :
    a.issuer = r ∧ a.address = loc ∧ a.columns = n := by
  simp only [find,Option.bind_eq_bind,Option.bind_eq_some_iff] at test
  obtain ⟨_,_,test⟩ := test
  split at test <;> try contradiction
  split at test <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at test
  obtain ⟨_,_,_,_,rfl⟩ := test
  exact ⟨rfl,rfl,rfl⟩

end

/-! ## Per-step consequences of the slot certificate -/

section

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j p : Nat} {r : StepOut Loc}
  {h : Guard Nat} {z : Instr Nat}

def span (v : String) (c b : Nat) := Mailbox.span v c b 4

structure Evidence (a : GrantSlot) (v : String) (b : Nat)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) : Prop where
  single : ℓ.cluster = (1,1,1)
  unpaired : d.paired = false
  lines : a.Program d.body
  seen : (a.watch d.body.length).Passes tape
  cuts : ∀ {t p}, t.2.val/32 = a.issuer → p ∈ a.sites → Single (tape t) p
  width : ℓ.nthreads % 32 = 0
  base : ∀ _ : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ base bytes align init, (d.vars ℓ.dyn).vars.filter (·.space == .shared) =
    [⟨v,.shared,base,bytes,align,init⟩] ∧ a.address = base + b
  privateTo : ∀ {t i r}, (runs t)[i]? = some r →
    a.slot.client (t.2.val/32) ((tape t).st i).pc = false →
    ∀ c l, l ∈ span v c b →
      (∀ st ∈ r.own, ∀ x, .acc x ∈ st → l ∉ x.fp) ∧
        ∀ u ∈ r.unit, ∀ x ∈ u, l ∉ x.fp

variable {Q : Type} [DecidableEq Q] {s : Description Q} {finish : Q}
  {g : Schedule Q LocalWord Nat} {fuel n : Nat}

theorem verified (test : a.check s d.body fuel n) (block : Blocks s d ℓ v finish)
    (ready : s.Evidence d g) (hr : (ℓ.prog d).Runs runs)
    (addr : ∀ t, a.address = (s.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base+b) : a.Evidence v b tape := by
  obtain ⟨⟨layout,watch⟩,audit⟩ := show (a.shape d.body ∧
      (a.watch d.body.length).sweep s.crew d.body fuel s.control n) ∧
      a.slot.audit.sweep s.crew d.body fuel s.control n by simpa only [check,Bool.and_eq_true] using test
  have seen : (a.watch d.body.length).Passes tape :=
    (Watch.certified watch).passes block ready hr
  refine ⟨block.single,block.unpaired,program layout,seen,?_,by rw [block.threads]; simp,?_,?_⟩
  · intro t p who site
    apply single ready.supports
    intro i g z lt line fire jump
    have active : ((a.watch d.body.length).request z).isNone = false := by
      cases z <;> first | rfl | contradiction
    obtain ⟨args,_,hs⟩ := seen lt line fire active
    have all := (Bool.and_eq_true_iff.mp hs).2
    rw [who,bne_self_eq_false,Bool.false_or] at all
    exact of_decide_eq_true (List.all_eq_true.mp all _ site)
  · intro t
    obtain ⟨bytes,align,init,single_⟩ := (block.entry (fun _ _ => 0) t).2.2.2.1
    exact ⟨_,bytes,align,init,single_,addr t⟩
  intro t i r hit outside c l mem
  obtain ⟨x,member,rfl⟩ := List.mem_map.mp mem
  apply Interval.untouched _ block ready ((Watch.certified audit).passes block ready hr) hit outside c
  rw [List.mem_range] at member
  simp only [slot,addr t]
  omega

end

end Lachesis.Flow.Barriers.GrantSlot

/-! ## Locating publication without a list of possible releases -/

namespace Lachesis.Flow.Barriers

/-- A candidate immediate named sync. Every use of this barrier in
the body must be strictly after the indicated instruction. -/
def laterBarrier (code : List Line) (pc start : Nat) : Bool :=
  match code[pc]? with
  | some (none,.bar (.imm x) _ .sync) =>
    x < 16 && code.zipIdx.all fun (l,p) => match l.2 with
      | .bar (.imm y) _ _ => start < p || y%2^32 != x
      | .bar .. => start < p
      | _ => true
  | _ => false

def FreshBarrier (code : List Line) (pc start : Nat) (b : BarId) : Prop :=
  (∃ n, code[pc]? = some (none,.bar (.imm b.val) n .sync)) ∧
  ∀ {p g y n w}, code[p]? = some (g,.bar y n w) → p ≤ start →
    ∃ k, y = .imm k ∧ k % 2^32 ≠ b.val

theorem freshBarrier {code : List Line} {pc start : Nat} (h : laterBarrier code pc start) :
    ∃ b, FreshBarrier code pc start b := by
  unfold laterBarrier at h
  split at h
  · rename_i x n atPc
    obtain ⟨lt,earlier⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨⟨x,of_decide_eq_true lt⟩,⟨_,atPc⟩,?_⟩
    intro p g y count w line le
    have test := List.all_eq_true.mp earlier _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
    cases y <;> simp [le.not_gt] at test
    exact ⟨_,rfl,test⟩
  contradiction

end Lachesis.Flow.Barriers
