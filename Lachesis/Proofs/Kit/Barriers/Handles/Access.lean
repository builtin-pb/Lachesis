import Proofs.Kit.Barriers.Handles.Plan
import Proofs.Kit.Barriers.Visits.Allocator

/-!
# The storage actually touched at the two nominated sites

Successful grants have a store by the performing lane. Grant faults
do not have a store. The scalar load may produce any allowed pair
of memory value and register result before admission.
-/

namespace Lachesis.Flow.Barriers.GrantSlot

open Front Prog Warp Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j p k c : Nat} {r : StepOut Loc}
  {l : Loc} {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e w : E}

variable (A : a.Evidence v b tape)
include A

theorem Evidence.load (atI : (runs t)[i]? = some r) (role : t.2.val/32 = a.issuer)
    (pc : ((tape t).st i).pc = a.read) :
    ∃ y m, Loaded 4 y m ∧ r = ⟨[[.acc ⟨span v t.1 b,.read .weak .ret y⟩]],[]⟩ ∧
      ((tape t).st (i+1)).regs a.dst = some m := by
  obtain ⟨x,line⟩ := A.lines.value
  rw [←pc] at line
  have small := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨args,values,check⟩ := A.seen small line rfl rfl
  obtain ⟨addr,hx,rfl⟩ := mapM_one values
  have eq : addr = a.address := by
    simpa [parameters,role,pc] using (Bool.and_eq_true_iff.mp check).1
  subst addr
  obtain ⟨cs,step⟩ := took line rfl ((tape t).fault_free small) ((tape t).step atI)
  simp only [Instr.step,loadStep,hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,hit,_,hc,rfl,after⟩ := step
  obtain ⟨len,guarded⟩ := (Option.guard_eq_some' _).mp hc
  obtain ⟨⟨y,m⟩,rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨base,_,_,_,single_,addr⟩ := A.base t
  have fp := shared_elems (c := t.1) (t := t.2) A.single single_ (.inl rfl) (by omega) hit
  rw [addr,Nat.add_sub_cancel_left] at fp
  subst ls
  refine ⟨y,m,guarded (y,m) (by simp),rfl,?_⟩
  rw [← after]
  simp [TState.adv,TState.set]

/-- The unique result stage if the record succeeded. Keep the
physical allocation at the two preceding stages for other users. -/
theorem Evidence.give (atI : (runs t)[i]? = some r)
    (pc : ((tape t).st i).pc = a.grant) :
    let env := (ℓ.prog d).env t
    let st := (tape t).st i
    r.unit = [] ∧ (AccessOrLive r ((tape t).st (i+1)) →
      GrantStages env st t.1 r a.columns a.address (span v t.1 b)) := by
  obtain ⟨x,n,line⟩ := A.lines.issue
  rw [←pc] at line
  have small := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨args,values,check⟩ := A.seen small line rfl rfl
  obtain ⟨addr,width,ha,hw,rfl⟩ := mapM_two values
  have args : addr = a.address ∧ width = a.columns := by
    simpa [parameters] using (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2)
  obtain ⟨rfl,rfl⟩ := args
  obtain ⟨nil,give⟩ := grant_of A.unpaired (took line rfl ((tape t).fault_free small) ((tape t).step atI))
  refine ⟨nil,fun ok => ?_⟩
  obtain ⟨n,l,fp,al,an,hfp,rest⟩ := give ok
  cases ha.symm.trans al
  cases hw.symm.trans an
  obtain ⟨base,_,_,_,single_,addr⟩ := A.base t
  have eq := (shared_bytes (c := t.1) (t := t.2) A.single single_ (.inl rfl) (by omega) hfp).2
  rw [addr,Nat.add_sub_cancel_left] at eq
  subst fp
  exact rest

/-! ## A unique grant store and ordinary slot reads -/

section

variable {m n : Nat} {y : Val}

def Stored (a : GrantSlot) (v : String) (b : Nat)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (c : Nat) (e : E) (n : Nat) : Prop :=
  ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i,
    t.1.val = c ∧ t.2.val = 32*a.issuer ∧ ((tape t).st i).pc = a.grant ∧
    G.ev e = .own t (t,i) 4 (.acc ⟨span v t.1 b,.write .weak n⟩)

def Fetched (a : GrantSlot) (v : String) (b : Nat)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (c : Nat) (e : E) (y : Val) : Prop :=
  ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i,
    t.1.val = c ∧ t.2.val/32 = a.issuer ∧ ((tape t).st i).pc = a.read ∧
    G.ev e = .own t (t,i) 0 (.acc ⟨span v t.1 b,.read .weak .ret y⟩)

def Touch (a : GrantSlot) (v : String) (b : Nat)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (c : Nat) (e : E) : Prop :=
  (∃ n, a.Stored v b tape G c e n) ∨ ∃ y, a.Fetched v b tape G c e y

omit A in
theorem for_block {c'} (left : l ∈ span v c b) (right : l ∈ span v c' b) : c = c' := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨_,_,eq⟩ := List.mem_map.mp right
  simp only [Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at eq
  exact eq.2.1.1.symm

omit A in
private theorem only_store {x : Access Loc Empty .thread}
    (stages : GrantStages ((ℓ.prog d).env t) ((tape t).st i) t.1 r a.columns a.address (span v t.1 b))
    (own : (r.own[k]?).bind (·[j]?) = some (.acc x))
    (hl : l ∈ span v c b) (mem : l ∈ x.fp) :
    ((ℓ.prog d).env t).leads ∧ k = 4 ∧ ∃ m, x = ⟨span v t.1 b,.write .weak m⟩ := by
  obtain ⟨mt,o,n,cs,y,u,w,w',_,valid,shape⟩ := stages
  have byte := hl
  obtain ⟨offset,_,rfl⟩ := List.mem_map.mp byte
  rw [shape] at own
  by_cases lead : ((ℓ.prog d).env t).leads = true
  · have miss : Loc.byte v (some (c,none)) (b+offset) ∉ cs := by
      intro there
      obtain ⟨_,_,hit⟩ := mapM_mem (valid lead).2 _ there
      change ℓ.locate d t.1 t.2 (.sp .tmem) 1 _ = _ at hit
      simp only [KLaunch.locate,Vars.locateIn] at hit
      split at hit <;> cases hit
    rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [lead,syncEvs,meetEv] at own
    all_goals subst x
    all_goals first | exact ⟨lead,rfl,_,rfl⟩ | simp [env_meet,miss] at mem
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [lead,syncEvs,meetEv] at own
  all_goals subst x; simp [env_meet] at mem

theorem Evidence.touch (he : (ℓ.prog d).Executes runs G)
    (hl : l ∈ span v c b) (ni : ¬G.IsInit e) (use : G.IsMemOp e) (hit : G.In e l) :
    a.Touch v b tape G c e := by
  obtain ⟨_,_,_,hn,_⟩ := he.upTo
  cases ev : G.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit u y =>
    obtain ⟨t,i,m,j,r,o,_,atI,h,_,eq⟩ := unit_name hn ev
    obtain ⟨st,atM,atJ⟩ := bind_getElem_mem h
    have same := congrArg Access.fp eq
    change y.fp = o.fp at same
    simp only [Exec.In,Exec.fp,ev,same] at hit
    cases which : a.slot.client (t.2.val/32) ((tape t).st i).pc with
    | false => exact ((A.privateTo atI which c l hl).2 st (List.mem_of_getElem? atM)
        o (List.mem_of_getElem? atJ) hit).elim
    | true =>
      simp only [slot,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at which
      obtain ⟨role,grant|read⟩ := which
      · simp [(A.give atI grant).1] at atM
      obtain ⟨_,_,_,rfl,_⟩ := A.load atI role read
      simp at atM
  | own t rec k z =>
    obtain ⟨i,j,rfl,_,h⟩ := own_name hn ev
    obtain ⟨r,atI,own⟩ := Option.bind_eq_some_iff.mp h
    cases z with
    | acc x =>
      have mem : l ∈ x.fp := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hit
      cases which : a.slot.client (t.2.val/32) ((tape t).st i).pc with
      | false =>
        obtain ⟨st,hs,hx⟩ := bind_getElem_mem own
        exact ((A.privateTo atI which c l hl).1 st (List.mem_of_getElem? hs)
          x (List.mem_of_getElem? hx) mem).elim
      | true =>
        simp only [slot,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at which
        obtain ⟨role,grant|read⟩ := which
        · have stages := (A.give atI grant).2 (.inr ⟨_,_,_,own⟩)
          obtain ⟨lead,rfl,m,rfl⟩ := only_store (a := a) (tape := tape) stages own hl mem
          have rem := (full_leader A.width).mp lead
          exact .inl ⟨m,t,i,for_block mem hl,by omega,grant,ev⟩
        obtain ⟨y,_,_,rfl,_⟩ := A.load atI role read
        cases k <;> cases j <;> simp at own
        subst x
        exact .inr ⟨y,t,i,for_block mem hl,role,read,ev⟩
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev] at use

theorem Evidence.unique (he : (ℓ.prog d).Executes runs G)
    (x : a.Stored v b tape G c e n) (y : a.Stored v b tape G c w m) : e = w ∧ n = m := by
  obtain ⟨t,i,home,role,grant,atE⟩ := x
  obtain ⟨u,j,home',role',grant',atW⟩ := y
  have eq : t = u := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (role.trans role'.symm))
  subst u
  have rdiv : t.2.val/32 = a.issuer := by omega
  have cut : Single (tape t) a.grant := A.cuts rdiv (by simp [sites])
  obtain rfl := cut.once grant grant'
    (he.upTo.own_lt atE) (he.upTo.own_lt atW)
  obtain ⟨name,inj,_,hn,_⟩ := he.upTo
  obtain ⟨_,_,eq,_,own⟩ := own_name hn atE
  cases eq
  obtain ⟨r,atI,h⟩ := Option.bind_eq_some_iff.mp own
  have stages := (A.give atI grant).2 (.inr ⟨_,_,_,h⟩)
  obtain ⟨_,o,_,_,_,_,_,_,_,_,shape⟩ := stages
  have leader := (full_leader (d := d) (t := t) A.width).mpr (by omega)
  have one {e : E} {y : Ev Loc} (event : G.ev e = .own t (t,i) 4 y) :
      name e = .own t i 4 0 := by
    obtain ⟨_,idx,eq,label,recAt⟩ := own_name hn event
    cases eq
    rw [ownAt,atI,Option.bind_some,shape,ite_eq_left leader] at recAt
    cases idx with
    | zero => exact label
    | succ => simp [syncEvs] at recAt
  have equal := inj ((one atE).trans (one atW).symm)
  subst w
  cases atE.symm.trans atW
  exact ⟨rfl,rfl⟩

end

end Lachesis.Flow.Barriers.GrantSlot
