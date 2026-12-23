import Proofs.Kit.Barriers.Handles.History
import Proofs.Kit.Barriers.Access.Cells
import Proofs.Kit.Matrix.Cells
import Proofs.Kit.Matrix.Handoff

/-!
# The two ends of a Tensor Memory interval

A grant has a separate update of the cell span. At the free the
span and the allocator are updated in the same stage. A tile user
establishes which operations lie between them and which earlier
writer supplies each cell of every matrix read.
-/

namespace Lachesis.Flow.Barriers.GrantSlot

open Front Prog Warp Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j p k c row col : Nat} {r : StepOut Loc}
  {l : Loc} {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e w : E}

structure Transfers (a : GrantSlot) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop where
  start : ∀ {e i c row col}, G.issueOf e = some i → G.In e (.cell c row col) →
    ∃ u : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ j,
      u.1.val = c ∧ u.2.val = 32*a.issuer ∧ ((tape u).st j).pc = a.grant ∧
      j < (runs u).length ∧ ((tape u).st (j+1)).fault = false ∧
      ∀ {w x}, G.ev w = .own u (u,j) 3 (.acc x) → G.BaseCause w i
  finish : ∀ {e i c row col}, G.issueOf e = some i → G.In e (.cell c row col) →
    ∀ {u : Fin ℓ.nctas × Fin ℓ.nthreads} {j w x}, u.1.val = c → u.2.val = 32*a.issuer → ((tape u).st j).pc = a.free →
      G.ev w = .own u (u,j) 2 (.acc x) → G.BaseCause e w
  order : ∀ {e i w j c row col}, G.issueOf e = some i → G.issueOf w = some j →
    G.In e (.cell c row col) → G.In w (.cell c row col) → G.Writes e → e ≠ w →
      ¬G.SameUnit e w → G.Cause e w ∨ G.Cause w e
  cover : ∀ {e i c row col}, G.issueOf e = some i → G.In e (.cell c row col) → G.Reads e →
    ∃ w j, G.issueOf w = some j ∧ G.Writes w ∧ G.In w (.cell c row col) ∧ w ≠ e ∧ G.Cause w e

attribute [local irreducible] rectangle

/-- The index in the stage matters at a deallocation. Its allocator
access and cell access share the same thread, record and stage. -/
def Boundary (a : GrantSlot) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (c p k j : Nat) (op : Upd) (e : E) (y : Val) : Prop :=
  ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i,
    t.1.val = c ∧ t.2.val = 32*a.issuer ∧ ((tape t).st i).pc = p ∧
    G.ev e = .own t (t,i) k (.acc ⟨rectangle c 0 128 512,.rmw .weak op none y⟩) ∧
    ∀ n, ownAt runs t i k n = some (.acc ⟨rectangle c 0 128 512,.rmw .weak op none y⟩) → n = j

variable {x : Access Loc Empty .thread} {op : Upd} {y z : Val}
  (A : a.Evidence v b tape) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
  (size : a.columns = 512)

section

theorem Boundary.fp (h : a.Boundary tape G c p k j op e y) :
    G.fp e = rectangle c 0 128 512 := by
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  rw [Exec.fp,ev]
  rfl

theorem Boundary.ni (h : a.Boundary tape G c p k j op e y) : ¬G.IsInit e := by
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  exact Exec.not_init_own ev

theorem Boundary.modifies (h : a.Boundary tape G c p k j op e y) (obj : op.obj) :
    G.Writes e ∧ G.Reads e ∧ G.obj e := by
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  simp [Exec.Writes,Exec.Reads,Exec.obj,Exec.acc?,ev,Op.mapR,Op.writes,Op.reads,Op.obj,obj]

theorem Boundary.own {i} (h : a.Boundary tape G c p k j op e y) (iss : G.issueOf w = some i) :
    e ≠ w := by
  rintro rfl
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  simp [Exec.issueOf,ev] at iss

include he

theorem Boundary.origin (h : a.Boundary tape G c p k j op e y) : G.originCta e = c := by
  obtain ⟨_,_,home,_,_,ev,_⟩ := h
  rw [Exec.originCta,ev]
  exact (he.own_cta ev).trans home

theorem Boundary.visit (h : a.Boundary tape G c p k j op e y) : a.Visit tape c p := by
  obtain ⟨t,i,home,lead,pc,ev,_⟩ := h
  obtain ⟨_,_,_,eq,atI,stage⟩ := he.upTo.own_at ev
  cases eq
  exact ⟨t,i,_,home,lead,pc,atI,.inr ⟨_,_,_,stage⟩⟩

include A

theorem Evidence.same_boundary (h : a.Boundary tape G c p k j op e y)
    (h' : a.Boundary tape G c p k j op w z) (site : p ∈ a.sites) : e = w := by
  obtain ⟨t,i,home,lead,pc,ev,slot⟩ := h
  obtain ⟨u,n,home',lead',pc',ev',slot'⟩ := h'
  obtain rfl : t = u := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (lead.trans lead'.symm))
  have cut : Single (tape t) p := A.cuts (t := t) (by omega) site
  obtain rfl := cut.once pc pc' (he.upTo.own_lt ev) (he.upTo.own_lt ev')
  obtain ⟨name,inj,_,hn,_⟩ := he.upTo
  obtain ⟨_,m,eq,label,hit⟩ := own_name hn ev
  obtain ⟨_,m',eq',label',hit'⟩ := own_name hn ev'
  cases eq
  cases eq'
  rw [slot m hit] at label
  rw [slot' m' hit'] at label'
  exact inj (label.trans label'.symm)

include ha in
theorem Evidence.boundaries (h : a.Boundary tape G c a.grant 3 0 (.alloc 0 16) e y)
    (h' : a.Boundary tape G c a.free 2 1 (.dealloc 0 16) w z) : e ≠ w ∧ G.Cause e w := by
  obtain ⟨t,i,home,lead,pc,ev,_⟩ := h
  obtain ⟨u,j,home',lead',pc',ev',_⟩ := h'
  obtain rfl : t = u := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (lead.trans lead'.symm))
  have cut : Single (tape t) a.grant := A.cuts (t := t) (by omega) (by simp [sites])
  have lim := he.upTo.own_lt ev'
  have lt : a.grant < a.free := by have := A.lines.order; omega
  obtain ⟨n,lt',here,_⟩ := cut.before (Nat.zero_le _) (lt.trans_eq pc'.symm) lim.le
    ((tape t).fault_free lim)
  obtain rfl := cut.once pc here (he.upTo.own_lt ev) (lt'.trans lim)
  have ne : e ≠ w := by rintro rfl; cases ev.symm.trans ev'
  exact ⟨ne, (Exec.BaseCause.of_allocator (he.upTo.order ev ev' (.inl lt'))
    (by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,ev])).cause ne (Exec.proxy_own ev) (Exec.proxy_own ev')⟩

end

/-! ## A successful grant covers the whole CTA -/

section

private theorem skip {mt n} {ys : List (List (Ev Loc))} {s : State}
    (hit : ((syncEvs ((ℓ.prog d).env t) s n false mt ++ ys)[k]?).bind (·[j]?) = some (.acc x))
    (atL : Loc.cell c row col ∈ x.fp) : ∃ i, k = i+2 ∧ (ys[i]?).bind (·[j]?) = some (.acc x) := by
  rcases k with _|_|k
  · rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
    subst x
    simp [env_meet] at atL
  · cases j <;> simp [syncEvs] at hit
    subst x
    simp [env_meet] at atL
  exact ⟨k,rfl,hit⟩

private theorem at_grant {s : State}
    (stages : GrantStages ((ℓ.prog d).env t) s t.1 r a.columns a.address (span v t.1 b))
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc x))
    (atL : Loc.cell c row col ∈ x.fp) :
    ((ℓ.prog d).env t).leads ∧ k = 3 ∧ j = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,own⟩ := stages
  rw [own] at hit
  obtain ⟨m,rfl,atM⟩ := skip hit atL
  by_cases lead : ((ℓ.prog d).env t).leads = true
  · rcases m with _|_|_|_|_|m <;> cases j <;> simp [lead] at atM
    all_goals subst x
    all_goals first | exact ⟨lead,rfl,rfl⟩ | simp [span,Mailbox.span,env_meet] at atL
  simp [lead] at atM
  obtain ⟨_,_,rfl⟩ := atM
  simp [env_meet] at atL

include A he ha size

private theorem Evidence.grant_stage (atI : (runs t)[i]? = some r)
    (pc : ((tape t).st i).pc = a.grant) (owner : t.2.val = 32*a.issuer)
    (live : AccessOrLive r ((tape t).st (i+1))) :
    ∃ y, r.own[3]? = some [.acc ⟨rectangle t.1 0 128 512,.rmw .weak (.alloc 0 16) none y⟩] := by
  have lead := (full_leader (d := d) (t := t) A.width).mpr (by omega)
  obtain ⟨_,o,k,cs,_,y,_,_,units,valid,own⟩ := (A.give atI pc).2 live
  rw [ite_eq_left lead] at own
  obtain ⟨w,store⟩ := he.own_of (k := 4) (j := 0)
    (x := .acc ⟨span v t.1 b,.write .weak (32*o)⟩) atI (by rw [own]; rfl)
  have zero := A.full_zero he ha size
    (show a.Stored v b tape G t.1 w (32*o) from ⟨_,_,rfl,owner,pc,store⟩)
  obtain rfl : o = 0 := by omega
  have eq : some 16 = some k := by rw [←units,size]; rfl
  cases eq
  have placed : ((ℓ.prog d).env t).span 0 128 512 = some (rectangle t.1 0 128 512) :=
    locate_span ℓ d t.1 t.2 le_rfl le_rfl
  have same := Option.some.inj ((valid lead).2.symm.trans placed)
  subst cs
  exact ⟨y,by rw [own]; rfl⟩

theorem Evidence.opened (visit : a.Visit tape c a.grant) :
    ∃ e y, a.Boundary tape G c a.grant 3 0 (.alloc 0 16) e y := by
  obtain ⟨t,i,r,rfl,owner,pc,atI,live⟩ := visit
  obtain ⟨y,stage⟩ := A.grant_stage he ha size atI pc owner live
  obtain ⟨e,ev⟩ := he.own_of (k := 3) (j := 0)
    (x := .acc ⟨rectangle t.1 0 128 512,.rmw .weak (.alloc 0 16) none y⟩)
    atI (by rw [stage]; rfl)
  refine ⟨e,y,t,i,rfl,owner,pc,ev,?_⟩
  rintro (_|n) hit
  · rfl
  simp [ownAt,atI,stage] at hit

private theorem Evidence.at_open (atI : (runs t)[i]? = some r)
    (pc : ((tape t).st i).pc = a.grant) (issuer : t.2.val/32 = a.issuer)
    (stage : (r.own[k]?).bind (·[j]?) = some (.acc x)) (hit : Loc.cell c row col ∈ x.fp)
    (ev : G.ev e = .own t (t,i) k (.acc x)) :
    ∃ y, a.Boundary tape G c a.grant 3 0 (.alloc 0 16) e y := by
  have ok : AccessOrLive r ((tape t).st (i+1)) := .inr ⟨_,_,_,stage⟩
  obtain ⟨lead,rfl,rfl⟩ := at_grant ((A.give atI pc).2 ok) stage hit
  have mod := (full_leader A.width).mp lead
  have owner : t.2.val = 32*a.issuer := by omega
  obtain ⟨y,loc⟩ := A.grant_stage he ha size atI pc owner ok
  rw [loc] at stage
  cases stage
  have home := (cell_rectangle.mp hit).1
  subst c
  refine ⟨y,t,i,rfl,owner,pc,ev,?_⟩
  rintro (_|n) member
  · rfl
  simp [ownAt,atI,loc] at member

end

/-! ## The deallocation uses the returned address -/

section

variable {id : BarId} (fresh : FreshBarrier d.body a.barrier a.grant id) (delivery : Delivers ℓ G)
include A he ha size fresh delivery

private theorem Evidence.at_close (atI : (runs t)[i]? = some r)
    (pc : ((tape t).st i).pc = a.free) (issuer : t.2.val/32 = a.issuer)
    (stage : (r.own[k]?).bind (·[j]?) = some (.acc x)) (hit : Loc.cell c row col ∈ x.fp)
    (ev : G.ev e = .own t (t,i) k (.acc x)) :
    ∃ y, a.Boundary tape G c a.free 2 1 (.dealloc 0 16) e y := by
  obtain ⟨n,line⟩ := A.lines.release
  rw [←pc] at line
  have lim := (List.getElem?_eq_some_iff.mp atI).1
  have live := (tape t).fault_free lim
  obtain ⟨_,m,store,ret⟩ := A.register he ha fresh delivery issuer lim.le live pc
  obtain rfl := A.full_zero he ha size store
  have addr : ((tape t).st i).val ((ℓ.prog d).env t) (.reg a.dst) = some 0 := ret
  obtain ⟨_,values,allow⟩ := A.seen lim line rfl rfl
  obtain ⟨width,hw,rfl⟩ := mapM_one values
  have eq : width = a.columns := by
    simpa [parameters] using (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp allow).1).2)
  rw [eq,size] at hw
  obtain ⟨⟨mt,z,y,_,_⟩,step⟩ := took line rfl live ((tape t).step atI)
  simp only [Instr.step,addr,hw,show nUnits 512 = some 16 from rfl,
    show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Env.peerWait_unpaired (env_pair A.unpaired t),Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨rs,stages,own⟩ := (taken step).2 (.inr ⟨_,_,_,stage⟩)
  rw [own] at stage
  obtain ⟨m,rfl,slot⟩ := skip stage hit
  split at stages
  · rename_i lead
    have placed : ((ℓ.prog d).env t).span 0 tmemLanes (unitCols*16) =
        some (rectangle t.1 0 128 512) := locate_span ℓ d t.1 t.2 le_rfl le_rfl
    simp only [placed,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at stages
    subst rs
    cases m <;> rcases j with _|_|j <;> simp at slot
    · subst x; simp at hit
    subst x
    have home := (cell_rectangle.mp hit).1
    subst c
    have mod := (full_leader A.width).mp lead
    have diff : [Loc.alloc t.1] ≠ rectangle t.1 0 128 512 := by
      intro same
      have alloc : Loc.alloc t.1 ∈ rectangle t.1 0 128 512 := by rw [← same]; simp
      simp [mem_rectangle] at alloc
    refine ⟨y,t,i,rfl,by omega,pc,ev,?_⟩
    rintro (_|_|n) member
    · simp [ownAt,atI,own,syncEvs,diff] at member
    · rfl
    simp [ownAt,atI,own,syncEvs] at member
  cases stages
  simp at slot

variable (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
  (windows : d.body.all fun l => Cells.byteWindows l.2)

include supports windows

theorem Evidence.cell (ni : ¬G.IsInit e) (hit : G.In e (.cell c row col)) :
    (∃ y, a.Boundary tape G c a.grant 3 0 (.alloc 0 16) e y) ∨
    (∃ y, a.Boundary tape G c a.free 2 1 (.dealloc 0 16) e y) ∨
    ∃ i, G.issueOf e = some i := by
  cases ev : G.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit i _ => exact .inr (.inr ⟨i,by rw [Exec.issueOf,ev]⟩)
  | own t rec k event =>
    obtain ⟨i,j,r,rfl,atI,stage⟩ := he.upTo.own_at ev
    cases event with
    | acc x =>
      have mem : Loc.cell c row col ∈ x.fp := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hit
      obtain ⟨_,z,line,fire,kind⟩ := Cells.own (tape := tape) A.unpaired supports windows atI stage mem
      have ask : ((a.watch d.body.length).request z).isNone = false := by
        cases z <;> first | rfl | contradiction
      obtain ⟨_,_,check⟩ := A.seen (he.upTo.own_lt ev) line fire ask
      have h := (Bool.and_eq_true_iff.mp check).1
      cases z <;> try contradiction
      all_goals simp only [parameters,Bool.and_eq_true,beq_iff_eq] at h
      case alloc => exact .inl (A.at_open he ha size atI h.1.2 h.1.1 stage mem ev)
      case dealloc => exact .inr (.inl (A.at_close he ha size fresh delivery atI h.1.2 h.1.1 stage mem ev))
    | meet m o ins =>
      obtain ⟨_,_,_,_,step⟩ := stepFacts ((tape t).step atI)
      have place := (step.meet m o ins ⟨_,_,stage⟩).2.2.1
      simp [Exec.In,Exec.fp,ev,Ev.fp,place,env_meet] at hit
    | _ => simp [Exec.In,Exec.fp,ev,Ev.fp] at hit

end

end Lachesis.Flow.Barriers.GrantSlot
