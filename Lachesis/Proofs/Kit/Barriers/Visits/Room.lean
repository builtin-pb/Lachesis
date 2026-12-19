import Proofs.Kit.Barriers.Visits.Allocator

/-! # The owner, name and optional room test of each allocator access -/

namespace Lachesis.Flow.Barriers

open Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {s s' : State} {z : Instr Nat} {c i j k n : Nat} {x y : Src Nat}

variable {a : Access Loc Empty .thread}

def AtAllocator (e : Env Nat Loc) (c h : Nat) (z : Instr Nat)
    (k j : Nat) (a : Access Loc Empty .thread) :=
  e.leads ∧ h = c ∧ k = 2 ∧ j = 0 ∧ a.op.reads ∧ allocator z ∧
    (a.op.blocks → ∃ x y b units v, z = .alloc x y ∧ Val.commonRoom [.tmem TmemState.init] units ∧
      a = ⟨[.alloc c],.rmw .weak (.alloc b units) (some (.wait (.room units))) v⟩)

private theorem no_cells {n m x cs} (h : ((ℓ.prog d).env t).span x m n = some cs) :
    Loc.alloc c ∉ cs := by
  intro mem
  obtain ⟨_,_,atL⟩ := mapM_mem h _ mem
  cases located atL

private theorem no_bytes {x ls} (h : ((ℓ.prog d).env t).bytes (.sp .shared) 4 4 x = some ls) :
    Loc.alloc c ∉ ls := by
  intro mem
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,atL⟩ := mapM_mem h _ mem
  cases located atL

private theorem skip_sync {l mt ys}
    (hit : ((syncEvs ((ℓ.prog d).env t) s l false mt ++ ys)[k]?).bind (·[j]?) = some (.acc a))
    (atL : Loc.alloc c ∈ a.fp) : ∃ i, k = i+2 ∧ (ys[i]?).bind (·[j]?) = some (.acc a) := by
  rcases k with _|_|k
  · rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
    subst a
    simp [env_meet] at atL
  · cases j <;> simp [syncEvs] at hit
    subst a
    simp [env_meet] at atL
  exact ⟨k,rfl,hit⟩

theorem Grant.access (h : Grant ((ℓ.prog d).env t) s t.1 r x y)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc a))
    (atL : Loc.alloc c ∈ a.fp) : AtAllocator ((ℓ.prog d).env t) c t.1 (.alloc x y) k j a := by
  obtain ⟨_,_,fp,_,_,bytes,mt,b,units,cs,v,u,w,w',size,valid,shape⟩ := h
  rw [shape] at hit
  obtain ⟨i,rfl,atI⟩ := skip_sync hit atL
  by_cases lead : ((ℓ.prog d).env t).leads = true
  · rcases i with _|_|_|_|_|i <;> cases j <;> simp [lead] at atI
    all_goals subst a
    · obtain rfl : c = _ := Loc.alloc.inj (List.mem_singleton.mp atL)
      exact ⟨lead,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨x,y,b,units,v,rfl,room_for size,rfl⟩⟩
    · exact (no_cells (valid lead).2 atL).elim
    · exact (no_bytes bytes atL).elim
    all_goals simp [env_meet] at atL
  simp [lead] at atI
  obtain ⟨_,_,rfl⟩ := atI
  simp [env_meet] at atL

def OnlyAllocator (e : Env Nat Loc) (h : Nat) (z : Instr Nat) (r : StepOut Loc) (c : Nat) :=
  (∀ {k j : Nat} {a : Access Loc Empty .thread},
    (r.own[k]?).bind (·[j]?) = some (.acc a) → Loc.alloc c ∈ a.fp → AtAllocator e c h z k j a) ∧
  ∀ {i j : Nat} {a : Access Loc Nat .unit},
    (r.unit[i]?).bind (·[j]?) = some a → Loc.alloc c ∉ a.fp

theorem classify_allocator (unpaired : d.paired = false) (ht : Took ((ℓ.prog d).env t) s z r s') :
    OnlyAllocator ((ℓ.prog d).env t) t.1 z r c := by
  by_cases other : allocator z = false
  · have valid := other_than_allocator (c := c) unpaired other ht
    exact ⟨fun h l => (valid.1 h l).elim,valid.2⟩
  cases z <;> try exact (other rfl).elim
  case alloc =>
    obtain ⟨none,h⟩ := grant_of unpaired ht
    exact ⟨fun hit loc => (h (.inr ⟨_,_,_,hit⟩)).access hit loc,by simp [none]⟩
  case relinquish =>
    obtain ⟨⟨mt,v,_,_⟩,step⟩ := ht
    simp only [Instr.step,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
      Env.peerWait_unpaired (env_pair unpaired t),Option.bind_eq_bind,Option.bind_some] at step
    obtain ⟨none,h⟩ := taken step
    refine ⟨?_,by simp [none]⟩
    intro k j a hit loc
    obtain ⟨rs,hrs,shape⟩ := h (.inr ⟨_,_,_,hit⟩)
    rw [shape] at hit
    obtain ⟨i,rfl,atI⟩ := skip_sync hit loc
    split at hrs <;> cases hrs <;> simp at atI
    obtain ⟨rfl,rfl,rfl⟩ := atI
    obtain rfl : c = _ := Loc.alloc.inj (List.mem_singleton.mp loc)
    exact ⟨by assumption,rfl,rfl,rfl,rfl,rfl,fun h => by contradiction⟩
  case dealloc =>
    obtain ⟨⟨mt,v,u,_,_⟩,step⟩ := ht
    simp only [Instr.step,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
      Env.peerWait_unpaired (env_pair unpaired t),Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,step⟩ := step
    obtain ⟨none,h⟩ := taken step
    refine ⟨?_,by simp [none]⟩
    intro k j a hit loc
    obtain ⟨rs,hrs,shape⟩ := h (.inr ⟨_,_,_,hit⟩)
    rw [shape] at hit
    obtain ⟨i,rfl,atI⟩ := skip_sync hit loc
    split at hrs
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hrs
      obtain ⟨cs,hcs,rfl⟩ := hrs
      cases i <;> rcases j with _|_|j <;> simp at atI
      · subst a
        obtain rfl : c = _ := Loc.alloc.inj (List.mem_singleton.mp loc)
        exact ⟨by assumption,rfl,rfl,rfl,rfl,rfl,fun h => by contradiction⟩
      subst a
      exact (no_cells hcs loc).elim
    cases hrs
    simp at atI

end Lachesis.Flow.Barriers

/-! ## Every real allocator update has the same performing thread -/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc} {b : E} {c : Nat}

theorem allocator_event (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (unpaired : d.paired = false) (hw : ℓ.nthreads % 32 = 0)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (ni : ¬G.IsInit b) (hit : G.In b (.alloc c)) :
    ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i g z a,
      t.1.val = c ∧ t.2.val % 32 = 0 ∧ name b = .own t i 2 0 ∧
      d.body[((tape t).st i).pc]? = some (g,z) ∧
      Guard.eval ((ℓ.prog d).env t) ((tape t).st i) g = some true ∧ allocator z ∧
      G.ev b = .own t (t,i) 2 (.acc a) ∧ G.Reads b ∧
      (G.blocks b → ∃ x y l units v, z = .alloc x y ∧ Val.commonRoom [.tmem TmemState.init] units ∧
        a = ⟨[.alloc c],.rmw .weak (.alloc l units) (some (.wait (.room units))) v⟩) := by
  cases ev : G.ev b with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit u y =>
    obtain ⟨t,i,m,j,r,o,_,h,ha,_,eq⟩ := unit_name hn ev
    have hv := (tape t).step h
    have same := congrArg Access.fp eq
    change y.fp = o.fp at same
    simp only [Exec.In,Exec.fp,ev,same] at hit
    unfold Valid at hv
    split at hv
    next =>
      rcases post_of_step hv with ⟨_,go⟩|⟨_,rfl,_⟩
      · exact ((classify_allocator unpaired go).2 ha hit).elim
      simp at ha
    contradiction
  | own t rec k x =>
    obtain ⟨i,j,rfl,tag,own⟩ := own_name hn ev
    obtain ⟨r,atI,ha⟩ := Option.bind_eq_some_iff.mp own
    have hv := (tape t).step atI
    obtain ⟨_,g,z,line,facts⟩ := stepFacts hv
    unfold Valid at hv
    rw [line] at hv
    rcases post_of_step hv with ⟨on_,go⟩|⟨_,rfl,_⟩
    swap
    · simp at ha
    cases x with
    | acc a =>
      change Loc.alloc c ∈ G.fp b at hit
      rw [Exec.fp,ev] at hit
      obtain ⟨lead,home,rfl,rfl,rd,act,stall⟩ := (classify_allocator unpaired go).1 ha hit
      have mod := (full_leader hw).mp lead
      refine ⟨_,_,_,_,_,home,mod,tag,line,on_,act,rfl,?_,fun blocked => stall ?_⟩
      · simpa [Exec.Reads,Exec.acc?,ev] using rd
      simpa [Exec.blocks,Exec.acc?,ev] using blocked
    | meet l o ins =>
      obtain ⟨_,_,place,_⟩ := facts.meet _ _ _ ⟨_,_,ha⟩
      simp [Exec.In,Exec.fp,ev,Ev.fp,place,env_meet] at hit
    | _ => simp [Exec.In,Exec.fp,ev,Ev.fp] at hit

end Lachesis.Flow.Barriers

/-! ## The first allocator update cannot wait for room -/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc} {b : E} {c issuer : Nat}

theorem Allocations.room (control : Allocations issuer tape) (unpaired : d.paired = false)
    (hw : ℓ.nthreads % 32 = 0)
    (full : (ℓ.prog d).Executes runs G) (hang : G.HangAt D)
    (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (hb : G.WaitsAt D b) (hit : G.In b (.alloc c)) : G.AnswersLast H b := by
  classical
  obtain ⟨name,inj,_,hn,_⟩ := id full
  have noninit : ¬G.IsInit b := fun h => hb.1 (hang.1 _ h)
  obtain ⟨t,i,g,z,acc,home,lead,tag,line,on_,act,ev,_,stall⟩ :=
    allocator_event tape unpaired hw hn noninit hit
  have role := control.owner (full.upTo.own_lt ev) line on_ act
  obtain ⟨x,y,l,k,v,rfl,good,rfl⟩ := stall hb.2.1
  obtain ⟨w,initial⟩ := full.initial (.alloc c)
  let w0 : {e // D e} := ⟨w,hang.1 _ ⟨_,_,initial⟩⟩
  have init : H.ev w0 = .init (.alloc c) (.tmem TmemState.init) := hp.init initial
  have only (u : {e // D e}) (wr : H.Writes u) (mem : H.In u (.alloc c)) : u = w0 := by
    have writes := (hp.Writes u).mp wr
    have inG := (hp.In u _).mp mem
    by_cases fresh : G.IsInit u.val
    · obtain ⟨p,_,e⟩ := fresh
      obtain rfl : Loc.alloc c = p := by simpa [Exec.In,Exec.fp,e] using inG
      exact Subtype.ext (full.upTo.init_unique e initial)
    obtain ⟨t',j,_,_,_,home',lead',tag',line',on',op,ev',reads,_⟩ :=
      allocator_event tape unpaired hw hn fresh inG
    have role' := control.owner (full.upTo.own_lt ev') line' on' op
    have eq : t' = t := Prod.ext (Fin.ext (home'.trans home.symm)) (Fin.ext (by omega))
    subst t'
    rcases lt_trichotomy j i with before | rfl | after
    · exact (control.first (full.upTo.own_lt ev) line on_ before line' op).elim
    · exact (hb.1 (inj (tag'.trans tag.symm) ▸ u.property)).elim
    exact (hb.1 (hang.2.1 b u u.property (.inl
      ⟨.inl hb.2.1,full.upTo.order ev ev' (.inl after),
        .inr ⟨.inl writes,.inr (.inl fun h => h.2 reads)⟩⟩))).elim
  refine ⟨.tmem TmemState.init,rfl,⟨w0,_,hit,by simp [Exec.Writes,init],
    by simp [Exec.In,Exec.fp,init],fun u wr mem => ?_⟩,?_,?_⟩
  · rw [only u wr mem]
    exact adm.wf.co_irrefl _
  · intro u p key wr mem _
    obtain rfl : p = .alloc c := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using key
    rw [only u wr mem]
    simp [Exec.wv,init]
  rw [show G.grant? b = some ((t,(t,i)),k) by simp [Exec.grant?,ev]]
  obtain ⟨base,hbase,fit⟩ := List.any_eq_true.mp good
  simp only [List.all_cons,List.all_nil,Bool.and_true] at fit
  refine ⟨base,hbase,?_⟩
  intro e group u l inE wr mem _
  obtain ⟨size,key⟩ := Exec.grant_member (G := G) group
  obtain ⟨stage,fp,op,b0,n,v0,other⟩ := Exec.grant_event key
  obtain ⟨m,j,eq,_,ho⟩ := Prog.own_name hn other
  have same : i = m := congrArg Prod.snd eq
  subst m
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp ho
  have hv := (tape t).step hr
  change ((ℓ.prog d).env t).code[((tape t).st i).pc]? = some (g,.alloc x y) at line
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨_,go⟩|⟨_,rfl,_⟩
  swap
  · simp at hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,shape⟩ :=
    (grant_of unpaired go).2 (.inr ⟨_,_,_,hx⟩)
  obtain ⟨ys,row,item⟩ := Option.bind_eq_some_iff.mp hx
  have here : Ev.acc ⟨fp,.rmw op (.alloc b0 n) (some (.wait (.room size))) v0⟩ ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? row,List.mem_of_getElem? item⟩
  rw [shape] at here
  have leads := (full_leader (d := d) hw).mpr lead
  simp [syncEvs,meetEv,leads] at here
  obtain rfl : l = .alloc c := by simpa [Exec.In,Exec.fp,other,Ev.fp,here.1,home] using inE
  rw [only u wr mem]
  exact ⟨TmemState.init,by simp [Exec.wv,init],fit⟩

end Lachesis.Flow.Barriers

/-!
## A returned grant forces the leader's extra arrival

Before it, there is the ordinary rendezvous and then only one
possible wait for room. No room test can be pending.
-/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m : Nat} {x : Ev Loc} {b : E}

open Exec.Protocol

variable {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {name : {e // D e} → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {a : Permissions} {open_ prior : Std.HashSet Nat}

variable {issuer : Nat} {r : StepOut Loc} {l : Loc} {w : Val} {e : E}

theorem Aligned.extra_done {addr size : Src Nat} (A : Aligned G D C tape stop) (hw : ℓ.nthreads % 32 = 0)
    (control : Allocations issuer tape)
    (early : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (positions C tape t i) k)
    (late : 1 < k) (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32)
    (eq : positions C tape u j = positions C tape t i)
    (lead : ((ℓ.prog d).env u).leads) (atJ : (runs u)[j]? = some r)
    (grant : Grant ((ℓ.prog d).env u) ((tape u).st j) u.1 r addr size)
    (arrive : G.ev e = .own u (u,j) 5 (.acc ⟨[l],.rmw .weak .rendezvousArrive none w⟩)) :
    D e := by
  by_contra missing
  obtain ⟨q,hq,rfl|pre⟩ := A.hang.2.2.2.1 e ⟨_,_,_,_,arrive⟩ missing
  · have h := hq.2.1
    simp [Exec.blocks,Exec.acc?,arrive,Op.blocks] at h
  obtain ⟨u',_,m,y,ev⟩ := hq.thread
  obtain ⟨j',p,r',rfl,slot,hit⟩ := A.full.upTo.own_at ev
  obtain ⟨rfl,order⟩ := A.full.upTo.po_at pre ev arrive
  rcases order with before|⟨rfl,lt⟩
  · exact early hq ev ⟨cta,warp⟩ (.inl ((C.monotone (tape _) before).trans_eq eq))
  by_cases small : m < 2
  · exact early hq ev ⟨cta,warp⟩ (.inr ⟨eq,by omega⟩)
  rw [atJ] at slot
  cases slot
  have blocked := hq.2.1
  cases y <;> simp only [Exec.blocks,Exec.acc?,ev] at blocked <;> try cases blocked
  case acc y =>
    have mem := grant.block lead (by omega) lt hit (by simpa using blocked)
    exact A.hang.no_answer hq fun H hp adm =>
      control.room A.unpaired hw A.full A.hang hp adm hq (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using mem)

end Lachesis.Flow.Barriers
