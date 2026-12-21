import Proofs.Kit.Barriers.Trace.Publication
import Proofs.Kit.Barriers.Handles.Timeline
import Proofs.Kit.Barriers.Visits.Fault

/-!
# A cut before the release of a named barrier

Require an actual synchronizing arrival from the chosen member.
The two cuts only locate the releasing and receiving instructions.
They do not by themselves provide any cross-thread order.
-/

namespace Lachesis.Flow.Barriers

open Front Prog Warp Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j p q k : Nat}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e : E} {x : Ev Loc} {id : BarId}

private theorem immediate {s s' : State} {r : StepOut Loc} {n : Src Nat}
    (step : Took ((ℓ.prog d).env t) s (.bar (.imm id.val) n .sync) r s') (live : s'.fault = false) :
    ∃ p y, (r.own[3]?).bind (·[0]?) = some (.acc
      ⟨[.bar t.1 id],.read (.strong .acquire .cta) (.wait (.past p)) y⟩) := by
  have eq : s.barId ((ℓ.prog d).env t) (.imm id.val) = some id := by
    simp only [TState.barId,TState.val,Option.bind_eq_bind,Option.bind_some,
      Nat.mod_eq_of_lt (show id.val < 2^32 by omega),dite_eq_left id.isLt]
  obtain ⟨⟨mt,m,v⟩,step⟩ := step
  simp only [Instr.step,eq,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    meetStep,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step⟩ := step
  split at step <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
  · exact ⟨m.phase,v,rfl⟩
  contradiction

private theorem FreshBarrier.later (fresh : FreshBarrier d.body p q id) (unpaired : d.paired = false)
    {a m y} (he : (ℓ.prog d).Executes runs G)
    (event : G.ev a = .own u (u,j) m (.acc y)) (hit : Loc.bar u.1 id ∈ y.fp) :
    q < ((tape u).st j).pc := by
  obtain ⟨_,_,_,eq,atJ,h⟩ := he.upTo.own_at event
  cases eq
  obtain ⟨_,_,⟨g,addr,n,w,line,num⟩,_⟩ := (named_record unpaired ((tape u).step atJ)).1 h hit
  apply lt_of_not_ge
  intro le
  obtain ⟨k,rfl,ne⟩ := fresh.2 line le
  simp only [TState.barId,TState.val,Option.bind_eq_bind,Option.bind_some] at num
  split at num
  · exact ne (congrArg Fin.val (Option.some.inj num))
  contradiction

theorem FreshBarrier.before (fresh : FreshBarrier d.body p q id) (unpaired : d.paired = false)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (delivers : Delivers ℓ G)
    (cta : t.1 = u.1) (warp : t.2.val/32 = u.2.val/32)
    (onRelease : Single (tape u) q) (onAcquire : Single (tape t) p)
    (after : p < ((tape t).st i).pc)
    (event : G.ev e = .own t (t,i) k x) (plain : G.tcgen05 e = false) :
    ∃ j, j < (runs u).length ∧ ((tape u).st j).pc = q ∧ ((tape u).st (j+1)).fault = false ∧
      ∀ {w m y}, G.ev w = .own u (u,j) m y → G.tcgen05 w = false → G.BasePath w e := by
  have lt := he.upTo.own_lt event
  obtain ⟨n,lt',pc,live⟩ := onAcquire.before (Nat.zero_le _) after lt.le ((tape t).fault_free lt)
  have small := lt'.trans lt
  have atN := List.getElem?_eq_getElem small
  obtain ⟨count,line⟩ := fresh.1
  rw [←pc] at line
  obtain ⟨phase,y,record⟩ := immediate (id := id)
    (took line rfl ((tape t).fault_free small) ((tape t).step atN)) live
  obtain ⟨b,acq⟩ := he.own_of atN record
  obtain ⟨a,m,k',z,rel,hit,obs,sync,first⟩ := delivers cta warp acq
  have right := fresh.later (tape := tape) unpaired he rel (by rwa [←cta])
  have lm := he.upTo.own_lt rel
  obtain ⟨j,earlier,grant,ok⟩ := onRelease.before (Nat.zero_le _) right lm.le ((tape u).fault_free lm)
  refine ⟨j,earlier.trans lm,grant,ok,?_⟩
  intro w h y' atW normal
  have bridge := Exec.Obs.path ha obs sync
  have last : G.tcgen05 b = false := by simp [Exec.tcgen05,acq]
  have out := Exec.path_plain (he.upTo.order atW rel (.inl earlier)) (.inl normal) first
  exact out.trans (bridge.trans (Exec.path_plain (he.upTo.order acq event (.inl lt')) (.inl last) plain))

end Lachesis.Flow.Barriers

/-!
## Publication of the handle

Only the response of a single CTA's grant is needed here. The value
of its allocated base is determined separately by allocator history.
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

variable {m n : Nat} {y : Val} {id : BarId}
variable (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
  (fresh : FreshBarrier d.body a.barrier a.grant id) (delivery : Delivers ℓ G)
include he ha fresh delivery

theorem Evidence.publish (read : a.Fetched v b tape G c e y) :
    ∃ w n, a.Stored v b tape G c w n ∧ w ≠ e ∧ G.Cause w e := by
  obtain ⟨t,i,rfl,role,pc,event⟩ := read
  let u : Fin ℓ.nctas × Fin ℓ.nthreads := (t.1,⟨32*a.issuer,by have := t.2.isLt; omega⟩)
  have issuer : u.2.val/32 = a.issuer := by simp [u]
  have lead := (full_leader (d := d) (t := u) A.width).mpr (by simp [u])
  have arrival : Single (tape u) a.grant := A.cuts issuer (p := a.grant) (by simp [sites])
  have wait : Single (tape t) a.barrier := A.cuts role (p := a.barrier) (by simp [sites])
  have plain : G.tcgen05 e = false := by rw [Exec.tcgen05,event]
  obtain ⟨j,lt,grant,ok,path⟩ := fresh.before (t := t) (u := u) (tape := tape) A.unpaired he ha
    delivery rfl (role.trans issuer.symm)
    arrival wait (A.lines.order.2.1.trans_eq pc.symm) event plain
  have atJ := List.getElem?_eq_getElem lt
  obtain ⟨_,o,_,_,_,_,_,_,_,_,shape⟩ := (A.give atJ grant).2 (.inl ok)
  obtain ⟨w,store⟩ := he.own_of (k := 4) (j := 0)
    (x := .acc ⟨span v u.1 b,.write .weak (32*o)⟩) atJ (by rw [shape,ite_eq_left lead]; rfl)
  have base := path store (by rw [Exec.tcgen05,store])
  exact ⟨w,32*o,⟨u,j,rfl,rfl,grant,store⟩,ha.base_ne base,
    ha.base_cause base (Exec.proxy_own store) (Exec.proxy_own event)⟩

omit A he ha fresh delivery in
theorem Touch.writer (h : a.Touch v b tape G c e) (write : G.Writes e) :
    ∃ n, a.Stored v b tape G c e n := by
  rcases h with hit | ⟨_,_,_,_,_,_,ev⟩
  · exact hit
  simp [Exec.Writes,Exec.acc?,ev,Op.writes] at write

omit A he ha fresh delivery in
theorem Touch.reader (h : a.Touch v b tape G c e) (read : G.Reads e) :
    ∃ y, a.Fetched v b tape G c e y := by
  rcases h with ⟨_,_,_,_,_,_,ev⟩ | hit
  · simp [Exec.Reads,Exec.acc?,ev,Op.reads] at read
  exact hit

omit A he ha fresh delivery in
theorem Stored.properties (h : a.Stored v b tape G c e n) :
    G.Writes e ∧ ¬G.IsInit e ∧ G.fp e = span v c b ∧ G.wv e = .num n := by
  obtain ⟨t,_,rfl,_,_,ev⟩ := h
  simp [Exec.Writes,Exec.IsInit,Exec.fp,Ev.fp,Exec.wv,Exec.acc?,ev,Op.writes]

theorem Evidence.value (read : a.Fetched v b tape G c e y) :
    ∃ w n, a.Stored v b tape G c w n ∧ y = .num n := by
  obtain ⟨w,n,store,ne,order⟩ := A.publish he ha fresh delivery read
  obtain ⟨t,i,rfl,_,_,ev⟩ := read
  obtain ⟨write,ni,fp,num⟩ := store.properties
  have same : G.fp e = span v t.1 b := by rw [Exec.fp,ev]; rfl
  have fits : n < 2 ^ (8 * (G.fp e).length) := by
    obtain ⟨o,k,grant,rfl⟩ := A.stored he ha store
    have := grant.limit
    rw [same]
    change 32*o < 2^32
    omega
  have last : G.rv e = G.wv w := by
    refine ha.read_last (by simp [Exec.Reads,Exec.acc?,ev,Op.reads]) (Exec.not_init_own ev)
      (Exec.not_nc_acc ev) write ni (fp.trans same.symm) (.inr ⟨n,8,num,?_,fits⟩) ne order ?_
    · intro l hl
      rw [same] at hl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      rw [he.space]
      rfl
    intro z l wr other touched hl _ distinct
    rw [Exec.In,same] at hl
    obtain ⟨_,hit⟩ := (A.touch he hl other (.inr wr) touched).writer wr
    exact (distinct (A.unique he hit store).1).elim
  exact ⟨w,n,store,by simpa [Exec.rv,Exec.acc?,ev,Op.rv?] using last.trans num⟩

/-! ## Race, value and lifetime obligations on the handle bytes -/

theorem Evidence.protected (coherent : ∀ e, ¬G.IsNc e)
    (hl : l ∈ span v c b) (done : Prop) : G.Protected l done := by
  refine Exec.Protected.of_data (T := a.Touch v b tape G c) ha coherent
    (fun hi used hit => A.touch he hl hi used hit) ?_ ?_ ?_ ?_ ?_ ?_
  · intro w e _ _ init atW
    obtain ⟨l',val,h⟩ := init
    obtain rfl : l = l' := by simpa [Exec.In,Exec.fp,h] using atW
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rw [Exec.wv,h,he.initial_value h]
    rfl
  · intro e touch
    rcases touch with ⟨_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩
    · exact Exec.Data.write ev
    exact Exec.Data.read ev
  · intro e touch _
    have home : G.home = Loc.home := by
      obtain ⟨_,_,_,_,_,_,_,_,hh,_⟩ := he
      exact hh
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rw [home]
    rcases touch with ⟨_,_,_,ct,_,_,ev⟩|⟨_,_,_,ct,_,_,ev⟩
    all_goals simp only [Exec.originCta,ev]; exact (he.upTo.own_cta ev).trans ct
  · intro e touch write
    obtain ⟨n,store⟩ := touch.writer write
    exact ⟨n,store.properties.2.2.2⟩
  · intro e x left right _ _ write diff _
    obtain ⟨n,store⟩ := left.writer write
    rcases right with ⟨m,other⟩ | ⟨y,read⟩
    · exact (diff (A.unique he store other).1).elim
    obtain ⟨w,m,sent,_,order⟩ := A.publish he ha fresh delivery read
    cases (A.unique he store sent).1
    exact .inl order
  intro e touched _ read
  obtain ⟨y,loaded⟩ := touched.reader read
  obtain ⟨w,m,sent,diff,order⟩ := A.publish he ha fresh delivery loaded
  exact ⟨w,.inl ⟨m,sent⟩,sent.properties.1,by rw [Exec.In,sent.properties.2.2.1]; exact hl,diff,order⟩

end Lachesis.Flow.Barriers.GrantSlot

/-!
## Carry the handle through to release

A cut on both sides of the interval and a register preservation
check suffice, even on a prefix ending just before deallocation.
No certificate of convergence is used to infer a handle value.
-/

namespace Lachesis.Flow.Barriers

theorem Single.less {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
    {x : Tape e rs} {q i j : Nat} (h : Single x q)
    (final : (x.st j).pc ≤ q) (lt : i < j) (lim : j ≤ rs.length)
    (live : (x.st j).fault = false) : (x.st i).pc < q := by
  induction j with
  | zero => omega
  | succ j ih =>
    have prev := lt_of_not_ge fun hq => final.not_gt ((h lim live).mpr hq)
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq | lt'
    · exact eq.symm ▸ prev
    exact ih prev.le lt' (Nat.le_of_lt lim) (x.fault_free lim)

end Lachesis.Flow.Barriers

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

variable {m n : Nat} {y : Val} {id : BarId}
variable (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
  (fresh : FreshBarrier d.body a.barrier a.grant id) (delivery : Delivers ℓ G)
include he ha fresh delivery

theorem Evidence.register (role : t.2.val/32 = a.issuer)
    (lim : i ≤ (runs t).length) (live : ((tape t).st i).fault = false)
    (pc : ((tape t).st i).pc = a.free) :
    ∃ w n, a.Stored v b tape G t.1 w n ∧
      ((tape t).st i).regs a.dst = some (n % 2^(8*4)) := by
  have load : Single (tape t) a.read := A.cuts role (p := a.read) (by simp [sites])
  have free : Single (tape t) a.free := A.cuts role (p := a.free) (by simp [sites])
  have right : a.read < a.free := A.lines.order.2.2.1.trans A.lines.order.2.2.2
  obtain ⟨j,lt,atRead,_⟩ := load.before (Nat.zero_le _) (right.trans_eq pc.symm) lim live
  have atJ := List.getElem?_eq_getElem (lt.trans_le lim)
  obtain ⟨val,m,loaded,eq,ret⟩ := A.load atJ role atRead
  obtain ⟨e,event⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨span v t.1 b,.read .weak .ret val⟩)
    atJ (by rw [eq]; rfl)
  obtain ⟨w,n,store,rfl⟩ := A.value he ha fresh delivery
    (show a.Fetched v b tape G t.1 e val from ⟨t,j,rfl,role,atRead,event⟩)
  change m = n % 2^(8*4) at loaded
  refine ⟨w,n,store,?_⟩
  rw [←loaded]
  have same : ∀ k, j+1 ≤ k → k ≤ i → ((tape t).st k).regs a.dst = some m := by
    intro k low
    induction k,low using Nat.le_induction with
    | base => exact fun _ => ret
    | succ k low ih =>
      intro high
      have small := Nat.lt_of_succ_le (high.trans lim)
      have ok : ((tape t).st (k+1)).fault = false := by
        rcases high.eq_or_lt with eq | lt
        · rw [eq]; exact live
        exact (tape t).fault_free (lt.trans_le lim)
      obtain ⟨_,_,_,line,facts⟩ := stepFacts ((tape t).step (List.getElem?_eq_getElem small))
      have left := load.later atRead low small.le ((tape t).fault_free small)
      have before := free.less pc.le high lim live
      exact (facts.regs ok a.dst (A.lines.preserved line left before)).trans (ih (by omega))
  exact same i lt le_rfl

private theorem Evidence.offer {o : Offer} {ins : Offers} {g : Guard Nat} {x size : Src Nat}
    (meet : ownAt runs t i k j = some (.meet l o ins))
    (code : d.body[o.site]? = some (g,.dealloc x size)) :
    ∃ w n r q, l = .meet t.1 r q ∧ a.Stored v b tape G t.1 w n ∧
      (Nat.unpair o.arg).2 = n % 2^(8*4) := by
  obtain ⟨r,atI,hit⟩ := Option.bind_eq_some_iff.mp meet
  obtain ⟨_,_,_,line,F⟩ := stepFacts ((tape t).step atI)
  obtain ⟨_,on_,place,site,offered⟩ := F.meet _ _ _ ⟨_,_,hit⟩
  rw [site] at code
  rw [env_code] at line
  cases code.symm.trans line
  have small := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨args,_,allow⟩ := A.seen small code on_ rfl
  have check := (Bool.and_eq_true_iff.mp allow).1
  simp only [parameters,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨role,pc⟩,_⟩ := check
  obtain ⟨s,release⟩ := A.lines.release
  rw [pc] at code
  cases code.symm.trans release
  obtain ⟨w,n,stored,loaded⟩ := A.register he ha fresh delivery role small.le ((tape t).fault_free small) pc
  have arg := offered rfl
  simp only [argOf,TState.val,loaded,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at arg
  obtain ⟨_,_,eq⟩ := arg
  refine ⟨w,n,_,_,place,stored,?_⟩
  rw [←eq,Nat.unpair_pair]

theorem Evidence.agrees {C : Cert} {special : Flow.Line → Bool}
    (common : Common C tape (fun t => (runs t).length))
    (hr : (ℓ.prog d).Runs runs) (ok : C.covers special d)
    (other : ∀ g z, special (g,z) → z.mask = none) : FreeAgrees ℓ d runs := by
  intro t i k j u i' k' j' l o o' ins ins' g x size meet meet' code
  have site := (common.same hr ok other meet meet' (Warp.visit meet).length (Warp.visit meet').length).1
  obtain ⟨w,n,r,q,place,store,addr⟩ := A.offer he ha fresh delivery meet code
  rw [site] at code
  obtain ⟨w',n',r',q',place',store',addr'⟩ := A.offer he ha fresh delivery meet' code
  have cta := (Loc.meet.inj (place.symm.trans place')).1
  rw [←cta] at store'
  rw [addr,addr',(A.unique he store store').2]

end Lachesis.Flow.Barriers.GrantSlot
