import Proofs.Kit.Barriers.Handles.Access
import Proofs.Kit.Allocator.History
import Proofs.Kit.Barriers.Visits.Room

/-!
# The timeline of the three updates on the CTA's allocator word

A mark is an event in the execution. A visit only needs a tape,
for example the release forced by a completed non-canceled lane.
Neither assumes that a later visit will occur.
-/

namespace Lachesis.Flow.Barriers.GrantSlot

open Front Prog Warp Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j p k c : Nat} {r : StepOut Loc}
  {l : Loc} {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e w : E}

section

def Visit (a : GrantSlot) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (c p : Nat) : Prop :=
  ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i r,
    t.1.val = c ∧ t.2.val = 32*a.issuer ∧ ((tape t).st i).pc = p ∧
    (runs t)[i]? = some r ∧ AccessOrLive r ((tape t).st (i+1))

def Mark (a : GrantSlot) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (c p : Nat) (e : E) : Prop :=
  ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i x,
    t.1.val = c ∧ t.2.val = 32*a.issuer ∧ ((tape t).st i).pc = p ∧
    G.ev e = .own t (t,i) 2 (.acc x) ∧ .alloc c ∈ x.fp

variable {q n : Nat} (A : a.Evidence v b tape)
  (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)

include A in
theorem Evidence.prior (visit : a.Visit tape c p) (mem : q ∈ a.sites) (lt : q < p) : a.Visit tape c q := by
  obtain ⟨t,i,r,home,lead,atP,atI,_⟩ := visit
  have cut : Single (tape t) q := A.cuts (t := t) (by omega) mem
  have lim := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨j,hj,atQ,ok⟩ := cut.before (Nat.zero_le _) (lt.trans_eq atP.symm) lim.le ((tape t).fault_free lim)
  exact ⟨t,j,_,home,lead,atQ,List.getElem?_eq_getElem (hj.trans lim),.inl ok⟩

include he in
theorem Mark.visit (event : a.Mark tape G c p e) : a.Visit tape c p := by
  obtain ⟨t,i,x,home,lead,pc,ev,_⟩ := event
  obtain ⟨_,_,_,eq,atI,h⟩ := he.upTo.own_at ev
  cases eq
  exact ⟨_,_,_,home,lead,pc,atI,.inr ⟨_,_,_,h⟩⟩

include A he
theorem Evidence.position (ni : ¬G.IsInit e) (hit : G.In e (.alloc c)) :
    a.Mark tape G c a.grant e ∨ a.Mark tape G c a.permit e ∨ a.Mark tape G c a.free e := by
  obtain ⟨_,_,_,hn,_⟩ := he.upTo
  obtain ⟨t,i,g,z,x,home,lead,_,line,fire,op,ev,_⟩ := allocator_event tape A.unpaired A.width hn ni hit
  have ask : ((a.watch d.body.length).request z).isNone = false := by
    cases z <;> first | rfl | contradiction
  obtain ⟨_,_,check⟩ := A.seen (he.upTo.own_lt ev) line fire ask
  have h := (Bool.and_eq_true_iff.mp check).1
  change Loc.alloc c ∈ G.fp e at hit
  rw [Exec.fp,ev] at hit
  cases z <;> try contradiction
  all_goals simp only [parameters,Bool.and_eq_true,beq_iff_eq] at h
  case alloc => exact .inl ⟨t,i,x,home,by omega,h.1.2,ev,hit⟩
  case relinquish => exact .inr (.inl ⟨t,i,x,home,by omega,h.2,ev,hit⟩)
  case dealloc => exact .inr (.inr ⟨t,i,x,home,by omega,h.1.2,ev,hit⟩)

include ha in
theorem Evidence.compare (x : a.Mark tape G c p e) (y : a.Mark tape G c q w) (mem : p ∈ a.sites) :
    (p = q → e = w) ∧ (p < q → e ≠ w ∧ G.Cause e w) := by
  obtain ⟨t,i,z,home,lead,pc,ev,hit⟩ := x
  obtain ⟨u,j,z',home',lead',pc',ev',hit'⟩ := y
  obtain rfl : t = u := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (lead.trans lead'.symm))
  have cut : Single (tape t) p := A.cuts (t := t) (by omega) mem
  have left := he.upTo.own_lt ev
  have right := he.upTo.own_lt ev'
  constructor
  · rintro rfl
    obtain rfl := cut.once pc pc' left right
    obtain ⟨name,inj,_,hn,_⟩ := he.upTo
    have tag {w x} (atJ : G.ev w = .own t (t,i) 2 (.acc x)) (l : Loc.alloc c ∈ x.fp) :
        name w = .own t i 2 0 := by
      have mem : G.In w (.alloc c) := by rw [Exec.In,Exec.fp,atJ]; exact l
      obtain ⟨_,_,_,_,_,_,_,label,_,_,_,ev,_⟩ := allocator_event tape A.unpaired A.width hn (Exec.not_init_own atJ) mem
      cases ev.symm.trans atJ
      exact label
    exact inj ((tag ev hit).trans (tag ev' hit').symm)
  intro lt
  obtain ⟨n,lt',here,_⟩ := cut.before (Nat.zero_le _) (lt.trans_eq pc'.symm) right.le ((tape t).fault_free right)
  obtain rfl := cut.once pc here left (lt'.trans right)
  have base := (he.access_order ev ev' (.inl lt')).base
  exact ⟨ha.base_ne base,
    ha.base_cause base (Exec.proxy_own ev) (Exec.proxy_own ev')⟩

end

/-! ## The value read by each allocator operation -/

section

variable {q o n : Nat} {val : Val} {state : TmemState}
  {update : Upd} {use : Option (Use .thread)}
  (A : a.Evidence v b tape) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)

structure Change (a : GrantSlot) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (c p : Nat) (e : E) (s : TmemState) : Prop where
  atSite : a.Mark tape G c p e
  reads : G.Reads e
  writes : G.Writes e
  obj : G.obj e
  fp : G.fp e = [.alloc c]
  defined : ∀ op ∈ G.acc? e, op.2.defined
  value : G.wv e = .tmem s

theorem Mark.ni (x : a.Mark tape G c p e) : ¬G.IsInit e := by
  obtain ⟨_,_,_,_,_,_,ev,_⟩ := x
  exact Exec.not_init_own ev

theorem changed (h : a.Mark tape G c p e)
    (ev : G.ev e = .own t (t,i) 2 (.acc ⟨[.alloc c],.rmw .weak update use val⟩))
    (obj : update.obj) (ok : (Op.rmw (R := E) .weak update use val).defined)
    (after : update.eval val = some (.tmem state)) : a.Change tape G c p e state := by
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Exec.Reads,Exec.Writes,Exec.obj,Exec.fp,Ev.fp,Exec.wv,Exec.acc?,ev,
    Op.reads,Op.writes,Op.obj,obj,after,ok]

include A he ha
theorem Evidence.initial (x : a.Mark tape G c a.grant e)
    (ev : G.ev e = .own t (t,i) 2 (.acc ⟨[.alloc c],.rmw .weak update use val⟩)) :
    val = .tmem TmemState.init := by
  have read : G.rv e = .tmem TmemState.init := by
    have wr : G.Writes e := by simp [Exec.Writes,Exec.acc?,ev,Op.writes]
    have fp : G.fp e = [.alloc c] := by rw [Exec.fp,ev]; rfl
    refine ha.read_initial (by simp [Exec.Reads,Exec.acc?,ev,Op.reads]) x.ni
      (Exec.not_nc_writes wr) ⟨_,by rw [Exec.In,fp]; exact List.mem_singleton_self _⟩ rfl ?_ ?_
    · rintro z l ⟨_,_,eq⟩ mem hit
      simp only [Exec.In,Exec.fp,eq,List.mem_singleton] at mem
      subst l
      simp only [Exec.In,fp,List.mem_singleton] at hit
      cases hit
      rw [Exec.wv,eq,he.initial_value eq]
      rfl
    intro y l _ ni mem hit ne
    simp only [Exec.In,fp,List.mem_singleton] at hit
    subst l
    have left : a.grant ∈ a.sites := by simp [sites]
    have before := A.lines.order
    rcases A.position he ni mem with h|h|h
    · exact (ne ((A.compare he ha h x left).1 rfl)).elim
    all_goals exact ((A.compare he ha x h left).2 (by omega)).2
  simpa [Exec.rv,Exec.acc?,ev,Op.rv?] using read

theorem Evidence.read_last (prev : a.Change tape G c p w state)
    (x : a.Mark tape G c q e)
    (ev : G.ev e = .own t (t,i) 2 (.acc ⟨[.alloc c],.rmw .weak update use val⟩))
    (next : p = a.grant ∧ q = a.permit ∨ p = a.permit ∧ q = a.free) :
    val = .tmem state := by
  have order := A.lines.order
  have left : p ∈ a.sites := by rcases next with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [sites]
  have right : q ∈ a.sites := by rcases next with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [sites]
  obtain ⟨ne,lt⟩ := (A.compare he ha prev.atSite x left).2 (by omega)
  have fp : G.fp e = [.alloc c] := by rw [Exec.fp,ev]; rfl
  have read : G.rv e = G.wv w := by
    have wr : G.Writes e := by simp [Exec.Writes,Exec.acc?,ev,Op.writes]
    refine ha.read_last (by simp [Exec.Reads,Exec.acc?,ev,Op.reads]) x.ni
      (Exec.not_nc_writes wr) prev.writes prev.atSite.ni (prev.fp.trans fp.symm)
      (.inl ⟨by rw [prev.value]; rfl,by rw [fp]; simp⟩) ne lt ?_
    intro y l _ ni mem hit nX nY
    simp only [Exec.In,fp,List.mem_singleton] at hit
    subst l
    have other {r} (mark : a.Mark tape G c r y) (site : r ∈ a.sites) (gap : r ≤ p ∨ q ≤ r) :
        G.Cause y w ∨ G.Cause e y := by
      rcases gap with h|h
      · obtain ⟨same,before⟩ := A.compare he ha mark prev.atSite site
        exact .inl (before (lt_of_le_of_ne h (fun eq => nY (same eq)))).2
      obtain ⟨same,before⟩ := A.compare he ha x mark right
      exact .inr (before (lt_of_le_of_ne h (fun eq => nX (same eq).symm))).2
    rcases A.position he ni mem with h|h|h <;> exact other h (by simp [sites]) (by omega)
  simpa [Exec.rv,Exec.acc?,ev,Op.rv?] using read.trans prev.value

end

/-! ## The size and base of the first grant

The address store alone gives no bound on the value. The read of
the initial allocator state puts the whole grant within its CTA.
-/

section

variable {n : Nat} (A : a.Evidence v b tape)
  (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)

def held (o k cap : Nat) : TmemState := ⟨TmemState.init.sizes.set o k,cap⟩

structure Granted (a : GrantSlot) (v : String) (b : Nat)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (c o k : Nat) : Prop where
  size : nUnits a.columns = some k
  positive : 0 < k
  limit : o + k ≤ 16
  store : ∃ w, a.Stored v b tape G c w (32*o)

theorem positive_units {m : Nat} (h : nUnits m = some k) : 0 < k := by
  unfold nUnits at h
  split at h
  next sizes =>
    cases h
    simp at sizes
    rcases sizes with rfl|rfl|rfl|rfl|rfl <;> decide
  contradiction

include A he ha
theorem Evidence.granted (visit : a.Visit tape c a.grant) :
    ∃ e o k, a.Granted v b tape G c o k ∧ a.Change tape G c a.grant e (held o k k) := by
  obtain ⟨t,i,r,rfl,owner,pc,atI,ok⟩ := visit
  have lead := (full_leader (d := d) (t := t) A.width).mpr (by omega)
  obtain ⟨_,o,k,cs,y,_,_,_,size,valid,own⟩ := (A.give atI pc).2 ok
  rw [ite_eq_left lead] at own
  obtain ⟨e,ev⟩ := he.own_of (k := 2) (j := 0) (x := .acc ⟨[.alloc t.1],
    .rmw .weak (.alloc o k) (some (.wait (.room k))) y⟩) atI (by rw [own]; rfl)
  have mark : a.Mark tape G t.1 a.grant e := ⟨_,_,_,rfl,owner,pc,ev,List.mem_singleton_self _⟩
  obtain rfl := A.initial he ha mark ev
  have fit := (valid lead).1
  simp only [Val.fits,TmemState.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  have lim : o + k ≤ 16 := fit.1.2
  have le : k ≤ TmemState.init.cap := by change k ≤ 16; omega
  obtain ⟨w,store⟩ := he.own_of (k := 4) (j := 0) (x := .acc ⟨span v t.1 b,.write .weak (32*o)⟩)
    atI (by rw [own]; rfl)
  refine ⟨e,o,k,⟨size,positive_units size,lim,w,t,i,rfl,owner,pc,store⟩,changed mark ev rfl ?_ ?_⟩
  · simp [Op.defined,Upd.eval,le,Cond.eval]
  simp [Upd.eval,le,held]

theorem Evidence.stored (store : a.Stored v b tape G c w n) :
    ∃ o k, a.Granted v b tape G c o k ∧ n = 32*o := by
  obtain ⟨t,i,home,owner,pc,ev⟩ := id store
  obtain ⟨_,_,_,eq,atI,h⟩ := he.upTo.own_at ev
  cases eq
  obtain ⟨_,o,k,grant,_⟩ := A.granted he ha ⟨t,i,_,home,owner,pc,atI,.inr ⟨_,_,_,h⟩⟩
  obtain ⟨_,other⟩ := grant.store
  exact ⟨o,k,grant,(A.unique he store other).2⟩

theorem Evidence.full_zero (size : a.columns = 512) (store : a.Stored v b tape G c w n) : n = 0 := by
  obtain ⟨o,k,h,rfl⟩ := A.stored he ha store
  have unit : some 16 = some k := by rw [←h.size,size]; rfl
  have := h.limit
  cases unit
  omega

end

end Lachesis.Flow.Barriers.GrantSlot
