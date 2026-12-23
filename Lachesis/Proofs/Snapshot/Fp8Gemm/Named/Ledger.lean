import Proofs.Snapshot.Fp8Gemm.Named.Record
import Proofs.Snapshot.Shared.Project.Tally
import Proofs.Snapshot.Shared.Project.Issue
import Proofs.Snapshot.Shared.Protocol.Debt

/-! # Every use of one CTA barrier, matched by counting

A thread's `n`-th barrier record on the word pays phase `n`. Nothing else is needed to number the phases: no site, loop
or path. The threads that use the word are a fixed crew of the barrier's count, and only a thread's last use may be an
arrival without a wait. -/
namespace Lachesis.Project.Named
open Front Warp Exec Flow Protocol

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}

abbrev Seat (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

/-- Record `i` of `t` arrives at the word. -/
def Hit (runs : Seat ℓ → List (StepOut Loc)) (c : Nat) (b : BarId) (t : Seat ℓ) (i : Nat) : Prop :=
  ∃ r, (runs t)[i]? = some r ∧ Touch r (.bar c b) true

/-- Record `i` of `t` also waits there. -/
def Waits (runs : Seat ℓ → List (StepOut Loc)) (c : Nat) (b : BarId) (t : Seat ℓ) (i : Nat) : Prop :=
  ∃ r, (runs t)[i]? = some r ∧ Touch r (.bar c b) false

open Classical in
noncomputable def turn (runs : Seat ℓ → List (StepOut Loc)) (c : Nat) (b : BarId) (t : Seat ℓ) : Nat → Nat :=
  tally fun i => decide (Hit runs c b t i)

def arrival (l : Loc) (n : Nat) (u : Val) : Ev Loc :=
  .acc ⟨[l],.rmw (.strong (.relaxed,.release) .cta) (.bar (n,none) 0 n 1) none u⟩

def pass (l : Loc) (p : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[l],.read (.strong .acquire .cta) (.wait (.past p)) v⟩

/-- A record whose one write of the word is its arrival. -/
structure Row (l : Loc) (n : Nat) (r : StepOut Loc) (u : Val) : Prop where
  unit : r.unit = []
  own : r.own[2]? = some [arrival l n u]
  only : ∀ {k j x}, (r.own[k]?).bind (·[j]?) = some (.acc x) → l ∈ x.fp → x.op.writes = true → k = 2 ∧ j = 0

/-- The threads that meet at the word, and what the program must show of their records. -/
structure Crew (runs : Seat ℓ → List (StepOut Loc)) (c : Nat) (b : BarId) (seats : Finset (Seat ℓ)) (n : Nat) : Prop where
  size : 0 < n ∧ seats.card = n
  member : ∀ {t i}, Hit runs c b t i → t ∈ seats
  arrive : ∀ {t i}, Hit runs c b t i → ∃ r u, (runs t)[i]? = some r ∧ Row (.bar c b) n r u
  wait : ∀ {t i r u}, Waits runs c b t i → (runs t)[i]? = some r → Row (.bar c b) n r u →
    ∃ v, r.own[3]? = some [pass (.bar c b) u.phase v]
  only : ∀ {t i}, Waits runs c b t i → Hit runs c b t i
  again : ∀ {t i j}, Hit runs c b t i → Hit runs c b t j → i < j → Waits runs c b t i

variable (c : Nat) (b : BarId) (seats : Finset (Seat ℓ)) (n : Nat)

noncomputable def ledger (runs : Seat ℓ → List (StepOut Loc)) (name : E → Name (Seat ℓ) Loc)
    (inj : Function.Injective name) : Protocol.Trace Unit (Seat ℓ) E where
  kind _ := .named fun _ => n
  batch _ _ := .uniform seats 1
  mark _ m t e := ∃ i, Hit runs c b t i ∧ turn runs c b t i = m ∧ name e = .own t i 2 0
  Ask _ m e := ∃ t i, Waits runs c b t i ∧ m = turn runs c b t i + 1 ∧ name e = .own t i 3 0
  unique := by
    rintro _ m t e f ⟨i,hi,eq,pos⟩ ⟨j,hj,eq',pos'⟩
    obtain rfl : i = j := tally.unique (by simpa using hi) (by simpa using hj) (eq.trans eq'.symm)
    exact inj (pos.trans pos'.symm)

variable {c b seats n} {t : Seat ℓ} {i j m : Nat} {e : E} {k : Nat}
  (I : Index (ℓ.prog d) runs G name) (C : Crew runs c b seats n)
local notation "T" => ledger c b seats n runs name I.inj

theorem turn_prior {k : Nat} (lt : k < turn runs c b t i) : ∃ j < i, Hit runs c b t j ∧ turn runs c b t j = k := by
  obtain ⟨j,hj,yes,eq⟩ := tally.prior lt
  exact ⟨j,hj,by simpa using yes,eq⟩

theorem turn_lt (h : Hit runs c b t i) (lt : i < j) : turn runs c b t i < turn runs c b t j :=
  tally.strict (by simpa using h) lt

include I C

theorem arrived (h : Hit runs c b t i) (pos : name e = .own t i 2 0) :
    ∃ u, G.ev e = .own t (t,i) 2 (arrival (.bar c b) n u) := by
  obtain ⟨r,u,hr,row⟩ := C.arrive h
  exact ⟨u,I.own pos hr (by rw [row.own]; rfl)⟩

theorem waited (h : Waits runs c b t i) (pos : name e = .own t i 3 0) :
    ∃ a u v, name a = .own t i 2 0 ∧ G.ev a = .own t (t,i) 2 (arrival (.bar c b) n u) ∧
      G.ev e = .own t (t,i) 3 (pass (.bar c b) u.phase v) ∧ G.po a e := by
  obtain ⟨r,u,hr,row⟩ := C.arrive (C.only h)
  obtain ⟨v,hv⟩ := C.wait h hr row
  have he : G.ev e = _ := I.own pos hr (show _ = some (pass (.bar c b) u.phase v) by rw [hv]; rfl)
  obtain ⟨a,ha⟩ := I.part.earlier he (by rw [Exec.obj,Exec.acc?,he]; rfl) (by rw [Exec.Reads,Exec.acc?,he]; rfl)
    (i' := i) (k' := 2) (j' := 0) (y := arrival (.bar c b) n u) (.inr ⟨rfl,by decide⟩)
    (by rw [ownAt,hr,Option.bind_some,row.own]; rfl)
  exact ⟨a,u,v,I.stage ha hr row.own,ha,he,I.part.events.order ha he (.inr ⟨rfl,by decide⟩)⟩

theorem cover (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (.bar c b)) : (T).Edit () e := by
  obtain ⟨t,i,r,pos,hr,hit⟩ := Touch.write I.atName wr at_ real
  have here : Hit runs c b t i := ⟨r,hr,hit⟩
  obtain ⟨r',u,hr',row⟩ := C.arrive here
  cases hr.symm.trans hr'
  refine ⟨turn runs c b t i,t,C.member here,i,here,rfl,?_⟩
  cases hn : name e with
  | init l => rw [hn] at pos; cases pos
  | unit t' i' k j =>
    rw [hn] at pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    obtain ⟨u',a,mem,_⟩ := I.unitAt hn hr
    rw [row.unit] at mem
    simp at mem
  | own t' i' k j =>
    rw [hn] at pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    have read := I.atName e
    rw [hn] at read
    simp only [Prog.evAt,ownAt,hr,Option.bind_some,Option.map_eq_some_iff] at read
    obtain ⟨x,hx,eq⟩ := read
    cases he : G.ev e with
    | init => exact (real ⟨_,_,he⟩).elim
    | unit => rw [he] at eq; cases eq
    | own t'' r'' k'' y =>
      rw [he] at eq
      simp only [Event.mapE,Event.own.injEq] at eq
      obtain ⟨rfl,_,rfl,rfl⟩ := eq
      cases x <;> simp only [Exec.Writes,he,Exec.acc?,Option.any,reduceCtorEq] at wr
      rename_i a
      rw [Warp.writes_mapR] at wr
      obtain ⟨rfl,rfl⟩ := row.only hx (by simpa [Exec.In,Exec.fp,he,Ev.fp] using at_) wr
      rfl

theorem total : ((T).batch () m).arrivals seats = n := by
  change ∑ _i ∈ seats, 1 = n
  simpa using C.size.2

theorem posted (h : (T).Post () m t e) : ∃ i u, Hit runs c b t i ∧ turn runs c b t i = m ∧
    name e = .own t i 2 0 ∧ G.ev e = .own t (t,i) 2 (arrival (.bar c b) n u) := by
  obtain ⟨_,i,hit,eq,pos⟩ := h
  obtain ⟨u,ev⟩ := arrived I C hit pos
  exact ⟨i,u,hit,eq,pos,ev⟩

theorem projects (ad : G.Admitted) : (T).Projects G := by
  have word {e} (h : (T).On () e) : G.obj e ∧ G.fp e = [.bar c b] := by
    rcases h with ⟨m,t,p⟩|⟨m,t,i,h,_,pos⟩
    · obtain ⟨_,_,_,_,_,ev⟩ := posted I C p
      exact ⟨by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl⟩
    obtain ⟨_,_,_,_,_,ev,_⟩ := waited I C h pos
    exact ⟨by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply I.part.events.finite_noninitial.subset
    rintro e ⟨w,action⟩ ⟨l,a,init⟩
    have := (word (e := e) action).1
    simp [Exec.obj,Exec.acc?,init] at this
  · rintro ⟨⟩ _
    obtain ⟨z,hz⟩ := I.part.initial (.bar c b)
    have fp : G.fp z = [.bar c b] := by rw [Exec.fp,hz]
    have same {e} (h : (T).On () e) : G.SameFp e z := fun l => by
      rw [Exec.In,Exec.In,(word h).2,fp]
    refine ⟨z,⟨⟨_,by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl⟩,by simp [Exec.Writes,hz],
      by simp [Exec.Reads,Exec.acc?,hz],?_,fun _ p => same (.inl p),fun _ _ _ => .inl ⟨_,_,hz⟩⟩,?_,
      fun _ _ q => same (.inr ⟨_,q⟩)⟩
    · rintro a wr ⟨l,atA,atZ⟩
      rw [Exec.In,fp,List.mem_singleton] at atZ
      subst l
      by_cases fresh : G.IsInit a
      · obtain ⟨l,v,ha⟩ := fresh
        simp only [Exec.In,Exec.fp,ha,List.mem_singleton] at atA
        subst l
        exact .inr (.inl (I.part.events.init_unique ha hz))
      exact .inr (.inr (cover I C wr fresh atA))
    rw [Exec.wv,hz]
    change Val.bar ⟨[],0,(0,none),0⟩ = _
    simp [Batch.state,Batch.arrivals,ledger]
  · rintro ⟨⟩ m t e p
    obtain ⟨_,_,_,_,_,ev⟩ := posted I C p
    rw [Exec.upd?,Exec.acc?,ev]
    change some (Upd.bar (n,none) 0 n 1) = some (Upd.bar (n,none) 0 (((T).batch () m).arrivals seats) 1)
    rw [total I C]
  · rintro ⟨⟩ m e ⟨t,i,h,rfl,pos⟩
    obtain ⟨a,u,v,ha,eva,eve,ord⟩ := waited I C h pos
    refine ⟨_,t,a,rfl,⟨C.member (C.only h),i,C.only h,rfl,ha⟩,ord,.strong .acquire .cta,v,.inl ?_⟩
    rw [Exec.acc?,eve]
    simp [pass,Exec.rv,Exec.acc?,eva,arrival,Op.mapR,Op.rv?]
  · rintro ⟨⟩ m t e p
    obtain ⟨i,u,hit,eq,pos,ev⟩ := posted I C p
    obtain ⟨j,lt,prev,at_⟩ := turn_prior (k := m) (c := c) (b := b) (t := t) (runs := runs) (by rw [eq]; omega)
    have waits := C.again prev hit lt
    obtain ⟨r,w,hr,row⟩ := C.arrive prev
    obtain ⟨v,hv⟩ := C.wait waits hr row
    have held : Held G t i e := .object ev (by rw [Exec.obj,Exec.acc?,ev]; rfl) (by rw [Exec.Reads,Exec.acc?,ev]; rfl)
    obtain ⟨q,hq,evq,before⟩ := I.prior held lt hr hv
    exact .direct ⟨t,j,waits,by rw [at_],hq⟩ (before (.inl (by rw [Exec.blocks,Exec.acc?,evq]; rfl)))
  · intro w m
    exact Batch.uniform_balanced seats 1 Nat.one_pos (by have := C.size; omega) _ _
      (.inr (by have := C.size; change n = _; omega))
  rintro ⟨⟩ m t k s e ⟨_,i,_,eq,pos⟩ ⟨_,j,_,eq',pos'⟩
  obtain ⟨rfl,rfl,_⟩ := Name.own.inj (pos.symm.trans pos')
  exact ⟨eq.symm.trans eq',rfl⟩

theorem matched (ad : G.Admitted) : (T).Matched G := (projects I C ad).matched ad

end Lachesis.Project.Named
