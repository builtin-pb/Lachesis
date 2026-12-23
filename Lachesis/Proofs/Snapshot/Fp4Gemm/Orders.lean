import Proofs.Snapshot.Fp4Gemm.Bars
import Proofs.Snapshot.Fp8Gemm.Named.Order

/-! # One thread's order, and the order a CTA's barrier gives

In a full execution, the two barriers of a CTA: whoever passed its `n`-th use of one has seen the arrival there of every
thread that sits at it (`passed`); and the events of a fence, a returned wait and a unit. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t s : Thread ℓ} {win : Bool}
  {p q : Spot} {m n k j : Nat} {r r' : StepOut Loc} {e f : E} {one : Bool}

/-! ## Places passed -/

/-- A record that touches a location is of a place. -/
theorem did_hit (T : Tale v (fun t => (runs t).length) wins) {l : Loc} {w : Bool} (row : (runs t)[m]? = some r) (hit : Touch r l w) : ∃ p, Did T t p m r := by
  have le := (List.getElem?_eq_some_iff.mp row).1.le
  obtain ⟨c,hc,_,_⟩ := T.valid le row
  have op : c.op.isSome := by
    by_contra no
    rw [T.silent le row hc (by simpa using no)] at hit
    rcases hit with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
  obtain ⟨_,did⟩ := T.did (List.getElem?_eq_some_iff.mp row).1 hc op
  cases row.symm.trans did.row; exact ⟨_,did⟩

/-- **A thread's wait at the `n`-th use of a barrier has seen every seat's arrival there.** -/
theorem Did.passed (W : Whole T) (b : Did T s (visit one s n) k r) (sits : Sits one s) (lt : n < uses one s) (cta : t.1.val = s.1.val) (sits' : Sits one t) :
    ∃ m r' a w x y, Did T t (visit one t n) m r' ∧ G.ev a = .own t (t,m) 2 (.acc x) ∧ G.ev w = .own s (s,k) 3 (.acc y) ∧
      G.tcgen05 a = false ∧ G.tcgen05 w = false ∧ G.BasePath a w := by
  obtain ⟨c,hc,op,at_⟩ := b.slot
  obtain ⟨mt,y,z,shape⟩ := b.use sits
  obtain ⟨w,name,hw⟩ := b.own W (k := 3) (j := 0) (x := Named.pass (.bar s.1.val (barId one)) y.phase z) (by rw [shape]; rfl)
  have ask : (rota one s.1.val T).Ask () (n+1) w :=
    ⟨s,n,mem_sitting.mpr ⟨rfl,sits⟩,rfl,lt,k,c,(List.getElem?_eq_some_iff.mp b.row).1.le,hc,op,at_,name⟩
  obtain ⟨bound,all⟩ := ((bars_project T s.1.isLt).matched v.admitted).acquired ask
  obtain ⟨a,⟨_,_,arr⟩,car⟩ := all n (by omega) t (mem_sitting.mpr ⟨cta,sits'⟩)
  obtain ⟨m,r',x,_,did,_,ha⟩ := seat_arrived T sits' arr
  have here : G.ctaOf a = G.ctaOf w := by
    rw [v.index.part.events.own_cta ha,v.index.part.events.own_cta hw]
    change t.1.val = s.1.val
    exact cta
  have same : G.ev w = .own s (s,k) 3 (Named.pass (.bar t.1.val (barId one)) y.phase z) := by rw [cta]; exact hw
  have moral : G.MorallyStrong a w := MorallyStrong.of_cta ha same here rfl rfl
  have sync : G.Sync a w := by
    refine Sync.of_obs (car.observes moral) (by rw [Exec.rel,Exec.acc?,ha]; rfl) (heads_own hw (by simp [Op.readOp]) (by simp [Op.query]))
      (by rw [Exec.acq,Exec.acc?,hw]; rfl) moral ?_
    rintro rfl
    cases ha.symm.trans hw
  exact ⟨m,r',a,w,_,_,did,ha,hw,by rw [Exec.tcgen05,ha]; rfl,by rw [Exec.tcgen05,hw]; rfl,sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hw)⟩

/-! ## Events of a record -/

/-- The event of a fence. -/
theorem Did.fence (W : Whole T) (a : Did T t p m r) {o : Fence} (call : ∀ x, callAt t p x = .fence o) :
    ∃ e, v.name e = .own t m 0 0 ∧ G.ev e = .own t (t,m) 0 (.fence o) := by
  have run := a.took
  rw [call] at run
  obtain ⟨rfl,_⟩ := Shape.fence run
  exact a.own W rfl

/-- The event of a returned wait. -/
theorem Did.wait (W : Whole T) (a : Did T t p m r) {o : Rd} {sc : Scope} {d off b : Nat} (call : ∀ x, callAt t p x = wait o sc d (place (rank t) off) b)
    (hi : off + 8 ≤ 228352) (al : off % 8 = 0) : ∃ q c y, v.name q = .own t m 1 0 ∧
      G.ev q = .own t (t,m) 1 (.acc ⟨bytes t.1 off 8,.read (.strong o sc) (.wait (.parity c)) y⟩) := by
  have run := a.took
  rw [call] at run
  obtain ⟨_,_,rfl,_⟩ := Shape.wait (T.host.mbar .own hi al) run
  obtain ⟨q,name,ev⟩ := a.own W (k := 1) (j := 0) rfl
  exact ⟨q,_,_,name,ev⟩

/-- A unit's event: the access its record gives, by an issue of the record. -/
theorem Did.unit (a : Did T t p m r) {q j : Nat} (name : v.name e = .unit t m q j) : ∃ b g y, (r.unit[q]?).bind (·[j]?) = some b ∧
    v.name g = .own t m 0 q ∧ G.ev e = .unit g y ∧ y.fp = b.fp ∧ y.op.mapR v.name = b.op.mapR (.unit t m q) := by
  have read := v.index.atName e
  rw [name] at read
  simp only [Prog.evAt,a.row,Option.bind_some,Option.map_eq_some_iff] at read
  obtain ⟨b,hb,_⟩ := read
  obtain ⟨g,y,ev,iss,eq⟩ := Prog.unit_ev v.index.atName name a.row hb
  exact ⟨b,g,y,hb,iss,ev,(Access.mk.inj eq).1,(Access.mk.inj eq).2⟩

/-- A lane at a line that only the elected one passes is elected. -/
theorem Did.won {q : Nat} (a : Did T t p m r) (pc : p.pc = q) (line : q ∈ single) : wins t = true := by
  obtain ⟨c,hc,op,rfl⟩ := a.slot
  exact elected (List.mem_of_getElem? hc) op (pc ▸ line)

end Lachesis.Fp4
