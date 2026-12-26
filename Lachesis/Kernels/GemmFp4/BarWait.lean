import Kernels.GemmFp4.Cluster

/-! # A CTA barrier arrives at stage two and can wait at stage three -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {C : Stall ℓ} {t u : Thread ℓ} {s z : State} {r : StepOut Loc}
  {c d : Slot} {k m n : Nat} {id : BarId}

local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem barrier_form (h : Contract ℓ text.program)
    (valid : id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128)
    (v : Took Eₜ s (.bar (.imm id.val) (.imm n) .sync) r z) :
    ∃ told, (r.own = syncEvs Eₜ s full id.val false told ++
      barEvs ((Eₜ).bar id) (n,none) 0 n 1 true (told.own 2) (told.own 3) ∧ r.unit = []) ∨
      r.own = [[meetEv Eₜ s full id.val told.ins],[.fail]] ∧ r.fails = true ∧ r.unit = [] := by
  obtain ⟨told,pick,step⟩ := v
  have cnt : (Eₜ).barCount n true = some n := by
    rcases valid with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Env.barCount]
  have bar : s.barId Eₜ (.imm id.val) = some id := by
    rcases valid with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have small : n % 2^32 = n := by rcases valid with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  have one : weight Eₜ = 1 := by
    rw [weight,Warp.peers (by rw [h.threads])]
    split <;> rfl
  simp only [Instr.step,TState.val,bar,small,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
    cnt,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · rw [one]; exact ⟨told,.inl ⟨rfl,rfl⟩⟩
  exact ⟨told,.inr ⟨rfl,rfl,rfl⟩⟩

theorem shape (h : Contract ℓ text.program)
    (valid : id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128)
    (v : Took Eₜ s (.bar (.imm id.val) (.imm n) .sync) r z) :
    (r.fails = false ∨ ∃ k j : Nat, ∃ b : Access Loc Empty .thread,
      (r.own[k]?).bind (·[j]?) = some (.acc b)) →
    ∃ x y, r.own[2]? = some [.acc ⟨[.bar t.1 id],.rmw (.strong (.relaxed,.release) .cta)
      (.bar (n,none) 0 n 1) none x⟩] ∧
      r.own[3]? = some [.acc ⟨[.bar t.1 id],.read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩] ∧
      ∀ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) → b.op.blocks →
        (k = 1 ∧ ∃ sm v, b = ⟨[(Eₜ).meet full s.meets],.read sm (.wait (.reached 32)) v⟩) ∨
        k = 3 ∧ b = ⟨[.bar t.1 id],.read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩ := by
  obtain ⟨told,⟨eq,_⟩|⟨eq,no,_⟩⟩ := barrier_form h valid v
  swap
  · rintro (bad | ⟨(_|_|k),(_|_|j),b,hit⟩) <;> first | simp [no] at bad | simp [eq,meetEv] at hit
  intro _
  rw [eq]
  refine ⟨told.own 2,told.own 3,rfl,rfl,?_⟩
  rintro (_|_|_|_|k) (_|_|j) b hit bl <;> simp [syncEvs,meetEv,barEvs] at hit
  all_goals subst b
  · cases bl
  · refine .inl ⟨rfl,.weak,told.own 1,?_⟩
    rw [peers (by rw [h.threads])]
  cases bl
  exact .inr ⟨rfl,rfl⟩

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

theorem Paused.bar (w : C.Paused t c k)
    (valid : id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128)
    (line : ∀ s : State, callAt t c.spot (data s) = .bar (.imm id.val) (.imm n) .sync) :
    (k = 1 ∧ c.meets ∧ ∃ b sm x, C.X.WaitsAt C.D b ∧ C.X.ev b = .own t (t,C.stop t) k (.acc
      ⟨[.meet t.1 (t.2.val/32) full (beats ((tape t (wins ℓ t)).take (C.stop t))).length],
        .read sm (.wait (.reached 32)) x⟩)) ∨
    (k = 3 ∧ ∃ e x b y, C.H.ev e = .own t (t,C.stop t) 2 (.acc
      ⟨[.bar t.1 id],.rmw (.strong (.relaxed,.release) .cta) (.bar (n,none) 0 n 1) none x⟩) ∧
      C.X.WaitsAt C.D b ∧ C.X.ev b = .own t (t,C.stop t) k (.acc
        ⟨[.bar t.1 id],.read (.strong .acquire .cta) (.wait (.past (C.H.rv e).phase)) y⟩)) := by
  obtain ⟨b,j,y,wait,ev,bl,r,s,z,row,hit,clock,v,site,took,_⟩ := w.wait
  rw [line] at took
  obtain ⟨x,o,ar,_,each⟩ := shape h valid took (.inr ⟨_,_,_,hit⟩)
  rcases each k j y hit bl with ⟨rfl,sm,d,rfl⟩|⟨rfl,rfl⟩
  · rw [clock] at ev
    refine .inl ⟨rfl,?_,b,sm,d,wait,ev⟩
    have op : c.op ≠ none := by
      intro no
      have body := site.2
      simp only [no] at body
      simp [body.2 _ _ v] at hit
    have made := (tape_call h a (List.mem_of_getElem? w.here)).resolve_left op s
    rw [line] at made
    exact made_meets made
  obtain ⟨e,he⟩ := C.exec.own_event (t := t) (i := C.stop t) (k := 2) (j := 0)
    (x := .acc ⟨[.bar t.1 id],.rmw (.strong (.relaxed,.release) .cta) (.bar (n,none) 0 n 1) none x⟩)
    (by rw [ownAt,row,Option.bind_some,ar]; rfl)
  have done := wait.2.2 e (C.exec.upTo.order he ev (.inr ⟨rfl,by decide⟩))
  let e' := (⟨e,done⟩ : {x // C.D x})
  have he' := (C.restriction.own_iff (x := e')).mpr he
  refine .inr ⟨rfl,e',x,b,o,he',wait,?_⟩
  simpa [Exec.rv,acc?,he',Op.rv?] using ev

/-- Each lane required at this place has contributed to the barrier
if a first wait is later than the arrival stage. -/
theorem First.bar_came (first : C.First t c k)
    (valid : id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128)
    (slot : (tape u (wins ℓ u))[m]? = some d) (op : d.op.isSome)
    (line : ∀ s : State, callAt u d.spot (data s) = .bar (.imm id.val) (.imm n) .sync)
    (lt : ∀ j, j ≤ 2 → time u d.spot j < time t c.spot k) :
    ∃ e x, C.H.ev e = .own u (u,m) 2 (.acc
      ⟨[.bar u.1 id],.rmw (.strong (.relaxed,.release) .cta) (.bar (n,none) 0 n 1) none x⟩) := by
  rcases (first.reached a h slot (lt 2 le_rfl)).eq_or_lt with rfl|past
  · obtain ⟨_,_,q,w⟩ := (C.at_front a h u).resolve_left fun e => (List.getElem?_eq_some_iff.mp slot).1.ne e.2
    obtain rfl := Option.some.inj (slot.symm.trans w.here)
    rcases w.bar a h valid line with ⟨rfl,_⟩|⟨_,e,x,b,y,ev,_⟩
    · exact (first.least _ _ _ w (lt 1 (by decide))).elim
    exact ⟨e,x,ev⟩
  obtain ⟨s,z,r,row,v,site,ok,_⟩ := C.returned a h past slot
  have took := did_call h a (List.mem_of_getElem? slot) op site v
  rw [line] at took
  obtain ⟨x,y,ar,_⟩ := shape h valid took (.inl ok)
  obtain ⟨e,he⟩ := C.window.done (t := u) (i := m) (k := 2) (j := 0)
    (x := .acc ⟨[.bar u.1 id],.rmw (.strong (.relaxed,.release) .cta) (.bar (n,none) 0 n 1) none x⟩)
    past (by rw [ownAt,row,Option.bind_some,ar]; rfl)
  exact ⟨e,x,he⟩

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.Paused.bar
