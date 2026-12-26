import Kernels.GemmFp4.Seen
import Kernels.GemmFp4.Ring.Last

/-! # Each use of a CTA barrier has one seat per participating thread -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {one : Bool} {t : Thread ℓ} {n i j m k u p : Nat}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} {x b : E}

theorem sits_iff (h : Contract ℓ text.program) : Sits one t ↔ t.2.val < quota one := by
  have size : t.2.val < 192 := h.threads ▸ t.2.isLt
  cases one <;> simp only [Sits,quota,kind,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega

theorem bar_kind (one : Bool) :
    barId one = 2 ∧ quota one = 160 ∨ barId one = 1 ∧ quota one = 128 := by cases one <;> decide

/-- The index of a barrier operation in the sequence of one lane's instructions. -/
structure Visit (one : Bool) (t : Thread ℓ) (n i : Nat) : Prop where
  sits : Sits one t
  lt : n < uses one t
  slot : ∃ c : Slot, (tape t (wins ℓ t))[i]? = some c ∧ c.op.isSome ∧ c.spot = visit one t n

theorem has_visit (sits : Sits one t) (lt : n < uses one t) : ∃ i, Visit one t n i := by
  obtain ⟨c,hc,op,spot⟩ := (visit_iff (win := wins ℓ t) (visit_line one t n)).mpr ⟨one,sits,n,lt,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨i,sits,lt,c,hi,op,spot⟩

theorem Visit.before (a : Visit one t n i) (b : Visit one t m j) (lt : n < m) : i < j := by
  obtain ⟨_,hi,_,si⟩ := a.slot
  obtain ⟨_,hj,_,sj⟩ := b.slot
  rw [← (sorted_index (tape_sorted t _) hi hj).1,si,sj]
  exact visit_lt lt b.lt

theorem Visit.same (a : Visit one t n i) (b : Visit one t m j) : i = j ↔ n = m := by
  constructor
  · intro eq
    rcases lt_trichotomy n m with l|e|g
    · exact (a.before b l).ne eq |>.elim
    · exact e
    exact (b.before a g).ne eq.symm |>.elim
  rintro rfl
  obtain ⟨_,hi,_,si⟩ := a.slot
  obtain ⟨_,hj,_,sj⟩ := b.slot
  exact (sorted_index (tape_sorted t _) hi hj).2.mp (si.trans sj.symm)

def bars (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) : Ring.Plan Bool E where
  mode one := .bar (quota one) (quota one)
  arr one n p x := ∃ (t : Thread ℓ) (i : Nat) (v : Val), t.1.val = u ∧ t.2.val = p ∧
    Visit one t n i ∧ X.ev x = .own t (t,i) 2 (.acc ⟨[.bar u (barId one)],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (quota one,none) 0 (quota one) 1) none v⟩)
  wait one m b := ∃ (t : Thread ℓ) (i n : Nat) (v y : Val) (x : E), t.1.val = u ∧ m = n+1 ∧
    Visit one t n i ∧ X.ev x = .own t (t,i) 2 (.acc ⟨[.bar u (barId one)],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (quota one,none) 0 (quota one) 1) none v⟩) ∧
    X.ev b = .own t (t,i) 3 (.acc ⟨[.bar u (barId one)],.read (.strong .acquire .cta) (.wait (.past v.phase)) y⟩)

/-- At a barrier a visit that returned made both records. -/
theorem Window.visited {runs : Thread ℓ → List (StepOut Loc)} {stop : Thread ℓ → Nat}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program) (hr : (ℓ.prog text.program).Runs runs)
    (hx : Window ℓ text.program runs X stop) (ad : X.Admitted) (lim : stop t ≤ (runs t).length)
    (v : Visit one t n i) (lt : i < stop t) :
    ∃ x b y z, X.ev x = .own t (t,i) 2 (.acc ⟨[.bar t.1 (barId one)],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (quota one,none) 0 (quota one) 1) none y⟩) ∧
    X.ev b = .own t (t,i) 3 (.acc ⟨[.bar t.1 (barId one)],.read (.strong .acquire .cta) (.wait (.past y.phase)) z⟩) := by
  obtain ⟨c,slot,op,spot⟩ := v.slot
  obtain ⟨r,s,z,row,ok,took⟩ := hx.passed h a hr ad lt lim slot op
  rw [spot,visit_call one n _ v.sits] at took
  obtain ⟨x,y,ar,wait,_⟩ := Stall.shape h (bar_kind one) took (.inl ok)
  obtain ⟨b,ev⟩ := hx.done (k := 2) (j := 0)
    (x := .acc ⟨[.bar t.1 (barId one)],.rmw (.strong (.relaxed,.release) .cta)
       (.bar (quota one,none) 0 (quota one) 1) none x⟩) lt (by rw [ownAt,row,Option.bind_some,ar]; rfl)
  obtain ⟨d,ed⟩ := hx.done (k := 3) (j := 0)
    (x := .acc ⟨[.bar t.1 (barId one)],.read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩)
    lt (by rw [ownAt,row,Option.bind_some,wait]; rfl)
  exact ⟨b,d,x,y,ev,ed⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.visited
