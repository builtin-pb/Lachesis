import Proofs.Snapshot.Fp8Gemm.Visit
import Proofs.Snapshot.Fp8Gemm.Iterations.Parameters
import Proofs.Snapshot.Shared.Slice.Operands

/-! # A line of the program within one visit

`At p i k`: record `k` of thread `t` is at line `p` during its visit `i` (one pass of the response loop). Three facts
serve every wait and payment outside the inner loops. A line after which the code only moves forward runs at most once a
visit. A line every path crosses ran before any later line of the visit, and in each earlier visit. And a slice of the
code entered with known registers gives the operands at each of its lines, stopped runs included. -/
namespace Lachesis.Gemm
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {d : Client} {p q i j k m n : Nat}

structure View.At (v : View h runs G) (t : Thread ℓ) (p i k : Nat) : Prop extends v.Within t i k where
  live : k ≤ (runs t).length
  pc : ((v.run t).st k).pc = p

/-- From line `p` to the loop's last line every edge goes past `p`. -/
def ahead (p last : Nat) (code : List Flow.Line) : Bool :=
  code.zipIdx.all fun ⟨(g,o),q⟩ =>
    if p ≤ q ∧ q < last then edges (fun x => decide (p < x)) code.length q g o else true

/-- Visit `i` crosses line `p` before any later line, if it gets that far. -/
def View.Crosses (v : View h runs G) (t : Thread ℓ) (d : Client) (p i : Nat) : Prop :=
  ∃ m, (v.run t).Passage (v.head t i) m (Reader.sites d).header p

namespace View.At

theorem past (once : ahead p (Reader.sites d).branch program.body) (role : View.assigned t d)
    (hi : i ≤ (v.book t).last) (lo : v.head t i ≤ j) (lt : j < k) (last : k < v.head t (i+1))
    (live : k ≤ (runs t).length) (high : p ≤ ((v.run t).st j).pc) : p < ((v.run t).st k).pc := by
  obtain ⟨q,eq,_,_,before⟩ := v.boundary t role hi ((v.lower t i).trans (lo.trans (lt.le.trans live)))
  induction k,lt using Nat.le_induction with
  | base =>
    have row := (v.run t).step (List.getElem?_eq_getElem (show j < (runs t).length from live))
    obtain ⟨g,o,site,_⟩ := row.frame
    have ok := List.all_eq_true.mp once ((g,o),_) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [high,before j lo (by omega) (by omega),and_self,ite_true] at ok
    exact of_decide_eq_true (row.edge site ok)
  | succ k le ih =>
    have now := ih (by omega) (by omega)
    have row := (v.run t).step (List.getElem?_eq_getElem (show k < (runs t).length from live))
    obtain ⟨g,o,site,_⟩ := row.frame
    have ok := List.all_eq_true.mp once ((g,o),_) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    have le : j ≤ k := by omega
    simp only [now.le,before k (lo.trans le) (by omega) (by omega),and_self,ite_true] at ok
    exact of_decide_eq_true (row.edge site ok)

theorem unique (once : ahead p (Reader.sites d).branch program.body) (role : View.assigned t d)
    (x : v.At t p i j) (y : v.At t p i k) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact ((past once role x.bound x.lo lt y.hi y.live x.pc.ge).ne y.pc.symm).elim
  · exact eq
  exact ((past once role x.bound y.lo gt x.hi x.live y.pc.ge).ne x.pc.symm).elim

theorem locate (role : View.assigned t d) (start : v.entry t ≤ k) (live : k ≤ (runs t).length)
    (pc : ((v.run t).st k).pc = p) (lo : (Reader.sites d).header ≤ p) (hi : p ≤ (Reader.sites d).branch) :
    ∃ i, v.At t p i k := by
  obtain ⟨i,x⟩ := v.within role start live (pc ▸ lo) (pc ▸ hi)
  exact ⟨i,x,live,pc⟩

theorem earlier (x : v.At t q i k) (cross : v.Crosses t d p i) (lt : p < q) : ∃ m < k, v.At t p i m := by
  obtain ⟨m,path⟩ := cross
  have lt' : m < k := by
    rcases lt_trichotomy m k with lt'|eq|gt
    · exact lt'
    · have := path.endAt (eq ▸ x.live); have := x.pc; rw [eq] at *; omega
    have := (path.inside x.lo gt x.live).2; have := x.pc; omega
  exact ⟨m,lt',⟨x.bound,path.le,lt'.trans x.hi⟩,lt'.le.trans x.live,path.endAt (lt'.le.trans x.live)⟩

/-- A lane past the end of visit `i` crossed every such line in it. -/
theorem _root_.Lachesis.Gemm.View.Crosses.done (cross : v.Crosses t d p i) (role : View.assigned t d)
    (hi : i ≤ (v.book t).last) (le : v.head t (i+1) ≤ k) (live : k ≤ (runs t).length)
    (low : p < (Reader.sites d).branch) : ∃ m < k, v.At t p i m := by
  obtain ⟨m,path⟩ := cross
  obtain ⟨q,eq,atQ,_,_⟩ := v.boundary t role hi ((v.lower t _).trans (le.trans live))
  have : m < q := by
    rcases lt_trichotomy m q with lt'|eq'|gt
    · exact lt'
    · have := path.endAt (by omega); have := atQ (by omega); rw [eq'] at *; omega
    have := (path.inside (by have := v.grows t (Nat.lt_succ_self i); omega) gt (by omega)).2
    have := atQ (by omega); omega
  exact ⟨m,by omega,⟨hi,path.le,by omega⟩,by omega,path.endAt (by omega)⟩

theorem prior (role : View.assigned t d) (x : v.At t q n k) (lt : i < n) (cross : v.Crosses t d p i)
    (low : p < (Reader.sites d).branch) : ∃ m < k, v.At t p i m :=
  cross.done role (lt.le.trans x.bound) (((v.grows t).monotone (show i+1 ≤ n from lt)).trans x.lo) x.live low

end View.At

theorem View.Crosses.on {l : Nat} {xs : Values} (path : (v.run t).Passage (v.head t i) j (Reader.sites d).header l)
    (enter : (v.run t).reach j l xs) (gap : intact l p [] program.body) : v.Crosses t d p i := by
  have le := of_decide_eq_true (Bool.and_eq_true_iff.mp gap).1
  obtain ⟨m,go,_⟩ := (v.run t).cross (i := j) gap (fun live => by rw [(enter live).1]; exact ⟨le_rfl,le⟩)
  exact ⟨m,path.join go⟩

variable {b : Slice.Fragment} {ρ : Valuation} {xs : Values}

/-- Run a slice over a part of the code with no exit in the middle. -/
theorem View.slice (v : View h runs G) (t : Thread ℓ) (fix : Slice.Fixed ((ℓ.prog program).env t) Iterations.limits ρ)
    (ok : b.check Iterations.limits program.body) (gap : intact b.first b.last [] program.body)
    (enter : (v.run t).reach j b.first xs) (good : b.regs b.first ρ = xs)
    (extra : ∀ k, j ≤ k → k < (runs t).length → ((v.run t).st (k+1)).fault = false →
      b.Supplied ((v.run t).st k) ((v.run t).st (k+1)) ρ) :
    ∃ e, b.Image (v.run t) j e ρ := by
  have le := of_decide_eq_true (Bool.and_eq_true_iff.mp gap).1
  obtain ⟨e,go,_⟩ := (v.run t).cross (i := j) gap (fun live => by rw [(enter live).1]; exact ⟨le_rfl,le⟩)
  exact ⟨e,Slice.Fragment.project (v.start t) fix (Iterations.config h) ok
    (Slice.Fragment.beginAt enter good) go fun k lo _ live => extra k lo live⟩

theorem View.At.inside {e l : Nat} (x : v.At t p i k) (once : ahead p (Reader.sites d).branch program.body)
    (role : View.assigned t d) (path : (v.run t).Passage (v.head t i) j (Reader.sites d).header l)
    (im : b.Image (v.run t) j e ρ) (low : l ≤ p) (high : p < b.last) : j ≤ k ∧ k ≤ e := by
  constructor
  · by_contra! lt
    have := (path.inside x.lo lt x.live).2; have := x.pc; omega
  by_contra! lt
  have atE := im.walk.endAt (lt.le.trans x.live)
  exact (past once role x.bound (path.le.trans im.walk.le) lt x.hi x.live (by omega)).ne x.pc.symm

/-- The operands at a line of the slice. -/
theorem View.At.read {e l : Nat} {args : List (Src Nat)} {ns : List Nat} (x : v.At t p i k)
    (once : ahead p (Reader.sites d).branch program.body) (role : View.assigned t d)
    (path : (v.run t).Passage (v.head t i) j (Reader.sites d).header l) (im : b.Image (v.run t) j e ρ)
    (low : l ≤ p) (high : p < b.last) (fix : Slice.Fixed ((ℓ.prog program).env t) Iterations.limits ρ)
    (ok : b.operands ρ p args = some ns) :
    args.mapM (((v.run t).st k).val ((ℓ.prog program).env t)) = some ns := by
  obtain ⟨lo,hi⟩ := x.inside once role path im low high
  exact im.read fix (Iterations.config h) ok lo hi x.live x.pc

end Lachesis.Gemm
