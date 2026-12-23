import Proofs.Snapshot.Fp8Gemm.Reader.Dispatch
import Proofs.Snapshot.Shared.Project.Frontier

/-! # Issued prefixes at dispatch and in each role -/
namespace Lachesis.Gemm.Job
open Front Project Flow Scheduler

variable {ℓ : KLaunch} {a b c u i j p : Nat} {rs : List (StepOut Loc)} {t : Fin ℓ.nthreads}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)
  (agree : Broadcast (t := t) x)
local notation "E" => ℓ.env program u t
local notation "R" => ℓ.clusters.rank u
local notation "W" => t.val/32
local notation "Z" => job (ℓ.clusters.rank u) (t.val/32)

include h start agree in
theorem select (pc : (x.st i).pc = 372) (le : i ≤ rs.length) :
    x.Replay i (laws E (.done (Z).delay)) ∧
      (i+(Z).delay ≤ rs.length → (x.st (i+(Z).delay)).pc = (Z).beginAt) := by
  have rankAt : (x.st i).regs 23 = some R := by
    refine x.calculate (xs := [R]) start rfl le rank_saved save_rank (by omega) (by omega) ?_
    intro k hk site
    have arg := Interval.initial x rank_live start rfl (by omega : k ≤ rs.length) site.le
    change (x.st k).regs 1 = some R at arg
    simp [TState.val,arg]
  have predAt : (x.st i).regs 309 = some (AluOp.apply (.setp .ne 32 false) [W,2]) := by
    refine x.calculate start rfl le saved pred (by omega) pc.le ?_
    intro k hk site
    have arg := warp x start agree (j := k) (by omega) (by omega) (by omega)
    simp [TState.val,arg]
  have input : Entry 372 (values (fun _ => 0) (path R W).inputs) (x.st i) :=
    ⟨pc,x.clear start pc le start_plain,warp x start agree le (by omega) (by omega),rankAt,predAt,trivial⟩
  have ht : t.val < 256 := Nat.lt_of_lt_of_eq t.isLt (threads h)
  have pass := Block.run (p := path R W) (e := E) (pc := (Z).beginAt)
    (w := .done (Z).delay) (vs := []) rfl (fun _ => rfl)
    (branch (h.rank_lt u) (w := W) (by omega)) rfl rfl rfl trivial input
  obtain ⟨run,enter⟩ := x.read pass trivial
  have num : (laws E (.done (Z).delay)).length = (Z).delay := by simp [laws,Word.expand]
  rw [num] at enter
  exact ⟨run,fun bound => (enter bound).1⟩

include start in
theorem stops (arrived : i ≤ rs.length → (x.st i).pc = (Z).finish) :
    ∃ k, i ≤ k ∧ k ≤ i+1 ∧ x.Stop k ∧
      (k ≤ rs.length → (x.st k).pc = 1853) := by
  have endAt {j : Nat} (arrive : j ≤ rs.length → (x.st j).pc = 1853) : x.Stop j :=
    x.stop fun le => by
      have atExit : (E).code[(x.st j).pc]? = some (none,.exit) := by rw [arrive le]; exact exit_line
      exact ⟨atExit,x.unfaulted start le atExit rfl⟩
  rcases end_site Z with step | step
  · have dest : i ≤ rs.length → (x.st i).pc = 1853 := fun le => (arrived le).trans step
    exact ⟨i,le_rfl,by omega,endAt dest,dest⟩
  have dest (le : i+1 ≤ rs.length) : (x.st (i+1)).pc = 1853 := by
    have site : (E).code[(x.st i).pc]? = some (none,.bra 1853) := by
      rw [arrived (by omega)]
      exact step
    have hf := x.unfaulted start (by omega) site rfl
    have ready : Ready E (x.st i) := Can.valid site rfl hf ⟨(),_,_,rfl⟩
    have go := ready.valid (x.step (List.getElem?_eq_getElem (show i < rs.length from le)))
    obtain ⟨⟨⟩,m⟩ := took site rfl hf go
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at m
    rw [← m.2]
  exact ⟨i+1,by omega,le_rfl,endAt dest,dest⟩

structure Selected (q : Job) (p i : Nat) : Prop where
  head : x.Passage 0 p 0 372
  dispatch : x.Replay p (laws E (.done q.delay))
  index : i = p+q.delay
  first : i ≤ rs.length → (x.st i).pc = q.beginAt
  body : ∃ j, x.Passage i j q.beginAt q.finish ∧
    ∃ k, j ≤ k ∧ k ≤ j+1 ∧ x.Stop k ∧ (k ≤ rs.length → (x.st k).pc = 1853)

/-- A lane reaches the dispatch once. -/
theorem Selected.arrives {x : Trace E rs} {q : Job} {k m c : Nat} (g : Selected x q p i) (f : Frontier x k 372 m c)
    (live : k < rs.length) : k = p := by
  rcases lt_trichotomy k p with lt|eq|gt
  · exact ((g.head.inside (Nat.zero_le _) lt live.le).2.ne (f.active live).1).elim
  · exact eq
  exact ((f.before gt (by omega)).ne (g.head.endAt (by omega))).elim

include h start agree in
theorem selected : ∃ p i, Selected x Z p i := by
  obtain ⟨p,head,_⟩ := x.cross (a := 0) (b := 372) (ds := []) (i := 0) beforeGate
    (fun _ => by rw [start]; exact ⟨le_rfl,Nat.zero_le _⟩)
  let i := p + (Z).delay
  have route : x.Replay p (laws E (.done (Z).delay)) ∧
      (i ≤ rs.length → (x.st i).pc = (Z).beginAt) := by
    by_cases seen : p ≤ rs.length
    · exact select h x start agree (head.endAt seen) seen
    exact ⟨.vacuous x (by omega),by intro; unfold i at *; omega⟩
  have inside : (Z).beginAt ≤ (Z).finish := of_decide_eq_true (Bool.and_eq_true_iff.mp (within Z)).1
  obtain ⟨j,line,_⟩ := x.cross (i := i) (a := (Z).beginAt) (b := (Z).finish)
    (ds := []) (within Z) (fun le => by rw [route.2 le]; exact ⟨le_rfl,inside⟩)
  exact ⟨p,i,head,route.1,rfl,route.2,j,line,stops x start line.endAt⟩

end Lachesis.Gemm.Job
