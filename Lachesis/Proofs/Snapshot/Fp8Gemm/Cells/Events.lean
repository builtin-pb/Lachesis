import Proofs.Snapshot.Fp8Gemm.Cells.Rings
import Proofs.Snapshot.Fp8Gemm.Region
import Proofs.Snapshot.Fp8Gemm.Turns

/-! # Finding a line's event in a visit, and `tcgen05`'s synchronization

In a complete view of runs without failures, a line that every path of a visit crosses has its record, and an unguarded
fence its event. `tcgen05`'s synchronization runs from a commit's signal, or from an after-fence through a
before-fence, to the after-fence that follows a wait. -/
namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {x f g : E}

/-- What of Tensor Memory has reached `f` goes on to the after-fence `g`. -/
def Passes (G : Exec I E) (f g : E) : Prop := ∃ b, Relation.ReflGen G.BasePath f b ∧ G.TcSync b g

theorem BaseCause.passed (r : G.BaseCause x f) (held : ∃ l, G.In x l ∧ G.space l = .tmem) (p : G.Passes f g) : G.BaseCause x g := by
  obtain ⟨b,p,sync⟩ := p
  have last : G.Along x b g := .single (.inr (.inr (.inl ⟨sync,held⟩)))
  rcases p with _|p
  · exact r.trans last
  exact (r.path p).trans last

end Lachesis.Exec

namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {i j k p q : Nat} {r : StepOut Loc} {d : Client}

/-- Every site, as reached by any thread. -/
def anywhere : Chart := { mark := fun _ => false, lap := 0, gain := 0, height := fun _ => 0 }

/-- The sites of an MMA warp, whose loop always has an iteration (line 889 skips it where `K < 1`). -/
def looping : Chart := { anywhere with choice := fun p => if p = 889 then some false else none }

/-- The code from below `p` to `q` is entered only from line `p`. -/
noncomputable def under (c : Chart) (p q : Nat) : Bool := (Region.span (p+1) q [p] []).check c program.body

theorem follows (t : Thread ℓ) : (v.run t).Follows anywhere := ⟨fun _ _ _ _ _ _ no => (by cases no),fun _ _ => rfl⟩

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem skips : program.body[879]? = some (none,.alu (.setp .lt 32 true) 740 [.reg 13,.imm 1]) := by by_reduction
theorem skipKept : Interval.check ⟨880,889,[740]⟩ program.body := by by_reduction
theorem skipSite : program.body[889]? = some (some (740,true),.bra 1003) := by by_reduction
end

theorem loops (seen : Iterations.Present v t) : (v.run t).Follows looping := by
  refine ⟨fun k lt g q b site on _ => ?_,fun _ _ => rfl⟩
  simp only [looping] at on
  split at on
  swap; · cases on
  rename_i pc
  cases on
  change program.body[_]? = _ at site
  rw [pc] at site
  cases site.symm.trans skipSite
  have := (v.run t).calculate (xs := [K ℓ,1]) (v.start t) rfl lt.le skipKept skips (by omega) (by omega) fun j hj at_ => by
    simp [TState.val,Iterations.dimension v seen (hj.le.trans lt.le) (by omega) (by omega)]
  have zero : AluOp.apply (.setp .lt 32 true) [K ℓ,1] = 0 := h.trip_branches.2.2.2.2.2.1
  simp [Guard.eval,TState.val,this,zero]

theorem Event.back {c : Chart} (e : Event v t q i k) (real : ∀ t, (v.run t).Sound) (follow : (v.run t).Follows c)
    (role : View.assigned t d) {z : Nat} (ok : under c p z = true)
    (lt : p < q) (hz : q ≤ z) (low : (Reader.sites d).header ≤ p) : ∃ j < k, Event v t p i j := by
  obtain ⟨j,before,en,_,all,_⟩ := follow.entered (by rw [v.start]; rfl) (real t) ok e.live
    (by simp only [Region.span,e.line]; simp; omega)
  have pc : ((v.run t).st j).pc = p := by simpa [Region.span] using en
  refine ⟨j,before,⟨e.visit.bound,?_,before.trans e.visit.hi⟩,before.trans e.live,pc⟩
  by_contra! early
  have := all _ early e.visit.lo
  rw [(v.header t role e.visit.bound (e.visit.lo.trans e.live.le)).1] at this
  simp [Region.span] at this
  omega

/-- A line at the end of a visit comes after one before it. -/
theorem Event.ahead (e : Event v t p i k) (f : Event v t q i j) (role : View.assigned t d) (lt : p < q)
    (ok : intact q (Reader.sites d).branch [] program.body = true) : k < j := by
  by_contra! le
  obtain ⟨z,eq,_,_,before⟩ := v.boundary t role f.visit.bound ((v.lower t i).trans (f.visit.lo.trans f.live.le))
  have hz := e.visit.hi
  obtain ⟨w,path,_⟩ := (v.run t).cross ok (fun _ => by
    rw [f.line]; exact ⟨le_rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩) (i := j)
  have reach : k ≤ w := by
    by_contra! far
    have := before w (f.visit.lo.trans path.le) (by omega) (by have := e.live; omega)
    rw [path.endAt (by have := e.live; omega)] at this
    omega
  have := (path.bounds le reach e.live.le).1
  rw [e.line] at this
  omega

variable (total : Total (ℓ.prog program) runs v.name)
include total

theorem emitted {st n : Nat} {x : Ev Loc} (row : (runs t)[k]? = some r) (at_ : (r.own[st]?).bind (·[n]?) = some x) :
    ∃ e, v.name e = .own t k st n ∧ G.ev e = .own t (t,k) st x := by
  obtain ⟨e,pos⟩ := total (.own t k st n) (by simp [Prog.evAt,ownAt,row,at_])
  exact ⟨e,pos,v.index.own pos row at_⟩

theorem Event.fence (e : Event v t p i k) {f : Fence} (site : program.body[p]? = some (none,.fence f)) :
    ∃ g, v.name g = .own t k 0 0 ∧ G.ev g = .own t (t,k) 0 (.fence f) := by
  have row := List.getElem?_eq_getElem e.live
  have sent := (Trace.atFence (v.start t) e.live.le (by rw [e.line]; exact site)).2
  have eq : (runs t)[k]'e.live = ⟨[[.fence f]],[]⟩ := (sent row).1
  exact emitted total row (by rw [eq]; rfl)

omit total in
/-- What a wait loop's record holds: its query blocks. -/
theorem waits {e : Env Nat Loc} {s z : State} {o : Rd} {sc : Scope} {a q : Src Nat} {ph : Phase} {p' : Nat} {n : Option (Src Nat)} {neg : Bool}
    {d' : Nat} (run : Took e s (.waitLoop o sc d' a ph q [] p' neg n) r z) :
    ∃ fp c y, r.own[1]? = some [.acc ⟨fp,.read (.strong o sc) (.wait c) y⟩] := by
  obtain ⟨⟨y,w⟩,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  exact ⟨_,_,_,rfl⟩

theorem Event.wait (e : Event v t p i k) (real : ∀ t, (v.run t).Sound) {o : Rd} {sc : Scope} {a q : Src Nat} {ph : Phase} {p' d' : Nat} {n : Option (Src Nat)}
    {neg : Bool} (site : program.body[p]? = some (none,.waitLoop o sc d' a ph q [] p' neg n)) :
    ∃ g fp c y, v.name g = .own t k 1 0 ∧ G.ev g = .own t (t,k) 1 (.acc ⟨fp,.read (.strong o sc) (.wait c) y⟩) := by
  have row := List.getElem?_eq_getElem e.live
  have ok := real t row
  obtain ⟨fp,c,y,at_⟩ := waits (Flow.took (by rw [e.line]; exact site) rfl ok.fault ok)
  obtain ⟨g,pos,ev⟩ := emitted total row (st := 1) (n := 0) (by rw [at_]; rfl)
  exact ⟨g,fp,c,y,pos,ev⟩

end Lachesis.Gemm.Cells
