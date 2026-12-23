import Proofs.Snapshot.Shared.Project.Writes
import Proofs.Snapshot.Shared.Project.Interaction
import Proofs.Snapshot.Shared.Project.Provenance

/-! # Locating a thread's own read-only accesses -/
namespace Lachesis.Project
open Flow Front

def Inspects {L : Type} (r : StepOut L) (l : L) : Prop :=
  ∃ g ∈ r.own, ∃ a : Access L Empty .thread, Ev.acc a ∈ g ∧ l ∈ a.fp ∧ a.op.writes = false

namespace Inspects
variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {l : L}
  {i : Instr Nat} (h : Inspects r l)

include h in
theorem touch : Touch r l false := by
  obtain ⟨_,hg,_,a,m,b⟩ := h
  exact .own hg a m b

def other : Instr Nat → Bool
  | .st .. | .mbInit .. | .arrive .. | .mma .. | .cpBulk .. | .commit .. | .tryCancel .. => true
  | _ => false

set_option maxHeartbeats 1500000 in
include h in
theorem own (step : Took e s i r z) : other i = false := by
  obtain ⟨choice,step⟩ := step
  cases i <;> try rfl
  case' cpBulk => cases choice
  case' mbInit => cases choice
  case' st => cases choice
  case' arrive => cases choice
  case' tryCancel => cases choice
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    cases_type* Exists And
    subst r
    simp [Inspects,Op.writes] at h

include h in
theorem load {o sp k ds a} (run : Took e s (.ld o sp k ds a) r z) :
    Interaction.load.Hit r ∧ ∃ v, s.val e a = some v ∧
    ∃ i < ds.length, ∃ j < k, e.locate sp 1 (v + i*k + j) = some l := by
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨v,ha,_,found,_,_,rfl,_⟩ := step
  obtain ⟨g,hg,y,hy,mem,_⟩ := h
  cases List.mem_singleton.mp hg
  obtain ⟨⟨_,_,_⟩,part,eq⟩ := List.mem_map.mp hy
  cases eq
  exact ⟨⟨_,List.mem_cons_self,_,hy,rfl⟩,v,ha,Env.elems_loc found (List.of_mem_zip part).1 mem⟩

include h in
theorem wait {o sc d a ph q body p pos hint} {v : Nat} {ls : List L}
    (run : Took e s (.waitLoop o sc d a ph q body p pos hint) r z)
    (ha : s.val e a = some v) (atV : e.mbar (.sp .shared) v = some ls) :
    l ∈ ls := by
  obtain ⟨⟨b,c⟩,step⟩ := run
  simp only [Instr.step,ha,atV,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := step
  obtain ⟨_,hg,_,hy,mem,_⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl <;> cases List.mem_singleton.mp hy <;> exact mem

theorem record {Th Cta Clu E R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
    {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
    {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L} {x : E}
    (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))
    (rd : G.Reads x) (th : G.IsThread x) (inL : G.In x l) (pure : ¬ G.Writes x) :
    ∃ t i r, (name x).record = some (t,i) ∧ (rs t)[i]? = some r ∧ Inspects r l := by
  obtain ⟨t,m,k,a,he⟩ := th
  cases a <;> simp only [Exec.Reads,he,Exec.acc?,Option.any,reduceCtorEq] at rd
  obtain ⟨i,j,_,pos,occ⟩ := Prog.own_name hn he
  simp only [ownAt,Option.bind_eq_some_iff] at occ
  obtain ⟨r,hr,st,hs,ha⟩ := occ
  simp only [Exec.In,Exec.fp,he,Ev.fp] at inL
  simp only [Exec.Writes,he,Exec.acc?,Option.any,Warp.writes_mapR,Bool.not_eq_true] at pure
  exact ⟨_,_,r,by rw [pos]; rfl,hr,_,List.mem_of_getElem? hs,_,List.mem_of_getElem? ha,inL,pure⟩

end Inspects
end Lachesis.Project
