import Proofs.Snapshot.Shared.Project.Index

/-!
# All effects of an issued unit

An issued unit reaches every destination of its own record. A stalled
thread need not issue every unit in that record. Keep the issuer's
exact event name when passing from the full trace to the done events.
-/
namespace Lachesis.Project

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k b : Nat} {a e : E} {r : StepOut L} {v : Ev L}

def Units (rs : Th → List (StepOut L)) (name : E → Name Th L) : Prop :=
  ∀ {e t i u j r} {x : Access L Nat .unit}, name e = .own t i 0 u →
    (rs t)[i]? = some r → (r.unit[u]?).bind (·[j]?) = some x →
    ∃ a, name a = .unit t i u j

def Total (P : Prog Th Cta Clu L R) (rs : Th → List (StepOut L)) (name : E → Name Th L) : Prop :=
  ∀ n, (P.evAt rs n).isSome → ∃ e, name e = n

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Clu] [Inhabited L] in
theorem Total.units (all : Total P rs name) : Units rs name := by
  intro e t i u j r x _ row unit
  exact all _ (by simp only [Prog.evAt,row,Option.bind_some,unit,Option.map_some]; rfl)

theorem Index.full (hx : P.Executes rs G) : ∃ name, Index P rs G name ∧ Total P rs name := by
  have part := Exec.Protocol.Prefix.full hx
  obtain ⟨fn,inj,all,atName,_⟩ := hx
  exact ⟨fn,⟨part,inj,atName⟩,all⟩

theorem Index.restrict (m : Index P rs G name) (all : Total P rs name)
    (hx : P.Executes rs G) {D : E → Prop} (hh : G.HangAt D)
    {H : Exec (ids Th Cta Clu L) {e // D e}} (hp : G.RestrictsTo D H) :
    Index P rs H (fun e => name e.1) ∧ Units rs (fun e : {e // D e} => name e.1) := by
  refine ⟨⟨.stall hx hh hp,fun _ _ he => Subtype.ext (m.inj he),fun x => ?_⟩,?_⟩
  · rw [m.atName,← hp.1 x,Event.mapE_mapE]; rfl
  intro e t i u j r x pos row unit
  obtain ⟨a,ha⟩ := all.units pos row unit
  obtain ⟨f,b,ev,issued,_⟩ := Prog.unit_ev m.atName ha row unit
  have eq : f = e.1 := m.inj (issued.trans pos.symm)
  exact ⟨⟨a,hh.2.2.1 a e.1 e.2 (by rw [Exec.issueOf,ev,eq])⟩,ha⟩

/-- An earlier blocking acquire is present even when the only
later event known to be present is a plain load. -/
theorem Index.acquire (m : Index P rs G name) {q : Nat}
    {fp : List L} {op : Op Empty .thread}
    (later : G.ev e = .own t (t,i) k v) (lt : j < i)
    (row : (rs t)[j]? = some r) (one : r.own[q]? = some [.acc ⟨fp,op⟩])
    (block : op.blocks) (acq : op.acq) :
    ∃ a, name a = .own t j q 0 ∧ G.ev a = .own t (t,j) q (.acc ⟨fp,op⟩) := by
  have place : ownAt rs t j q 0 = some (.acc ⟨fp,op⟩) := by rw [ownAt,row]; simp [one]
  obtain ⟨a,ev⟩ := m.part.events.acquire_before later (.inl lt) place block acq
  exact ⟨a,m.stage ev row one,ev⟩

end Lachesis.Project
