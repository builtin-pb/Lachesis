import Proofs.Snapshot.Shared.Project.Index
import Proofs.Snapshot.Shared.Project.Effects

/-! # Recover a particular earlier wait, even a relaxed one -/

namespace Lachesis.Project

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {e : E} {r : StepOut L} {v : Ev L}

def Query (rows : List (StepOut L)) (i : Nat) (ls : List L) (p : Bool) : Prop :=
  ∀ ⦃r⦄, rows[i]? = some r → ∃ sc sem v w,
    r = ⟨[[.acc ⟨ls,.read (.strong .relaxed sc) (.test (.parity p)) v⟩],
      [.acc ⟨ls,.read (.strong sem sc) (.wait (.parity p)) w⟩]],[]⟩

omit [DecidableEq L] [Inhabited L] in
theorem Trace.Says.query {env : Env Nat L} {rows : List (StepOut L)} {x : Trace env rows}
    {s : Rd} {off n : Nat} {scope : Scope} {ls : List L} {p : Bool}
    (wait : x.Says i (.wait s scope off n)) (atWord : env.mbar (.sp .shared) off = some ls)
    (parity : Phase.parity.odd n = p) : Query rows i ls p := by
  intro row atR
  obtain ⟨v,w,rfl⟩ := wait.wait atR atWord
  exact ⟨scope,s,v,w,by rw [← parity]⟩

namespace Index
variable (M : Index P rs G name) {ls : List L} {p : Bool}
include M

theorem query (atQ : name e = .own t i 1 0) (hr : Query (rs t) i ls p) :
    ∃ s w, G.ev e = .own t (t,i) 1 (.acc ⟨ls,.read s (.wait (.parity p)) w⟩) := by
  have len := M.record (e := e) (t := t) (i := i) (by rw [atQ]; rfl)
  have atR := List.getElem?_eq_getElem len
  obtain ⟨sc,s,_,w,h⟩ := hr atR
  rw [h] at atR
  exact ⟨.strong s sc,w,M.own atQ atR rfl⟩

theorem held_query (atQ : name e = .own t i 1 0) (hr : Query (rs t) i ls p) :
    Held G t i e := by
  obtain ⟨s,w,he⟩ := M.query atQ hr
  exact .object he (by rw [Exec.obj,Exec.acc?,he]; rfl) (by rw [Exec.Reads,Exec.acc?,he]; rfl)

theorem wait_before (held : Held G t i e) (live : i < (rs t).length)
    (lt : j < i) (hr : Query (rs t) j ls p) :
    ∃ q, name q = .own t j 1 0 ∧ G.Before q e := by
  have atR := List.getElem?_eq_getElem (lt.trans live)
  obtain ⟨sc,s,_,w,h⟩ := hr atR
  rw [h] at atR
  obtain ⟨q,pos,hq,earlier⟩ := M.prior held lt atR (k := 1)
    (v := .acc ⟨ls,.read (.strong s sc) (.wait (.parity p)) w⟩) rfl
  exact ⟨q,pos,earlier (.inl (by rw [Exec.blocks,Exec.acc?,hq]; rfl))⟩

theorem query_order {ls' : List L} {p' : Bool}
    (atQ : name e = .own t i 1 0) (hr : Query (rs t) i ls p)
    (lt : j < i) (early : Query (rs t) j ls' p') :
    ∃ q, name q = .own t j 1 0 ∧ G.po q e := by
  have live := M.record (e := e) (t := t) (i := i) (by rw [atQ]; rfl)
  obtain ⟨q,hq,_⟩ := M.wait_before (M.held_query atQ hr) live lt early
  obtain ⟨_,_,he⟩ := M.query atQ hr
  obtain ⟨_,_,hp⟩ := M.query hq early
  exact ⟨q,hq,M.part.events.order hp he (.inl lt)⟩

end Index

end Lachesis.Project
