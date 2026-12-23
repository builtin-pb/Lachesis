import Proofs.Snapshot.Shared.Project.Provenance
import Proofs.Kit.Protocol.Prefix

/-!
# Looking up earlier positions in an admitted prefix

In a stall a blocking acquire is present before any later thread
event. A relaxed wait needs a different reason. It holds even a
relaxed update (a read-modify-write), and it holds an issue. These
are also the two sources of payments in a barrier history.
-/
namespace Lachesis.Project

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k b : Nat} {e : E} {r : StepOut L} {v : Ev L}

structure Index (P : Prog Th Cta Clu L R) (rs : Th → List (StepOut L))
    (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L) : Prop where
  part : Exec.Protocol.Prefix P rs G
  inj : Function.Injective name
  atName : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)

namespace Index

variable (m : Index P rs G name)
include m

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Clu] [Inhabited L] in
theorem record (pos : (name e).record = some (t,i)) : i < (rs t).length := by
  by_contra! late
  have none := List.getElem?_eq_none (l := rs t) late
  have read := m.atName e
  cases eq : name e <;> simp [eq,Name.record] at pos
  all_goals
    obtain ⟨rfl,rfl⟩ := pos
    simp [eq,Prog.evAt,ownAt,none] at read

theorem own (pos : name e = .own t i k j) (hr : (rs t)[i]? = some r)
    (atR : (r.own[k]?).bind (·[j]?) = some v) :
    G.ev e = .own t (t,i) k v :=
  Prog.ev_own m.atName pos (by simpa only [ownAt,hr,Option.bind_some] using atR)

theorem stage (he : G.ev e = .own t (t,i) k v) (hr : (rs t)[i]? = some r)
    (single : r.own[k]? = some [v]) : name e = .own t i k 0 := by
  obtain ⟨i',j,eq,pos,there⟩ := Prog.own_name m.atName he
  cases (Prod.mk.inj eq).2
  have one : [v][j]? = some v := by simpa only [ownAt,hr,single,Option.bind_some] using there
  have := (List.getElem?_eq_some_iff.mp one).choose
  rw [show j = 0 by simpa using this] at pos
  exact pos

end Index

/-- The thread event whose predecessors the prefix retains.
In the second case this is the issuer of the unit event. -/
inductive Held (G : Exec (ids Th Cta Clu L) E) (t : Th) (i : Nat) (e : E) : Prop
  | object {k : Nat} {v : Ev L} : G.ev e = .own t (t,i) k v → G.obj e → G.Reads e → Held G t i e
  | asynchronous {f : E} {k : Nat} {v : Ev L} : G.ev f = .own t (t,i) k v → G.issueOf e = some f →
      ¬G.Writes f → Held G t i e

theorem Held.prior (h : Held G t i e) (part : Exec.Protocol.Prefix P rs G) (lt : b < i)
    (earlier : ownAt rs t b k j = some v) :
    ∃ q, G.ev q = .own t (t,b) k v ∧ (G.IsWait q → G.Before q e) := by
  cases h with
  | object he obj read =>
    obtain ⟨q,hq⟩ := part.earlier he obj read (.inl lt) earlier
    exact ⟨q,hq,fun wait => .single (.inl (.inl ⟨wait,part.events.order hq he (.inl lt),
      .inr ⟨.inr (.inl obj),.inr (.inl (fun blind => blind.2 read))⟩⟩))⟩
  | asynchronous hf issued no =>
    obtain ⟨q,hq⟩ := part.prior hf (.inr ⟨⟨_,issued⟩,no⟩) (.inl lt) earlier
    refine ⟨q,hq,fun wait => Relation.TransGen.tail (.single (.inl (.inl
      ⟨wait,part.events.order hq hf (.inl lt),.inr ⟨.inr (.inr (.inl ⟨_,issued⟩)),?_⟩⟩)))
      (.inl (.inr (.inl issued)))⟩
    exact .inr (.inl fun writes => no writes.1)

theorem Index.prior (m : Index P rs G name) (h : Held G t i e) (lt : b < i)
    (hr : (rs t)[b]? = some r) (single : r.own[k]? = some [v]) :
    ∃ q, name q = .own t b k 0 ∧ G.ev q = .own t (t,b) k v ∧ (G.IsWait q → G.Before q e) := by
  have atB : ownAt rs t b k 0 = some v := by simp [ownAt,hr,single]
  obtain ⟨q,hq,prev⟩ := h.prior m.part lt atB
  exact ⟨q,m.stage hq hr single,hq,prev⟩

end Lachesis.Project
