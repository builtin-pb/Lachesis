import Kernels.AllReduce.Poll.Component
import Kernels.AllReduce.Ring.Waiting
import Kernels.AllReduce.AssembleShape

/-! # The successful tests in the admitted graph

This proof does not assume that every read returned a number. A
comparison which passed even with a fallback value still excludes the
marker. This lets the read witness be used before proving the source
of each reload.
-/

namespace Lachesis.AllReduce.Poll
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {P : H.Prefix t} {rs : Log} {mem : Bytes} {n q w : Nat} {v : Nat → Nat} {V : Values}

structure Emitted (P : H.Prefix t) (rs : Log) : Prop where
  recd : ∀ {i r}, (i,r) ∈ rs → P.recd i = r
  own : ∀ {i r} {k l : Nat} {x : Ev Location}, (i,r) ∈ rs → (r.own[k]?).bind (·[l]?) = some x →
    ∃ e, H.X.ev e = .own t (t,i) k x

theorem Emitted.of_present {i j : Nat} (path : P.toTrack.Path i j rs) (hj : j ≤ P.cut)
    (pr : H.Present t) : Emitted P rs := by
  refine ⟨fun h => (path.record h).2.2,?_⟩
  intro k r a l x h hit
  obtain ⟨-,lt,eq⟩ := path.record h
  apply pr (j:=l)
  rw [ownAt,P.agree k (lt.trans_le hj),eq]
  exact hit

def Tagged (_ : H.Prefix t) (rs : Log) (ls : List Location) (tag : H.E → Prop) : Prop :=
  ∀ ⦃i r⦄ ⦃k l : Nat⦄ ⦃use val e⦄, (i,r) ∈ rs →
    (r.own[k]?).bind (·[l]?) = some (Ev.acc ⟨ls,.read (.strong .relaxed .sys) use val⟩) →
    H.X.ev e = .own t (t,i) k (.acc ⟨ls,.read (.strong .relaxed .sys) use val⟩) → tag e

variable {tag : H.E → Prop}

private theorem observed (result : Result (S.prog.env t) n v rs V n (4*n))
    (loc : Located (S.prog.env t) n v mem) (hq : q < n) (hw : w < 4)
    (emit : Emitted P rs) (tags : Tagged P rs (mem q w) tag) :
    ∃ e, tag e ∧ Loaded 4 (H.X.rv e) (V q w) ∧
      (H.X.rv e ≠ .num (2^31) ∨ ∃ a, tag a ∧ H.X.rv a ≠ .num (2^31) ∧ H.X.po a e) := by
  obtain ⟨i,u,c,load,data,pass⟩ := result.words loc _ hq
  have here := vector_at mem q u hw
  obtain ⟨e,he⟩ := emit.own load here
  have rv : H.X.rv e = u.own w := by rw [rv,acc?,he]; rfl
  refine ⟨e,tags load here he,?_,?_⟩
  · rw [rv,data _ hw]
    exact Val.loads _ _ _
  obtain ⟨j,le,⟨u',c',read,yes⟩ | ⟨u',spin⟩⟩ := pass _ hw (by omega)
  · have full : u'.own w ≠ .num (2^31) := by
      intro eq
      apply yes
      rw [reply,eq]
      rfl
    rcases le.lt_or_eq with lt|rfl
    · right
      obtain ⟨a,ha⟩ := emit.own read (vector_at mem q u' hw)
      refine ⟨a,tags read (vector_at mem q u' hw) ha,?_,H.po ha he (.inl lt)⟩
      rw [Exec.rv,acc?,ha]
      exact full
    · left
      have same := (emit.recd read).symm.trans (emit.recd load)
      rw [← same,vector_at mem q u' hw] at here
      have val : u'.own w = u.own w := (Op.read.inj
        (Access.mk.inj (Ev.acc.inj (Option.some.inj here))).2).2.2
      rwa [rv,← val]
  · right
    have lt : j < i := by
      rcases le.lt_or_eq with lt|rfl
      · exact lt
      have eq := congrArg (fun r : Record => r.own.length) ((emit.recd spin).symm.trans (emit.recd load))
      exact False.elim ((show 2 ≠ 1 by decide) eq)
    obtain ⟨a,ha⟩ := emit.own spin (spin_at (mem q w) u')
    exact ⟨a,tags spin (spin_at (mem q w) u') ha,Word.wait_full H.ok ha (by decide),
      H.po ha he (.inl lt)⟩

theorem Result.sample (result : Result (S.prog.env t) n v rs V n (4*n))
    (loc : Located (S.prog.env t) n v mem) (hq : q < n) (hw : w < 4)
    (emit : Emitted P rs) (tags : Tagged P rs (mem q w) tag) :
    ∃ e, tag e ∧ H.X.rv e ≠ .num (2^31) := by
  obtain ⟨e,h,-,full|⟨a,ha,full,-⟩⟩ := observed result loc hq hw emit tags
  · exact ⟨e,h,full⟩
  · exact ⟨a,ha,full⟩

theorem Result.lastRead (result : Result (S.prog.env t) n v rs V n (4*n))
    (loc : Located (S.prog.env t) n v mem) (hq : q < n) (hw : w < 4)
    (emit : Emitted P rs) {B : H.Slots} {j r b : Nat}
    (tags : Tagged P rs (mem q w) (B.read j r b)) : B.LastRead j r b (V q w) :=
  observed result loc hq hw emit tags

end Lachesis.AllReduce.Poll
#print axioms Lachesis.AllReduce.Poll.Result.lastRead
