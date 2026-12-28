import Kernels.FA4Backward.Main.SitesAll
import Kernels.FA4Backward.Main.NamedRank

/-! # Ordinals of visible operations

An unconstrained spill can have an empty vector in the shape relation.
Exclude the whole class of spills together with argument loads when
counting instructions. This suffices for every asynchronous issue,
meeting, fence and flag, even with two different position witnesses. -/

namespace Lachesis.Backward.Main
open Front Setup Script

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {t : S.Thread} {r z : Record} {m n : Nat}
  {a : Act} {p : Point}

def Hidden (t : S.Thread) (r : Record) : Prop :=
  r.unit = [] ∧ ∀ st ∈ r.own, ∀ e ∈ st,
    (∃ v o w val, e = Fields.read t v o w val) ∨
    ∃ fp x, e = .acc ⟨fp,.write .weak x⟩

namespace Hidden

theorem quiet (q : Quiet t r) : Hidden t r := by
  rcases q with rfl|⟨unit,st,own,fields⟩
  · exact ⟨rfl,by simp⟩
  refine ⟨unit,?_⟩
  intro g hg e he
  rw [own,List.mem_singleton] at hg
  subst g
  obtain ⟨v,_,o,w,val,eq⟩ := fields e he
  exact .inl ⟨v,o,w,val,eq⟩

theorem spill (t : S.Thread) (p : Nat) (ws : List Nat) : Hidden t (Reduce.spill t p ws) := by
  refine ⟨rfl,?_⟩
  intro st hs e he
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp he
  exact .inr ⟨_,_,rfl⟩

theorem meeting (sh : shape t a m r) (hp : point a = some p) : ¬ Hidden t r := by
  obtain ⟨_,_,met⟩ := Named.point_head sh hp
  obtain ⟨st,hs,he⟩ := met.mem
  intro q
  rcases q.2 st hs _ he with ⟨_,_,_,_,h⟩|⟨_,_,h⟩ <;> cases h

theorem shared {k c b : Nat} {v : Val} (hk : 0 < k)
    {st : List (Ev Place)} (hs : st ∈ r.own)
    (he : Ev.acc ⟨sharedBytes c b k,.read .weak .ret v⟩ ∈ st) :
    ¬ Hidden t r := by
  intro q
  rcases q.2 st hs _ he with ⟨_,_,_,_,h⟩|⟨_,_,h⟩
  · have hit : (some 1,FA4Causal.sm c b) ∈
        (Ev.acc ⟨sharedBytes c b k,.read .weak .ret v⟩).fp :=
      mem_sharedBytes.mpr ⟨0,hk,rfl⟩
    rw [h] at hit
    simp [Fields.read,Ev.fp,History.paramBytes,FA4Causal.sm_eq] at hit
  cases h

private theorem fixed_head {e : Ev Place} {tl : List (Ev Place)} {rest : List (List (Ev Place))}
    (q : Hidden t r)
    (eq : r.own = (e::tl)::rest)
    (notRead : ∀ v o w val, e ≠ Fields.read t v o w val)
    (notStore : ∀ fp x, e ≠ .acc ⟨fp,.write .weak x⟩) : False := by
  have hs : e::tl ∈ r.own := by rw [eq]; exact List.mem_cons_self
  rcases q.2 _ hs e List.mem_cons_self with ⟨_,_,_,_,h⟩|⟨_,_,h⟩
  · exact notRead _ _ _ _ h
  exact notStore _ _ h

private theorem stats {dot : Bool} {g j : Nat}
    (sh : shape t (Compute.Stats.action t dot g j) m r) : ¬ Hidden t r := by
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  apply shared (v:=u.own 0) (c:=block t)
    (b:=Compute.Stats.loc t dot g j + 0*Compute.Stats.laneWidth dot)
    (k:=Compute.Stats.laneWidth dot) (by cases dot <;> decide)
    (List.mem_singleton_self _)
  cases dot <;> exact List.mem_cons_self

theorem basic (b : Basic D t a) (sh : shape t a m r) (sh' : shape t a n z)
    (q : Hidden t r) : Hidden t z := by
  cases b with
  | store4 =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh'
    exact spill _ _ _
  | stats => exact (stats sh q).elim
  | elect | broadcast | send | recv | first | bar | tcWait | warpBarrier | tcLoad | tcStore =>
    exact (meeting sh rfl q).elim
  | report | tile | bulk | peer =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    cases q.1
  | score | kv | dq =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
    cases q.1
  | start | exit | fence | commit | wait | seed =>
    obtain ⟨rfl,_⟩ := sh
    exact (fixed_head q rfl (by intro _ _ _ _ eq; simp [Fields.read] at eq) (by intro _ _ eq; simp [Fields.read] at eq)).elim
  | poll | signal =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact (fixed_head q rfl (by intro _ _ _ _ eq; simp [Fields.read] at eq) (by intro _ _ eq; simp [Fields.read] at eq)).elim

theorem action (h : Active D t) {i : Nat} (ha : (actions D t)[i]? = some a)
    (sh : shape t a m r) (sh' : shape t a n z) (q : Hidden t r) :
    Hidden t z := by
  obtain ⟨_,all⟩ := Reduction.index h
  rcases all _ _ ha with other|⟨_,_,_,send⟩
  · cases other with
    | basic b => exact basic b sh sh' q
    | gate | take | stop | give => exact (meeting sh rfl q).elim
    | load =>
      obtain ⟨v,rfl⟩ := sh
      exact (shared (v:=v) (k:=4) (c:=block t) (b:=288) (by decide)
        (List.mem_singleton_self _) (List.mem_singleton_self _) q).elim
  cases send <;> obtain ⟨⟨_,rfl⟩,_⟩ := sh <;> cases q.1

end Hidden
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Hidden.action
