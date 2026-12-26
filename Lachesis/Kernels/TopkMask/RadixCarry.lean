import Kernels.TopkMask.RadixAdjacent
import Kernels.TopkMask.RadixSteps

/-! # The two words passed between digit searches

Index zero is the key prefix and index one is the residual rank.
The entry at pass zero records the initial stores. Entry d+1 records
the result of the leader's store for pass d. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u b pc l : Nat}
  {z : Record} {t : S.Thread}

theorem Row.next {r : Row (T t) i} {q m : Nat} (hb : b < 25)
    (hit : (r.segment d b)[j]? = some (pc,z)) :
    r.index d b j < r.index (d+1) q m := by
  let blocks := (r.data d).block t i ((T t).seq.atRow i).phase d
    (((T t).seq.atRow i).meets+4+25*d)
  have inBlock : j < (blocks b).length := by
    have h := (List.getElem?_eq_some_iff.mp hit).1
    rw [show blocks b = r.segment d b ++ Bar.item t (barPC b)
      (((T t).seq.atRow i).meets+4+25*d+b) ((r.data d).bar b) from rfl,List.length_append]
    omega
  have stop : blockStart blocks b + j < (r.passes d).length := block_lt blocks hb inBlock
  unfold Row.index Row.offset
  unfold blocks at stop
  rw [block_succ r.passes d]
  omega

namespace Crew
variable {A : Crew T κ c i}

def pair (A : Crew T κ c i) : Nat → Nat → Nat
  | 0, l => (if l = 0 then 0 else ((T (A.thread 0)).seq.atRow i).value) % 2^32
  | d+1, l => (if l = 0 then (A.cells d 0).patch d
      else loaded (A.cells d 0).election.pair 1) % 2^32

theorem pair_bound (A : Crew T κ c i) (d l : Nat) : A.pair d l < 2^32 := by
  cases d <;> exact Nat.mod_lt _ (by decide)

theorem initial (A : Crew T κ c i) : A.pair 0 0 = 0 ∧
    A.pair 0 1 = k S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i) := by
  have hk : k S.launches[(A.thread 0).1].ℓ (assigned (A.thread 0) i) =
      k S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i) := by
    unfold assigned
    rw [A.cta 0 (by decide)]
    exact congrArg (fun κ : Fin S.launches.length =>
      k S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i)) (A.launch 0 (by decide))
  have live := (A.body 0).live
  have value := ((T (A.thread 0)).value live (by rw [hk]; exact A.limit 0 (by decide))).1
  obtain ⟨_,call⟩ := H.call (A.thread 0).1
  have bound := (call.limits _ ((T (A.thread 0)).seq.valid_at live)).2
  refine ⟨rfl,?_⟩
  change ((T (A.thread 0)).seq.atRow i).value % 2^32 = _
  rw [value,Nat.mod_eq_of_lt (bound.trans_lt (call.width.2.2.trans_lt (by decide))),hk]

theorem leader (A : Crew T κ c i) (d : Nat) (hl : l < 2) :
    ∃ z : Record, ((A.body 0).segment d 24)[1]? = some (578,z) ∧
      (z.own[0]?).bind (·[l]?) =
        some (.acc ⟨Lane.sharedWord (A.thread 0) (2048+4*l),.write .weak (A.pair (d+1) l)⟩) := by
  refine ⟨_, ((A.cells d 0).leader_get i ((T (A.thread 0)).seq.atRow i).phase d
    (A.lane 0 (by decide))).2, ?_⟩
  interval_cases l <;> rfl

theorem Ready.opening (ready : A.Ready d 1) (hj : j < 1024) (hl : l < 2) :
    ∃ E, Nonempty ((A.body j).At d 0 374 E
      (.acc ⟨Lane.sharedWord (A.thread j) (2048+4*l),
        .read .weak .ret ((A.cells d j).pair.1.own l)⟩)) := by
  have hit : ((A.body j).segment d 0)[0]? =
      some (374,Action.reads (Election.pair (A.thread j) 2048) (A.cells d j).pair.1) := rfl
  refine ready j hj 0 (by decide) hit (k := 0) (l := l) ?_
  interval_cases l <;> rfl

theorem Ready.incoming (ready : A.Ready d 1) (hl : l < 2) :
    ∃ E, A.Point 0 (previous d) E
      (.acc ⟨Lane.sharedWord (A.thread 0) (2048+4*l),.write .weak (A.pair d l)⟩) := by
  obtain ⟨_,⟨open₀⟩⟩ := ready.opening (j := 0) (by decide) (l := 0) (by decide)
  cases d with
  | zero =>
    let r := A.body 0
    have first := r.initial_get (A.lane 0 (by decide))
    have own : ((Action.writes .weak (Election.pair (A.thread 0) 2048)
          [0,((T (A.thread 0)).seq.atRow i).value]).own[0]?).bind (·[l]?) =
        some (.acc ⟨Lane.sharedWord (A.thread 0) (2048+4*l),.write .weak (A.pair 0 l)⟩) := by
      interval_cases l <;> rfl
    have lt : r.setupIndex 1 < r.index 0 0 open₀.j := by
      have := (List.getElem?_eq_some_iff.mp first).1
      unfold Row.setupIndex Row.index Row.offset
      omega
    obtain ⟨E,he,_⟩ := (T (A.thread 0)).prior open₀.seen open₀.event
      (.inl lt) (r.setup_get first) own
    exact ⟨E,.setup ⟨1,0,l,_,first,own,lt.trans open₀.seen,he⟩⟩
  | succ d =>
    obtain ⟨_,hit,own⟩ := A.leader d hl
    obtain ⟨E,⟨w⟩,_⟩ := open₀.prior (by have := open₀.hd; omega) (by decide) hit own
      (Row.next (by decide) hit)
    exact ⟨E,.digit w⟩

theorem opening (clean : ¬H.X.Failed) (between : A.Between)
    (ready : A.Ready d 1) (hj : j < 1024) (hl : l < 2) :
    Transfer H.X (A.pair d l) (loaded (A.cells d j).pair l) := by
  obtain ⟨E,store⟩ := ready.incoming hl
  obtain ⟨R,⟨load⟩⟩ := ready.opening hj hl
  exact (adjacent clean between store (.digit load) hj (by omega)
    (A.pair_bound d l) (Val.loads ..)).1

end Crew
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Crew.opening
