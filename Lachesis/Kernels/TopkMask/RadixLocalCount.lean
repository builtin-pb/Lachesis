import Kernels.TopkMask.RadixLocalBound
import Kernels.TopkMask.RadixCarry
import Kernels.TopkMask.RadixLoad

/-! # Counting matching keys in one block

The scalar cursor is both the index in the block's slice and an
inverse for the pair of lane and visit numbers. On a complete run
each matching visit's increment has an event at exactly that action
position, even when several visits use the same instruction. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u k n p m : Nat} {A : Crew T κ c i}
  {x : Nat → Nat}

theorem scalar_span (A : Crew T κ c i) (hj : j < 1024) :
    Lane.countVisits (A.thread j) = visits 1 (span S.launches[κ].ℓ (c%3)) j := by
  unfold Lane.countVisits
  rw [A.cta _ hj,A.lane _ hj]
  exact congrArg (fun κ : Fin S.launches.length =>
    visits 1 (span S.launches[κ].ℓ (c%3)) j) (A.launch _ hj)

theorem increment (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (hd : d < 4) (hj : j < 1024) (hk : k < Lane.countVisits (A.thread j))
    (test : Local.test d (A.cells d j).pivot (loaded ((A.cells d j).keys k).read 0) = 0)
    (bin : Local.digit d (loaded ((A.cells d j).keys k).read 0) = u) :
    ∃ E ∈ A.adds d u, A.Visit d u E j k := by
  let data := A.cells d j
  let t := A.thread j
  let r := A.body j
  let pc := VectorPass.tag 405 420 429 (Lane.countVisits t) k
  let pos := Local.readAt t d data.pivot data.keys k + 1
  let z := Action.add (Lane.sharedWord t (4*u)) 1 (data.keys k).old true
  let e := Ev.acc ⟨Lane.sharedWord t (4*u),Access.unitOp (data.keys k).old⟩
  have hit : (r.segment d 1)[pos]? = some (pc,z) := by
    have h := Local.increment_get (keys := (A.cells d j).keys) hk test
    rw [bin] at h
    exact h
  have own : (z.own[0]?).bind (·[0]?) = some e := rfl
  have get := r.get hd (by decide) hit
  have seen : r.index d 1 pos < (T t).path.count := by
    rw [whole]
    exact (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨E,he⟩ := exec.own_event ((T t).ownAt_of seen get own)
  let a : r.At d 1 pc E e := ⟨hd,by decide,pos,0,0,z,hit,own,seen,he⟩
  exact ⟨E,mem_adds.mpr ⟨j,hj,pc,_,⟨a⟩⟩,hj,hk,test,bin,pc,_,a,rfl⟩

theorem local_count (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (between : A.Between) (hd : d < 4) (hu : u < 256)
    (pref : Prefix (vocab S.launches[κ].ℓ) x n d p m) (start : A.pair d 0 = p)
    (source : ∀ j < 1024, ∀ k < Lane.countVisits (A.thread j),
      loaded ((A.cells d j).keys k).read 0 =
        key (x (c%3 * chunk S.launches[κ].ℓ + cursor 1 j k))) :
    loaded (A.cells d u).exchange.bin 0 = blockCount S.launches[κ].ℓ x d p u (c%3) := by
  obtain ⟨_,call⟩ := H.call κ
  have hc := Nat.mod_lt c (by decide : 0 < 3)
  have lower := (call.span_bounds hc).1
  have ready := A.ready exec whole hd
  obtain ⟨R,phase,read⟩ := local_phase clean between (ready.mono (by decide)) hu
  obtain ⟨lane,ordinal,v⟩ := A.occurrences d u
  have pivot (j : Nat) (hj : j < 1024) : (A.cells d j).pivot = p :=
    ((opening clean between (ready.mono (by decide)) hj (l := 0) (by decide)).eq H.ok).trans start
  let index := fun E => cursor 1 (lane E) (ordinal E)
  have count : H.X.rv R = .num (blockCount S.launches[κ].ℓ x d p u (c%3)) := by
    refine phase.read_local H.ok call hc index ?_ ?_ ?_
    · intro E he
      have step := v E he
      refine ⟨(cursor_lt (.inl rfl) lower step.lane).mpr ?_,pref.visit.mp ?_⟩
      · rw [←A.scalar_span step.lane]
        exact step.index
      · unfold index
        rw [←source _ step.lane _ step.index,←pivot _ step.lane]
        exact ⟨step.active,step.slot⟩
    · intro E he F hf eq
      obtain ⟨l,k,_⟩ := cursor_inj (.inl rfl) (v E he).lane (v F hf).lane
        (show 0 < 1 by decide) (show 0 < 1 by decide) eq
      exact (v E he).unique (by rw [l,k]; exact v F hf)
    · intro col hcol hit
      obtain ⟨j,hk,hb,eq⟩ := cursor_cover (.inl rfl) lower hcol
      rw [show col % 1 = 0 by omega,Nat.add_zero] at eq
      rw [←A.scalar_span j] at hk
      have tests := pref.visit.mpr hit
      rw [←eq,←source _ j _ hk,←pivot _ j] at tests
      obtain ⟨E,he,step⟩ := increment exec whole hd j hk tests.1 tests.2
      obtain ⟨l,k⟩ := (v E he).indices step
      exact ⟨E,he,by unfold index; rw [l,k,eq]⟩
  rw [read] at count
  unfold loaded
  rw [count]
  exact Nat.mod_eq_of_lt ((blockCount_le call hc).trans_lt (by decide))

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.local_count
