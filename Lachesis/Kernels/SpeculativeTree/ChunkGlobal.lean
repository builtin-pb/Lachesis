import Kernels.SpeculativeTree.ChunkGathered
import Kernels.SpeculativeTree.ChunkInitial
import Kernels.SpeculativeTree.WalkRun

/-! # The exact stores of a chunk leader -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E}
  {x : Batch} {d : Trace} {i j k s : Nat} {r : Record}

def outIndex (x : Batch) (t : S.Thread) (s : Nat) :=
  if s = 1 then x.size*x.chunks+t.2.1.val else t.2.1.val

def outValue (x : Batch) (t : S.Thread) (s : Nat) :=
  if s < 2 then chunkSum (weights x (batch x t)) (chunk x t)
  else chunkMax (weights x (batch x t)) (chunk x t)

private theorem out_eq (h : Correct d x (batch x t) (chunk x t)) (hs : s < 3) :
    d.result s = outValue x t s := by
  interval_cases s
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem input (h : (i,r) ∈ vectorEvents x t) : Raw.Local t r := by
  simp only [vectorEvents] at h
  split at h
  · rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
        simp [Raw.Local,metaRead,fourRead,readVec,Op.writes]
    split at h
    · cases h
    cases List.mem_singleton.mp h
    simp [Raw.Local,fourRead,readVec,Op.writes]
  · cases h

private theorem nonlocal_output (h : (i,r) ∈ d.events x t) (no : ¬Raw.Local t r) :
    t.2.2.val = 0 ∧ ∃ s < 3, i = outputAt x t s ∧ r = output (S:=S) x t s (d.result s) := by
  rcases Trace.mem_events.mp h with h|⟨_,rfl⟩|h|⟨_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩|h|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (no (Raw.head_clear (.inr (List.mem_append_left _ h))).1).elim
  · exact (no (by simp [Raw.Local])).elim
  · exact (no (input h)).elim
  · exfalso
    apply no
    unfold Trace.meetRecord
    split <;> simp [Raw.Local,Dispatch.barrier,Dispatch.ballot,Dispatch.rendezvous,barEvs,
      History.meet,History.bar,Op.writes,Raw.internal,Vars.spaceOf]
  · exfalso
    apply no
    simp [Raw.Local,stored,writeVec,Raw.internal,smem,AllReduce.sharedBytes,Vars.spaceOf]
  · exfalso
    apply no
    intro a ha hw
    simp only [fetched,readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
    obtain ⟨⟨_,_⟩,_,h⟩ := ha
    cases h; cases hw
  · exact h
  · exact (no (by simp [Raw.Local])).elim
  · exact (no (by simp [Raw.Local])).elim

theorem seen_global (ok : Through H t.1.val) (ht : t.1.val%3 = 1)
    {q k ls op} (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩))
    (hw : op.writes) (hg : ∃ l ∈ H.X.fp e, H.X.space l = .global) :
    let x := calls (t.1.val/3)
    t.2.2.val = 0 ∧ ∃ s < 3, H.Stored e t (outputAt x t s)
      (if s < 2 then .sums else .valid) (outIndex x t s) (outValue x t s) ∧
      ∃ y, (H.runs t)[outputAt x t s]? = some ⟨[[y]],[]⟩ := by
  obtain ⟨i,_,rfl,_⟩ := H.own he
  obtain ⟨l,hl,space⟩ := hg
  rw [fp_own he] at hl
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  have non : ¬Raw.internal t b := by
    rintro ⟨a,rfl,h⟩
    rw [H.graph.space] at space
    exact h ((Launches.space_byte t.1 a).symm.trans space)
  let Q := view H t ht
  have cut := ok rfl Q he (.inr (.inr ⟨_,rfl,.inr ⟨hw,_,hb,non⟩⟩))
  obtain ⟨r,j,hr,hj⟩ := Q.event he cut
  obtain ⟨st,hs,hit⟩ := Option.bind_eq_some_iff.mp hj
  have bad : ¬Raw.Local t r := fun h => non (h ⟨ls,op⟩
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hit⟩) hw b hb)
  obtain ⟨hz,s,lt,rfl,rfl⟩ := nonlocal_output hr bad
  cases k <;> cases j <;> simp [output,wordWrite] at hj
  obtain ⟨rfl,rfl⟩ := hj
  have h := output_correct ok ht hz lt he cut (by simp [tcgen05,he])
  have eq := out_eq h lt
  refine ⟨hz,s,lt,?_,?_⟩
  · rw [← eq]
    simpa [History.Stored,outIndex] using he
  · rw [Q.lane.agree _ cut,(Q.walk.path.record hr).2.2]
    exact ⟨_,rfl⟩

private theorem exit_at (h : (i,(⟨[[.exit]],[]⟩ : Record)) ∈ d.events x t) :
    i = at290 x t + 1 := by
  rcases Trace.mem_events.mp h with h|⟨_,e⟩|h|⟨_,_,_,e⟩|⟨_,_,_,_,e⟩|⟨_,_,_,_,_,_,e⟩|
    ⟨_,_,_,_,e⟩|⟨_,e⟩|⟨h,_⟩
  · simp [History.entryEvents,startWait,argEvents,argumentRead] at h
  · cases e
  · simp only [vectorEvents] at h
    split_ifs at h <;> simp [metaRead,fourRead,readVec,List.range_succ] at h
  · unfold Trace.meetRecord at e
    split at e <;> cases e
  · cases e
  · simp [fetched,readVec] at e
    have m := List.mem_singleton.mpr (show (Ev.exit : Ev Location) = .exit from rfl)
    rw [e] at m
    obtain ⟨_,_,e⟩ := List.mem_map.mp m; cases e
  · cases e
  · cases e
  · exact h

theorem issued_global (ok : Through H t.1.val) (ht : t.1.val%3 = 1) (hz : t.2.2.val = 0)
    {q k} (he : H.X.ev e = .own t q k .exit) (s : Nat) (hs : s < 3) :
    let x := calls (t.1.val/3)
    ∃ w, H.Stored w t (outputAt x t s) (if s < 2 then .sums else .valid)
      (outIndex x t s) (outValue x t s) := by
  intro x
  let Q := view H t ht
  obtain ⟨i,rfl,hi,_,rfl,_⟩ := H.exit_pos he
  have cut := ok rfl Q he (.inr (.inl rfl))
  have eq := Option.some.inj ((Q.lane.agree _ cut).symm.trans hi)
  have at_ : i = at290 x t + 1 := by
    rcases (Q.walk.path.at_step (Nat.zero_le _) (cut.trans_le (Meet.upper Q.walk))).2 with h|h
    · rw [eq] at h; cases h
    rw [eq] at h
    exact exit_at h
  have lt : outputAt x t s < i := by
    rw [at_,at290,ite_eq_left hz]
    interval_cases s <;> simp [outputAt]
  have seen := Q.walk.path.record (Trace.mem_events.mpr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hz,s,hs,rfl,rfl⟩))))))))
  have ho : ownAt H.runs t (outputAt x t s) 0 0 = some
    (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t (if s < 2 then .sums else .valid)
      ((if s < 2 then Tensor.sums else .valid).width*outIndex x t s)
      (if s < 2 then Tensor.sums else .valid).width,.write .weak (Q.d.result s)⟩)
    := by rw [ownAt,Q.lane.agree _ (lt.trans cut),seen.2.2]; rfl
  obtain ⟨w,hw⟩ := H.earlier he (.inl lt) ho
  refine ⟨w,?_⟩
  have good := output_correct ok ht hz hs hw (lt.trans cut) (by simp [tcgen05,hw])
  rw [← out_eq good hs]
  exact hw

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.seen_global
#print axioms Lachesis.SpeculativeTree.Chunk.issued_global
