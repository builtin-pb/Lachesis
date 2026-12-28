import Kernels.DeepSeekRouter.Cluster.MapWrites

/-! # Inverting an arbitrary store in a trace

For a record in the issued prefix, the proof needs just membership
in the continued trace. All three shared regions are distinguished. -/

namespace Lachesis.Router.Cluster.Trace
open Front

variable {g : Gate} {S : Launches} {A B : Launched}
    {t : S.Thread} {V : Values A.ℓ} {weight : Nat → Nat}
    {i stage l val : Nat} {sem : Strength Wr} {ls : List Location} {r : Record}
    (R : Trace t V weight)

def Local (R : Trace t V weight) (i l : Nat) (ls : List Location) (x : Nat) : Prop :=
  l = 0 ∧
    ((i = 42 ∧ ls = Region.hist.word (rank t) (tid t) ∧ x = 0) ∨
     (lastLane t ∧ i = totalAt t A.ℓ R.d + 7 ∧ ls = Region.scan.word (rank t) (warp t) ∧
       x = R.s.scanned A.ℓ % 2^32) ∨
     (i = R.j+8 ∧ ls = Region.offsets.word (rank t) (tid t) ∧ x = R.s.offset t A.ℓ % 2^32))

private theorem no_done {j m : Nat} {u : Told} {first : Bool}
    (h : (i,r) ∈ done t j m u first) : NoStore r := by
  simp only [done,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact no_barrier _ _ _ _
  all_goals simp [NoStore]

theorem classify (H : History g S A B) (ht : t.1.val = 1)
    (h : (i,r) ∈ R.events)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ sem = .weak ∧ (R.Store (g := g) i l ls val ∨ R.Local i l ls val) := by
  simp only [events,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · obtain ⟨a,b,c,local_ | ⟨act,hi,e,hv⟩⟩ := head_write h hit
    · exact ⟨a,c,.inr ⟨b,.inl local_⟩⟩
    rw [(R.active act).2] at hv
    subst l i val
    exact ⟨a,c,.inl ⟨_,_,.weightStore act,e⟩⟩
  · obtain ⟨a,b,c,scan⟩ := sheet_write h hit
    exact ⟨a,c,.inr ⟨b,.inr (.inl scan)⟩⟩
  · obtain ⟨a,c,store⟩ := tile_write (R := R) H ht h hit
    exact ⟨a,c,.inl store⟩
  · simp only [Suffix.events,List.mem_append] at h
    rcases h with (((h|h)|h)|h)|h
    · obtain ⟨hi,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      unfold saveOffset at hit
      obtain ⟨a,b,c,e,f⟩ := one_written hit
      exact ⟨a,c,.inr ⟨b,.inr (.inr ⟨hi,e,f⟩)⟩⟩
    · obtain ⟨a,c,store⟩ := R.counter_write H h hit
      exact ⟨a,c,.inl store⟩
    · simp only [readyOffsets,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact ((no_barrier _ _ _ _).contra hit).elim
      · exact ((no_wait _ _ _ _ _).contra hit).elim
    · obtain ⟨a,c,store⟩ := R.map_write H ht h hit
      exact ⟨a,c,.inl store⟩
    · exact ((no_done h).contra hit).elim

end Lachesis.Router.Cluster.Trace

#print axioms Lachesis.Router.Cluster.Trace.classify
