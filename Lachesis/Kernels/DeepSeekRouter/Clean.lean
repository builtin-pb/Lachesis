import Kernels.DeepSeekRouter.Entrance
import Kernels.DeepSeekRouter.Cluster.MapWrites

/-! # No failure record on a cluster walk with exact inputs

Only two cases need values. The selected shuffle source offered an
operand, and the token store has an in-bounds destination. -/

namespace Lachesis.Router.Cluster.Trace
open Front

variable {g : Gate} {S : Launches} {A B : Launched}
    {t : S.Thread} {V : Values A.ℓ} {weight : Nat → Nat}
    {i : Nat} {r : Record}
    (R : Trace t V weight)

theorem has_exit : ∃ i, (i,⟨[[.exit]],[]⟩) ∈ R.events := by
  refine ⟨finishAt t A.ℓ R.d R.j+6,?_⟩
  simp [events,Suffix.events,done]

theorem clean_sheet (h : (i,r) ∈ R.s.events t A.ℓ R.d) : r.fails = false := by
  simp only [Sheet.events,List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · simp only [published,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  · obtain ⟨_,_,_,_,rfl⟩ := mem_peers.mp h
    rfl
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rfl
  · obtain ⟨n,hn,eq⟩ := List.mem_map.mp h
    obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    obtain ⟨o,ho,_⟩ := R.exactScan.shot n (List.mem_range.mp hn)
    simp only [Shot.record,exchange,ho,Option.isSome_some,ite_true]
    rfl
  · unfold publishedTotal at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rfl
    cases h
  simp only [vectorEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

theorem clean_tiles (h : (i,r) ∈ emit t A.ℓ (upTo A.ℓ V.expert (tid t))
    (count A.ℓ V.expert (tid t)) R.zs) : r.fails = false := by
  obtain ⟨⟨j,w⟩,hw,eq⟩ := List.mem_map.mp h
  obtain ⟨_,rfl⟩ := Prod.mk.inj eq
  have valid := R.tile.valid _ hw
  cases w with
  | batch | limit => rfl
  | padding _ _ n =>
    rcases valid.2.1 with rfl|rfl <;> rfl

theorem clean_tail (H : History g S A B) (ht : t.1.val = 1)
    (h : (i,r) ∈ R.z.events t A.ℓ R.d R.s R.j) : r.fails = false := by
  simp only [Suffix.events,List.mem_append] at h
  rcases h with (((h|h)|h)|h)|h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rfl
  · unfold counters at h
    split_ifs at h <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at h
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
    · obtain ⟨_,rfl⟩ := h
      rfl
  · simp only [readyOffsets,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  · unfold routed at h
    split at h
    case isFalse => cases h
    rename_i active
    by_cases valid : R.d.high.bits < 256
    · simp only [maps,offsetRead,ite_eq_left valid,R.token H ht active valid,List.mem_append,
        List.mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
    simp only [maps,offsetRead,ite_eq_right valid,List.nil_append,List.append_nil,
      List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨_,rfl⟩ := h
    rfl
  simp only [done,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

theorem clean (H : History g S A B) (ht : t.1.val = 1)
    (h : (i,r) ∈ R.events) : r.fails = false := by
  simp only [events,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact clean_head h
  · exact R.clean_sheet h
  · exact R.clean_tiles h
  exact R.clean_tail H ht h

end Lachesis.Router.Cluster.Trace
