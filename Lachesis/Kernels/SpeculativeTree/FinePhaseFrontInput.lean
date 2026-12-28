import Kernels.SpeculativeTree.FinePhaseNeed

/-! # Inputs used after the chunk is selected -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open Chunk (tokens base fourRead arrayIndex)
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {x : Batch} {y c i j k : Nat} {r : Record}
  {a : Access Location Empty .thread} {test : Record → Prop}

theorem openingInput (ok : SelectedWord (S:=S) x t test) (hk : 0 < k) :
    Section x t y 2 k test (opening x t 0) := by
  intro i r hr a ha _
  cases List.mem_singleton.mp hr
  exact Input.single ha hk ((ok _).mpr rfl) (.shared .selected)

theorem vectorInput {v : Tensor} (ok : VectorReads (S:=S) x t c test)
    (active : base c t.2.2.val < x.vocab) (last : base c t.2.2.val+3 < x.vocab)
    (hv : v = .target ∨ v = .draft) (lt : i < k)
    (ha : Ev.acc a ∈ (fourRead (S:=S) x t v (arrayIndex x t.2.1.val c t.2.2.val)
      (tokens x t.2.1.val c t.2.2.val v)).own.flatten) :
    Input x t y 2 test (fourRead (S:=S) x t v (arrayIndex x t.2.1.val c t.2.2.val)
      (tokens x t.2.1.val c t.2.2.val v)) a (i < k) := by
  refine ⟨lt,(ok active v hv _).mpr (fun _ _ => rfl),?_⟩
  simp only [fourRead,readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := ha
  cases eq
  have h := List.mk_mem_zipIdx_iff_getElem?.mp hj
  rw [List.getElem?_map] at h
  obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  simp only [List.length_range] at lt
  simp only [List.getElem_range,arrayIndex,Nat.add_assoc]
  exact ⟨_,rfl,.token (z:=base c t.2.2.val+j) (by omega) hv⟩

theorem reductionQuiet {d : Reduction} (hr : (i,r) ∈ d.events x t c j)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) : False := by
  rcases List.mem_append.mp hr with left|last
  · rcases List.mem_append.mp left with first|pub
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp first
      cases eq; exact need.ballot ha
    exact need.publish pub ha
  cases List.mem_singleton.mp last
  exact need.barrier ha

theorem frontInput (H : History S programs n calls) (ht : t.1.val%3 = 2)
    (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c) (d : Reduction) :
    let x := calls (t.1.val/3)
    Section x t y 2 (frontSteps x t c) (frontAllow (S:=S) x t c y) (frontEvents x t c y 0 d) := by
  intro x i r hr a ha need
  have h := CoarseStage.crossing_lt hc
  let ok := frontOK H (y:=y) ht h
  simp only [frontEvents,List.mem_append,zero_add] at hr
  rcases hr with ((op|vec)|scalars)|quiet
  · exact openingInput ok.selected (by unfold frontSteps; omega) op ha need
  · simp only [vectorEvents] at vec
    split at vec
    next active =>
      have ⟨_,hu⟩ := (H.thread_lt t).2.2 ht
      have last : base c t.2.2.val+3 < x.vocab := ((H.inputs t.1).vector_lt h hu).2 active
      have upper : 32 < frontSteps x t c := by unfold frontSteps; omega
      rcases List.mem_append.mp vec with l|d
      · rcases List.mem_append.mp l with args|target
        · exact Input.args args ha H ht (by decide) (by intros; omega) ok.params
        cases List.mem_singleton.mp target
        exact vectorInput ok.vector active last (.inl rfl) (by omega) ha
      split at d
      · cases d
      rcases List.mem_append.mp d with args|draft
      · exact Input.args args ha H ht (by decide) (by intros; omega) ok.params
      cases List.mem_singleton.mp draft
      exact vectorInput ok.vector active last (.inr rfl) (by omega) ha
    cases vec
  · simp only [scalarEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at scalars
    rcases scalars with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Input.single ha (by unfold frontSteps; omega) ((ok.scalar.prefixWord _).mpr rfl)
        (.shared (.aggregate hc))
    · exact Input.single ha (by unfold frontSteps; omega) ((ok.scalar.previous _).mpr rfl)
        (.shared (.previous hc))
    · exact Input.single ha (by unfold frontSteps; omega) ((ok.scalar.threshold _).mpr rfl)
        (.shared .scaled)
  exact (reductionQuiet quiet ha need).elim

end Lachesis.SpeculativeTree.Fine
