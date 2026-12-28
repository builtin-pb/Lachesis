import Kernels.FA4Backward.Main.ComputeValueIndex

/-! # Projecting the elected warp's log onto one accumulator

The projection only examines an action's allowed records. In
particular a commit, a wait, a fence and a fresh election never
mark a position. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Chunks Main.Bundle
open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {d pc a b i q : Nat} {p : Product t}

noncomputable def mark (t : S.Thread) (d : Nat) (a : Act) : Bool :=
  decide (∃ m r, shape t a m r ∧
    ∃ sz b st, st ∈ r.own ∧ Ev.issue (.mma d sz b) ∈ st)

theorem mark_mma : mark t d (.mma p) = decide (d = p.x.d) := by
  rw [mark,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,⟨⟨_,_,rfl⟩,_⟩,_,_,st,hs,he⟩
    obtain rfl := List.mem_singleton.mp hs
    simp [Mma.issue] at he
    exact he.1
  rintro rfl
  let u : Told := ⟨fun _ => .leftover,fun _ _ => .leftover,fun _ => none⟩
  let v : Pick := ⟨fun _ => 0,fun _ _ _ => none⟩
  refine ⟨0,p.record u v,⟨⟨u,v,rfl⟩,?_⟩,_,_,_,List.mem_singleton_self _,List.mem_cons_self⟩
  intro l o ins m
  obtain ⟨st,hs,he⟩ := m.mem
  obtain rfl := List.mem_singleton.mp hs
  simp at he

theorem mark_elect : mark t d (Main.elect t pc) = false := by
  simp only [mark,decide_eq_false_iff_not]
  rintro ⟨m,_,⟨⟨u,rfl⟩,_⟩,sz,b,st,hs,he⟩
  unfold sync at hs
  dsimp only at hs
  split at hs <;> simp [syncEvs,meetEv] at hs <;>
    rcases hs with rfl|rfl <;> simp at he

theorem mark_wait : mark t d (waitAt t a q) = false := by
  simp only [mark,decide_eq_false_iff_not]
  rintro ⟨m,_,⟨⟨u,rfl⟩,_⟩,sz,b,st,hs,he⟩
  simp [pollRecord] at hs
  rcases hs with rfl|rfl <;> simp at he

theorem mark_report : mark t d (.commitBoth t a) = false := by
  simp only [mark,decide_eq_false_iff_not]
  rintro ⟨m,_,⟨⟨u,rfl⟩,_⟩,sz,b,st,hs,he⟩
  obtain rfl := List.mem_singleton.mp hs
  simp at he

theorem mark_after : mark t d after = false := by
  simp [mark,after,fixed,shape]

theorem mark_score (he : lane t = leader D t) :
    (score D t pc a b q).map (mark t d) = false :: List.replicate 8 (decide (d=q)) := by
  simp only [score,eight,picked,gate,ite_eq_left he,List.map_cons,mark_elect,List.map_map,
    Function.comp_def,mark_mma]
  rfl

theorem mark_kv (he : lane t = leader D t) :
    (kv D t pc a b q).map (mark t d) = false :: List.replicate 8 (decide (d=a+128)) := by
  simp only [kv,eight,picked,gate,ite_eq_left he,List.map_cons,mark_elect,List.map_map,
    Function.comp_def,mark_mma]
  rfl

theorem mark_dq (he : lane t = leader D t) :
    (Chunks.dq D t pc q).map (mark t d) =
      (List.replicate 8 [false,decide (d=64)]).flatten := by
  simp only [Chunks.dq,List.map_flatMap,dqIssue,picked,gate,ite_eq_left he,List.map_cons,
    List.map_nil,mark_elect,mark_mma]
  rfl

theorem mark_commit (he : lane t = leader D t) :
    (report D t pc a).map (mark t d) = [false,false] := by
  simp only [report,picked,gate,ite_eq_left he,List.map_cons,List.map_nil,
    mark_elect,mark_report]

theorem mark_broadcast : mark t d (.broadcast pc a) = false := by
  simp only [mark,decide_eq_false_iff_not]
  rintro ⟨m,_,⟨u,rfl⟩,sz,b,st,hs,he⟩
  unfold shuffleRecord at hs
  dsimp only at hs
  split at hs
  · split at hs <;> simp [StepOut.fail,syncEvs,meetEv] at hs <;>
      rcases hs with (rfl|rfl|rfl) <;> simp at he
  simp [StepOut.fail] at hs
  rcases hs with rfl|rfl <;> simp [meetEv] at he

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.mark_dq
#print axioms Lachesis.Backward.Main.Issuer.mark_score
