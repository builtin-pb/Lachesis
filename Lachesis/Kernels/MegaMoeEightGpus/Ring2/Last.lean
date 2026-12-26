import Kernels.MegaMoeEightGpus.Ring2.Induction
import Proofs.Kit.Round

/-!
# The word in a stalled execution

Apply the same protocol to the admitted restriction of a stall. A phase
with all its seats present has completed. A phase with one missing seat
has not. These facts answer a pending parity wait. For a named barrier
only the first is required.
-/

namespace Lachesis.Exec.Ring2.Plan

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E}
  {w : W} {s z : E} {m : Nat} {S : Finset Nat}

structure Last (P : Plan W E) (G : Exec I E) (w : W) (z s : E) (m : Nat) (S : Finset Nat)
    : Prop extends History P G w s m S where
  writes : G.Writes s
  same : G.SameFp s z
  maximal : ∀ a, G.Writes a → G.Overlap a z → a = s ∨ G.co a s

theorem Word.last (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) :
    ∃ s m S, P.Last G w z s m S := by
  classical
  let A := insert z (H.finite.toFinset.filter (P.Arr w))
  have hz : z ∈ A := Finset.mem_insert_self ..
  have kind : ∀ a, a ∈ A ↔ a = z ∨ P.Arr w a := by
    intro a
    simp only [A, Finset.mem_insert, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact or_congr_right ⟨And.right,fun ha => ⟨(H.reading hw ha).ni,ha⟩⟩
  have spec : ∀ a ∈ A, G.Writes a ∧ G.SameFp a z := by
    intro a ha
    rcases (kind _).mp ha with rfl | ha
    · exact ⟨hw.writes,fun _ => Iff.rfl⟩
    · exact ⟨H.write ha,hw.arr _ ha⟩
  obtain ⟨s,hs,hmax⟩ := A.exists_max_image (fun x => (A.filter (G.co · x)).card) ⟨_,hz⟩
  obtain ⟨hsw,hsfp⟩ := spec _ hs
  obtain ⟨l,hl⟩ := hw.byte
  have hin : ∀ a ∈ A, G.In a l := fun a ha => ((spec _ ha).2 l).mpr hl
  have top : ∀ a ∈ A, a = s ∨ G.co a s := by
    intro a ha
    apply or_iff_not_imp_left.mpr
    intro hne
    apply (h.wf.co_total a s (spec _ ha).1 hsw ⟨l,hin a ha,hin s hs⟩ hne).resolve_right
    intro hsa
    have hsub : A.filter (G.co · s) ⊂ A.filter (G.co · a) := by
      refine ⟨fun b hb => ?_,fun hsub => ?_⟩
      · obtain ⟨hb,hbs⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hb,h.wf.co_trans b s a hbs hsa ⟨l,hin b hb,hin a ha⟩⟩
      · exact h.wf.co_irrefl s (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs,hsa⟩))).2
    exact (Finset.card_lt_card hsub).not_ge (hmax _ ha)
  have hhist : ∃ m S, P.History G w s m S := by
    rcases (kind _).mp hs with rfl | ⟨j,p,ha⟩
    · exact ⟨_,_,.initial H h hw⟩
    exact ((H.good h _).arr ha).history
  obtain ⟨m,S,hh⟩ := hhist
  refine ⟨s,m,S,hh,hsw,hsfp,fun a haw hov => ?_⟩
  rcases hw.cover a haw hov (EarlierGood.earlier (fun {x} _ _ => H.good h x) H h) with ⟨hi,_⟩ | ha
  · obtain ⟨l,hal,hzl⟩ := hov
    exact or_iff_not_imp_left.mpr fun hne => h.wf.co_init _ _ hi hsw
      ⟨l,hal,(hsfp l).mpr hzl⟩ hne
  exact top a ((kind _).mpr ha)

def Filled (P : Plan W E) (w : W) (j : Nat) : Prop :=
  ∀ p, p < (P.mode w j).slots → ∃ a, P.arr w j p a

theorem Last.complete_iff (hl : P.Last G w z s m S) (H : P.Rules G) (hw : P.Word G w z)
    (j : Nat) : P.Filled w j ↔ j < m := by
  constructor
  · intro hf
    apply hl.seats.full (H.valid w)
    intro p hp
    obtain ⟨a,ha⟩ := hf p hp
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    obtain ⟨l,hz⟩ := hw.byte
    exact hl.members ha (hl.maximal a (H.write ha') ⟨l,(hw.arr a ha' l).mpr hz,hz⟩)
  · intro hj p hp
    obtain ⟨a,ha,_⟩ := hl.complete hp (j := j) (.inl hj)
    exact ⟨a,ha⟩

section Restricted

variable {X : Exec I E} {D : E → Prop} {Y : Exec I {e // D e}}
  {T : Plan W {e // D e}} {b : E} {x z s : {e // D e}}

end Restricted

end Lachesis.Exec.Ring2.Plan
