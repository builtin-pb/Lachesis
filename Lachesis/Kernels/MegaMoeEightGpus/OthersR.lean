import Kernels.MegaMoeEightGpus.OwnRing
import Kernels.MegaMoeEightGpus.HaltP

/-! # Who halts at a barrier whose phases differ

As `Ring/Last` and `Halts.parity`, for `Rota`. -/

namespace Lachesis.Exec.Ring.Rota

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Rota W E} {w : W} {s z : E} {m : Nat} {S : Finset Nat}

/-- The state of a word at its last write. -/
structure Last (P : Rota W E) (G : Exec I E) (w : W) (z s : E) (m : Nat) (S : Finset Nat) : Prop extends History P G w s m S where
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

/-- Each seat of the phase has an arrival. -/
def Filled (P : Rota W E) (w : W) (j : Nat) : Prop :=
  ∀ p, p < (P.mode w j).slots → ∃ a, P.arr w j p a

theorem Last.complete_iff (hl : P.Last G w z s m S) (H : P.Rules G) (hw : P.Word G w z)
    (j : Nat) : P.Filled w j ↔ j < m := by
  constructor
  · intro hf
    refine Seats.over (H.valid w) hl.seats fun p hp => ?_
    obtain ⟨a,ha⟩ := hf p hp
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    obtain ⟨l,hz⟩ := hw.byte
    exact hl.members ha (hl.maximal a (H.write ha') ⟨l,(hw.arr a ha' l).mpr hz,hz⟩)
  · intro hj p hp
    obtain ⟨a,ha,_⟩ := hl.complete hp (j := j) (.inl hj)
    exact ⟨a,ha⟩

end Lachesis.Exec.Ring.Rota

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
variable {I : Type} {T : Rota I W.E} {w : I} {z : W.E} {m : Nat}

theorem last_turn {s : W.E} {S : Finset Nat} (hw : T.Word W.H w z) (hl : T.Last W.H w z s m S) {w' : W.E} {l : Loc} (hz : W.H.In z l) (h : W.LastW w' l) : w' = s := by
  rcases hl.maximal w' h.1 ⟨l, h.2.1, hz⟩ with h1 | h1
  · exact h1
  · exact absurd h1 (h.2.2 s hl.writes ((hl.same l).2 hz))

/-- **Who halts at a ring's word** lacks an arrival of the lap before the one that it would not wait for, or that lap too is full. -/
theorem Halts.turn (S : W.Stopped) (H : T.Rules W.H) (hw : T.Word W.H w z) (hn : (T.mode w 0).named = false) {fp : List Loc} {sm : Strength Rd} {v : Val} (h : W.Halts t i j ⟨fp, .read sm (.wait (.parity (m % 2 == 0))) v⟩) (hf : ∀ l, l ∈ fp.map k.byte ↔ W.H.In z l) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨done, missing⟩ := hcon
  obtain ⟨s, n, S', hl⟩ := hw.last H W.ha
  obtain ⟨l, hz⟩ := hw.byte
  have hle := Nat.le_of_not_lt (mt (hl.complete_iff H hw m).mpr missing)
  have hge : m ≤ n := by
    cases m with
    | zero => omega
    | succ j => exact (hl.complete_iff H hw j).mp (done j rfl)
  have he : n = m := by omega
  have h1 := h.obj S (v0 := (T.mode w n).state n S') (Mode.state_obj _ _ _) ((hf l).2 hz) fun w' l' h2 h3 => by
    rw [last_turn hw hl ((hf l').1 h2) h3]; exact hl.value
  subst he
  have hn := (H.kind w n).trans hn
  cases hm : T.mode w n <;> simp only [hm, Mode.named, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at hn
  rw [hm] at h1
  simp only [Op.withVal, Op.answers, Mode.state, Cond.eval] at h1
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] at h1 <;> omega
end World
end Lachesis.MegaMoeEightGpus
