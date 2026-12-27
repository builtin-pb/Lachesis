import Kernels.MoeDispatch.Launch.Start
import Kernels.MoeDispatch.Launch.Prereqs

/-! # Ordinary starts across any number of calls

The launch list names one previous call directly. To reach an older call,
pass through the start and exit of one prepare thread in the preceding call.
That step gives both execution precedence and a causal path that crosses
aliases. It uses no dependent wait as a hand-off for another grid's work.
-/

namespace Lachesis.Dispatch.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)
    {a b w : H.E} {u t : S.Thread}

/-- The earlier thread has exited. Its work reaches this start, which has
a direct predecessor even when there are several intervening calls. -/
private theorem chain (start : H.X.IsStart w) (hw : H.X.thOf w = some t)
    (lt : u.1.val < t.1.val) (rank : u.1.val%8 = t.1.val%8)
    (prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1) :
    (∃ q k e, H.X.ev e = .own u q k .exit) ∧
    (∃ y, H.X.AfterGrid y w) ∧ (∀ a, H.X.thOf a = some u → H.X.Come a w) := by
  induction n : t.1.val using Nat.strong_induction_on generalizing t w with
  | ind i ih =>
    by_cases near : t.1.val/48 ≤ u.1.val/48+1
    · have hp : u.1.val ∈ S.launches[t.1].prereqs :=
        (H.contract.prereqs _ _).mpr (by omega)
      have waits : H.X.WaitsFor w u := ⟨t,hw,.inl ⟨start,H.prereq hp⟩⟩
      obtain ⟨q,k,e,he⟩ := H.exited waits
      exact ⟨⟨q,k,e,he⟩, ⟨e,u,by simp [thOf,he],waits⟩,
        fun a ha => Come.of ⟨u,ha,waits⟩ start⟩
    let κ : Fin S.launches.length :=
      ⟨48 * (t.1.val/48-1) + t.1.val%8, by have := t.1.isLt; omega⟩
    have launchable := (H.admits κ).launchable
    let v : S.Thread := ⟨κ, ⟨0,launchable.1⟩, ⟨0,launchable.2.1⟩⟩
    have num : v.1.val = 48 * (t.1.val/48-1) + t.1.val%8 := rfl
    have hp : v.1.val ∈ S.launches[t.1].prereqs :=
      (H.contract.prereqs _ _).mpr (by omega)
    have waits : H.X.WaitsFor w v := ⟨t,hw,.inl ⟨start,H.prereq hp⟩⟩
    obtain ⟨q,k,e,he⟩ := H.exited waits
    have next : H.X.AfterGrid e w := ⟨v,by simp [thOf,he],waits⟩
    obtain ⟨g,hg,rfl|po⟩ := H.starts he (by omega)
    · rw [hg] at he; cases he
    obtain ⟨exit,⟨y,previous⟩,reach⟩ := ih v.1.val (by omega) (t := v) (w := g)
      ⟨_,_,_,hg⟩ (by simp [thOf,hg]) (by omega) (by omega) (.inl (by omega)) rfl
    exact ⟨exit,⟨e,next⟩,fun a ha =>
      (reach a ha).next previous po ⟨_,_,_,he⟩ next start⟩

theorem stream_exit (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) (rank : u.1.val%8 = t.1.val%8)
    (prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  obtain ⟨w,hw,_⟩ := H.after_start hb (by omega)
  exact (H.chain (t := t) ⟨_,_,_,hw⟩ (by simp [thOf,hw]) lt rank prev).1

theorem stream_before (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) (rank : u.1.val%8 = t.1.val%8)
    (prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1)
    (effect : H.X.Effect b) : H.X.Before a b := by
  obtain ⟨w,hw,later⟩ := H.after_start hb (by omega)
  obtain ⟨_,⟨y,hy⟩,reach⟩ := H.chain (t := t) ⟨_,_,_,hw⟩ (by simp [thOf,hw]) lt rank prev
  rcases later with rfl|h
  · exact (reach a ha).time
  · exact (reach a ha).before hy h (.inl effect)

theorem stream_come (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) (rank : u.1.val%8 = t.1.val%8)
    (prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1)
    (plain : H.X.Plain b) : ∃ w, H.X.Come a w ∧ Relation.ReflTransGen H.X.BaseEdge w b := by
  obtain ⟨w,hw,later⟩ := H.after_start hb (by omega)
  have come := (H.chain (t := t) ⟨_,_,_,hw⟩ (by simp [thOf,hw]) lt rank prev).2.2 a ha
  refine ⟨w,come,?_⟩
  rcases later with rfl|h
  · exact .refl
  · exact (h.path come.start.awaits.plain plain).to_reflTransGen

theorem stream_proxy (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) (rank : u.1.val%8 = t.1.val%8)
    (prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1)
    (plain : H.X.Plain b) (gb : H.X.proxy b = .generic) : H.X.ProxyPreserved a b := by
  obtain ⟨w,come,path⟩ := H.stream_come ha hb lt rank prev plain
  exact come.generic path (H.prior_ne ha hb lt) gb

theorem stream_cause (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) (rank : u.1.val%8 = t.1.val%8)
    (prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1)
    (plain : H.X.Plain b) (gb : H.X.proxy b = .generic) : H.X.Cause a b :=
  .inl (H.stream_proxy ha hb lt rank prev plain gb)

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.stream_cause
