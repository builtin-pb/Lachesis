import Proofs.Kit.Round

/-! Recovering a stalled thread's current wait, including the case where
the missing event initially found is an asynchronous unit's work. -/

namespace Lachesis.Exec.HangAt

variable {I : Ids} {E : Type} {G : Exec I E} {D : E → Prop} {R : I.Clu → Prop}

/-- A thread that waits nowhere has done all its events, or another launch keeps it back. -/
theorem done_or_kept (hh : G.HangAt D R) {t : I.Th} (h : ∀ b, G.WaitsAt D b → G.thOf b = some t → False) :
    (∀ e, G.thOf e = some t → D e) ∨ ∃ e, G.IsThread e ∧ G.thOf e = some t ∧ ¬D e ∧ G.KeptBack D R e := by
  by_contra! hk
  obtain ⟨⟨e, he, hd⟩, hk⟩ := hk
  refine hd ?_
  clear hd
  revert e
  have own {e r k x} (he : G.ev e = .own t r k x) : D e := by
    by_contra hn
    obtain ⟨b,hb,rfl | hp⟩ := (hh.held_or e ⟨_,_,_,_,he⟩ hn).resolve_right (hk e ⟨_,_,_,_,he⟩ (by simp [thOf,he]) hn)
    · exact h _ hb (by simp [thOf,he])
    obtain ⟨_,_,_,_,_,_,_,he',he'',_⟩ := hp
    rw [he] at he''
    cases he''
    exact h _ hb (by simp [thOf,he'])
  intro e he
  cases h' : G.ev e with
  | init => simp [thOf,h'] at he
  | own u r k x =>
    simp only [thOf,h',Option.some.injEq] at he
    subst u
    exact own h'
  | unit i y =>
    cases hi : G.ev i <;> simp [thOf,h',hi] at he
    subst t
    exact hh.2.2.1 e i (own hi) (by simp [issueOf,h'])

theorem done_if_no_wait [I.One] (hh : G.HangAt D) {t : I.Th}
    (h : ∀ b, G.WaitsAt D b → G.thOf b = some t → False) : ∀ e, G.thOf e = some t → D e :=
  (hh.done_or_kept h).resolve_right fun ⟨e, _, _, _, hk⟩ => KeptBack.none e hk

theorem no_answer {b : E} (hh : G.HangAt D R) (hb : G.WaitsAt D b)
    (ha : ∀ H : Exec I {e // D e}, G.RestrictsTo D H → H.Admitted → G.AnswersLast H b)
    (hr : R (G.cluOf b) := by trivial) : False :=
  let ⟨H, hp, hH, hw⟩ := hh.2.2.2.2
  (ha H hp hH).not_blocked (hw b hb hr)

end Lachesis.Exec.HangAt
