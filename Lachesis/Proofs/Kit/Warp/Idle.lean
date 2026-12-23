import Proofs.Kit.Round

/-! Recovering a stalled thread's current wait, including the case where
the missing event initially found is an asynchronous unit's work. -/

namespace Lachesis.Exec.HangAt

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {D : E → Prop}

theorem done_if_no_wait (hh : G.HangAt D) {t : I.Th}
    (h : ∀ b, G.WaitsAt D b → G.thOf b = some t → False) : ∀ e, G.thOf e = some t → D e := by
  have own {e r k x} (he : G.ev e = .own t r k x) : D e := by
    by_contra hn
    obtain ⟨b,hb,rfl | hp⟩ := hh.held e ⟨_,_,_,_,he⟩ hn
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

theorem no_answer {b : E} (hh : G.HangAt D) (hb : G.WaitsAt D b)
    (ha : ∀ H : Exec I {e // D e}, G.RestrictsTo D H → H.Admitted → G.AnswersLast H b) : False := by
  classical
  refine no_hang_least (fun q => if q = b then 0 else 1) ?_ hh
  intro H hp hH q hq hm
  obtain rfl : q = b := by simpa using hm b hb
  exact ha _ hp hH

end Lachesis.Exec.HangAt
