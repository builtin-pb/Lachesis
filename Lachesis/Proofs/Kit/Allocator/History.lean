import Proofs.Kit.Facts

/-! # Reading the first and next updates of an object

The first access can cover many independent locations initially holding
the same object value. A successor may read a multi-byte word, provided
it has one causally last write of that exact footprint.
-/

namespace Lachesis.Exec.Admitted

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {r x : E} {v : Val}

/-- All writes except the initial ones and the read itself follow this read. -/
theorem read_initial (h : G.Admitted)
    (hr : G.Reads r) (hi : ¬G.IsInit r) (hn : ¬G.IsNc r) (hl : ∃ l, G.In r l)
    (hv : v.obj)
    (init : ∀ {y l}, G.IsInit y → G.In y l → G.In r l → G.wv y = v)
    (after : ∀ {y l}, G.Writes y → ¬G.IsInit y → G.In y l → G.In r l → y ≠ r → G.Cause r y) :
    G.rv r = v := by
  have src : ∀ {y l}, G.rf y l r → G.wv y = v := by
    intro y l hrf
    obtain ⟨hy,_,hy',hr'⟩ := h.wf.rf_wf y l r hrf
    by_cases hinit : G.IsInit y
    · exact init hinit hy' hr'
    exact absurd (after hy hinit hy' hr' (by rintro rfl; exact h.rf_self hrf hi)) (h.not_cause_rf hrf hn)
  obtain ⟨l,hl⟩ := hl
  obtain ⟨w,hw⟩ := h.wf.rf_total r l hr hl
  have ret := h.wf.rv_wf r hr
  obtain ⟨y,_,hy,he⟩ := ret.object_source (ret.obj_of hw (by rw [src hw]; exact hv))
  exact he.symm.trans (src hy)

/-- A causally last write determines the value returned at its footprint. -/
theorem read_last (h : G.Admitted)
    (hr : G.Reads r) (hi : ¬G.IsInit r) (hn : ¬G.IsNc r)
    (hx : G.Writes x) (hxi : ¬G.IsInit x) (hfp : G.fp x = G.fp r)
    (hfits : ((G.wv x).obj = true ∧ G.fp r ≠ []) ∨
      ∃ m k, G.wv x = .num m ∧ (∀ l ∈ G.fp r, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp r).length))
    (hne : x ≠ r) (hc : G.Cause x r)
    (others : ∀ {y l}, G.Writes y → ¬G.IsInit y → G.In y l → G.In r l → y ≠ r → y ≠ x →
      G.Cause y x ∨ G.Cause r y) : G.rv r = G.wv x := by
  refine h.rv_eq hr ?_ hfp hfits
  intro l hl
  obtain ⟨y,hy⟩ := h.wf.rf_total r l hr hl
  have hxl : G.In x l := by rw [In,hfp]; exact hl
  by_cases he : y = x
  · exact he ▸ hy
  obtain ⟨hw,_,hyl,_⟩ := h.wf.rf_wf y l r hy
  have hyi := fun hinit => h.no_read_init hy hn hinit hx hxl hxi hne hc
  have hprev := (others hw hyi hyl hl (by rintro rfl; exact h.rf_self hy hi) he).resolve_right
    (h.not_cause_rf hy hn)
  exact (h.no_read_overwritten hy hn hx hxl (Ne.symm he) hne hc
    (h.co_of_cause hw hx ⟨l,hyl,hxl⟩ he hprev)).elim

end Lachesis.Exec.Admitted
