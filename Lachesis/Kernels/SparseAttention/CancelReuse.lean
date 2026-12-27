import Kernels.SparseAttention.CancelPlan

/-! # Why neither scheduler barrier can be reused too soon

The scheduler waits on the previous response itself. A reader cannot
acknowledge twice without seeing another response, whose declaration
itself follows all prior acknowledgments. -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Shield Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
  {start : Thread k → Nat} {C : Clock H start} {i j n p m c : Nat} {a q : H.E}
  {b : Bool} {y : Ev Loc}

theorem prior (h : C.Due t j b n) (lt : j < i) (hc : t.1.val = c)
    (ha : H.X.ev a = .own t (t,i) p y) :
    ∃ q, (C.plan c).wait b n q ∧ H.X.Before q a ∧ H.X.po q a ∧
      ∃ v, H.X.ev q = .own t (t,j) 1 (waited t.1 (offset b) n v) := by
  have rec_ : ∃ u v, (H.runs t)[j]? = some (waitRec t.1 (offset b) n u v) := by
    cases h with
    | ready _ h | wait h =>
      obtain ⟨_,hr,hm⟩ := h.rec_
      cases hm
      exact ⟨_,_,hr⟩
  obtain ⟨_,v,hr⟩ := rec_
  obtain ⟨q,hq⟩ := H.earlier ha (m := j) (n := 1) (j := 0) (.inl lt)
    (z := waited t.1 (offset b) n v) (by rw [own_at hr]; rfl)
  have po := H.po hq ha (.inl lt)
  refine ⟨q,⟨t,j,v,hc,h,hq⟩,?_,po,v,hq⟩
  exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks,Exec.acc?,hq,waited,Op.blocks]),po,
    .inl (by simp [Exec.acq,Exec.acc?,hq,waited,Op.acq])⟩))

theorem floor (h : (C.plan c).wait b (n+2) q) :
    ∃ r, (C.plan c).wait b (n+1) r ∧ H.X.po r q := by
  obtain ⟨t,i,v,hc,d,he⟩ := h
  cases d with
  | ready hw hi =>
    obtain ⟨j,lt,hj⟩ := hi.toSite.previous (n := n+1) (p := 0) (by decide) (.inr hw)
      (by have := hi.low; omega)
    obtain ⟨r,hr,_,po,_⟩ := prior (.ready hw hj) lt hc he
    exact ⟨r,hr,po⟩
  | wait hi =>
    obtain ⟨j,lt,hj⟩ := hi.toSite.previous (n := n) (p := 4) (by decide) (.inl le_rfl)
      (by have := hi.low; omega)
    obtain ⟨r,hr,_,po,_⟩ := prior (.wait hj) lt hc he
    exact ⟨r,hr,po⟩

theorem reuse (h : (C.plan c).arr b (n+1) p a) (early : (C.plan c).Earlier H.X a) :
    ∃ q, (C.plan c).wait b (n+1) q ∧ H.X.Before q a := by
  obtain ⟨t,i,hc,h⟩ := h
  have scheduler {p : Nat} {a' : H.E} {x : Ev Loc} (hi : C.Hit t i (n+1) p)
      (he : H.X.ev a' = .own t (t,i) 0 x) (hs : a' = a ∨ H.X.issueOf a = some a') :
      ∃ q, (C.plan c).wait false (n+1) q ∧ H.X.Before q a := by
    obtain ⟨j,lt,hj⟩ := hi.toSite.previous (n := n) (p := 4) (by decide) (.inl le_rfl)
      (by have := hi.low; omega)
    obtain ⟨q,hq,bef,_⟩ := prior (Due.wait hj) lt hc he
    refine ⟨q,hq,?_⟩
    rcases hs with rfl | hs
    · exact bef
    exact bef.trans (.single (.inl (.inr (.inl hs))))
  cases h with
  | pledge _ hi he => exact scheduler hi he (.inl rfl)
  | signal _ hi hs he => exact scheduler hi hs (.inr (by simp [issueOf,he]))
  | note _ hi he =>
    obtain ⟨j,lt,hj⟩ := hi.toSite.previous (n := n+1) (p := 4) (by decide) (.inl le_rfl)
      (by have := hi.last (by decide); omega)
    obtain ⟨q,hq,hb,_⟩ := prior (Due.wait hj) lt hc he
    obtain ⟨e,⟨u,l,hu,seat⟩,heq,_⟩ := early false (n+2) q hq hb (n+1) (by omega) 0
      (show 0 < (mode false).slots by decide)
    cases seat with
    | pledge hw hl hev =>
      obtain ⟨g,hg,hd⟩ := hl.toSite.previous (n := n+1) (p := 0) (by decide) (.inr hw)
        (by have := hl.last (by decide); omega)
      obtain ⟨r,hr,br,_⟩ := prior (Due.ready hw hd) hg hu hev
      exact ⟨r,hr,br.trans (heq.trans hb)⟩

end Lachesis.SparseAttention.CLC.Clock
