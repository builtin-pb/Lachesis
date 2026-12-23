import Proofs.FA4.Staging.Proxy

/-! # Coverage and conflicting accesses of the output staging area -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {e x j : E} {l : Loc} {i g u k r : Nat}

variable {i' g' r' k' : Nat} (H : Execution d f G) (T : Trace d f)

include H in
theorem Write.before (h : Write f G t i g r k e) (h' : Write f G t i' g r k x)
    (hi : i < i') (hne : e ≠ x) : G.Cause e x := by
  have hp := h.point.po H.events.upTo h'.point (.inl (Nat.succ_lt_succ hi))
  obtain ⟨_,_,he⟩ := h.ev
  obtain ⟨_,_,hx⟩ := h'.ev
  have hb := Exec.path_plain hp (.inl (by simp [Exec.tcgen05,he])) (by simp [Exec.tcgen05,hx])
  exact hb.reach.cause hne (by simp [Exec.proxy,he]) (by simp [Exec.proxy,hx])

include H T

theorem Write.order (h : Write f G t i g r k e) (h' : Write f G t' i' g' r' k' x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨hc,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.range hl hl'
  obtain rfl : g = g' := by unfold oBase at *; omega
  obtain ⟨m,hm,he⟩ := h.byte hl
  obtain ⟨m',hm',hx⟩ := h'.byte hl'
  have hbyte := he.symm.trans hx
  simp only [shared,Loc.byte.injEq] at hbyte
  obtain ⟨ht,rfl,rfl⟩ := vectorBase.unique h.lane h'.lane h.component h'.component hm hm' hbyte.2.2
  obtain rfl : t = t' := Prod.ext (Fin.ext hc) (Fin.ext ht)
  rcases Nat.lt_trichotomy i i' with hi|rfl|hi
  · exact .inl (h.before H h' hi hne)
  · exact (hne (h.unique H T h')).elim
  · exact .inr (h'.before H h hi hne.symm)

theorem Write.order_drain (h : Write f G t i g r k e) (h' : Drain f G t' i' g' u j x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨hc,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.inside hl hl'
  obtain rfl : g = g' := by unfold oBase at *; omega
  rcases le_or_gt i i' with hi | hi
  · exact .inl (h.before_drain H T h' (Fin.ext hc) hi hne)
  · exact .inr (h'.before_write H T h (Fin.ext hc.symm) hi hne.symm)

theorem Drain.writer (h : Drain f G t i g u j e) (ht : t'.2.val/128 = 2) (hc : t'.1 = t.1)
    (hr : r < 16) (hk : k < 4) : ∃ x, Write f G t' i g r k x := by
  have link := Epilogue.publish H h ht hc le_rfl
  obtain ⟨-,h₁,h₂⟩ := Epilogue.vector ℓ i g hr
  have hi : i < passes ℓ t'.1 := by rw [hc]; exact h.tile
  have ho := occurs (a := .vector g r) (z := keys ℓ) (w := f.wins t') hi ⟨ht,rfl,h.half,hr⟩
  obtain ⟨n,r₀,hg,hp,-,es,hes,-,hv⟩ := T.at_point ho (T.before ho link.sent (Point.trans h₁ h₂))
  obtain ⟨v,hw⟩ := hv k hk
  obtain ⟨x,hx⟩ := H.events.own_of (k := 0) (j := k)
    (x := .acc ⟨word t'.1 (vectorBase t'.2 g r) k,.write .weak v⟩) hg
    (by rw [hes]; exact hw)
  exact ⟨x,hi,ht,h.half,hr,hk,⟨_,_,(List.getElem?_eq_some_iff.mp hg).1,hp,hx⟩,_,_,hx⟩

theorem Drain.cover (h : Drain f G t i g u j e) (hl : G.In e l) :
    ∃ x, Touch d f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨n,hlo,hhi,rfl⟩ := h.inside _ hl
  obtain ⟨s,r,k,m,hs,hr,hk,hm,he⟩ := vectorBase.cover hlo hhi
  obtain ⟨t',hc,ht⟩ := H.of_cta t s (by omega)
  subst s
  obtain ⟨x,hx⟩ := h.writer H T hs hc hr hk
  have hne : x ≠ e := by rintro rfl; exact h.read hx.access.1
  refine ⟨x,.write hx,hx.access.1,?_,hne,hx.before_drain H T h hc le_rfl hne⟩
  obtain ⟨_,_,hy⟩ := hx.ev
  simp only [Exec.In,Exec.fp,hy,Ev.fp,word,List.mem_map,List.mem_range]
  exact ⟨m,hm,by rw [he,hc]⟩

end Lachesis.FA4.Staging
