import Kernels.MoeGemmSecond.Paths
import Proofs.Kit.Matrix.Handoff

/-! # From one use of a place to the next

A wait accepts two kinds of publication. A copy or a commit releases at its own signal. A thread arriving relaxed releases at the preceding fence of its shared memory.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {w w' : Wd} {y y' : Ev Loc} {s : Nat}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

omit W in
theorem lt_at (h : x.ph = 1) (h' : x'.ph = 1) (hn : x.n < x'.n) : x.at_ k c < x'.at_ k c := by unfold Entry.at_ Entry.key; rw [h, h']; omega

theorem its_ld (h : ld c = ld o) : its k c = its k o := by unfold its; rw [h]

theorem fence_after (D : Doo t x i j y e) (hw : wp t = 1) (h2 : t.1.val % 2 = 0) (hg : g < 16 * its k t.1) (hx : x.ph = 1 ∧ 64 * g + 7 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 7 ∧ Doo t x' i' 0 (.fence .tcAfter) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 7, 6 + 8 * g + g / 16 + 2, .fence .tcAfter⟩) (in1 k _ _ _ hw h2 hg (by unfold step1 step1b; simp)) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem fence_copy (D : Doo t x i j y e) (hw : wp t = 0) (hl : Lead t) (hg : g < 16 * its k t.1) (h4 : g % 4 = 0) (hx : x.ph = 1 ∧ 64 * g + 4 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 4 ∧ Doo t x' i' 0 (.fence (.proxy (.sp .shared))) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 4, 6, .fence (.proxy (.sp .shared))⟩) (in0 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw hl hg (by unfold step0; simp [h4])) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem fence_turn (D : Doo t x i j y e) (hw : wp t = 2) (hg : g < 16 * its k t.1) (hx : x.ph = 1 ∧ 64 * g + 13 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 13 ∧ Doo t x' i' 0 (.fence (.proxy (.sp .shared))) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 13, 6 + 2 * (g / 4) + 2, .fence (.proxy (.sp .shared))⟩) (in2 k _ _ _ hw hg (by unfold step2; simp)) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩

/-- An ordinary event before a step's after-fence comes before the work that the step issues. -/
theorem to_work (D : Doo t x i j y e) (he : tcEv y = false) (hx : x.ph = 1 ∧ x.n < 64 * g + 7) (D' : Doo t x' i' 0 (.issue c') i0) (hc : c'.tcgen05 = true) (hx' : x'.ph = 1 ∧ 64 * g + 7 < x'.n) (hw : wp t = 1) (h2 : t.1.val % 2 = 0) (hg : g < 16 * its k t.1) : H.BasePath e i0 := by
  obtain ⟨jf, xf, f, hj, h1, hn, hf⟩ := W.fence_after D' hw h2 hg hx'
  exact path_after hf.ev (W.po D.ev hf.ev (.inl ((W.idx D hf).2 (lt_at hx.1 h1 (by omega))))) (W.po hf.ev D'.ev (.inl hj)) (by simp [tcgen05, D'.ev, hc]) (not_allocator (D.tc.trans he))

/-- The acquire end of a publication of block `c`'s shared memory. The relay waits with an acquire of the local word. The other receivers use a cluster fence after their wait. -/
inductive Pickup {k : KLaunch} {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (c o : Nat) (q : E) : E → Prop
  | direct {t : Thread k} {i v m} (hq : H.ev q = .own t (t, i) 1 (.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity (odd m))) v⟩)) (hc : t.1.val = c) : Pickup H c o q q
  | fenced {t : Thread k} {i j v m fp rd sc g} (hq : H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read (.strong rd sc) (.wait (.parity (odd m))) v⟩))
      (hg : H.ev g = .own t (t, j) 0 (.fence (.thread .acquire .cluster))) (hc : ld t.1 = ld c) (hi : i < j) : Pickup H c o q g

theorem Pickup.acquires (h : Pickup H c o q f) : H.AcqPattern q f := by
  cases h with
  | direct hq hc => exact ⟨heads_own hq rfl (fun _ => rfl), by simp [Exec.acq, acc?, hq, Op.mapR, Op.acq], .inl rfl⟩
  | fenced hq hf hc hi =>
    refine ⟨heads_own hq rfl (fun _ => rfl), by simp [Exec.acq, hf], .inr ⟨by simp [Exec.strong, scope?, acc?, hq, Op.mapR, Op.scope?], ?_, .inl (by simp [Exec.Reads, acc?, hf])⟩⟩
    exact W.po hq hf (.inl hi)

omit W in
theorem Pickup.carries (h : Pickup H c o q f) (e : E) : H.Restricts f e := by
  cases h with
  | direct hq => exact restricts_all (not_restrictedFence_acc hq) _
  | fenced _ hf => exact restricts_all (by simp [Exec.IsRestrictedFence, hf]) _

/-- A signal releases the work it reports. -/
theorem pickup_unit {up : Upd} {v : Val} (h : Pickup H c o q f) (ha : H.ev a = .unit i0 (.signal (mb c o) up v)) (hu : up.obj)
    (hca : H.ctaOf a = c) (ho : H.Obs a q) (hc : c < 148) : H.Along e a f := by
  have hpr : H.proxy a = .generic := by simp [Exec.proxy, ha, Access.signal, Op.obj, Op.operand?, hu]
  have hcl : H.cluOf a = ld c := by
    obtain ⟨_, _, _, _, _, _, hclu, -⟩ := id W.he
    unfold Exec.cluOf; rw [hca, hclu]; exact W.set.clu hc
  refine .single (.inr (.inl ⟨⟨.inr ⟨a, q, ⟨by simp [Exec.rel, acc?, ha, Access.signal, Op.rel], .inl rfl⟩, ho, Pickup.acquires W h⟩, ?_, ?_⟩, ?_, h.carries e⟩))
  · cases h with
    | direct hq hct =>
      exact ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, ha, Access.signal, Op.scope?, cluOf, hca, W.cta_own hq, hct], by simp [ScopeIncludes, scope?, acc?, hq, Op.mapR, Op.scope?, hca, W.cta_own hq, hct]⟩,
        hpr.trans (proxy_own hq).symm, fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, ha, hq, Access.signal, Ev.fp], .inl (by simp [Exec.address, ha, hq])⟩⟩
    | fenced hq hf hct hi =>
      refine ⟨.inr ⟨?_, ?_⟩, hpr.trans (proxy_own hf).symm, fun _ h' => ?_⟩
      · simp [ScopeIncludes, scope?, acc?, ha, Access.signal, Op.scope?, hcl, W.clu_own hf, hct]
      · simp [ScopeIncludes, scope?, hf, hcl, W.clu_own hf, hct]
      · simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, hf] at h'
  · cases h with
    | direct hq => rintro rfl; rw [ha] at hq; cases hq
    | fenced _ hf => rintro rfl; rw [ha] at hf; cases hf
  · simp [Restricts, ha]

/-- From a restricted release through the arrival and the wait that sees it. -/
theorem pickup_turn {v : Val} {fp : Fp} (h : Pickup H c o q b)
    (hf : H.ev f = .own t (t, i) 0 (.fence (.restricted (.sharedCta false)))) (ha : H.ev a = .own t (t, j) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) v⟩))
    (hi : i < j) (hc : t.1.val = c) (ho : H.Obs a q) (hz : H.IsMemOp e)
    (hl : ∀ l, H.In e l → H.space l = .shared ∧ H.home l = c) : H.Along e f b := by
  refine .single (.inr (.inl ⟨⟨.inr ⟨a, q, ⟨by simp [Exec.rel, hf], .inr ⟨by simp [Exec.strong, scope?, acc?, ha, Op.mapR, Op.scope?],
    .inl ⟨W.po hf ha (.inl hi), .inl (by simp [Exec.Writes, acc?, hf])⟩⟩⟩, ho, Pickup.acquires W h⟩, ?_, ?_⟩, ?_, h.carries e⟩))
  · have hn : ¬H.IsMemOp f := by simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, hf]
    cases h with
    | direct hq hct =>
      exact ⟨.inr ⟨by simp [ScopeIncludes, scope?, hf, W.clu_own hf, W.clu_own hq, hct, hc], by simp [ScopeIncludes, scope?, acc?, hq, Op.mapR, Op.scope?, W.cta_own hf, W.cta_own hq, hc, hct]⟩,
        by rw [proxy_own hf, proxy_own hq], fun h => (hn h).elim⟩
    | fenced hq hg hct hi =>
      exact ⟨.inr ⟨by simp [ScopeIncludes, scope?, hf, W.clu_own hf, W.clu_own hg, hct, hc], by simp [ScopeIncludes, scope?, hg, W.clu_own hf, W.clu_own hg, hc, hct]⟩,
        by rw [proxy_own hf, proxy_own hg], fun h => (hn h).elim⟩
  · cases h with
    | direct hq => rintro rfl; rw [hf] at hq; cases hq
    | fenced _ hg => rintro rfl; rw [hf] at hg; cases hg
  · simp only [Restricts, hf, W.cta_own hf, hc]; exact ⟨hz, hl⟩

end Play
end Lachesis.MoeGemmSecond
