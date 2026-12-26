import Kernels.MoeGemmSecond.Paths
import Proofs.Kit.Matrix.Handoff

/-! # From one use of a place to the next

A step's fence of the lane that has the copies made stands between what an earlier step does with a stage's bytes and what the step does.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {w w' : Wd} {y y' : Ev Loc} {s : Nat}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

omit W in
theorem lt_at (h : x.ph = 1) (h' : x'.ph = 1) (hn : x.n < x'.n) : x.at_ k c < x'.at_ k c := by unfold Entry.at_ Entry.key; rw [h, h']; omega

theorem its_ld (h : ld c = ld o) : its k c = its k o := by unfold its; rw [h]

/-- Paths in a warp that multiplies: into a step's work, across its after-fence; and from its release to a commit's signal. -/
theorem fence_rel (D : Doo t x i j y e) (hw : wp t = 1) (h2 : t.1.val % 2 = 0) (hg : g < 16 * its k t.1) (hx : x.ph = 1 ∧ 64 * g + 5 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 5 ∧ Doo t x' i' 0 (.fence (.thread .release .cluster)) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 5, 6 + 8 * g + g / 16 + 2, .fence (.thread .release .cluster)⟩) (in1 k _ _ _ hw h2 hg (by unfold step1 step1b; simp)) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem fence_after (D : Doo t x i j y e) (hw : wp t = 1) (h2 : t.1.val % 2 = 0) (hg : g < 16 * its k t.1) (hx : x.ph = 1 ∧ 64 * g + 6 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 6 ∧ Doo t x' i' 0 (.fence .tcAfter) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 6, 6 + 8 * g + g / 16 + 2, .fence .tcAfter⟩) (in1 k _ _ _ hw h2 hg (by unfold step1 step1b; simp)) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem fence_copy (D : Doo t x i j y e) (hw : wp t = 0) (hl : Lead t) (hg : g < 16 * its k t.1) (h4 : g % 4 = 0) (hx : x.ph = 1 ∧ 64 * g + 1 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 1 ∧ Doo t x' i' 0 (.fence (.proxy (.sp .shared))) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 1, 6, .fence (.proxy (.sp .shared))⟩) (in0 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw hl hg (by unfold step0; simp [h4])) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem fence_turn (D : Doo t x i j y e) (hw : wp t = 2) (hg : g < 16 * its k t.1) (hx : x.ph = 1 ∧ 64 * g + 13 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * g + 13 ∧ Doo t x' i' 0 (.fence (.proxy (.sp .shared))) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * g + 13, 6 + 2 * (g / 4) + 2, .fence (.proxy (.sp .shared))⟩) (in2 k _ _ _ hw hg (by unfold step2; simp)) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩

/-- An ordinary event before a step's after-fence comes before the work that the step issues. -/
theorem to_work (D : Doo t x i j y e) (he : tcEv y = false) (hx : x.ph = 1 ∧ x.n < 64 * g + 6) (D' : Doo t x' i' 0 (.issue c') i0) (hc : c'.tcgen05 = true) (hx' : x'.ph = 1 ∧ 64 * g + 6 < x'.n) (hw : wp t = 1) (h2 : t.1.val % 2 = 0) (hg : g < 16 * its k t.1) : H.BasePath e i0 := by
  obtain ⟨jf, xf, f, hj, h1, hn, hf⟩ := W.fence_after D' hw h2 hg hx'
  exact path_after hf.ev (W.po D.ev hf.ev (.inl ((W.idx D hf).2 (lt_at hx.1 h1 (by omega))))) (W.po hf.ev D'.ev (.inl hj)) (by simp [tcgen05, D'.ev, hc]) (not_allocator (D.tc.trans he))

/-- **What a step's filling waits for**: the commit of each earlier step of the stage, after that step's products; and, by the commit's fence, all that the step's product waited for. -/
theorem next {t : Thread k} {xq : Entry} {iq : Nat} {v : Val} (hq : Waits (.empty c s) m q) (Dq : Doo t xq iq 1 (.acc ⟨mb c (emptyAt s), .read (.strong .acquire .cluster) (.wait (.parity (odd m))) v⟩) q) (hct : t.1.val = c) (hs : s < 8) (hj : j < m) :
    ∃ u xa i i0 a v, u.1.val = ld c ∧ wp u = 1 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 18 ∧ 8 * j + s < 16 * its k c ∧ Doo u xa i 0 (.issue .commit) i0 ∧ H.ev a = .unit i0 (.signal (mb c (emptyAt s)) (.mb 1 0) v) ∧ H.BasePath a q ∧
      ∃ qf, Waits (.full (ld c) s) (j + 1) qf ∧ H.BasePath qf q := by
  obtain ⟨u, xa, i, i0, a, v', h1, h2, hl, hph, hn, hlt, D, ha, hob, hpa⟩ := W.heard_empty hq hj
  have h2' : u.1.val % 2 = 0 := by rw [h1]; unfold ld; omega
  have hi : its k u.1 = its k c := W.its_ld (by rw [h1, ld_idem])
  obtain ⟨jf, xf, f, hj1, hf1, hf2, Df⟩ := W.fence_rel D h2 h2' (g := 8 * j + s) (by rw [hi]; exact hlt) ⟨hph, by omega⟩
  have hd : (Wd.full (ld c) s).Due (j + 1) u := ⟨h2, j, rfl, by rw [hi]; exact hlt⟩
  obtain ⟨qf, iqf, xqf, sf, vf, hqf, hi', h3, h4, Dqf⟩ := W.waited Df (w := .full (ld c) s) ⟨hs, by unfold ld; omega⟩ h1 (by omega) hd fun x' h h' => lt_at h hf1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  refine ⟨u, xa, i, i0, a, v', h1, h2, hl, hph, hn, hlt, D, ha, hpa, qf, hqf, (W.path Dqf Df (.inl hi')).trans ?_⟩
  -- the fence before the commit makes its signal a release
  have hrel : H.Sync f q := by
    refine ⟨.inr ⟨a, q, ⟨by simp [Exec.rel, Df.ev], .inr ⟨by simp [Exec.strong, scope?, acc?, ha, Access.signal, Op.scope?], .inr ⟨by simp [Exec.Writes, acc?, Df.ev], i0, by simp [issueOf, ha], by simp [asyncOp, D.ev], W.po Df.ev D.ev (.inl hj1)⟩⟩⟩, hob,
      ⟨⟨⟨.thread, .read (.strong .acquire .cluster) (.wait (.parity (odd m))) v⟩, by simp [acc?, Dq.ev, Op.mapR], rfl, fun _ => rfl⟩, by simp [Exec.acq, acc?, Dq.ev, Op.acq], .inl rfl⟩⟩, ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp [ScopeIncludes, scope?, Df.ev, W.clu_own Df.ev, W.clu_own Dq.ev, h1, hct, ld_idem]
    · simp [ScopeIncludes, scope?, acc?, Dq.ev, Op.scope?, W.clu_own Df.ev, W.clu_own Dq.ev, h1, hct, ld_idem]
    · rw [proxy_own Df.ev, proxy_own Dq.ev]
    · intro h; simp [IsMemOp, Reads, Writes, acc?, Df.ev] at h
    · rintro rfl; have := Df.ev.symm.trans Dq.ev; cases this
  exact hrel.base (by rintro ⟨_, _, _, _, h⟩; rw [Df.ev] at h; cases h) (not_restrictedFence_acc Dq.ev)
end Play
end Lachesis.MoeGemmSecond
