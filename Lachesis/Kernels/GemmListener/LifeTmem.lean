import Kernels.GemmListener.LifeEnds

/-! # Tensor Memory's hand-over from block to block

The pair's first block allocates in both, and tells the other the base through a byte of its own. Nothing waits for the allocation's writes themselves, nor for the byte's reset; they are before the other block's end by the last meeting of the pair (`gone`), of which each of the two is the arriving side for one.
-/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

namespace World
variable (R : W.Right) (hd : W.Done) {t : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e : E}
include R hd

omit R in
theorem fence_done (hL : W.Live t) {f : Fence} (hx : x ∈ W.prog t) (ha : x.act = .fence f) (h0 : x.lead = false) : ∃ i q, W.Do t i x 0 (.fence f) q := by
  obtain ⟨i, r, V⟩ := hd.all t hL x hx fun h => by rw [h0] at h; cases h
  exact ⟨i, V.fence ha⟩

/-- The scope and the strength of the arrival at `gone`: the first block's comes behind its fence, the other's releases. -/
abbrev goneWr (r : Nat) : Wr := if r % 2 = 0 then .relaxed else .release

omit R in
/-- **The pair's last meeting**: a thread of warp 0 arrives at the other block's `gone`, where one of that block waits, passes the fences of Tensor Memory and leaves. -/
theorem gone_meet (hL : W.Live t) (hw : wp t = 0) : ∃ (u : Thread k) (i' : Nat) (xa : Entry) (va : Val) (a : E) (iq : Nat) (xq : Entry) (vq : Val) (q : E), u.1.val = bl k t.1 (mate (rk k t.1)) ∧ clu u = clu t ∧ wp u = 0 ∧ W.Live u ∧
    xa.v = W.sq (clu t) + 1 ∧ xa.j = 0 ∧ 1073 ≤ xa.i ∧ (rk k t.1 % 2 = 0 → 1080 < xa.i) ∧ W.Do t i' xa 0 (.acc ⟨mb u.1 doneAt, .rmw (.strong (.relaxed, goneWr (rk k t.1)) .cluster) (.mb 1 (0 : Nat)) (some .ret) va⟩) a ∧
    xq.v = W.sq (clu u) + 1 ∧ xq.j = 0 ∧ xq.i = 1078 ∧ W.Do u iq xq 1 (.acc ⟨mb u.1 doneAt, .read (.strong .acquire .cluster) (.wait (.parity (odd 1))) vq⟩) q ∧ W.bars.arr (.gone u.1) 0 (ln t) a ∧ W.bars.wait (.gone u.1) 1 q := by
  have hr := W.set.rk_lt t.1
  have hm : mate (rk k t.1) < 4 ∧ mate (mate (rk k t.1)) = rk k t.1 := by unfold mate; split_ifs <;> omega
  obtain ⟨xa, hxa, h0, h1, h2, h3, h4, ha⟩ : ∃ xa ∈ W.prog t, xa.lead = false ∧ xa.v = W.sq (clu t) + 1 ∧ xa.j = 0 ∧ 1073 ≤ xa.i ∧ (rk k t.1 % 2 = 0 → 1080 < xa.i) ∧ xa.act = .arrive (mate (rk k t.1)) doneAt 0 (goneWr (rk k t.1)) .cluster := by
    have hc : ∀ {x}, x ∈ closing k t.1 0 (W.sq (clu t)) → x ∈ W.prog t := fun h => in_closing (by rw [hw]; exact h)
    unfold closing at hc
    by_cases h : rk k t.1 % 2 = 0
    · simp only [h, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, List.mem_append] at hc
      exact ⟨_, hc (.inl (.inr (.head _))), rfl, rfl, rfl, by simp, fun _ => by simp, by rw [goneWr, ite_eq_left h]⟩
    · simp only [h, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, List.mem_append] at hc
      exact ⟨_, hc (.inl (.inl (.inl (.inr (.head _))))), rfl, rfl, rfl, by simp, fun h' => (h h').elim, by rw [goneWr, ite_eq_right h]⟩
  obtain ⟨i', r, V⟩ := hd.all t hL xa hxa fun h => by rw [h0] at h; cases h
  obtain ⟨_, _, _, _, hr'⟩ := V.said
  rw [ha] at hr'
  cases hr' with
  | bad hs => cases hs
  | loose _ ha => simp at ha
  | @arrive _ _ _ _ _ _ va =>
    obtain ⟨a, Da⟩ := V.all (j := 0) (n := 0) rfl
    obtain ⟨u, hu, hu1, -, hc, hLu, hk⟩ := other Da hm.1 (w' := 0) (l := 0) (by decide) (by decide)
    obtain ⟨iq, xq, vq, q, q1, q2, q3, Dq, hq⟩ := wait_gone hd hLu hu1
    rw [← hu] at Da
    refine ⟨u, i', xa, va, a, iq, xq, vq, q, hu, hc, hu1, hLu, h1, h2, h3, h4, ⟨V.tag, Da⟩, q1, q2, q3, Dq, ⟨u.1.isLt, (ln_lt t), t, i', xa, a, ?_, ?_⟩, hq⟩
    · simp only [Wd.Seat, Wd.blk, hk]
      exact ⟨hc.symm, hw, trivial, hm.2.symm, trivial, _, _, ha⟩
    · change W.Hit t i' xa _ ((Mode.ring 32 []).upd _) a a
      rw [Mode.upd_ring (ln_lt t)]; exact .own ⟨V.tag, Da⟩

theorem gone_obs {u : Thread k} {va vq : Val} {a q : E} {i' iq n : Nat} {wr : Wr} (hc : clu u = clu t) (Da : W.H.ev a = .own t (t, i') 0 (.acc ⟨mb u.1 doneAt, .rmw (.strong (.relaxed, wr) .cluster) (.mb 1 (0 : Nat)) (some .ret) va⟩))
    (Dq : W.H.ev q = .own u (u, iq) 1 (.acc ⟨mb u.1 doneAt, .read (.strong .acquire .cluster) (.wait (.parity (odd 1))) vq⟩)) (ha : W.bars.arr (.gone u.1) 0 n a) (hq : W.bars.wait (.gone u.1) 1 q) : W.H.Before a q ∧ W.H.Obs a q ∧ W.H.MorallyStrong a q := by
  obtain ⟨h1, h2⟩ := counted R ha hq Nat.zero_lt_one
  have hcl : W.H.cluOf a = W.H.cluOf q := by
    obtain ⟨_, _, _, _, _, _, hclu, -⟩ := id W.he
    unfold Exec.cluOf
    rw [W.he.own_cta Da, W.he.own_cta Dq, hclu]; exact (W.set.clu_eq _).trans (hc.symm.trans (W.set.clu_eq _).symm)
  have ms : W.H.MorallyStrong a q := .of_acc Da Dq (.inr ⟨by simp [ScopeIncludes, scope?, acc?, Da, Op.scope?, Op.mapR, hcl], by simp [ScopeIncludes, scope?, acc?, Dq, Op.scope?, Op.mapR, hcl]⟩)
  exact ⟨h1, h2 ms, ms⟩

/-- **The allocation in the other block** is before that block's end. -/
theorem ends_grant {b : Nat} {fp : Fp} {w : Val} (D : W.Do t i x j (.acc ⟨fp, .rmw .weak (.alloc b 16) none w⟩) e) (hw : wp t = 0) (hr : rk k t.1 % 2 = 0) (hx : x.v = 0) (ht : ∃ c r q, .cell c r q ∈ fp) : W.Ends (bl k t.1 (mate (rk k t.1))) e := by
  have hL : W.Live t := ⟨t, e, _, _, _, rfl, D.ev⟩
  obtain ⟨u, ia, xa, va, a, iq, xq, vq, q, hu, hc, hw', hLu, a1, a2, -, a4, Da, q1, q2, q3, Dq, ha, hq⟩ := gone_meet hd hL hw
  obtain ⟨-, ho, -⟩ := gone_obs R hd hc Da.ev Dq.ev ha hq
  have fences {t : Thread k} (h : wp t = 0) : (∃ m, (⟨W.sq (clu t) + 1, 0, 1079, m, .fence .tcAfter, false⟩ : Entry) ∈ W.prog t) ∧ ∃ m, (⟨W.sq (clu t) + 1, 0, 1080, m, .fence .tcBefore, false⟩ : Entry) ∈ W.prog t := by
    have hc : ∀ {x}, x ∈ closing k t.1 0 (W.sq (clu t)) → x ∈ W.prog t := fun h' => in_closing (by rw [h]; exact h')
    unfold closing at hc
    simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, List.mem_append] at hc
    exact ⟨⟨_, hc (.inl (.inl (.inr (.tail _ (.head _)))))⟩, ⟨_, hc (.inl (.inl (.inr (.tail _ (.tail _ (.head _))))))⟩⟩
  obtain ⟨m1, hf⟩ := (fences hw).2
  obtain ⟨if1, f, Df⟩ := fence_done hd hL hf rfl rfl
  obtain ⟨m2, hg⟩ := (fences hw').1
  obtain ⟨ig, g, Dg⟩ := fence_done hd hLu hg rfl rfl
  obtain ⟨m3, hh⟩ := (fences hw').2
  obtain ⟨ih, h, Dh⟩ := fence_done hd hLu hh rfl rfl
  obtain ⟨ex, h1, h2, h3, h4⟩ := exit_after hd Dh.ev nofun
  refine ⟨ex, h1, h2.trans hu, .inl ⟨f, .single (.inr (.inr (.inl ⟨by simp [allocator, tcgen05, acc?, D.ev], W.po D.ev Df.ev (.inl ((R.order D Df).2 (.inl (by simp only; omega))))⟩))), ?_⟩⟩
  -- The fence that all of Tensor Memory's work passes, and the arrival behind it.
  refine .head (.inr (.inr (.inl ⟨⟨by simp [tcBeforeFence, Df.ev], by simp [tcAfterFence, Dg.ev], a, q, .inr (W.po Df.ev Da.ev (.inl ((R.order Df Da).2 (.inr ⟨by simp only; omega, .inr ⟨by simp only; omega, a4 hr⟩⟩)))), ho, by simp [Exec.blocks, acc?, Dq.ev, Op.blocks, Op.mapR],
    W.po Dq.ev Dg.ev (.inl ((R.order Dq Dg).2 (.inr ⟨by simp only; omega, .inr ⟨by simp only; omega, by simp only; omega⟩⟩)))⟩, ?_⟩))) ?_
  · obtain ⟨c, r, p, hl⟩ := ht
    exact ⟨_, show Loc.cell c r p ∈ W.H.fp e by simp [Exec.fp, D.ev, Ev.fp, hl], by rw [W.he.space]; rfl⟩
  · exact BasePath.along ((CausalPo.of (W.po Dg.ev Dh.ev (.inl ((R.order Dg Dh).2 (.inr ⟨rfl, .inr ⟨rfl, by simp⟩⟩)))) (.inl (by simp [tcgen05, Dg.ev, Dh.ev])) (allocator_fence Dg.ev)).base.trans (CausalPo.of h3 (.inr (.inl (by simp [tcBeforeFence, Dh.ev]))) (allocator_fence Dh.ev)).base) e

/-- **The byte's reset** by the other block is before the first block's end. -/
theorem ends_reset {fp : Fp} {n : Nat} (D : W.Do t i x j (.acc ⟨fp, .write (.strong .relaxed .cluster) n⟩) e) (hw : wp t = 0) (hr : rk k t.1 % 2 = 1) (hx : x.v = 0) : W.Ends (bl k t.1 (mate (rk k t.1))) e := by
  obtain ⟨u, ia, xa, va, a, iq, xq, vq, q, hu, hc, hw', hLu, a1, a2, -, -, Da, q1, q2, q3, Dq, ha, hq⟩ := gone_meet hd ⟨t, e, _, _, _, rfl, D.ev⟩ hw
  rw [goneWr, ite_eq_right (by omega)] at Da
  obtain ⟨-, ho, ms⟩ := gone_obs R hd hc Da.ev Dq.ev ha hq
  obtain ⟨ex, h1, h2, h3, h4⟩ := exit_after hd Dq.ev nofun
  have hs : W.H.Sync a q := .of_obs ho (by simp [Exec.rel, acc?, Da.ev, Op.rel, Op.mapR]) (heads_own Dq.ev rfl fun _ => rfl) (by simp [Exec.acq, acc?, Dq.ev, Op.acq, Op.mapR]) ms (by rintro rfl; have := Da.ev.symm.trans Dq.ev; cases this)
  exact ⟨ex, h1, h2.trans hu, .inl (BasePath.reach ((CausalPo.ordinary (W.po D.ev Da.ev (.inl ((R.order D Da).2 (.inl (by omega))))) (by simp [tcgen05, D.ev]) (by simp [tcgen05, Da.ev])).base.trans ((hs.base (not_restrictedFence_acc Da.ev) (not_restrictedFence_acc Dq.ev)).trans (CausalPo.ordinary h3 (by simp [tcgen05, Dq.ev]) h4).base)))⟩

/-- What the other block waits for in the first is before the first's end. -/
theorem ends_look {fp : Fp} {s : Strength Rd} {c : Cond} {w : Val} (D : W.Do t i x j (.acc ⟨fp, .read s (.wait c) w⟩) e) (hw : wp t = 0) (hx : x.v = 0) : W.Ends (bl k t.1 (mate (rk k t.1))) e := by
  obtain ⟨u, ia, xa, va, a, iq, xq, vq, q, hu, hc, hw', hLu, a1, a2, -, -, Da, q1, q2, q3, Dq, ha, hq⟩ := gone_meet hd ⟨t, e, _, _, _, rfl, D.ev⟩ hw
  have h1 := wait_before D.ev (W.po D.ev Da.ev (.inl ((R.order D Da).2 (.inl (by omega))))) (.inr ⟨.inl (by simp [Exec.Writes, acc?, Da.ev, Op.writes, Op.mapR]), fun h => h.2 (by simp [Exec.Reads, acc?, Da.ev, Op.reads, Op.mapR])⟩)
  exact hu ▸ ends_wait hd Dq.ev (.inr (h1.trans (gone_obs R hd hc Da.ev Dq.ev ha hq).1))

end World
end Lachesis.GemmListener
