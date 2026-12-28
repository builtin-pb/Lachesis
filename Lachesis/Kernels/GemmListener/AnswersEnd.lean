import Kernels.GemmListener.AnswersHeld

/-! # A cluster asks for each square once, and no more after a no -/

namespace Lachesis.GemmListener
open Front Exec Ans

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

namespace Ans

theorem answer_lt {r c : Nat} (h : clcAnswer k.clusters r = some (some c)) : c < k.nctas := by
  unfold clcAnswer at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hx
    obtain rfl := Option.some.inj (Option.some.inj h)
    obtain ⟨h1, h2, h3, -⟩ := hx
    simp only [linearIndex, KLaunch.nctas, PTX.vol]
    generalize bits r _ _ = x at *; generalize bits r _ _ = y at *; generalize bits r _ _ = z at *
    change x < k.grid.1 at h1; change y < k.grid.2.1 at h2; change z < k.grid.2.2 at h3
    change x + k.grid.1 * (y + k.grid.2.1 * z) < k.grid.1 * k.grid.2.1 * k.grid.2.2
    have h4 : k.grid.2.1 * z + k.grid.2.1 ≤ k.grid.2.1 * k.grid.2.2 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h3
    have h5 : k.grid.1 * (y + k.grid.2.1 * z) + k.grid.1 ≤ k.grid.1 * (k.grid.2.1 * k.grid.2.2) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_assoc k.grid.1 k.grid.2.1]; omega
  · cases h
theorem answer_no {r : Nat} (h : clcAnswer k.clusters r = some none) : more r = false := by
  unfold clcAnswer clcSuccess at h
  unfold more
  simp only at h
  split at h; · cases h
  split at h
  · rename_i h'; simpa using h'
  · split at h <;> cases h

end Ans

namespace Ans

/-- A cancellation is a request of the list. -/
theorem asks (R : W.Right) {e : E} {t : Thread k} {r : Thread k × Nat} {j n : Nat} (h : W.H.ev e = .own t r j (.issue (.tryCancel n))) : ∃ i v, r = (t, i) ∧ W.Do t i (askE v) 0 (.issue (.tryCancel n)) e ∧ wp t = 1 ∧ rk k t.1 = 0 ∧ v < W.sq (World.clu t) := by
  obtain ⟨i, rc, m, rfl, -, hn, ⟨-, -, h'⟩ | ⟨x, h'⟩ | ⟨x, -, -, -, h'⟩⟩ := R.own h
  · rcases h' with h' | ⟨st, h', hq⟩
    · simp [h'] at hn
    obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.1 hn
    rw [h'] at h1
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1)
    exact (hq _ (List.mem_of_getElem? h2)).elim
  · have D : W.Do t i x j _ e := ⟨h'.tag, h⟩
    obtain ⟨s, hs⟩ : ∃ s, x.act = .ask s := by
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      have h1 := List.mem_of_getElem? h1; have h2 := List.mem_of_getElem? h2
      obtain ⟨m, hd⟩ := h'.did
      exact hd.cancels h'.ptr h1 h2
    obtain ⟨hw, hr, v, hv, rfl⟩ : wp t = 1 ∧ rk k t.1 = 0 ∧ ∃ v < W.sq (World.clu t), x = askE v := by have := only (R.mem D).1; unfold Only at this; rw [hs] at this; exact this
    obtain ⟨-, -, rfl, -⟩ := rcd_ask R D hs
    exact ⟨i, v, rfl, D, hw, hr, hv⟩
  · rcases h' with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
/-- Behind every yes but the last answer stands the request for it, which cancelled a cluster. -/
theorem cancels (R : W.Right) {L v : Nat} (hv : v + 1 < W.sq L) : ∃ p : Thread k × Nat, W.tag p.1 p.2 = some (askE v) ∧ ∃ c, (k.prog d).Cancels W.runs p.1 p.2 c := by
  obtain ⟨t, i, x, n, i0, hL, D, hx⟩ := R.asked hv
  obtain ⟨i1, v', h, D1, -⟩ := asks R D.ev
  cases h
  obtain rfl : x = askE v' := Option.some.inj (D.tag.symm.trans D1.tag)
  obtain rfl : v' = v := Nat.succ.inj hx
  have hn := R.request D1 rfl
  obtain ⟨_, j1, h1, -, ho⟩ := Prog.own_name W.name_ev D1.ev
  cases h1
  have hy : more n = true := by rw [hn, hL]; exact (W.visits L).2.1 _ hv
  obtain ⟨c, hc⟩ : ∃ c, (k.prog d).answer n = some (some c) := by
    rcases h : (k.prog d).answer n with _ | _ | c
    · have := R.sched.1 _ _ _ _ ho; rw [h] at this; cases this
    · rw [answer_no h] at hy; cases hy
    · exact ⟨c, rfl⟩
  exact ⟨(t, i), D1.tag, c, n, j1, ho, hc⟩
end Ans

/-- **A cluster makes at most as many squares as there are blocks**: each yes is for another cluster. -/
theorem squares_le (R : W.Right) (L : Nat) (_ : ∃ t, World.clu t = L ∧ W.Live t) : W.sq L ≤ k.nctas + 1 := by
  classical
  choose f h1 h2 using fun v : Fin (W.sq L - 1) => cancels R (L := L) (v := v.val) (by omega)
  have := R.sched.cancels_card (S := Finset.range k.nctas) (fun r c h => Finset.mem_range.2 (answer_lt h)) (I := Finset.univ.image f) fun p hp => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp; exact h2 v
  rw [Finset.card_image_of_injective _ fun v v' h => Fin.ext ?_] at this
  · simp at this; omega
  · have h3 := h1 v; rw [h, h1 v'] at h3
    simpa [askE] using (congrArg Entry.v (Option.some.inj h3)).symm

/-- **No request follows a failed one that was seen**: the failed one is the last, and whatever was asked before is behind the fence before it. -/
theorem no_retry (R : W.Right) : ¬W.H.RetryCancel := by
  rintro ⟨i1, w, l, rd, i2, hw, hnr, hrf, ⟨u, ru, ju, y, hrd⟩, hcta, hno, t1, q1, k1, r1, t2, q2, k2, r2, e1, hans, e2, hne⟩
  obtain ⟨hww, hrr, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨j1, v1, rfl, D1, hw1, hr1, hv1⟩ := asks R e1
  obtain ⟨j2, v2, rfl, D2, hw2, hr2, hv2⟩ := asks R e2
  obtain ⟨b, hw⟩ := unitOf_some hw
  obtain ⟨r, hr, n, hn, hi, rfl | ⟨z, rfl⟩⟩ := ask_unit R D1 rfl hw
  swap; · exact hnr (by simp [Exec.Reads, acc?, hw, Access.signal, Op.reads])
  cases hn
  obtain ⟨p, rfl, hp1, hp2⟩ := mem_by.1 (show l ∈ by_ _ _ 16 by simpa [Exec.In, Exec.fp, hw] using hwl)
  have hp : 352 ≤ p ∧ p < 384 := by unfold respAt at hp1 hp2; omega
  have hs : (p - 352) / 16 = v1 % 2 := by unfold respAt at hp1 hp2; omega
  have hT := touch R (not_init_own hrd) hrl hp
  rw [hs] at hT
  -- the read is a load of an answer, in the asker's block
  rcases hT with ⟨-, -, -, -, h⟩ | @⟨u', i', j, v, z, _, D, hc, hrs, hv⟩
  · rw [hrd] at h; cases h
  obtain rfl := (Event.own.inj (hrd.symm.trans D.ev)).1
  have e3 : u.1.val = t2.1.val := by rw [← W.cta_own hrd, hcta, W.cta_own e2]
  obtain rfl : r = 0 := by rw [← W.set.rk_bl t1.1.isLt hr, ← hc, e3, hr2]
  have e4 : u.1.val = t1.1.val := by rw [hc]; conv_rhs => rw [← W.set.bl_rk t1.1.isLt, hr1]
  obtain rfl := ask_same R D1 D2 (Fin.ext (e4.symm.trans e3))
  -- the failed request is the cluster's last
  have hl : ¬v1 + 1 < W.sq (World.clu t1) := fun h => by
    have := (W.visits (World.clu t1)).2.1 _ h
    obtain ⟨_, _, _, _, _, _, _, _, _, ha⟩ := id W.he
    rw [← R.request D1 rfl, answer_no (show clcAnswer k.clusters r1 = some none by rw [ha] at hans; exact hans)] at this; cases this
  have h21 : v2 < v1 := by
    rcases Nat.lt_or_ge v2 v1 with h | h
    · exact h
    · obtain rfl : v2 = v1 := by omega
      exact (hne (by rw [R.same D1 D2])).elim
  have hu : World.clu u = World.clu t1 := by unfold World.clu; rw [e4]
  have hc1 : bl k t1.1 (rk k (bl k t1.1 0)) = bl k t1.1 0 := by rw [W.set.rk_bl t1.1.isLt hr]
  have hvl := got_lt R D
  obtain rfl : v = v1 := by
    by_contra h
    exact W.ha.not_cause_rf hrf (read_write R D1 hc1 rfl hw D hc hrs hv (by rw [hu] at hvl; omega))
  -- the request before it, its fence, the wait, the load
  obtain ⟨iF, rF, hiF, OF⟩ := R.past D1 (x' := ⟨v + 1, 0, 754, m0 1 + v + 1, .fence (.thread .release .cta), true⟩) (by unfold World.prog; rw [hw1]; exact asks_mem (l := ln t1) hr1 hv1 _ (.tail _ (.tail _ (.head _)))) (fun _ => (R.mem D1).2 rfl) (.inr ⟨rfl, .inr ⟨rfl, show 754 < 757 by decide⟩⟩)
  obtain ⟨F, DF⟩ := OF.fence rfl
  obtain ⟨iq, z', q, hq, Dq⟩ := waited R D (by decide) hrs hvl
  obtain ⟨t, i3, n, i0, sg, z1, D3, -, ht, -, hsg, -, hob⟩ := heard_ans R Dq rfl le_rfl rfl
  obtain rfl := ask_same R D1 D3 (Fin.ext (by rw [ht, ← e4, hc, W.set.bl_bl t1.1.isLt hr hr]))
  obtain rfl := R.same D1 D3
  refine hno (.inl (BasePath.reach ((W.path D2.ev DF.ev (.inl ((R.order D2 DF).2 (.inl (by simp [askE]; omega))))).trans ((Sync.base ⟨.inr ⟨sg, q, ⟨by simp [rel, DF.ev], .inr ⟨by simp [strong, scope?, acc?, hsg, Access.signal, Op.scope?], .inr ⟨by simp [Exec.Writes, acc?, DF.ev], i0, by simp [issueOf, hsg], by simp [asyncOp, D3.ev], W.po DF.ev D3.ev (.inl hiF)⟩⟩⟩, hob, ⟨heads_own Dq.ev rfl fun _ => rfl, by simp [acq, acc?, Dq.ev, Op.mapR, Op.acq], .inl rfl⟩⟩, ?_, ?_⟩ ?_ (not_restrictedFence_acc Dq.ev)).trans (W.path Dq.ev D.ev (.inl hq))))))
  · refine ⟨.inr ⟨?_, ?_⟩, by rw [proxy_own DF.ev, proxy_own Dq.ev], fun h => ?_⟩
    · simp [ScopeIncludes, scope?, DF.ev, W.cta_own DF.ev, W.cta_own Dq.ev, e4]
    · simp [ScopeIncludes, scope?, acc?, Dq.ev, Op.mapR, Op.scope?, W.cta_own DF.ev, W.cta_own Dq.ev, e4]
    · simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, DF.ev] at h
  · rintro rfl; have := DF.ev.symm.trans Dq.ev; cases this
  · rintro ⟨_, _, _, _, h⟩; have := DF.ev.symm.trans h; cases this

end Lachesis.GemmListener
