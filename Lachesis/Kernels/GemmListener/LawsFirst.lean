import Kernels.GemmListener.LawsWord

/-! # What sets a barrier up comes before all else that is done there -/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- Of the issues, the products, the loads of sums and the commits are Tensor Memory's. -/
theorem Did.tensor {c w l p m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d c w l p m a q r m' q') (h0 : q.ptr = 0) {j n : Nat} {b : AsyncOp} (hb : (r.own[j]?).bind (·[n]?) = some (.issue b)) (ht : b.tcgen05 = true) {fp : Fp} {up : Upd} (hr : Reaches k c a fp up) :
    ∃ o ds, a = .commit o ds := by
  obtain ⟨st, h1, h2⟩ := bind_mem hb
  have h3 := List.mem_flatten.2 ⟨st, h1, h2⟩
  clear hb h1 h2
  cases hr <;> cases h
  all_goals first
    | exact ⟨_, _, rfl⟩
    | (simp [met] at h3; done)
    | (simp [met] at h3; subst h3; cases ht)
    | (simp [met] at h3; obtain ⟨-, rfl⟩ := h3; cases ht)
    | (rename_i h _ _ _; exact (h h0).elim)

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j : Nat} {x : Entry} {e i0 : E} {fp : Fp} {up : Upd} {l : Loc} {y : Ev Loc} {w : Wd}

/-- A commit has a fence of its thread's before it. -/
theorem Right.to_commit (R : W.Right) {a : AsyncOp} (D : W.Do t i x 0 (.issue a) i0) (ha : a.tcgen05 = true) (hr : Reaches k t.1 x.act fp up) :
    ∃ (n m : Nat) (f : E), n < i ∧ 0 < x.v ∧ W.Do t n ⟨x.v, 1, 868, m, .fence .tcAfter, false⟩ 0 (.fence .tcAfter) f := by
  obtain ⟨o, ds, hc⟩ : ∃ o ds, x.act = .commit o ds := by
    obtain ⟨i', rc, n, h, h1, h2, h3⟩ := R.own D.ev
    obtain rfl : i = i' := congrArg Prod.snd h
    rcases h3 with ⟨h3, -⟩ | ⟨x', h3⟩ | ⟨x, -, -, -, ⟨_, _, h3⟩ | ⟨_, _, h3⟩⟩
    · rw [D.tag] at h3; cases h3
    · obtain rfl := Option.some.inj (D.tag.symm.trans h3.tag)
      obtain ⟨_, hd⟩ := h3.did; exact hd.tensor h3.ptr h2 ha hr
    · cases h3
    · cases h3
  have hs := R.stand D
  unfold Stand at hs; rw [hc] at hs
  obtain ⟨h1, h2, -, hs⟩ := hs
  have h3 : 0 < x.v ∧ x.v ≤ W.sq (clu t) ∧ (x.j = 1 → 868 < x.i) ∧ 0 < x.j := by
    simp only [Entry.InStep, Entry.InSq] at hs; omega
  obtain ⟨n, m, f, h4, Df⟩ := R.prev_fence (v' := x.v - 1 + 1) D (on_after (by omega) h1 h2 W.set.steps_pos) (by omega)
  rw [show x.v - 1 + 1 = x.v by omega] at Df
  exact ⟨n, m, f, h4, h3.1, Df⟩

/-- A barrier's word, once it is known what sets it up. -/
theorem Right.word_of (R : W.Right) (hw : w.Ok k) {z : E} (fz : W.H.fp z = w.place) (wz : W.H.Writes z) (rz : ¬W.H.Reads z) (hv : W.H.wv z = (w.mode k).state 0 ∅)
    (one : ∀ a, W.H.Writes a → W.H.Overlap a z → W.H.IsInit a ∨ (∃ (t : Thread k) (i : Nat) (x : Entry) (n : MbCount), W.Do t i x 0 (.acc ⟨w.place, .fresh n⟩) a ∧ ∃ o, w.place = mb t.1 o) → W.H.IsInit a ∧ ¬W.H.IsInit z ∨ a = z)
    (first : ∀ b, W.H.Reads b → W.H.SameFp b z → ¬W.H.IsInit b → W.H.IsInit z ∨ W.H.Cause z b) : W.bars.Word W.H w z := by
  have hW := Wd.whole hw
  obtain ⟨l0, hl0⟩ := hW.some
  have same {a : E} (h : W.H.fp a = w.place) : W.H.SameFp a z := fun l => by simp only [Exec.In, h, fz]
  have cov {a : E} (hi : ¬W.H.IsInit a) (ho : W.H.Overlap a z) : W.At w.place a := by
    obtain ⟨l, h1, h2⟩ := ho
    exact R.at_barrier hi h1 (by rwa [Exec.In, fz] at h2) hW
  have hitArr {a : E} (h : W.bars.Arr w a) : W.H.obj a ∧ W.H.fp a = w.place := by
    obtain ⟨m, p, -, hp, t, i, x, i0, -, h⟩ := h
    obtain ⟨-, h2, h3, -⟩ := R.hit h hl0 (hW.word hl0)
    exact ⟨(h2.modifies (Mode.upd_obj ..)).obj, h3⟩
  refine ⟨⟨l0, by rwa [Exec.In, fz]⟩, wz, rz, hv, fun a ha hov => ?_, first, fun a h => same (hitArr h).2, ?_, fun a ha b hr hf hi => ?_⟩
  · by_cases hi : W.H.IsInit a
    · exact (one a ha hov (.inl hi)).imp_right .inl
    right
    cases cov hi hov with
    | set D' h => exact .inl ((one a ha hov (.inr ⟨_, _, _, _, D', h⟩)).resolve_left fun h => hi h.1)
    | read D' => simp [Exec.Writes, Exec.acc?, D'.ev, Op.writes, Op.mapR] at ha
    | hit h => obtain ⟨m, p, h, -⟩ := R.arr_of hw h; exact .inr ⟨m, p, h⟩
  · rintro q ⟨m, -, t, i, x, j, s, c, v, D', -⟩
    exact same (by simp [Exec.fp, D'.ev, Ev.fp])
  · refine .inr ⟨(hitArr ha).1, ?_, fun l => (same (hitArr ha).2 l).trans (hf l).symm⟩
    cases cov hi ⟨l0, (hf l0).2 (by rwa [Exec.In, fz]), by rwa [Exec.In, fz]⟩ with
    | set D' => simp [Exec.Reads, Exec.acc?, D'.ev, Op.reads, Op.mapR] at hr
    | read D' hu _ => obtain ⟨c, hc, rfl | rfl⟩ := hu <;> simp [Exec.obj, Exec.acc?, D'.ev, Op.obj, Op.mapR, hc]
    | hit h => obtain ⟨m, p, h, -⟩ := R.arr_of hw h; exact (hitArr ⟨m, p, h⟩).1

/-- The word of an `mbarrier`. -/
theorem Right.word_mb (R : W.Right) (hw : w.Ok k) (hb : ∀ c i, w ≠ .bar c i) (D : W.Do t i x j y e) (hx : 0 < x.v) (hc : bl k t.1 0 = bl k w.blk 0) : ∃ z, W.bars.Word W.H w z ∧ W.H.fp z = w.place := by
  obtain ⟨z, u, iz, xz, n, o, ho, hp, hu, Dz, hn, -⟩ := R.set_up hw hb D hx hc
  have hz : W.H.ev z = .own u (u, iz) 0 (.acc ⟨w.place, .fresh n⟩) := by rw [hp, ← hu]; exact Dz.ev
  have hW := Wd.whole hw
  obtain ⟨l0, hl0⟩ := hW.some
  have fz : W.H.fp z = w.place := by simp [Exec.fp, hz, Ev.fp]
  have rz : ¬W.H.Reads z := by simp [Exec.Reads, Exec.acc?, hz, Op.reads, Op.mapR]
  have pz : W.H.proxy z = .generic := Exec.proxy_own hz nofun
  -- a path from it to the first square of every thread that comes here
  have path {t : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e : E} (D : W.Do t i x j y e) (hx : 0 < x.v) (hc : bl k t.1 0 = bl k w.blk 0) : ∃ (ib m : Nat) (v : Val) (b : E), ib < i ∧
      W.Do t ib ⟨0, 0, 359, m, .clu false, false⟩ 2 (.acc ⟨[.cround (clu t) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) b ∧ W.H.BaseCause z b := by
    obtain ⟨z', u', iz', xz', n', o', ho', hp', hu', Dz', -, h⟩ := R.set_up hw hb D hx hc
    obtain ⟨-, rfl⟩ := mb_inj (hp.symm.trans hp')
    obtain rfl := R.set_once (Fin.ext (hu.trans hu'.symm)) ho Dz Dz'
    exact h
  have own_ {t : Thread k} {i j : Nat} {x : Entry} {fp : Fp} {op : Op Empty .thread} {b : E} (D : W.Do t i x j (.acc ⟨fp, op⟩) b) (hx : 0 < x.v) (hc : bl k t.1 0 = bl k w.blk 0) (ho : ∀ v, op ≠ .nc v) (htc : W.H.tcgen05 b = false) (hne : z ≠ b) : W.H.Cause z b := by
    obtain ⟨ib, m, v, bc, hlt, Db, hp⟩ := path D hx hc
    exact (hp.path (Exec.CausalPo.ordinary (W.po Db.ev D.ev (.inl hlt)) (by simp [Exec.tcgen05, Db.ev]) htc).base).cause hne pz (Exec.proxy_own D.ev fun _ v h => ho v (by cases h; rfl))
  have cov {a : E} (hi : ¬W.H.IsInit a) (ho : W.H.Overlap a z) : W.At w.place a := by
    obtain ⟨l, h1, h2⟩ := ho
    exact R.at_barrier hi h1 (by rwa [Exec.In, fz] at h2) hW
  have near {t : Thread k} {i : Nat} {x : Entry} {up : Upd} {i0 e : E} (h : W.Hit t i x w.place up e i0) : (∃ j y, W.Do t i x j y i0) ∧ 0 < x.v ∧ bl k t.1 0 = bl k w.blk 0 ∧ Reaches k t.1 x.act w.place up := by
    obtain ⟨hr, -, -, ⟨j, y, D⟩, -⟩ := R.hit h hl0 (hW.word hl0)
    obtain ⟨m, p, hs, -⟩ := seat_of W.set hw (R.stand D) hr
    exact ⟨⟨j, y, D⟩, Reaches.late (R.stand D) (hp ▸ hr), seat_near hs, hr⟩
  have over {b : E} (hf : W.H.SameFp b z) : W.H.Overlap b z := ⟨l0, (hf l0).2 (by rwa [Exec.In, fz]), by rwa [Exec.In, fz]⟩
  refine ⟨z, R.word_of hw fz (by simp [Exec.Writes, Exec.acc?, hz, Op.writes, Op.mapR]) rz ?_ (fun a ha hov h => ?_) fun b hr hf hi => .inr ?_, fz⟩
  · rw [Wd.fresh hb, ← hn]; simp [Exec.wv, hz, Exec.acc?, Op.mapR]
  · rcases h with hi | ⟨t', i', x', n', D', o', h⟩
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; exact nomatch hz.symm.trans h⟩
    · obtain ⟨h1, rfl⟩ := mb_inj (hp.symm.trans h)
      exact .inr (R.set_once (Fin.ext (h1.symm.trans hu.symm)) ho (h ▸ D') Dz)
  · have hne : z ≠ b := by rintro rfl; exact rz hr
    cases cov hi (over hf) with
    | set D' => simp [Exec.Reads, Exec.acc?, D'.ev, Op.reads, Op.mapR] at hr
    | read D' _ h =>
      obtain ⟨h1, h2⟩ := h _ _ hp
      exact own_ D' h2 (by rw [h1]) nofun (by simp [Exec.tcgen05, D'.ev]) hne
    | hit h =>
      obtain ⟨-, h2, hn, hr⟩ := near h
      obtain ⟨m, p, ⟨-, -, t', i', x', i1, -, h'⟩, -⟩ := R.arr_of hw h
      have hu2 := (R.hit h' hl0 (hW.word hl0)).2.1
      have h5 := (R.hit h hl0 (hW.word hl0)).2.2.2.2.1
      cases h with
      | own D' => exact own_ D' h2 hn nofun hu2.plain hne
      | @unit a v _ _ D' he =>
        have hi0 := h5.resolve_left (by rintro rfl; exact nomatch D'.ev.symm.trans he)
        obtain ⟨ib, m, v, bc, hlt, Db, hp⟩ := path D' h2 hn
        have tb : W.H.tcgen05 bc = false := by simp [Exec.tcgen05, Db.ev]
        refine .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, ?_, _, hi0, hp.path ?_⟩))
        · exact (hu2.modifies (Mode.upd_obj ..)).obj
        · cases ha : a.tcgen05 with
          | false => exact (Exec.CausalPo.ordinary (W.po Db.ev D'.ev (.inl hlt)) tb (by simp [Exec.tcgen05, D'.ev, ha])).base
          | true =>
            obtain ⟨n1, m1, f, hf1, hv, Df⟩ := R.to_commit D' ha hr
            refine .tail (.single (Exec.CausalPo.edge ⟨W.po Db.ev Df.ev (.inl ((R.order Db Df).2 (.inl hv))), Exec.not_allocator tb, .inr (.inr (.inl ?_))⟩)) (Exec.CausalPo.edge ⟨W.po Df.ev D'.ev (.inl hf1), Exec.allocator_fence Df.ev, .inl ?_⟩)
            · simp [Exec.tcAfterFence, Df.ev]
            · simp [Exec.tcgen05, D'.ev, Df.ev, ha]

/-- A named barrier is as the launch leaves it, until someone comes. -/
theorem Right.init_bar (R : W.Right) {c : Nat} {b : Fin 16} (hw : (Wd.bar c b).Ok k) (hr : W.H.Reads e) (hl : W.H.In e (.bar c b)) : ∃ z v, W.H.ev z = .init (.bar c b) v := by
  have fin := W.he.finite_noninitial
  haveI : IsStrictOrder E W.H.Before := { irrefl := W.ha.time.1, trans := fun _ _ _ => Relation.TransGen.trans }
  have wf : Set.WellFoundedOn {e | ¬W.H.IsInit e} W.H.Before := fin.wellFoundedOn
  refine wf.induction (P := fun e => W.H.Reads e → W.H.In e (.bar c b) → ∃ z v, W.H.ev z = .init (.bar c b) v) hr.not_init (fun e _ ih hr hl => ?_) hr hl
  obtain ⟨a, hrf⟩ := W.ha.wf.rf_total e _ hr hl
  obtain ⟨ha, -, hal, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  by_cases hi : W.H.IsInit a
  · obtain ⟨l, v, hz⟩ := hi
    obtain rfl : Loc.bar c b = l := by simpa [Exec.In, Exec.fp, hz] using hal
    exact ⟨a, v, hz⟩
  · have hW : Whole [Loc.bar c b] := .inr ⟨_, _, rfl⟩
    refine ih a hi (.single (.inr (.inr ⟨_, hrf⟩))) ?_ hal
    cases R.at_barrier hi hal (.head _) hW with
    | set _ h => obtain ⟨o, h⟩ := h; exact (by_bar h.symm).elim
    | read D' => simp [Exec.Writes, Exec.acc?, D'.ev, Op.writes, Op.mapR] at ha
    | hit h =>
      obtain ⟨m, p, ⟨-, -, t', i', x', i1, -, h'⟩, -⟩ := R.arr_of hw h
      exact ((R.hit h' (.head _) (hW.word (.head _))).2.1.modifies (Mode.upd_obj ..)).reads

theorem Right.word_bar (R : W.Right) {c : Nat} {b : Fin 16} (hw : (Wd.bar c b).Ok k) (hr : W.H.Reads e) (hl : W.H.In e (.bar c b)) : ∃ z, W.bars.Word W.H (.bar c b) z := by
  obtain ⟨z, v, hz⟩ := R.init_bar hw hr hl
  have iz : W.H.IsInit z := ⟨_, _, hz⟩
  refine ⟨z, R.word_of hw (by simp [Exec.fp, hz, Wd.place]) (by simp [Exec.Writes, hz]) (by simp [Exec.Reads, Exec.acc?, hz]) ?_ (fun a ha hov h => .inr ?_) fun _ _ _ _ => .inl iz⟩
  · rw [show W.H.wv z = k.init d (.bar c b) by rw [Exec.wv, hz, W.he.initial_value hz]; rfl]
    simp only [Wd.mode]; split <;> simp [Mode.state, KLaunch.init, Loc.init]
  · rcases h with ⟨l, v', hi⟩ | ⟨_, _, _, _, _, o, h⟩
    · obtain ⟨l', h1, h2⟩ := hov
      simp only [Exec.In, Exec.fp, hi, hz, List.mem_singleton] at h1 h2
      subst h1; subst h2
      exact W.he.init_unique hi hz
    · exact (by_bar h.symm).elim
end World
end Lachesis.GemmListener
