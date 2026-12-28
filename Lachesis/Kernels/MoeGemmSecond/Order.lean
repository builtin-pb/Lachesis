import Kernels.MoeGemmSecond.Cells

/-! # The uses of a cell are in order -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' β κ κ' q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- Two units of one record, by their numbers. -/
theorem unit_same {rc : Rec} {b1 b2 : Access Loc E .unit} (hs : Seen k d runs P ts t i x rc) (h1 : H.ev i0 = .own t (t, i) 0 y) (e1 : H.ev a = .unit i0 b1) (h2 : H.ev i1 = .own t (t, i) 0 y') (e2 : H.ev b = .unit i1 b2) :
    ∃ (u u' j j' : Nat) (b0 b0' : Access Loc Nat .unit), UAcc k d t.1 (ln t) x.act u j b0 ∧ UAcc k d t.1 (ln t) x.act u' j' b0' ∧ b1.fp = b0.fp ∧ b2.fp = b0'.fp ∧ (u = u' → i0 = i1) := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  have key {i0 a : E} {b1 : Access Loc E .unit} {y : Ev Loc} (h1 : H.ev i0 = .own t (t, i) 0 y) (e1 : H.ev a = .unit i0 b1) : ∃ u j b0, UAcc k d t.1 (ln t) x.act u j b0 ∧ b1.fp = b0.fp ∧ name i0 = .own t i 0 u := by
    obtain ⟨t1, n, u, j, r1, b0, h1', h2, h3, h4, h6⟩ := Prog.unit_name hn e1
    obtain ⟨n', j', h7, h8, -⟩ := Prog.own_name hn h1
    rw [h4] at h8
    cases h7; cases h8
    rw [W.in_runs hs.rec_] at h2; cases h2
    exact ⟨u, j, b0, hs.is.uacc h3, congrArg Access.fp h6, h4⟩
  obtain ⟨u, j, b0, a1, a2, a3⟩ := key h1 e1
  obtain ⟨u', j', b0', a1', a2', a3'⟩ := key h2 e2
  exact ⟨u, u', j, j', b0, b0', a1, a1', a2, a2', fun h => inj (by rw [a3, a3', h])⟩

/-- Work whose operands follow each other in the pipe (S:41190–41206). -/
theorem piped {a1 a2 : AsyncOp} {b1 b2 : Access Loc E .unit} (D : Doo t x i 0 (.issue a1) i0) (D' : Doo t x' i' 0 (.issue a2) i1) (h : x.at_ k t.1 < x'.at_ k t.1) (he : H.ev e = .unit i0 b1) (he' : H.ev e' = .unit i1 b2) (hp : pipes (a1, b1.op.operand?) (a2, b2.op.operand?) = true) (ho : a1 = .tcCp true → H.Overlap e e') : H.BasePath e e' :=
  Pipe.base ⟨i0, i1, a1, a2, ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ⟨by simp [issueOf, he'], by simp [asyncOp, D'.ev]⟩, W.po D.ev D'.ev (.inl ((W.idx D D').2 h)), by simpa [Exec.operand?, acc?, he, he'] using hp, ho⟩

/-- A successful wait before an after-fence, and the path onward from that fence. -/
def Through (H : Exec (ids (Thread k) Nat Nat Loc) E) (q b : E) : Prop :=
  H.blocks q ∧ ∃ f, H.tcAfterFence f ∧ H.po q f ∧ H.BasePath f b

/-- Only a Tensor Memory access can cross this pair of fences. -/
theorem tc_cross {q1 s : E} (hin : H.In e (.cell c r q)) (hp : H.BaseCause e f) (hf : H.tcBeforeFence f)
    (hs : f = s ∨ H.po f s) (ho : H.Obs s q1) (ht : Through H q1 b) : H.BaseCause e b := by
  obtain ⟨hb, f', hf', hp', he⟩ := ht
  have hsync : H.TcSync f f' := ⟨hf, hf', s, q1, hs, ho, hb, hp'⟩
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  exact (hp.trans (.single (.inr (.inr (.inl ⟨hsync, _, hin, by rw [hsp]; rfl⟩))))).path he

/-- The start of tile's rounds of a warp that stores: it has waited for the tile's products, and crosses the after-fence. -/
theorem tile_open (D : Doo t x i 0 y i0) (hc : t.1.val = c) (hw : 3 < wp t) (hg : g < 8 * its k c) (hn : x.ph = 1 ∧ 64 * g + 2 < x.n) (ht : tcEv y = true := by rfl) : (∃ q, (bars k d runs P ts H).wait (.tfull c (g / 8 % 2)) (g / 8 / 2 + 1) q ∧ Through H q i0) ∧
    ∀ {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E}, Doo t x' i' j' y' b → tcEv y' = false → x'.at_ k t.1 < past k t.1 + 64 * (8 * (g / 8)) + 2 → H.BasePath b i0 := by
  subst hc
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 64 * (8 * (g / 8)) + 2, 5 + (if wp t = 4 then 12 else 11) * (8 * (g / 8)), .fence .tcAfter⟩) (in3 k _ _ _ hw (r := 8 * (g / 8)) (by omega) (by
    unfold step3; simp only [show 8 * (g / 8) % 8 = 0 by omega, ↓reduceIte, List.append_assoc]; exact List.mem_append_left _ (.tail _ (.head _)))) rfl (lt_at rfl hn.1 (by simp only; omega))
  have cross {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E} (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hx : x'.at_ k t.1 < past k t.1 + 64 * (8 * (g / 8)) + 2) : H.BasePath b i0 :=
    path_after Df.ev (W.po D'.ev Df.ev (.inl ((W.idx D' Df).2 (by unfold Entry.at_ Entry.key at hx ⊢; simp only; omega)))) (W.po Df.ev D.ev (.inl hj)) (D.tc.trans ht) (not_allocator (D'.tc.trans hy))
  refine ⟨?_, cross⟩
  obtain ⟨q, iq, xq, rd, s, v, hq, hi, h1, h2, Dq⟩ := W.waited D (w := .tfull t.1 (g / 8 % 2)) (m := g / 8 / 2 + 1) (Nat.mod_lt _ (by decide)) rfl (fun h => by omega) ⟨by omega, g / 8 / 2, rfl, by omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  simp only [Wd.step, Wd.skew] at h2
  refine ⟨q, hq, by simp [Exec.blocks, acc?, Dq.ev, Op.blocks], f, by simp [tcAfterFence, Df.ev],
    W.po Dq.ev Df.ev (.inl ((W.idx Dq Df).2 (lt_at h1 rfl (by simp only; omega)))), ?_⟩
  exact CausalPo.base (.of (W.po Df.ev D.ev (.inl hj)) (.inl (by rw [D.tc.trans ht]; simp [tcgen05, Df.ev])) (allocator_fence Df.ev))

/-- The last round of every tile has a before-fence ahead of its TEMPTY signal. -/
theorem fence_load (D' : Doo t x' i' j' y' b) (hw : 3 < wp t) (hg : g < 8 * its k t.1) (hx' : past k t.1 + 64 * (8 * (g / 8) + 7) + 13 < x'.at_ k t.1) :
    ∃ jf xf f, jf < i' ∧ xf.ph = 1 ∧ xf.n = 64 * (8 * (g / 8) + 7) + 13 ∧ Doo t xf jf 0 (.fence .tcBefore) f := by
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D' (x' := ⟨1, 64 * (8 * (g / 8) + 7) + 13, 5 + (if wp t = 4 then 12 else 11) * (8 * (g / 8) + 7) + 8, .fence .tcBefore⟩) (in3 k _ _ _ hw (r := 8 * (g / 8) + 7) (by omega) (by unfold step3; simp [show (8 * (g / 8) + 7) % 8 = 7 by omega])) rfl (lt_of_eq_of_lt (by unfold Entry.at_ Entry.key; ring) hx')
  exact ⟨jf, _, f, hj, rfl, rfl, Df⟩

/-- A load of cells is over before the next products into them are let in. -/
theorem load_over {v : Val} (D : Doo t x i 0 (.issue .tcLd) i0) (hw : 3 < wp t) (hg : g < 8 * its k t.1) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 + o + 4 * p ∧ o < 2 ∧ p < 2) (he : H.ev e = .unit i0 ⟨[.cell c r q], .read .weak (.feed .tmem) v⟩)
    (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hx' : past k t.1 + 64 * (8 * (g / 8) + 7) + 13 < x'.at_ k t.1) : ∃ f, H.BaseCause e f ∧ H.tcBeforeFence f ∧ H.po f b ∧ H.BasePath f b := by
  obtain ⟨jf, xf, f, hj, hph, hn', Df⟩ := W.fence_load D' hw hg hx'
  obtain ⟨js, xs, s, hjs, h1, h2, Ds⟩ : ∃ js xs s, js < jf ∧ xs.ph = 1 ∧ xs.n = 64 * g + 8 + 4 * p ∧ Doo t xs js 2 (.asyncWait (.tc false)) s := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · obtain ⟨js, s, h, Ds⟩ := W.earlier Df (x' := ⟨1, 64 * g + 8, 5 + (if wp t = 4 then 12 else 11) * g + 3, .tcwait (pick [1352, 1398, 1446, 1493, 1541, 1588, 1636, 1684] (g % 8))⟩) (in3 k _ _ _ hw hg (by unfold step3; simp)) (lt_at rfl hph (by simp only; omega)) (j' := 2) (p := 0) (y' := .asyncWait (.tc false)) (fun r' h => by unfold Is at h; cases h; rfl)
      exact ⟨js, _, s, h, rfl, rfl, Ds⟩
    · obtain ⟨js, s, h, Ds⟩ := W.earlier Df (x' := ⟨1, 64 * g + 12, 5 + (if wp t = 4 then 12 else 11) * g + 7, .tcwait (pick [1362, 1408, 1456, 1503, 1551, 1598, 1646, 1694] (g % 8))⟩) (in3 k _ _ _ hw hg (by unfold step3; simp)) (lt_at rfl hph (by simp only; omega)) (j' := 2) (p := 0) (y' := .asyncWait (.tc false)) (fun r' h => by unfold Is at h; cases h; rfl)
      exact ⟨js, _, s, h, rfl, rfl, Ds⟩
  have hr : H.ReportedTo e f := Issued.wait_before (w := false) ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩ (by simp [Exec.obj, acc?, he, Op.obj]) Ds.ev Df.ev (W.po D.ev Ds.ev (.inl ((W.idx D Ds).2 (lt_at hn.1 h1 (by omega))))) (W.po Ds.ev Df.ev (.inl hjs))
  obtain ⟨s', h3, h4⟩ := hr
  exact ⟨f, h3.reach.path h4, by simp [tcBeforeFence, Df.ev], W.po Df.ev D'.ev (.inl hj),
    path_plain (W.po Df.ev D'.ev (.inl hj)) (.inr ⟨_, _, _, Df.ev⟩) (D'.tc.trans hy)⟩

/-- A product into columns that a tile's loads still read waits for them. -/
theorem sum_open (D : Doo t x i 0 (.issue c') i0) (hc' : c'.tcgen05 = true) (hw : wp t = 1) (hc : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 7 < x.n) :
    (∃ q, (bars k d runs P ts H).wait (.tempty (ld c) (g / 16 % 2)) (g / 16 / 2) q ∧ Through H q i0) ∧ ∀ {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E}, Doo t x' i' j' y' b → tcEv y' = false → x'.at_ k t.1 < past k t.1 + 64 * g + 7 → H.BasePath b i0 := by
  have h2 : t.1.val % 2 = 0 := by rw [hc]; unfold ld; omega
  have hi : its k t.1 = its k c := W.its_ld (by rw [hc, ld_idem])
  obtain ⟨jf, xf, f, hj, h1, hnf, hf⟩ := W.fence_after D hw h2 (g := g) (by rw [hi]; exact hg) hn
  have cross {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E} (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hx : x'.at_ k t.1 < past k t.1 + 64 * g + 7) : H.BasePath b i0 :=
    path_after hf.ev (W.po D'.ev hf.ev (.inl ((W.idx D' hf).2 (by unfold Entry.at_ Entry.key at hx ⊢; rw [h1, hnf]; omega)))) (W.po hf.ev D.ev (.inl hj)) (by simp [tcgen05, D.ev, hc']) (not_allocator (D'.tc.trans hy))
  refine ⟨?_, cross⟩
  obtain ⟨q, iq, xq, rd, s, v, hq, hi', h3, h4, Dq⟩ := W.waited D (w := .tempty (ld c) (g / 16 % 2)) (m := g / 16 / 2) ⟨Nat.mod_lt _ (by decide), by unfold ld; omega⟩ hc (fun h => by omega) ⟨hw, by rw [hi]; omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  simp only [Wd.step, Wd.skew] at h4
  refine ⟨q, hq, by simp [Exec.blocks, acc?, Dq.ev, Op.blocks], f, by simp [tcAfterFence, hf.ev],
    W.po Dq.ev hf.ev (.inl ((W.idx Dq hf).2 (lt_at h3 h1 (by omega)))), ?_⟩
  exact CausalPo.base (.of (W.po hf.ev D.ev (.inl hj)) (.inl (by simp [tcgen05, hf.ev, D.ev, hc'])) (allocator_fence hf.ev))

/-- An arrival on TFULL reports the work of the tile. Its implicit before-fence pairs with the reader's after-fence. -/
theorem worked {b1 : Access Loc E .unit} {c' : AsyncOp} {it : Nat} {q1 : E} (D : Doo u x' i' 0 (.issue c') i0) (hw : wp u = 1) (hl : Lead u) (hcm : c'.committed = true) (hx : x'.ph = 1 ∧ x'.n < 64 * (16 * it + 15) + 21) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false)
    (hq : (bars k d runs P ts H).wait (.tfull c (it % 2)) m q1) (hj : it / 2 < m) (hc : u.1.val = ld c) (hin : H.In e (.cell c r q)) (ht : Through H q1 b) : H.BaseCause e b := by
  obtain ⟨u', xa, i1, i2, a, v, h1, h2, hl', hph, hn, D', ha, hp⟩ := W.heard_tfull hq hj
  obtain rfl : u' = u := W.lead_ext hl' hl (by omega) (by omega)
  have hcb : H.CompletedBy e a := Issued.reported ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩
    (by simp [Exec.obj, acc?, he, ho]) hcm (W.po D.ev D'.ev (.inl ((W.idx D D').2 (lt_at hx.1 hph (by omega)))))
    (by simp [asyncOp, D'.ev]) (by simp [issueOf, ha])
  exact W.tc_cross hin hcb.reach (by simp [tcBeforeFence, issueOf, ha, asyncOp, D'.ev]) (.inl rfl) hp ht

/-- A later product reusing the same columns observes the prior loader's TEMPTY arrival. -/
theorem loaded_before {v : Val} (D : Doo t x i 0 (.issue .tcLd) i0) (hw : 3 < wp t) (hc : t.1.val = c) (hg : g < 8 * its k c) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 + o + 4 * p ∧ o < 2 ∧ p < 2) (he : H.ev e = .unit i0 ⟨[.cell c r q], .read .weak (.feed .tmem) v⟩)
    (D' : Doo u x' i' 0 (.issue c') i1) (ht : c'.tcgen05 = true) (hw' : wp u = 1) (hc' : u.1.val = ld c) (hg' : g' < 16 * its k c) (hn' : x'.ph = 1 ∧ 64 * g' + 7 < x'.n) (hlt : g / 8 < g' / 16) (hs : g / 8 % 2 = g' / 16 % 2) : H.BaseCause e i1 := by
  obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.sum_open D' ht hw' hc' hg' hn'
  obtain ⟨xa, ia, a, v1, h2, h3, Da, ho⟩ := W.heard_tempty (u := t) (j := g / 8 / 2) hq1 (by omega) (by rw [hc]) hw
  obtain ⟨f, hp, hf, hpo, -⟩ := W.load_over D hw (by rw [hc]; exact hg) hn he Da rfl (by unfold Entry.at_ Entry.key; rw [h2, h3]; omega)
  have hin : H.In e (.cell c r q) := by simp [Exec.In, Exec.fp, he]
  exact W.tc_cross hin hp hf (.inr hpo) ho hp1

/-- A storer of this block waited for the tile, crossed back through its before-fence, then met the rest of the block at barrier 0. -/
theorem last_work {w : Val} {b1 : Access Loc E .unit} {c' : AsyncOp} {it : Nat}
    (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (D : Doo u x' i' 0 (.issue c') i0) (hw : wp u = 1) (hl : Lead u)
    (hcm : c'.committed = true) (hx : x'.ph = 1 ∧ x'.n < 64 * (16 * it + 15) + 21) (hit : it < its k c)
    (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : u.1.val = ld c) (ht : t.1.val = c) (hin : H.In e (.cell c r q)) : H.BaseCause e b := by
  obtain ⟨v, hv, hv2⟩ := W.storer c (by rw [← ht]; exact W.set.cta t)
  obtain ⟨ya, ia, _, a, hka, Da, ha⟩ := W.zero_all Db (u := v) (hv.trans ht.symm)
  have hg : 8 * it < 8 * its k v.1 := by rw [hv]; omega
  obtain ⟨jf, xf, f, hj, hph, hn, Df⟩ := W.fence_load Da (by omega) hg (by rw [hka]; have := W.past_big v.1; omega)
  obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.tile_open Df hv (by omega) (g := 8 * it) (by omega) ⟨hph, by omega⟩
  rw [show 8 * it / 8 = it by omega] at hq1
  have hpath := path_plain (W.po Df.ev Da.ev (.inl hj)) (.inr ⟨_, _, _, Df.ev⟩) Da.tc
  exact (W.worked D hw hl hcm hx he ho hq1 (by omega) hc hin hp1).path (hpath.trans ha)

/-- A grant comes before all work on the cells. -/
theorem grant_unit {b1 : Access Loc Empty .thread} {b2 : Access Loc E .unit} (D : Doo u x' i' j' (.acc b1) a) (hq : x'.act = .alloc p) (hc : ld u.1 = ld t.1) (D' : Doo t x i 0 (.issue c') i0) (hx : 51 < x.at_ k t.1)
    (cross : ∀ {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E}, Doo t x' i' j' y' b → tcEv y' = false → x'.at_ k t.1 < 52 → H.BasePath b i0) (he : H.ev b = .unit i0 b2) (ho : b2.op.obj = false) : H.BaseCause a b := by
  obtain ⟨yb, ib, w, b0, hib, hk, Db⟩ := W.meet_wait D' (n := 1) (by decide) (by simpa [meetAt] using hx)
  exact ((W.first_wait D (by rw [(W.grant_past D hq).2]; decide) Db hc).path (cross Db rfl (by rw [hk]; simp [meetAt]))).path (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, ho], by simp [issueOf, he]⟩)
end Play
end Lachesis.MoeGemmSecond
