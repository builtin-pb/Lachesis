import Kernels.MoeGemmSecond.Cells

/-! # The uses of a cell are in order -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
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

/-- The start of tile's rounds of a warp that stores: it has waited for the tile's products, and crosses the after-fence. -/
theorem tile_open (D : Doo t x i 0 (.issue .tcLd) i0) (hc : t.1.val = c) (hw : 3 < wp t) (hg : g < 8 * its k c) (hn : x.ph = 1 ∧ 64 * g + 1 < x.n) : (∃ q, (bars k d runs P ts H).wait (.tfull c (g / 8 % 2)) (g / 8 / 2 + 1) q ∧ H.BasePath q i0) ∧
    ∀ {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E}, Doo t x' i' j' y' b → tcEv y' = false → x'.at_ k t.1 < past k t.1 + 64 * (8 * (g / 8)) + 1 → H.BasePath b i0 := by
  subst hc
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 64 * (8 * (g / 8)) + 1, 5 + (if wp t = 4 then 12 else 11) * (8 * (g / 8)), .fence .tcAfter⟩) (in3 k _ _ _ hw (r := 8 * (g / 8)) (by omega) (by
    unfold step3; simp only [show 8 * (g / 8) % 8 = 0 by omega, ↓reduceIte, List.append_assoc]; exact List.mem_append_left _ (.tail _ (.head _)))) rfl (lt_at rfl hn.1 (by simp only; omega))
  have cross {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E} (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hx : x'.at_ k t.1 < past k t.1 + 64 * (8 * (g / 8)) + 1) : H.BasePath b i0 :=
    path_after Df.ev (W.po D'.ev Df.ev (.inl ((W.idx D' Df).2 (by unfold Entry.at_ Entry.key at hx ⊢; simp only; omega)))) (W.po Df.ev D.ev (.inl hj)) (by simp [tcgen05, D.ev, AsyncOp.tcgen05]) (not_allocator (D'.tc.trans hy))
  refine ⟨?_, cross⟩
  obtain ⟨q, iq, xq, s, v, hq, hi, h1, h2, Dq⟩ := W.waited D (w := .tfull t.1 (g / 8 % 2)) (m := g / 8 / 2 + 1) (Nat.mod_lt _ (by decide)) rfl (fun h => by omega) ⟨by omega, g / 8 / 2, rfl, by omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  simp only [Wd.step, Wd.skew] at h2
  exact ⟨q, hq, cross Dq rfl (by unfold Entry.at_ Entry.key; rw [h1, h2]; omega)⟩

/-- A load of cells is over before the next products into them are let in. -/
theorem load_over {v : Val} (D : Doo t x i 0 (.issue .tcLd) i0) (hw : 3 < wp t) (hg : g < 8 * its k t.1) (hn : x.ph = 1 ∧ x.n = 64 * g + 5 + o + 4 * p ∧ o < 2 ∧ p < 2) (he : H.ev e = .unit i0 ⟨[.cell c r q], .read .weak (.feed .tmem) v⟩)
    (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hx' : past k t.1 + 64 * (8 * (g / 8) + 7) + 12 < x'.at_ k t.1) : H.BaseCause e b := by
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D' (x' := ⟨1, 64 * (8 * (g / 8) + 7) + 12, 5 + (if wp t = 4 then 12 else 11) * (8 * (g / 8) + 7) + 8, .fence .tcBefore⟩) (in3 k _ _ _ hw (r := 8 * (g / 8) + 7) (by omega) (by unfold step3; simp [show (8 * (g / 8) + 7) % 8 = 7 by omega])) rfl (lt_of_eq_of_lt (by unfold Entry.at_ Entry.key; ring) hx')
  obtain ⟨js, xs, s, hjs, h1, h2, Ds⟩ : ∃ js xs s, js < jf ∧ xs.ph = 1 ∧ xs.n = 64 * g + 7 + 4 * p ∧ Doo t xs js 2 (.asyncWait (.tc false)) s := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · obtain ⟨js, s, h, Ds⟩ := W.earlier Df (x' := ⟨1, 64 * g + 7, 5 + (if wp t = 4 then 12 else 11) * g + 3, .tcwait (pick [1150, 1196, 1244, 1291, 1339, 1386, 1434, 1482] (g % 8))⟩) (in3 k _ _ _ hw hg (by unfold step3; simp)) (lt_at rfl rfl (by simp only; omega)) (j' := 2) (p := 0) (y' := .asyncWait (.tc false)) (fun r' h => by unfold Is at h; cases h; rfl)
      exact ⟨js, _, s, h, rfl, rfl, Ds⟩
    · obtain ⟨js, s, h, Ds⟩ := W.earlier Df (x' := ⟨1, 64 * g + 11, 5 + (if wp t = 4 then 12 else 11) * g + 7, .tcwait (pick [1160, 1206, 1254, 1301, 1349, 1396, 1444, 1492] (g % 8))⟩) (in3 k _ _ _ hw hg (by unfold step3; simp)) (lt_at rfl rfl (by simp only; omega)) (j' := 2) (p := 0) (y' := .asyncWait (.tc false)) (fun r' h => by unfold Is at h; cases h; rfl)
      exact ⟨js, _, s, h, rfl, rfl, Ds⟩
  have hr : H.ReportedTo e f := Issued.wait_before (w := false) ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩ (by simp [Exec.obj, acc?, he, Op.obj]) Ds.ev Df.ev (W.po D.ev Ds.ev (.inl ((W.idx D Ds).2 (lt_at hn.1 h1 (by omega))))) (W.po Ds.ev Df.ev (.inl hjs))
  obtain ⟨s', h3, h4⟩ := hr
  exact h3.reach.path (h4.trans (path_plain (W.po Df.ev D'.ev (.inl hj)) (.inr ⟨_, _, _, Df.ev⟩) (D'.tc.trans hy)))

/-- A product into columns that a tile's loads still read waits for them. -/
theorem sum_open (D : Doo t x i 0 (.issue c') i0) (hc' : c'.tcgen05 = true) (hw : wp t = 1) (hc : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 6 < x.n) :
    (∃ q, (bars k d runs P ts H).wait (.tempty (ld c) (g / 16 % 2)) (g / 16 / 2) q ∧ H.BasePath q i0) ∧ ∀ {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E}, Doo t x' i' j' y' b → tcEv y' = false → x'.at_ k t.1 < past k t.1 + 64 * g + 6 → H.BasePath b i0 := by
  have h2 : t.1.val % 2 = 0 := by rw [hc]; unfold ld; omega
  have hi : its k t.1 = its k c := W.its_ld (by rw [hc, ld_idem])
  obtain ⟨jf, xf, f, hj, h1, hnf, hf⟩ := W.fence_after D hw h2 (g := g) (by rw [hi]; exact hg) hn
  have cross {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E} (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hx : x'.at_ k t.1 < past k t.1 + 64 * g + 6) : H.BasePath b i0 :=
    path_after hf.ev (W.po D'.ev hf.ev (.inl ((W.idx D' hf).2 (by unfold Entry.at_ Entry.key at hx ⊢; rw [h1, hnf]; omega)))) (W.po hf.ev D.ev (.inl hj)) (by simp [tcgen05, D.ev, hc']) (not_allocator (D'.tc.trans hy))
  refine ⟨?_, cross⟩
  obtain ⟨q, iq, xq, s, v, hq, hi', h3, h4, Dq⟩ := W.waited D (w := .tempty (ld c) (g / 16 % 2)) (m := g / 16 / 2) ⟨Nat.mod_lt _ (by decide), by unfold ld; omega⟩ hc (fun h => by omega) ⟨hw, by rw [hi]; omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  simp only [Wd.step, Wd.skew] at h4
  exact ⟨q, hq, cross Dq rfl (by unfold Entry.at_ Entry.key; rw [h3, h4]; omega)⟩

/-- What is granted before the loops comes before the pair's second meeting is over. -/
theorem first_wait {w : Val} {y1 : Access Loc Empty .thread} (D : Doo u x' i' j' (.acc y1) a) (hx' : x'.at_ k u.1 < 50) (Db : Doo t x i 2 (metW (ld t.1) 1 w) b) (hc : ld u.1 = ld t.1) : H.BaseCause a b := by
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) hc
  exact (BaseCause.of_po_acc (W.po D.ev Da.ev (.inl ((W.idx D Da).2 (by simp [meetAt] at hka; omega)))) D.ev Da.ev).path (hp (by decide))

/-- A grant comes before all work on the cells. -/
theorem grant_unit {b1 : Access Loc Empty .thread} {b2 : Access Loc E .unit} (D : Doo u x' i' j' (.acc b1) a) (hq : x'.act = .alloc p) (hc : ld u.1 = ld t.1) (D' : Doo t x i 0 (.issue c') i0) (hx : 51 < x.at_ k t.1)
    (cross : ∀ {i' j' : Nat} {x' : Entry} {y' : Ev Loc} {b : E}, Doo t x' i' j' y' b → tcEv y' = false → x'.at_ k t.1 < 52 → H.BasePath b i0) (he : H.ev b = .unit i0 b2) (ho : b2.op.obj = false) : H.BaseCause a b := by
  obtain ⟨yb, ib, w, b0, hib, hk, Db⟩ := W.meet_wait D' (n := 1) (by decide) (by simpa [meetAt] using hx)
  exact ((W.first_wait D (by rw [(W.grant_past D hq).2]; decide) Db hc).path (cross Db rfl (by rw [hk]; simp [meetAt]))).path (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, ho], by simp [issueOf, he]⟩)
end Play
end Lachesis.MoeGemmSecond
