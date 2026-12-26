import Kernels.SparseScores.Cells

/-! # The uses of a cell are in order -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- The products of a split after a copy that begins it, or its task. -/
theorem Cp.work {k : KLaunch} {c col B : Nat} (h : Cp k c col B) : ∃ T j, T < its k c ∧ Of k c T j ∧ B < 128 * sj T j + 10 * 0 + 6 ∧ ((B = 128 * hd k c T + 2 ∧ j = pre k c T ∧ col = 384 + 4 * (T % 3)) ∨ 128 * sj T j + 2 < B ∧ ∃ a < 3, col = 396 + 12 * (j % 3) + 4 * a) := by
  rcases h with ⟨T, hT, hs, rfl, rfl⟩ | ⟨T, hT, j, ho, a, ha, rfl, rfl⟩
  · have ho : Of k c T (pre k c T) := ⟨Nat.le_refl _, by rw [pre_succ]; omega⟩
    have h1 := hd_sj ho
    exact ⟨T, pre k c T, hT, ho, by simp only [sj]; omega, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨T, j, hT, ho, by omega, .inr ⟨by omega, a, ha, rfl⟩⟩

theorem sj_past {k : KLaunch} {c T j : Nat} (hi : T < its k c) (ho : Of k c T j) : 128 * sj T j + 128 < past k c := by
  have := ho.lt hi; have h2 : sj T j = 2 * T + 1 + j := rfl; unfold past; omega

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

/-- An access by a unit. -/
def _root_.Lachesis.SparseScores.Pf.IsUnit (H : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) : Prop := ∃ i0 b, H.ev e = .unit i0 b

variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' q r T : Nat} {x x' : Entry} {rc : Rec} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Celt" => Cel k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

/-- What an entry is when its work is known. -/
theorem act_of {a : AsyncOp} (hs : Seen k d runs P ts t i x rc) (hi : H.ev i0 = .own t (t, i) 0 (.issue a)) : x.act.op = some a := by
  obtain ⟨r1, j, hr, hj, -⟩ := W.own hi
  rw [W.in_runs hs.rec_] at hr; cases hr
  have hd := hs.is
  unfold Is at hd
  generalize x.act = a at hd
  cases hd
  case tcld => rcases j with _ | j <;> simp at hj; exact congrArg some hj
  case cp => have := List.mem_of_getElem? hj; simp at this; exact congrArg some this.2.symm
  case mma => rcases j with _ | j <;> simp at hj; exact congrArg some hj
  case commit => rcases j with _ | j <;> simp at hj; exact congrArg some hj
  case load => rcases j with _ | j <;> simp at hj; exact congrArg some hj
  all_goals (exfalso; first | (rcases j with _ | _ | j <;> simp [met] at hj; done) | (have := List.mem_of_getElem? hj; simp at this))

/-- Two units of one record, by their numbers. -/
theorem unit_same {b1 b2 : Access Loc E .unit} (hs : Seen k d runs P ts t i x rc) (h1 : H.ev i0 = .own t (t, i) 0 y) (e1 : H.ev a = .unit i0 b1) (h2 : H.ev i1 = .own t (t, i) 0 y') (e2 : H.ev b = .unit i1 b2) :
    ∃ (u u' j j' : Nat) (b0 b0' : Access Loc Nat .unit), UAcc k t.1 (wp t) (ln t) x.act u j b0 ∧ UAcc k t.1 (wp t) (ln t) x.act u' j' b0' ∧ b1.fp = b0.fp ∧ b2.fp = b0'.fp ∧ (u = u' → i0 = i1) := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  have key {i0 a : E} {b1 : Access Loc E .unit} {y : Ev Loc} (h1 : H.ev i0 = .own t (t, i) 0 y) (e1 : H.ev a = .unit i0 b1) : ∃ u j b0, UAcc k t.1 (wp t) (ln t) x.act u j b0 ∧ b1.fp = b0.fp ∧ name i0 = .own t i 0 u := by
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

/-! ## Hands -/

/-- A lane's loads of a split's sums come after its products are committed. -/
theorem load_open (D : Doo t x i 0 (.issue .tcLd) i0) (hc : t.1.val = c) (hw : wp t < 12) (hi : T < its k c) (ho : Of k c T j) (hn : x.ph = 1 ∧ 128 * sj T j + 1 < x.n) : (∃ q, Waits (.sFull c (wp t / 4)) (j + 1) q ∧ H.BasePath q i0) ∧ ∃ xf jf f, xf.ph = 1 ∧ jf < i ∧ Doo t xf jf 0 (.fence .tcAfter) f := by
  subst hc
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 128 * sj T j + 1, 4 + 16 * j, .fence .tcAfter⟩) (in0s hw hi ho (by unfold split0; simp)) rfl (lt_at rfl hn.1 hn.2)
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited Df (w := .sFull t.1 (wp t / 4)) (m := j + 1) (y0 := ⟨1, 128 * sj T j, 0, .ptr⟩) (by change wp t / 4 < 3; omega) (fun h => by omega) ⟨rfl, rfl, hw, rfl, j, rfl, T, hi, ho, rfl⟩ (fun _ => by dsimp only; omega) (by dsimp only; omega)
  exact ⟨⟨q, hq, W.to_tc Dq Df D hi hj rfl⟩, _, jf, f, rfl, hj, Df⟩

/-- Work of a split's third comes after the lanes have let the last split's sums go. -/
theorem sum_open {c' : AsyncOp} (D : Doo t x i 0 (.issue c') i0) (hc' : c'.tcgen05 = true) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hi : T < its k c) (ho : Of k c T j) (hg : g < 3) (hn : x.ph = 1 ∧ 128 * sj T j + 10 * g + 2 < x.n) : (∃ q, Waits (.sFree c g) j q ∧ H.BasePath q i0) ∧ ∃ xf jf f, xf.ph = 1 ∧ jf < i ∧ Doo t xf jf 0 (.fence .tcAfter) f := by
  subst hc
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (fence15 hw hl hi ho hg) rfl (lt_at rfl hn.1 hn.2)
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited Df (w := .sFree t.1 g) (m := j) (y0 := ⟨1, 128 * sj T j + 10 * g + 1, 0, .ptr⟩) hg (fun _ _ => hl) ⟨rfl, rfl, hw, T, hi, ho, rfl⟩ (fun _ => by dsimp only; omega) (by dsimp only; omega)
  exact ⟨⟨q, hq, W.to_tc Dq Df D hi hj hc'⟩, _, jf, f, rfl, hj, Df⟩

/-- Work of Tensor Memory is over at the commits behind it. -/
theorem sum_over {b1 : Access Loc E .unit} {c' : AsyncOp} (D : Doo t x i 0 (.issue c') i0) (hcm : c'.committed = true) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (ho : Of k c T j) (hx : x.ph = 1 ∧ x.n < 128 * sj T j + 10 * g + 10) (he : H.ev e = .unit i0 b1) (hob : b1.op.obj = false)
    (hq : Waits (.sFull c g) m a) (hj : j < m) : H.BaseCause e a := by
  obtain ⟨u, xa, i2, i', i1, a', v, h1, h2, h3, h4, h5, h6, h7, D', ha, -, hp⟩ := W.heard_sum hq hj
  obtain rfl := lead_ext hl h3 (hc.trans h1.symm) (hw.trans h2.symm)
  obtain rfl := ho.unique h6
  exact (W.committed D hcm he hob D' ha (lt_at hx.1 h4 (by omega))).reach.path hp

/-- What stands in or behind the loops, past the number `n`, where that is phase 1's. -/
theorem lt_past (hn : n < past k c) (hx : x.ph = 1) (hx1 : x.n = n) (h : 1 ≤ x'.ph) (h' : x'.ph = 1 → n < x'.n) : x.at_ k c < x'.at_ k c := by
  unfold Entry.at_ Entry.key; rw [hx, hx1]
  rcases Nat.lt_or_ge 1 x'.ph with h2 | h2
  · have : 2 * past k c ≤ x'.ph * past k c := Nat.mul_le_mul_right _ h2
    omega
  · have h1 : x'.ph = 1 := by omega
    rw [h1]; have := h' h1; omega

/-- A lane's load is over before the next products are let in. -/
theorem load_over {v : Val} (D : Doo t x i 0 (.issue .tcLd) i0) (hw : wp t < 12) (hi : T < its k t.1) (ho : Of k t.1 T j) (hn : x.ph = 1 ∧ x.n = 128 * sj T j + 2 + 2 * o + o / 4 ∧ o < 8) (he : H.ev e = .unit i0 ⟨[.cell c r q], .read .weak (.feed .tmem) v⟩)
    (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (hph : 1 ≤ x'.ph) (hx' : x'.ph = 1 → 128 * sj T j + 20 < x'.n) : H.BaseCause e b := by
  have hsp := sj_past hi ho
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D' (x' := ⟨1, 128 * sj T j + 20, 4 + 16 * j + 16, .fence .tcBefore⟩) (in0s hw hi ho (by unfold split0; simp)) rfl (W.lt_past (n := 128 * sj T j + 20) (by omega) rfl rfl hph hx')
  obtain ⟨xs, js, s, hjs, h1, h2, Ds⟩ : ∃ xs js s, js < jf ∧ xs.ph = 1 ∧ xs.n = 128 * sj T j + 2 + 2 * o + o / 4 + 1 ∧ Doo t xs js 2 (.asyncWait (.tc false)) s := by
    obtain ⟨js, s, h, Ds⟩ := W.earlier Df (x' := ⟨1, 128 * sj T j + 2 + 2 * o + o / 4 + 1, 4 + 16 * j + 2 * o + 1, .tcwait (pick (([[1082, 1325, 1584], [1108, 1351, 1610], [1134, 1377, 1636], [1160, 1403, 1662], [1201, 1445, 1705], [1227, 1471, 1731], [1253, 1497, 1757], [1279, 1523, 1783]] : List (List Nat)).getD o []) (copyOf k t.1 T j) + 1)⟩) (in0s hw hi ho (by
      have := hn.2.2
      interval_cases o <;> (unfold split0 take_; simp))) (lt_at rfl rfl (by have := hn.2.2; simp only; omega)) (j' := 2) (p := 0) (y' := .asyncWait (.tc false)) (fun r' h => by unfold Is at h; cases h; rfl)
    exact ⟨_, js, s, h, rfl, rfl, Ds⟩
  obtain ⟨s', h3, h4⟩ : H.ReportedTo e f := Issued.wait_before (w := false) ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩ (by simp [Exec.obj, acc?, he, Op.obj]) Ds.ev Df.ev (W.po D.ev Ds.ev (.inl ((W.idx D Ds).2 (lt_at hn.1 h1 (by omega))))) (W.po Ds.ev Df.ev (.inl hjs))
  exact h3.reach.path (h4.trans (path_plain (W.po Df.ev D'.ev (.inl hj)) (.inr ⟨_, _, _, Df.ev⟩) (D'.tc.trans hy)))

/-- A warp that reads sums, in block `c`. -/
theorem reader (hc : c < 148) (hg : g < 3) : ∃ u : Thread k, u.1.val = c ∧ wp u = 4 * g := by
  obtain ⟨u, h1, h2⟩ := W.thread c (128 * g) hc (by omega)
  exact ⟨u, h1, by change u.2.val / 32 = _; omega⟩

/-- Work whose commit a reading lane has waited for comes before what that lane does next. -/
theorem told {b1 : Access Loc E .unit} {c' : AsyncOp} (D : Doo t x i 0 (.issue c') i0) (hcm : c'.committed = true) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hi : T < its k c) (ho : Of k c T j) (hg : g < 3) (hx : x.ph = 1 ∧ x.n < 128 * sj T j + 10 * g + 10) (he : H.ev e = .unit i0 b1) (hob : b1.op.obj = false)
    (hu : u.1.val = c) (hwu : wp u = 4 * g) (D' : Doo u x' i' j' y' b) (hy : tcEv y' = false) (hph : 1 ≤ x'.ph) (hx' : x'.ph = 1 → 128 * sj T j < x'.n) : H.BaseCause e b := by
  subst hu
  obtain ⟨q, iq, xq, v, hq, hiq, -, -, Dq, -⟩ := W.waited D' (w := .sFull u.1 g) (m := j + 1) (y0 := ⟨1, 128 * sj T j, 0, .ptr⟩) hg (fun h => by omega) ⟨rfl, rfl, by omega, by omega, j, rfl, T, hi, ho, rfl⟩ hx' hph
  exact (W.sum_over D hcm hw hl hc ho hx he hob hq (Nat.lt_succ_self _)).path (W.path Dq D' (.inl hiq) rfl hy)

/-- A copy of scales is over before the next one to its columns is issued. -/
theorem cp_lt {b1 : Access Loc E .unit} {col : Nat} (D : Doo t x i 0 (.issue (.tcCp true)) i0) (D' : Doo t x' i' 0 (.issue (.tcCp true)) i1) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hc8 : c < 148) (hn : x.ph = 1 ∧ Cp k c col x.n) (hn' : x'.ph = 1 ∧ Cp k c col x'.n) (h : x.n < x'.n)
    (he : H.ev e = .unit i0 b1) (hob : b1.op.obj = false) : H.BaseCause e i1 := by
  obtain ⟨T, j, hT, ho, hB, h1⟩ := hn.2.work
  obtain ⟨T', j', hT', ho', hB', h1'⟩ := hn'.2.work
  obtain ⟨u, hu, hwu⟩ := W.reader (g := 0) hc8 (by decide)
  have hs := hd_sj ho; have hs' := hd_sj ho'
  rcases h1 with ⟨h2, h3, h4⟩ | ⟨h2, o, h3, h4⟩ <;> rcases h1' with ⟨h2', h3', h4'⟩ | ⟨h2', o', h3', h4'⟩
  · have hlt : T < T' := by
      rcases Nat.lt_trichotomy T T' with h | rfl | h
      · exact h
      · omega
      · have := hd_lt (k := k) (c := c) h; have := hd_tl (k := k) (c := c) (i := T'); omega
    obtain ⟨q', hq', hp'⟩ := W.used_q D' rfl hc hw hl hT' ⟨hn'.1, by omega⟩
    obtain ⟨q2, hq2, hp2⟩ := W.filledQ_full hq' (Nat.lt_succ_self _)
    obtain ⟨xa, ia, a, ya, h5, h6, h7, Da, hy, hp⟩ := W.heard_free hq2 (j := T / 3) (by omega) hu (by omega)
    rw [show 3 * (T / 3) + T' % 3 = T by omega] at h6 h7
    exact (W.told D rfl hw hl hc hT ho (g := 0) (by decide) ⟨hn.1, by omega⟩ he hob hu (by omega) Da hy (by omega) (fun _ => by simp only [sj]; omega)).path ((hp.trans hp2).trans hp')
  · omega
  · omega
  · have hj : j < j' := by
      rcases Nat.lt_trichotomy j j' with h | rfl | h
      · exact h
      · obtain rfl := ho.unique ho'
        rcases hn.2 with ⟨T1, -, -, e1, -⟩ | ⟨T1, hT1, j1, ho1, a1, ha1, e1, e2⟩ <;> rcases hn'.2 with ⟨T2, -, -, e1', -⟩ | ⟨T2, hT2, j2, ho2, a2, ha2, e1', e2'⟩ <;> omega
      · have := sj_lt ho' ho h; omega
    obtain ⟨⟨q', hq', hp'⟩, -⟩ := W.sum_open D' rfl hw hl hc hT' ho' (g := 0) (by decide) ⟨hn'.1, by omega⟩
    obtain ⟨xa, ia, i2, a, ya, h5, h6, h7, h8, Da, hy, -, hp⟩ := W.heard_read hq' hj hu (by omega) (by omega)
    obtain rfl := ho.unique h7
    exact (W.told D rfl hw hl hc hT ho (g := 0) (by decide) ⟨hn.1, by omega⟩ he hob hu (by omega) Da hy (by omega) (fun _ => by omega)).path (hp.trans hp')

/-! ## The grant and the free -/

/-- The issue of work on cells, with an after-fence before it in the loops. -/
theorem cel_issue (h : Celt c r q e) (hu : IsUnit H e) : ∃ t x i i0 c' b2 xf jf f, Doo t x i 0 (.issue c') i0 ∧ c'.tcgen05 = true ∧ t.1.val = c ∧ H.ev e = .unit i0 b2 ∧ b2.op.obj = false ∧ xf.ph = 1 ∧ jf < i ∧ Doo t xf jf 0 (.fence .tcAfter) f := by
  obtain ⟨i9, b9, h9⟩ := hu
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | sum D hw hl hc hm he hq hb =>
    obtain ⟨-, xf, jf, f, h1, h2, h3⟩ := W.sum_open D rfl hw hl hc hm.task hm.of hm.third ⟨hm.ph, by have := hm.at_; omega⟩
    exact ⟨_, _, _, _, _, _, xf, jf, f, D, rfl, hc, he, by rcases hb with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl, h1, h2, h3⟩
  | scale D hw hl hc hm he hr hq hb =>
    obtain ⟨-, xf, jf, f, h1, h2, h3⟩ := W.sum_open D rfl hw hl hc hm.task hm.of hm.third ⟨hm.ph, by have := hm.at_; omega⟩
    exact ⟨_, _, _, _, _, _, xf, jf, f, D, rfl, hc, he, by obtain ⟨_, h⟩ := hb; rw [h]; rfl, h1, h2, h3⟩
  | @cp t _ _ _ _ _ _ D hw hl hc hn he hq hb hw4 hf =>
    obtain ⟨T, j, hT, ho, hB, h1⟩ := hn.2.work
    subst hc
    rcases h1 with ⟨h2, -, -⟩ | ⟨h2, -⟩
    · obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 128 * hd k t.1 T + 1, 5, .fence .tcAfter⟩) (in15h hw hl hT (by unfold head15; simp)) rfl (lt_at rfl hn.1 (by dsimp only; omega))
      exact ⟨_, _, _, _, _, _, _, jf, f, D, rfl, rfl, he, by obtain ⟨_, h⟩ := hb; rw [h]; rfl, rfl, hj, Df⟩
    · obtain ⟨-, xf, jf, f, h1, h2, h3⟩ := W.sum_open D rfl hw hl rfl hT ho (g := 0) (by decide) ⟨hn.1, by omega⟩
      exact ⟨_, _, _, _, _, _, xf, jf, f, D, rfl, rfl, he, by obtain ⟨_, h⟩ := hb; rw [h]; rfl, h1, h2, h3⟩
  | load D hw hc hi ho hn he hq =>
    obtain ⟨-, xf, jf, f, h1, h2, h3⟩ := W.load_open D hc hw hi ho ⟨hn.1, by omega⟩
    exact ⟨_, _, _, _, _, _, xf, jf, f, D, rfl, hc, he, rfl, h1, h2, h3⟩

omit W in
theorem key_inj {x y : Entry} (hx : x ∈ plan t) (hy : y ∈ plan t) (h : x.at_ k t.1 = y.at_ k t.1) : x = y := by
  have hs := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (ln t)).1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  have hp := List.pairwise_iff_getElem.1 (show (plan t).Pairwise _ from hs)
  rcases Nat.lt_trichotomy i j with h' | rfl | h'
  · have := hp i j hi hj h'; unfold Entry.at_ at h; omega
  · rfl
  · have := hp j i hj hi h'; unfold Entry.at_ at h; omega
/-- What stands at the end's barrier is of the last phase. -/
theorem ph_late (D : Doo t x i j y e) (hw : wp t < 12) (h : x.at_ k t.1 = 2 * past k t.1) : x.ph = 2 := by
  obtain ⟨⟨_, hs⟩, -⟩ := D
  have hm : (⟨2, 0, 4 + 16 * Pf.pre k t.1 (its k t.1), .bar 1840 8 384⟩ : Entry) ∈ plan t := by unfold plan prog; rw [ite_eq_left hw]; exact List.mem_append_right _ (.head _)
  rw [key_inj hs.mem hm (h.trans (by unfold Entry.at_ Entry.key; simp))]

/-- Work on the cells comes after their grant. -/
theorem cel_first (hb : Celt c r q b) (hu : IsUnit H b) {b1 : Access Loc Empty .thread} (D : Doo u x' i' j' (.acc b1) a) (hq : x'.act = .alloc p) (hc : u.1.val = c) : H.BaseCause a b := by
  obtain ⟨t, x, i, i0, c', b2, xf, jf, f, D', ht, hct, he, ho, h1, h2, Df⟩ := W.cel_issue hb hu
  obtain ⟨⟨_, hs⟩, -⟩ := id D
  obtain ⟨-, h3, h4⟩ := at_alloc (W.st hs) hq
  obtain ⟨x2, i2, y2, a2, x3, i3, v3, n3, q3, h5, D2, h6, h7, h8, D3, -, hp⟩ := W.gate (t := u) Df false (Fin.ext (hc.trans hct.symm)) nofun nofun (by
    have := W.ph_key (t := t) h1; unfold Entry.at_ bkey; simp; omega)
  refine ((BaseCause.of_po_acc (W.po D.ev D2.ev (.inl ((W.idx D D2).2 (by rw [h5]; unfold Entry.at_ Entry.key bkey; rw [h3, h4]; simp)))) D.ev D2.ev).path hp).path ?_
  exact (W.to_tc D3 Df D' h8 h2 ht).trans (W.from_issue he ho)

/-- What the lanes of a warp that scores come to at the end comes before the free. -/
theorem to_free {y1 : Access Loc Empty .thread} (D' : Doo t x' i' j' (.acc y1) f) (hx : x'.act = .dealloc p) (hy : tcEv (.acc y1) = true) (hc : u.1 = t.1) (hw : wp u < 12)
    (hout : ∀ {xa : Entry} {ia ja : Nat} {ya : Ev Loc} {a : E}, Doo u xa ia ja ya a → tcEv ya = false → 1 ≤ xa.ph → (xa.ph = 1 → past k u.1 ≤ xa.n) → H.BaseCause e a) : H.BaseCause e f := by
  obtain ⟨⟨_, hs'⟩, -⟩ := id D'
  obtain ⟨hw0, h2, h3⟩ := at_free (W.st hs') hx
  obtain ⟨x2, i2, y2, a, x3, i3, v3, n3, q, h4, D2, h5, h6, h7, D3, -, hp⟩ := W.gate (t := u) D' true hc (fun _ => hw) (fun _ => by omega) (by unfold Entry.at_ Entry.key bkey; rw [h2, h3]; simp)
  have h4' : x2.at_ k u.1 = 2 * past k u.1 := h4
  refine ((hout D2 h5 (by have := W.ph_late D2 hw h4'; omega) fun h => ?_).path hp).path (CausalPo.base ⟨W.po D3.ev D'.ev (.inl h7), not_allocator (D3.tc.trans rfl), .inr (.inr (.inr ?_))⟩)
  · have := W.ph_late D2 hw h4'; omega
  · simp [Exec.allocator, D'.tc, hy, acc?, D'.ev]

/-- Work on the cells comes before the free. -/
theorem cel_last (ha : Celt c r q a) (hu : IsUnit H a) {b1 : Access Loc Empty .thread} (D : Doo t x i j (.acc b1) b) (hq : x.act = .dealloc p) (hy : tcEv (.acc b1) = true) (hc : t.1.val = c) (hc8 : c < 148) : H.BaseCause a b := by
  obtain ⟨i9, b9, h9⟩ := hu
  have go {v : Thread k} {x1 : Entry} {i1 T1 j1 g1 : Nat} {c' : AsyncOp} {i2 : E} {b2 : Access Loc E .unit} (D1 : Doo v x1 i1 0 (.issue c') i2) (hcm : c'.committed = true) (hw : wp v = 15) (hl : Lead v) (hcv : v.1.val = c) (hi : T1 < its k c) (ho : Of k c T1 j1) (hg : g1 < 3)
      (hx : x1.ph = 1 ∧ x1.n < 128 * sj T1 j1 + 10 * g1 + 10) (he : H.ev a = .unit i2 b2) (hob : b2.op.obj = false) : H.BaseCause a b := by
    obtain ⟨u, hu1, hu2⟩ := W.reader hc8 hg
    refine W.to_free D hq hy (u := u) (Fin.ext (hu1.trans hc.symm)) (by omega) fun D2 h1 h2 h3 => W.told D1 hcm hw hl hcv hi ho hg hx he hob hu1 hu2 D2 h1 h2 fun h => ?_
    have := h3 h; have := sj_past hi ho; rw [hu1] at *; omega
  cases ha with
  | grant D' => rw [D'.ev] at h9; cases h9
  | free D' => rw [D'.ev] at h9; cases h9
  | sum D' hw hl hct hm he hq' hb => exact go D' rfl hw hl hct hm.task hm.of hm.third ⟨hm.ph, by have := hm.at_; have := hm.num; omega⟩ he (by rcases hb with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl)
  | scale D' hw hl hct hm he hr' hq' hb => exact go D' rfl hw hl hct hm.task hm.of hm.third ⟨hm.ph, by have := hm.at_; have := hm.num; omega⟩ he (by obtain ⟨_, h⟩ := hb; rw [h]; rfl)
  | cp D' hw hl hct hn he hq' hb hw4 hf =>
    obtain ⟨T, j, hT, ho, hB, -⟩ := hn.2.work
    exact go D' rfl hw hl hct hT ho (g1 := 0) (by decide) ⟨hn.1, by omega⟩ he (by obtain ⟨_, h⟩ := hb; rw [h]; rfl)
  | @load v _ _ _ _ _ _ _ D' hw hct hi ho hn he hq' =>
    subst hct
    refine W.to_free D hq hy (u := v) (Fin.ext hc.symm) hw fun D2 h1 h2 h3 => W.load_over D' hw hi ho hn he D2 h1 h2 fun h => ?_
    have := h3 h; have := sj_past hi ho; omega

/-! ## Two uses -/

omit W in
theorem uacc_cp {o col u j c w l : Nat} {b : Access Loc Nat .unit} {c1 r1 q1 : Nat} (h : UAcc k c w l (.cp o col) u j b) (hl : Loc.cell c1 r1 q1 ∈ b.fp) : u = r1 / 32 := by
  cases h with
  | cpS _ _ hs => obtain ⟨_, h, -⟩ := mem_by.1 (hs _ hl); rw [sm_eq] at h; cases h
  | cpW hq =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨r2, hr2, j2, hj2, h⟩ := hl; cases h; omega

/-- The freeing comes after the grant. -/
theorem grant_free {b1 b2 : Access Loc Empty .thread} (D : Doo t x i j (.acc b1) a) (hx : x.act = .alloc o) (D' : Doo u x' i' j' (.acc b2) b) (hx' : x'.act = .dealloc p) (hy : tcEv (.acc b2) = true) (hc : t.1.val = u.1.val) : H.BaseCause a b := by
  obtain ⟨⟨_, hs⟩, -⟩ := id D; obtain ⟨⟨_, hs'⟩, -⟩ := id D'
  obtain ⟨h1, h2, h3⟩ := at_alloc (W.st hs) hx
  obtain ⟨h1', h2', h3'⟩ := at_free (W.st hs') hx'
  obtain ⟨x2, i2, y2, a2, x3, i3, v3, n3, q3, h5, D2, h6, h7, h8, D3, -, hp⟩ := W.gate (t := t) D' false (Fin.ext hc) nofun nofun (by
    unfold Entry.at_ Entry.key bkey; rw [h2']; have : 1280 ≤ past k u.1 := by unfold past; omega
    simp; omega)
  refine ((BaseCause.of_po_acc (W.po D.ev D2.ev (.inl ((W.idx D D2).2 (by rw [h5]; unfold Entry.at_ Entry.key bkey; rw [h2, h3]; simp)))) D.ev D2.ev).path hp).trans ?_
  refine BasePath.along (CausalPo.base ⟨W.po D3.ev D'.ev (.inl h8), not_allocator (D3.tc.trans rfl), .inr (.inr (.inr ?_))⟩) _
  simp [Exec.allocator, D'.tc, hy, acc?, D'.ev]
end Play
end Lachesis.SparseScores.Pf
