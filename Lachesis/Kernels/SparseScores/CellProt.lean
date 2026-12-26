import Kernels.SparseScores.CellOrder
import Proofs.Kit.Allocator.History

/-! # The cells are protected -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' q r T B : Nat} {x x' : Entry} {rc : Rec} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Celt" => Cel k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

/-- A product's one issue. -/
theorem mma_one {d1 d2 : Nat} {s1 s2 : Nat × Nat} (D : Doo t x i 0 (.issue (.mma d1 s1)) i0) (D' : Doo t x' i' 0 (.issue (.mma d2 s2)) i1) (hp : x.ph = x'.ph) (hn : x.n = x'.n) : i0 = i1 := by
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hp, hn])
  have hop := W.act_of hs e1
  have hd := hs.is
  unfold Is at hd
  generalize x.act = a at hop hd
  cases hd <;> simp [Act.op] at hop
  exact W.only hs rfl e1 e2

/-- A block's cells are freed once. -/
theorem free_one {p' : Nat} {v v' : Val} (D : Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩) a) (hq : x.act = .dealloc p) (h0 : ln t = 0) (hct : t.1.val = c) (D' : Doo u x' i' 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v'⟩) b) (hq' : x'.act = .dealloc p') (h0' : ln u = 0) (hct' : u.1.val = c) : a = b := by
  obtain ⟨⟨rc, hs⟩, h1⟩ := D; obtain ⟨⟨rc', hs'⟩, h2⟩ := D'
  have e1 := at_free (W.st hs) hq; have e2 := at_free (W.st hs') hq'
  obtain rfl := thr_ext (hct.trans hct'.symm) (e1.1.trans e2.1.symm) (h0.trans h0'.symm)
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [e1.2.1, e1.2.2, e2.2.1, e2.2.2])
  obtain ⟨m, m', b1, b2, b3⟩ := W.index_eq hs h1 h2
  refine b3 ?_
  have hcl : [Loc.alloc t.1 1] ≠ cells c := fun h => by
    have : Loc.alloc t.1 1 ∈ cells c := by rw [← h]; exact .head _
    obtain ⟨_, -, _, -, h⟩ := mem_cells.1 this; cases h
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd with
  | dealloc => rcases m with _ | _ | m <;> rcases m' with _ | _ | m' <;> simp [met, h0, hcl] at b1 b2 ⊢

/-- **Two uses of a cell, one a write, are in order.** -/
theorem cel_order (ha : Celt c r q a) (hb : Celt c r q b) (hla : H.In a (.cell c r q)) (hlb : H.In b (.cell c r q)) (hw : H.Writes a) (hne : a ≠ b) (hu : H.SameUnit a b → (H.operand? b).any (· != .acc)) (hc : c < 148) : H.BaseCause a b ∨ H.BaseCause b a := by
  have ov : H.Overlap a b := ⟨_, hla, hlb⟩
  have one {i0 : E} {b1 b2 : Access Loc E .unit} (h1 : H.ev a = .unit i0 b1) (h2 : H.ev b = .unit i0 b2) (hno : b2.op.operand?.any (· != .acc) = false) : False := by
    have := hu ⟨_, by simp [issueOf, h1]; rfl, by simp [issueOf, h2]⟩
    simp only [operand?, acc?, h2, Option.bind_some, hno] at this; cases this
  have ug {e : E} {i0 : E} {b1 : Access Loc E .unit} (h : H.ev e = .unit i0 b1) : IsUnit H e := ⟨_, _, h⟩
  have ha' := ha; have hb' := hb
  cases ha with
  | @grant t x i n v p D hq h0 hct =>
    cases hb with
    | @grant t' x' i' n' v' p' D' hq' h0' hct' =>
      exfalso
      obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
      have h1 := at_alloc (W.st hs) hq; have h2 := at_alloc (W.st hs') hq'
      obtain rfl := thr_ext (hct.trans hct'.symm) (h1.1.trans h2.1.symm) (h0.trans h0'.symm)
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2])
      have hd := hs.is
      unfold Is at hd; rw [hq] at hd
      cases hd with
      | allocLane hl => exact hl h0
      | allocLead => exact hne (W.only hs rfl e1 e2)
    | free D' hq' h0' hct' => exact .inl (W.grant_free D hq D' hq' rfl (hct.trans hct'.symm))
    | sum _ _ _ _ _ he | scale _ _ _ _ _ he | cp _ _ _ _ _ he | load _ _ _ _ _ _ he => exact .inl (W.cel_first hb' (ug he) D hq hct)
  | @free t x i v p D hq h0 hct =>
    cases hb with
    | grant D' hq' h0' hct' => exact .inr (W.grant_free D' hq' D hq rfl (hct'.trans hct.symm))
    | @free t' x' i' v' p' D' hq' h0' hct' =>
      exact (hne (W.free_one D hq h0 hct D' hq' h0' hct')).elim
    | sum _ _ _ _ _ he | scale _ _ _ _ _ he | cp _ _ _ _ _ he | load _ _ _ _ _ _ he => exact .inr (W.cel_last hb' (ug he) D hq rfl hct hc)
  | @sum t x i i0 T j g n b1 D hw1 hl hct hm he hq hb1 =>
    obtain ⟨m, hop⟩ : ∃ m, b1.op = .write .weak m := by
      rcases hb1 with h | ⟨-, v, h⟩
      · exact h
      · simp [Exec.Writes, acc?, he, h, Op.writes] at hw
    cases hb with
    | grant D' hq' h0' hct' => exact .inr (W.cel_first ha' (ug he) D' hq' hct')
    | free D' hq' h0' hct' => exact .inl (W.cel_last ha' (ug he) D' hq' rfl hct' hc)
    | @sum t' x' i' i0' T' j' g' n' b1' D' hw' hl' hct' hm' he' hq' hb1' =>
      obtain rfl := lead_ext hl hl' (hct.trans hct'.symm) (hw1.trans hw'.symm)
      obtain rfl : g = g' := by omega
      have hop' : b1'.op.operand? = none ∨ b1'.op.operand? = some .acc := by rcases hb1' with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> simp [Op.operand?]
      have hop1 : b1.op.operand? = none := by rw [hop]; rfl
      rcases Nat.lt_trichotomy x.n x'.n with h | h | h
      · exact .inl (W.piped D D' (lt_at hm.ph hm'.ph h) he he' (by rcases hop' with h | h <;> rw [hop1, h] <;> simp [pipes]) nofun).reach
      · obtain rfl := W.mma_one D D' (hm.ph.trans hm'.ph.symm) h
        exact (one he he' (by rcases hop' with h | h <;> rw [h] <;> rfl)).elim
      · exact .inr (W.piped D' D (lt_at hm'.ph hm.ph h) he' he (by rcases hop' with h | h <;> rw [hop1, h] <;> simp [pipes]) nofun).reach
    | scale D' hw' hl' hct' hm' he' hr' hq' hb1' => have := hm.third; omega
    | cp D' hw' hl' hct' hn' he' hq' hb1' hw4' hf' => have := hm.third; omega
    | @load t' x' i' i0' T' j' o v' D' hw' hct' hi' ho' hn' he' hq' =>
      have hob : b1.op.obj = false := by rw [hop]; rfl
      obtain rfl : g = wp t' / 4 := by omega
      have h1 := hm.at_; have h2 := hm.num
      by_cases hle : j ≤ j'
      · left
        obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.load_open D' hct' hw' hi' ho' ⟨hn'.1, by omega⟩
        exact ((W.sum_over D rfl hw1 hl hct hm.of ⟨hm.ph, by omega⟩ he hob hq1 (by omega)).path hp1).path (W.from_issue he' rfl)
      · right
        obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.sum_open D rfl hw1 hl hct hm.task hm.of hm.third ⟨hm.ph, by omega⟩
        obtain ⟨xa, ia, i2, a1, ya, h3, h4, h5, h6, Da, hy, -, hp⟩ := W.heard_read hq1 (j := j') (by omega) hct' hw' rfl
        obtain rfl := ho'.unique h5
        subst hct'
        exact ((W.load_over D' hw' hi' ho' hn' he' Da hy (by omega) (fun _ => by omega)).path (hp.trans hp1)).path (W.from_issue he hob)
  | scale D hw1 hl hct hm he hr hq hb1 => obtain ⟨_, h⟩ := hb1; simp [Exec.Writes, acc?, he, h, Op.writes] at hw
  | load D hw1 hct hi ho hn he hq => simp [Exec.Writes, acc?, he, Op.writes] at hw
  | @cp t x i i0 col w b1 D hw1 hl hct hn he hq hb1 hw4 hf =>
    obtain ⟨s1, hop⟩ := id hb1
    have hop1 : b1.op.operand? = none := by rw [hop]; rfl
    have hob : b1.op.obj = false := by rw [hop]; rfl
    cases hb with
    | grant D' hq' h0' hct' => exact .inr (W.cel_first ha' (ug he) D' hq' hct')
    | free D' hq' h0' hct' => exact .inl (W.cel_last ha' (ug he) D' hq' rfl hct' hc)
    | sum D' hw' hl' hct' hm' he' hq' hb1' => have := hm'.third; omega
    | load D' hw' hct' hi' ho' hn' he' hq' => omega
    | @scale t' x' i' i0' T' j' g' n' col' b1' D' hw' hl' hct' hm' he' hr' hq' hb1' =>
      obtain rfl := lead_ext hl hl' (hct.trans hct'.symm) (hw1.trans hw'.symm)
      obtain ⟨v', hop'⟩ := hb1'
      have hop2 : b1'.op.operand? = some .tmem := by rw [hop']; rfl
      rcases Nat.lt_trichotomy x.n x'.n with h | h | h
      · exact .inl (W.piped D D' (lt_at hn.1 hm'.ph h) he he' (by rw [hop1, hop2]; rfl) fun _ => ov).reach
      · exfalso
        have h1 := hm'.at_; have h2 := hm'.num; have h3 : g' = 0 ∨ g' = 1 ∨ g' = 2 := by have := hm'.third; omega
        have h4 : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3 := by omega
        rcases hn.2 with ⟨T1, -, -, -, e1⟩ | ⟨T1, -, j1, -, a1, ha1, -, e1⟩ <;> rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl | rfl <;> omega
      · exact .inr (W.piped D' D (lt_at hm'.ph hn.1 h) he' he (by rw [hop1, hop2]; rfl) nofun).reach
    | @cp t' x' i' i0' col' w' b1' D' hw' hl' hct' hn' he' hq' hb1' hw4' hf' =>
      obtain rfl := lead_ext hl hl' (hct.trans hct'.symm) (hw1.trans hw'.symm)
      obtain ⟨s1', hop'⟩ := hb1'
      have hob' : b1'.op.obj = false := by rw [hop']; rfl
      have four {col B : Nat} (h : Cp k c col B) : col % 4 = 0 := by rcases h with ⟨T1, -, -, e1, -⟩ | ⟨T1, -, j1, -, a1, ha1, e1, -⟩ <;> omega
      obtain rfl : col = col' := by have := four hn.2; have := four hn'.2; omega
      rcases Nat.lt_trichotomy x.n x'.n with h | h | h
      · exact .inl ((W.cp_lt D D' hw1 hl hct hc hn hn' h he hob).path (W.from_issue he' hob'))
      · exfalso
        obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
        obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hn.1, hn'.1, h])
        obtain ⟨u, u', j, j', b0, b0', g1, g2, f1, f2, hi⟩ := W.unit_same hs e1 he e2 he'
        have l1 : Loc.cell c r q ∈ b0.fp := by rw [← f1]; simpa [Exec.In, Exec.fp, he] using hla
        have l2 : Loc.cell c r q ∈ b0'.fp := by rw [← f2]; simpa [Exec.In, Exec.fp, he'] using hlb
        have huu : u = u' := by
          have hop' := W.act_of hs e1
          unfold Act.op at hop'
          split at hop' <;> simp at hop'
          rename_i ha
          rw [ha] at g1 g2
          rw [uacc_cp g1 l1, uacc_cp g2 l2]
        obtain rfl := hi huu
        exact one he he' (by rw [hop']; rfl)
      · exact .inr ((W.cp_lt D' D hw1 hl hct hc hn' hn h he' hob').path (W.from_issue he hob))

variable (hX : (k.prog d).Executes runs H)
include hX

/-- A copy of scales writes numbers. -/
theorem cp_num {fp : Fp} {q : E} (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (D : Doo t x i 0 (.issue (.tcCp true)) i0) : ∃ n, H.wv e = .num n := by
  rcases W.evu he with ⟨t', i', x', r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, h', -⟩
  · obtain ⟨⟨r1, hs⟩, hev⟩ := D
    have h1 := hw.issue
    rw [hev] at h1
    simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h1
    obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h1
    have := hs.tag.symm.trans hw.seen.tag; cases this
    have hop := hw.op
    have hd := hw.seen.is
    have ho := W.off hw.seen
    unfold Is at hd; unfold Off at ho
    have hac := hw.acc
    have hr := hw.read; have hcp := hw.copy
    have hct := W.set.cta t
    generalize x.act = a at hd hac hop ho
    unfold Act.op at hop
    split at hop <;> simp at hop
    cases hac with
    | cpS => have := hr _ _ _ rfl; cases this
    | @cpW o col w hw4 =>
      obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
      simp only [Op.copy.injEq] at h5; subst h5
      cases hd with
      | cp hl hu =>
        obtain ⟨v, s, g1, g2, g3⟩ := hu u hw4
        rw [g1] at h6
        simp [cpUnit] at h6; subst h6
        obtain ⟨fp2, op2⟩ := b2'
        have h10 := h9 _ _ _ rfl
        simp only at h8 h10; subst h8 h10
        have : H.wv e = H.rv q := by simp [Exec.wv, he, acc?]
        rw [this]
        refine fed_value' W.ha (by simp [Exec.Reads, acc?, h7, Op.reads]) (by simp [Exec.obj, acc?, h7, Op.obj]) fun l hl => ?_
        obtain ⟨p, rfl, p1, p2⟩ := mem_by.1 (g3 l (by simpa [Exec.In, Exec.fp, h7] using hl))
        exact (W.protect_shared hX (done := False) hct (by omega)).feed
  · cases h'

/-- What a use of a cell is as an access. -/
theorem cel_data (h : Celt c r q e) (hu : IsUnit H e) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ H.proxy e ≠ .texture ∧ (∀ a, H.operand? e ≠ some (.map a)) := by
  obtain ⟨i9, b9, h9⟩ := hu
  have tx : H.proxy e ≠ .texture := unit_ne_texture (i := i9) (by simp [issueOf, h9])
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | @sum _ _ _ _ _ _ _ _ b D hw hl hc hm he hq hb =>
    obtain ⟨fp, op⟩ := b
    rcases hb with ⟨n, h⟩ | ⟨-, v, h⟩ <;> simp only at h <;> subst h
    · exact ⟨.unit_write he, fun _ => ⟨n, by simp [Exec.wv, acc?, he]⟩, tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
    · exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  | @scale _ _ _ _ _ _ _ _ _ b D hw hl hc hm he hr hq hb =>
    obtain ⟨fp, op⟩ := b
    obtain ⟨v, h⟩ := hb; simp only at h; subst h
    exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  | @cp _ _ _ _ _ _ b D hw hl hc hn he hq hb hw4 hf' =>
    obtain ⟨fp, op⟩ := b
    obtain ⟨v, h⟩ := hb; simp only at h; subst h
    exact ⟨.copy he, fun _ => W.cp_num hX he D, tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  | load D hw hc hi ho hn he hq => exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩

omit W hX in
theorem cel_kind (h : Celt c r q e) : IsUnit H e ∨ (∃ t x i n v p, Doo t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc n 16) none v⟩) e ∧ x.act = .alloc p ∧ ln t = 0 ∧ t.1.val = c) ∨ ∃ t x i v p, Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩) e ∧ x.act = .dealloc p ∧ ln t = 0 ∧ t.1.val = c := by
  cases h with
  | grant D hq h0 hc => exact .inr (.inl ⟨_, _, _, _, _, _, D, hq, h0, hc⟩)
  | free D hq h0 hc => exact .inr (.inr ⟨_, _, _, _, _, D, hq, h0, hc⟩)
  | sum _ _ _ _ _ he | scale _ _ _ _ _ he | cp _ _ _ _ _ he | load _ _ _ _ _ _ he => exact .inl ⟨_, _, he⟩

/-- The first product of a split's third writes all of its cells. -/
theorem sum_source (D : Doo t x i j' y e) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hi : T < its k c) (ho : Of k c T j) (hg : g < 3) (hn : x.ph = 1 ∧ 128 * sj T j + 10 * g + 6 < x.n) (hr : r < 128) (hq : 128 * g ≤ q ∧ q < 128 * g + 128) :
    ∃ x1 i1 i0 a b n, Mm k c T j g 0 x1 ∧ Doo t x1 i1 0 (.issue (.mma (128 * g) (128, 128))) i0 ∧ H.ev a = .unit i0 b ∧ b.op = .write .weak n ∧ H.In a (.cell c r q) := by
  subst hc
  obtain ⟨⟨_, hs0⟩, -⟩ := D
  obtain ⟨i1, rc, h, hs⟩ := W.past_ hs0 (x' := ⟨1, 128 * sj T j + 10 * g + 6, 5, .mma (T % 3) (j % 3) g false⟩) (in15s hw hl hi ho (by interval_cases g <;> (unfold split15 third; simp))) (lt_at rfl hn.1 hn.2)
  have hd := hs.is
  unfold Is at hd
  cases hd with
  | mma hU =>
    obtain ⟨rs, ds, n, rfl, -, hds, -⟩ := hU.parts
    obtain ⟨a, i2, b, he, hi1, name, hb⟩ := hX.unit_event (t := t) (n := i1) (u := 0) (j := rs.length) (W.in_runs hs.rec_) (b0 := ⟨ds, .write .weak n⟩) (by simp) (x := .issue (.mma (128 * g) (128, 128))) (by simp [ownAt, W.in_runs hs.rec_])
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    refine ⟨_, i1, i2, a, _, n, ⟨hi, ho, hg, by decide, rfl, rfl⟩, ⟨⟨_, hs⟩, hi1⟩, he, by cases op <;> simp [Op.mapR] at hb ⊢; exact hb, ?_⟩
    simp only [Exec.In, Exec.fp, he]
    exact (hds _).2 ⟨r, hr, q - 128 * g, by omega, by congr 1; omega⟩

/-- The copy of the scales that a product reads. -/
theorem cp_source {col : Nat} (D : Doo t x i j' y e) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hn : x.ph = 1 ∧ B < x.n) (hC : Cp k c col B) (hr : r < 128) (hq : col ≤ q ∧ q < col + 4) :
    ∃ x1 i1 i0 a b s, x1.ph = 1 ∧ x1.n = B ∧ Doo t x1 i1 0 (.issue (.tcCp true)) i0 ∧ H.ev a = .unit i0 b ∧ b.op = .copy s ∧ H.In a (.cell c r q) := by
  subst hc
  obtain ⟨o, hm⟩ : ∃ o, (⟨1, B, 5, .cp o col⟩ : Entry) ∈ plan t := by
    rcases hC with ⟨T, hT, hs, rfl, rfl⟩ | ⟨T, hT, j, ho, a, ha, rfl, rfl⟩
    · exact ⟨sfqAt (T % 3), in15h hw hl hT (by unfold head15; dsimp only; rw [ite_eq_right (by omega)]; simp)⟩
    · exact ⟨sfkAt (j % 3) + 512 * a, in15s hw hl hT ho (by interval_cases a <;> (unfold split15 third; simp) <;> omega)⟩
  obtain ⟨⟨_, hs0⟩, -⟩ := D
  obtain ⟨i1, rc, h, hs⟩ := W.past_ hs0 hm (lt_at rfl hn.1 hn.2)
  have hd := hs.is
  unfold Is at hd
  cases hd with
  | @cp _ _ us hl8 hu =>
    obtain ⟨v, s, h1, -, -⟩ := hu (r / 32) (by omega)
    obtain ⟨a, i2, b, he, hi1, name, hb⟩ := hX.unit_event (t := t) (n := i1) (u := r / 32) (j := 1) (W.in_runs hs.rec_) (b0 := ⟨(List.range 32).flatMap fun r' => (List.range 4).map fun j => .cell t.1 (32 * (r / 32) + r') (col + j), .copy 0⟩) (by simp only [h1]; rfl) (x := .issue (.tcCp true)) (by
      simp only [ownAt, W.in_runs hs.rec_, Option.bind_some, List.getElem?_cons_zero, List.getElem?_map, h1]; rfl)
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    cases op <;> simp [Op.mapR] at hb
    refine ⟨_, i1, i2, a, _, _, rfl, rfl, ⟨⟨_, hs⟩, hi1⟩, he, rfl, ?_⟩
    simp only [Exec.In, Exec.fp, he, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨r % 32, by omega, q - col, by omega, by congr 1 <;> omega⟩

theorem cel_cause (ha : ¬H.IsInit a) (hb : ¬H.IsInit b) (hCa : Celt c r q a) (hCb : Celt c r q b) (hla : H.In a (.cell c r q)) (hlb : H.In b (.cell c r q)) (h : H.BaseCause a b) (hne : a ≠ b) : H.Cause a b := by
  have side {e : E} (hC : Celt c r q e) : H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) := by
    rcases cel_kind hC with hu | ⟨t, x, i, n, v, p, D, -⟩ | ⟨t, x, i, v, p, D, -⟩
    · exact (W.cel_data hX hC hu).2.2
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
  obtain ⟨_, _, _, _, _, _, _, hsp, _, -⟩ := id W.he
  exact h.on_cell hla hlb (by rw [hsp]; rfl) hne (side hCa).2 (side hCb).2 (side hCa).1 (side hCb).1

/-- What a use of a cell reads was written, after the grant. -/
theorem cel_source (hC : Celt c r q e) (hr8 : r < 128) (hu : IsUnit H e) (hl : H.In e (.cell c r q)) (hr : H.Reads e) : ∃ a, IsUnit H a ∧ H.Writes a ∧ H.In a (.cell c r q) ∧ a ≠ e ∧ H.BaseCause a e := by
  have fin {a : E} {i1 : E} {b1 : Access Loc E .unit} (he : H.ev a = .unit i1 b1) (hop : (∃ n, b1.op = .write .weak n) ∨ ∃ q, b1.op = .copy q) (hla : H.In a (.cell c r q)) (hp : H.BaseCause a e) : ∃ a, IsUnit H a ∧ H.Writes a ∧ H.In a (.cell c r q) ∧ a ≠ e ∧ H.BaseCause a e := by
    have hne : ¬H.Reads a := by rcases hop with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Exec.Reads, acc?, he, h, Op.reads]
    exact ⟨a, ⟨_, _, he⟩, by rcases hop with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Exec.Writes, acc?, he, h, Op.writes], hla, by rintro rfl; exact hne hr, hp⟩
  obtain ⟨i9, b9, h9⟩ := hu
  cases hC with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | @sum t x i i0 T j g n b D hw hl' hct hm he hq hb =>
    obtain ⟨hpos, v, hop⟩ : 0 < n ∧ ∃ v, b.op = .read .weak (.feed .acc) v := by
      rcases hb with ⟨n, h⟩ | h
      · simp [Exec.Reads, acc?, he, h, Op.reads] at hr
      · exact h
    have hn : 128 * sj T j + 10 * g + 6 < x.n := by have := hm.at_; omega
    obtain ⟨x1, i1, i2, a, b1, n1, hm1, D', ha, hop', hla⟩ := W.sum_source hX D hw hl' hct hm.task hm.of hm.third ⟨hm.ph, hn⟩ hr8 hq
    exact fin ha (.inl ⟨_, hop'⟩) hla (W.piped D' D (lt_at hm1.ph hm.ph (by have := hm1.at_; omega)) ha he (by rw [hop, hop']; simp [Op.operand?, pipes]) nofun).reach
  | @scale t x i i0 T j g n col b D hw hl' hct hm he hrd hq hb =>
    obtain ⟨v, hop⟩ := hb
    obtain ⟨B, hB, hC⟩ := hrd.source hm
    obtain ⟨x1, i1, i2, a, b1, s, h1, h2, D', ha, hop', hla⟩ := W.cp_source hX D hw hl' hct ⟨hm.ph, hB⟩ hC hr8 ⟨hq.1, hq.2.1⟩
    exact fin ha (.inr ⟨s, hop'⟩) hla (W.piped D' D (lt_at h1 hm.ph (by omega)) ha he (by rw [hop, hop']; simp [Op.operand?, pipes]) fun _ => ⟨_, hla, hl⟩).reach
  | cp D hw hl' hct hn he hq hb hw4 hfp => obtain ⟨_, h⟩ := hb; simp [Exec.Reads, acc?, he, h, Op.reads] at hr
  | @load t x i i0 T j o v D hw hct hi ho hn he hq =>
    obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.load_open D hct hw hi ho ⟨hn.1, by omega⟩
    obtain ⟨u, xa, i2, T', i1, a', v', h1, h2, h3, h4, h5, h6, h7, D', -, -, -⟩ := W.heard_sum hq1 (Nat.lt_succ_self _)
    obtain rfl := ho.unique h6
    obtain ⟨x1, i1, i2, a, b1, n1, hm1, D1, ha, hop', hla⟩ := W.sum_source hX D' h2 h3 h1 hi ho (g := wp t / 4) (by omega) ⟨h4, by omega⟩ hr8 hq
    exact fin ha (.inl ⟨_, hop'⟩) hla (((W.sum_over D1 rfl h2 h3 h1 ho ⟨hm1.ph, by have := hm1.at_; omega⟩ ha (by rw [hop']; rfl) hq1 (Nat.lt_succ_self _)).path hp1).path (W.from_issue he rfl))

/-- Who is past barrier 0 finds the cells granted. -/
theorem grant_ex (D : Doo t x i j y e) (hx : 52 < x.at_ k t.1) (hc : t.1.val = c) : ∃ (a : E) (u : Thread k) (x' : Entry) (i' p : Nat) (v : Val) (n : Nat), Doo u x' i' 3 (.acc ⟨cells c, .rmw .weak (.alloc n 16) none v⟩) a ∧ x'.act = .alloc p ∧ ln u = 0 ∧ u.1.val = c := by
  subst hc
  obtain ⟨u, hu1, hu2⟩ := W.thread t.1 448 (W.set.cta t) (by decide)
  have hw : wp u = 14 := by change u.2.val / 32 = 14; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  obtain ⟨x2, i2, y2, a2, x3, i3, v3, n3, q3, h5, D2, -⟩ := W.gate (t := u) D false (Fin.ext hu1) nofun nofun hx
  obtain ⟨⟨_, hs2⟩, -⟩ := D2
  obtain ⟨i', rc, -, hs⟩ := W.past_ hs2 (x' := ⟨0, 51, 2, .alloc 114⟩) (in_start _ _ _ _ _ (by unfold start; simp [hw])) (by
    change _ < x2.at_ k u.1; rw [h5]; unfold Entry.key bkey; simp)
  have hd := hs.is
  unfold Is at hd
  obtain ⟨n, v, h2⟩ : ∃ n v, rc.own[3]? = some [Ev.acc ⟨cells u.1, .rmw .weak (.alloc n 16) none v⟩] := by
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocLead => exact ⟨_, _, rfl⟩
  obtain ⟨a, Da⟩ := W.do_ hX hs (j := 3) (p := 0) (by rw [h2]; rfl)
  rw [hu1] at Da
  exact ⟨a, u, _, i', _, v, n, Da, rfl, h0, hu1⟩

omit W hX in
theorem in_acc {k1 : Nat} {up : Upd} {v : Val} (hr : r < 128) (hq : q < 512) (D : Doo t x i k1 (.acc ⟨cells c, .rmw .weak up none v⟩) a) : H.In a (.cell c r q) := by
  simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact mem_cells.2 ⟨r, hr, q, hq, rfl⟩

variable (hP : ∀ t, P t = runs t)
include hP

/-- A grant's cells were unheld. -/
theorem grant_cells {w : Val} (hc : c < 148) (D : Doo t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc n 16) none w⟩) e) (hq : x.act = .alloc p) (h0 : ln t = 0) (hct : t.1.val = c) : w = .unheld := by
  have mem {l : Loc} (hl : H.In e l) : ∃ r' < 128, ∃ q' < 512, l = .cell c r' q' := mem_cells.1 (by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl)
  have hr := W.ha.read_initial (r := e) (v := .unheld) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.cell c 0 0, in_acc (by decide) (by decide) D⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨r', -, q', -, rfl⟩ := mem hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw hy hl hl' hne => by
      obtain ⟨r', h2, q', h3, rfl⟩ := mem hl'
      have hC := (W.cel_at hP hy hl).2.2.2
      have hC0 : Celt c r' q' e := .grant D hq h0 hct
      refine W.cel_cause hX (not_init_own D.ev) hy hC0 hC hl' hl ?_ hne.symm
      rcases cel_kind hC with hu | ⟨t', x', i', n', v', p', D', hq', h0', hc'⟩ | ⟨t', x', i', v', p', D', hq', h0', hc'⟩
      · exact W.cel_first hC hu D hq hct
      · exfalso
        obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
        have h1 := at_alloc (W.st hs) hq; have h2 := at_alloc (W.st hs') hq'
        obtain rfl := thr_ext (hct.trans hc'.symm) (h1.1.trans h2.1.symm) (h0.trans h0'.symm)
        obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2])
        have hd := hs.is
        unfold Is at hd; rw [hq] at hd
        cases hd with
        | allocLane hl => exact hl h0
        | allocLead => exact hne (W.only hs rfl e2 e1)
      · exact W.grant_free D hq D' hq' rfl (hct.trans hc'.symm))
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

/-- What a free finds in its cells are numbers. -/
theorem free_cells {w : Val} (hc8 : c < 148) (D : Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none w⟩) e) (hq : x.act = .dealloc p) (h0 : ln t = 0) (hc : t.1.val = c) : ∃ n, w = .num n := by
  have hr : ∃ n, H.rv e = .num n := by
    refine (W.ha.wf.rv_wf e (by simp [Exec.Reads, acc?, D.ev, Op.reads])).number fun y l hrf => ?_
    obtain ⟨hw, -, hyl, hl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hl' : l ∈ cells c := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl
    obtain ⟨r, hr, q, hq9, rfl⟩ := mem_cells.1 hl'
    have hC0 : Celt c r q e := .free D hq h0 hc
    obtain ⟨⟨_, hs⟩, -⟩ := id D
    obtain ⟨-, g2, g3⟩ := at_free (W.st hs) hq
    have hlt : 52 < x.at_ k t.1 := by
      have : 1280 ≤ past k t.1 := by unfold past; omega
      unfold Entry.at_ Entry.key; rw [g2]; omega
    obtain ⟨a0, u, x', i', q', v', m', Da, hq', h0', hc'⟩ := W.grant_ex hX D hlt hc
    have hla : H.In a0 (.cell c r q) := in_acc hr hq9 Da
    have hne : a0 ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
    have hac : H.Cause a0 e := W.cel_cause hX (not_init_own Da.ev) (not_init_own D.ev) (.grant Da hq' h0' hc') hC0 hla hl (W.grant_free Da hq' D hq rfl (hc'.trans hc.symm)) hne
    by_cases hi : H.IsInit y
    · exact (W.ha.no_read_init hrf hi (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) hla (not_init_own Da.ev) hne hac).elim
    have hC := (W.cel_at hP hi hyl).2.2.2
    rcases cel_kind hC with hu | ⟨t', x1, i1, n', v1, p', D', hq1, h01, hc1⟩ | ⟨t', x1, i1, v1, p', D', hq1, h01, hc1⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hX hC hu).2.1 hw
      rw [hn]; rfl
    · obtain rfl := W.grant_cells hX hP hc8 D' hq1 h01 hc1
      simp only [Exec.wv, acc?, D'.ev]; rfl
    · have : y = e := W.free_one D' hq1 h01 hc1 D hq h0 hc
      subst this
      exact (W.ha.rf_self hrf hi).elim
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

/-- **Every cell is used well.** -/
theorem protect_cell {done : Prop} (hc : c < 148) (hr : r < 128) (hq9 : q < 512) : H.Protected' (.cell c r q) done := by
  have hsp : H.space (.cell c r q) = .tmem ∧ H.home (.cell c r q) = c := by
    obtain ⟨_, _, _, _, _, _, _, hsp, hh, -⟩ := id W.he
    exact ⟨by rw [hsp]; rfl, by rw [hh]; rfl⟩
  have at_ {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.cell c r q)) := (W.cel_at hP hi hl).2.2.2
  have cs {a b : E} (ha : ¬H.IsInit a) (hb : ¬H.IsInit b) (hla : H.In a (.cell c r q)) (hlb : H.In b (.cell c r q)) (h : H.BaseCause a b) (hne : a ≠ b) : H.Cause a b := W.cel_cause hX ha hb (at_ ha hla) (at_ hb hlb) hla hlb h hne
  refine ⟨fun {a b} hne hw _ hi hi' hl hl' hu => .inr ?_, fun {e w} hread hi ho hl hw hl' => ?_, fun hfed {e} hi _ hl op hop => ?_, fun {a b} hco hadj hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [hsp.1]; exact nofun, fun hd e hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · exact (W.cel_order (at_ hi hl) (at_ hi' hl') hl hl' hw hne hu hc).imp (fun h => cs hi hi' hl hl' h hne) fun h => .inl (cs hi' hi hl' hl h hne.symm)
  · have hu : IsUnit H e := by
      rcases cel_kind (at_ hi hl) with hu | ⟨t, x, i, n, v, p, D, -⟩ | ⟨t, x, i, v, p, D, -⟩
      · exact hu
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
    obtain ⟨a, hua, hwa, hla, hne, hca⟩ := W.cel_source hX (at_ hi hl) hr hu hl hread
    have hia : ¬H.IsInit a := by obtain ⟨_, _, h⟩ := hua; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
    have hca := cs hia hi hla hl hca hne
    by_cases hiw : H.IsInit w
    · exact .inr (.inr ⟨a, hwa, hla, W.ha.wf.co_init _ _ hiw hwa ⟨_, hl', hla⟩ (by rintro rfl; exact hia hiw), hne, hca⟩)
    rcases cel_kind (at_ hiw hl') with huw | ⟨t, x, i, n, v, p, D, hq, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · exact .inl (.inl ((W.cel_data hX (at_ hiw hl') huw).2.1 hw))
    · have hne' : w ≠ a := by rintro rfl; obtain ⟨_, _, h⟩ := hua; rw [D.ev] at h; cases h
      exact .inr (.inr ⟨a, hwa, hla, W.ha.co_of_cause hw hwa ⟨_, hl', hla⟩ hne' (cs hiw hia hl' hla (W.cel_first (at_ hia hla) hua D hq hct) hne'), hne, hca⟩)
    · have hne' : e ≠ w := by rintro rfl; obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
      exact .inr (.inl (cs hi hiw hl hl' (W.cel_last (at_ hi hl) hu D hq rfl hct hc) hne'))
  · rcases cel_kind (at_ hi hl) with hu | ⟨t, x, i, n, v, p, D, hq, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨ho, -, hd⟩ := (W.cel_data hX (at_ hi hl) hu).1
      exact hd op hop fun hr => hfed.value W.ha hr ho
    · obtain rfl := W.grant_cells hX hP hc D hq h0 hct
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    · obtain ⟨n, rfl⟩ := W.free_cells hX hP hc D hq h0 hct
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · -- a unit writes: before it is the grant, or a unit's number
    obtain ⟨hwa, -, -⟩ := W.ha.wf.co_wf _ _ hco
    have hub : IsUnit H b := by
      rcases cel_kind (at_ hi hl') with hu | ⟨t, x, i, n, v, p, D, -⟩ | ⟨t, x, i, v, p, D, -⟩
      · exact hu
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
    by_cases hia : H.IsInit a
    · exfalso
      obtain ⟨t, x, i, i0, c', b2, xf, jf, f, D, ht, hct, he, hob, h1, h2, Df⟩ := W.cel_issue (at_ hi hl') hub
      obtain ⟨a0, u, x', i', q', v', m', Da, hq', h0', hc'⟩ := W.grant_ex hX Df (by have := W.ph_key (t := t) h1; unfold Entry.at_; omega) hct
      have hla : H.In a0 (.cell c r q) := in_acc hr hq9 Da
      have hw0 : H.Writes a0 := by simp [Exec.Writes, acc?, Da.ev, Op.writes]
      have hi0 : ¬H.IsInit a0 := not_init_own Da.ev
      have hne : a0 ≠ b := by rintro rfl; rw [Da.ev] at he; cases he
      exact hadj a0 (W.ha.wf.co_init _ _ hia hw0 ⟨_, hl, hla⟩ (by rintro rfl; exact hi0 hia)) (W.ha.co_of_cause hw0 hwo.1 ⟨_, hla, hl'⟩ hne (cs hi0 hi hla hl' (W.cel_first (at_ hi hl') hub Da hq' hc') hne))
    rcases cel_kind (at_ hia hl) with hu | ⟨t, x, i, n, v, p, D, hq, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hX (at_ hia hl) hu).2.1 hwa
      rw [hn] at hobj; cases hobj
    · obtain rfl := W.grant_cells hX hP hc D hq h0 hct
      simp [Exec.wv, acc?, D.ev, Op.mapR, Upd.eval, Val.obj] at hobj
    · have hne : b ≠ a := by rintro rfl; exact W.ha.wf.co_irrefl _ hco
      exact W.ha.co_cycle hco (W.ha.co_of_cause hwo.1 hwa ⟨_, hl', hl⟩ hne (cs hi hia hl' hl (W.cel_last (at_ hi hl') hub D hq rfl hct hc) hne))
  · refine (hr.2.2.2 ?_).elim
    rw [hsp.2]
    rcases cel_kind (at_ hr.not_init hr.2.1) with hu | ⟨t, x, i, n, v, p, D, hq, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨t, x, i, i0, c', b2, xf, jf, f, D, ht, hct, he, -⟩ := W.cel_issue (at_ hr.not_init hr.2.1) hu
      rw [originCta, he]; exact (W.cta_own D.ev).trans hct
    · rw [originCta, D.ev]; exact (W.cta_own D.ev).trans hct
    · rw [originCta, D.ev]; exact (W.cta_own D.ev).trans hct
  · rcases cel_kind (at_ hi hl) with hu | ⟨t, x, i, n, v, p, D, hq, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hX (at_ hi hl) hu).2.1 hw
      rw [hn]; rfl
    · obtain rfl := W.grant_cells hX hP hc D hq h0 hct
      simp only [Exec.wv, acc?, D.ev]; rfl
    · obtain ⟨n, rfl⟩ := W.free_cells hX hP hc D hq h0 hct
      simp only [Exec.wv, acc?, D.ev]; rfl
end Play
end Lachesis.SparseScores.Pf
