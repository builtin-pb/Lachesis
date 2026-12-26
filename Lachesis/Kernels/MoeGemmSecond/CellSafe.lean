import Kernels.MoeGemmSecond.Order

/-! # The cells are used well -/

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
set_option quotPrecheck false in
local notation "Celt" => Cel k d runs P ts H

omit W in
/-- An access by a unit. -/
def _root_.Lachesis.MoeGemmSecond.IsUnit (H : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) : Prop := ∃ i0 b, H.ev e = .unit i0 b

omit W in
theorem edge {b1 : Access Loc E .unit} (he : H.ev b = .unit i0 b1) (ho : b1.op.obj = false) : H.BasePath i0 b := IssueEdge.base ⟨by simp [Exec.obj, acc?, he, ho], by simp [issueOf, he]⟩

theorem its_c (h : t.1.val = ld c) : its k t.1 = its k c := W.its_ld (by rw [h, ld_idem])

/-- Work on the cells comes after their grant. -/
theorem cel_first (hb : Celt c r q b) (hu : IsUnit H b) {b1 : Access Loc Empty .thread} (D : Doo u x' i' j' (.acc b1) a) (hq : x'.act = .alloc p) (hc : u.1.val = ld c) : H.BaseCause a b := by
  have hb9 := W.past_big (k := k) (d := d)
  have lead {t : Thread k} {x : Entry} {i : Nat} {c' : AsyncOp} {i0 : E} {b2 : Access Loc E .unit} {g : Nat} (D' : Doo t x i 0 (.issue c') i0) (hc' : c'.tcgen05 = true) (hw : wp t = 1) (hct : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 6 < x.n) (he : H.ev b = .unit i0 b2) (ho : b2.op.obj = false) : H.BaseCause a b :=
    W.grant_unit D hq (by rw [hc, hct]) D' (by have := hb9 t.1; unfold Entry.at_ Entry.key; rw [hn.1]; omega) (fun D2 hy hx => (W.sum_open D' hc' hw hct hg hn).2 D2 hy (by have := hb9 t.1; omega)) he ho
  cases hb with
  | grant D' => obtain ⟨_, _, h⟩ := hu; rw [D'.ev] at h; cases h
  | free D' => obtain ⟨_, _, h⟩ := hu; rw [D'.ev] at h; cases h
  | sum D' hw hl hct hg hn he hq' hb hf => exact lead D' rfl hw hct hg ⟨hn.1, by omega⟩ he (by rcases hb with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl)
  | scale D' hw hl hct hg hn he hq' hb hf => exact lead D' rfl hw hct hg ⟨hn.1, by omega⟩ he (by obtain ⟨_, h⟩ := hb; rw [h]; rfl)
  | cp D' hw hl hct hg hβ hn he hq' hb hw4 hf => exact lead D' rfl hw hct hg.1 ⟨hn.1, by omega⟩ he (by obtain ⟨_, h⟩ := hb; rw [h]; rfl)
  | @load t _ _ _ _ _ _ _ D' hw hct hg hn he hq' =>
    exact W.grant_unit D hq (by rw [hc, hct, ld_idem]) D' (by have := hb9 t.1; unfold Entry.at_ Entry.key; rw [hn.1]; omega) (fun D2 hy hx => (W.tile_open D' hct hw hg ⟨hn.1, by omega⟩).2 D2 hy (by have := hb9 t.1; omega)) he rfl

/-- Work on the cells comes before the last meeting is over. -/
theorem cel_meet {w : Val} (ha : Celt c r q a) (hu : IsUnit H a) (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (hc : ld t.1 = ld c) : H.BaseCause a b := by
  have hb9 := W.past_big (k := k) (d := d)
  cases ha with
  | grant D' => obtain ⟨_, _, h⟩ := hu; rw [D'.ev] at h; cases h
  | free D' => obtain ⟨_, _, h⟩ := hu; rw [D'.ev] at h; cases h
  | @sum _ _ _ _ g _ _ D' hw hl hct hg hn he hq' hb hf =>
    exact W.last_work Db D' hw hl (by rw [hct]; unfold ld; omega) rfl (it := g / 16) ⟨hn.1, by omega⟩ (by rw [W.its_c hct]; omega) he (by rcases hb with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl) (by rw [hct, ld_idem, hc])
  | @scale _ _ _ _ g _ _ D' hw hl hct hg hn he hq' hb hf =>
    exact W.last_work Db D' hw hl (by rw [hct]; unfold ld; omega) rfl (it := g / 16) ⟨hn.1, by omega⟩ (by rw [W.its_c hct]; omega) he (by obtain ⟨_, h⟩ := hb; rw [h]; rfl) (by rw [hct, ld_idem, hc])
  | @cp _ _ _ _ g _ _ _ D' hw hl hct hg hβ hn he hq' hb hw4 hf =>
    exact W.last_work Db D' hw hl (by rw [hct]; unfold ld; omega) rfl (it := g / 16) ⟨hn.1, by omega⟩ (by rw [W.its_c hct]; omega) he (by obtain ⟨_, h⟩ := hb; rw [h]; rfl) (by rw [hct, ld_idem, hc])
  | @load t' _ _ _ _ _ _ _ D' hw hct hg hn he hq' =>
    obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) (u := t') (by rw [hct, hc])
    exact (W.load_over D' hw (by rw [hct]; exact hg) hn he Da hy2 (by have := hb9 t'.1; rw [hct] at this; simp [meetAt] at hka; rw [hct] at hka ⊢; omega)).path (hp (by decide))

theorem cel_last (ha : Celt c r q a) (hu : IsUnit H a) {b1 : Access Loc Empty .thread} (D : Doo t x i j (.acc b1) b) (hq : x.act = .dealloc p) (hy : tcEv (.acc b1) = true) (hc : t.1.val = c) : H.BaseCause a b := by
  obtain ⟨yb, ib, w, b0, Db, hp⟩ := W.free_last D hq hy
  exact (W.cel_meet ha hu Db (by rw [hc])).path hp

variable (hX : (k.prog d).Executes runs H)
include hX

/-- An access of a product's unit, as an event. -/
theorem mma_ev {rc : Rec} {s a q0 h : Nat} {acc : Bool} {R : Access Loc Nat .unit → Prop} (hs : Seen k d runs P ts t i x rc) (ha : x.act = .mma s a acc q0) (hh : h < 2) (which : ∀ U, MmaUnit (ld t.1) (ld t.1 + h) s a acc U → ∃ b0 ∈ U, R b0) :
    ∃ (e i0 : E) (b : Access Loc E .unit) (b0 : Access Loc Nat .unit), R b0 ∧ Doo t x i 0 (.issue (.mma (128 * a) (256, 128))) i0 ∧ H.ev e = .unit i0 b ∧ b.fp = b0.fp ∧ (∀ s o v, b0.op = .read s o v → b.op = .read s o v) ∧ ∀ s n, b0.op = .write s n → b.op = .write s n := by
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd with
  | @mma _ _ _ _ u0 u1 h0 h1 hv0 hv1 =>
    obtain ⟨U, hU, hr1, ho1⟩ : ∃ U, MmaUnit (ld t.1) (ld t.1 + h) s a acc U ∧ ([u0, u1] : List _)[h]? = some U ∧ ([Ev.issue (.mma (128 * a) (256, 128)), .issue (.mma (128 * a) (256, 128))] : List (Ev Loc))[h]? = some (.issue (.mma (128 * a) (256, 128))) := by
      obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
      · exact ⟨u0, h0, rfl, rfl⟩
      · exact ⟨u1, h1, rfl, rfl⟩
    obtain ⟨b0, hb0, hR⟩ := which U hU
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb0
    obtain ⟨e, i1, b, he, hi1, name, hb⟩ := hX.unit_event (t := t) (n := i) (u := h) (j := j) (W.in_runs hs.rec_) (b0 := b0) (by simp only [hr1, Option.bind_some]; exact hj) (x := .issue (.mma (128 * a) (256, 128))) (by simp only [ownAt, W.in_runs hs.rec_, Option.bind_some, List.getElem?_cons_zero]; exact ho1)
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at hb
    refine ⟨e, i1, ⟨fp, op⟩, b0, hR, ⟨⟨_, hs⟩, hi1⟩, he, hb.1, fun s o v h => ?_, fun s n h => ?_⟩
    · rw [h] at hb; cases op <;> simp [Op.mapR] at hb ⊢; exact hb.2
    · rw [h] at hb; cases op <;> simp [Op.mapR] at hb ⊢; exact hb.2

/-- The first product of a step whose work goes on. -/
theorem mma_seen (D : Doo t x i j y e) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 12 < x.n) : ∃ i1 rc m, i1 < i ∧ Seen k d runs P ts t i1 ⟨1, 64 * g + 12, m, .mma (g % 8) (g / 16 % 2) (decide (g % 16 ≠ 0)) (4 * (g % 16))⟩ rc := by
  obtain ⟨⟨_, hs⟩, -⟩ := D
  obtain ⟨i1, rc, h, hs'⟩ := W.past_ hs (x' := ⟨1, 64 * g + 12, 6 + 8 * g + g / 16 + 5, .mma (g % 8) (g / 16 % 2) (decide (g % 16 ≠ 0)) (4 * (g % 16))⟩) (in1 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw (by rw [hc]; unfold ld; omega) (g := g) (by rw [W.its_c hc]; exact hg) (by
      have hl' : ln t = Elected k t.1 (wp t) := hl
      unfold step1 step1b MoeGemmSecond.only; simp [hl'])) (lt_at rfl hn.1 hn.2)
  exact ⟨i1, rc, _, h, hs'⟩

/-- A product's read of a block's scales, in a step whose work goes on. -/
theorem scale_mid (D : Doo t x i j y e) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 12 < x.n) (hβ : β = 2 ∨ β = 3) :
    ∃ x1 i1 i0 e b v, x1.ph = 1 ∧ x1.n = 64 * g + 12 ∧ Doo t x1 i1 0 (.issue (.mma (128 * (g / 16 % 2)) (256, 128))) i0 ∧ H.ev e = .unit i0 b ∧ b.op = .read .weak (.feed .tmem) v ∧
      ∀ w < 4, ∃ r' q', 32 * w ≤ r' ∧ r' < 32 * w + 32 ∧ colOfB β ≤ q' ∧ q' < colOfB β + 4 ∧ H.In e (.cell c r' q') := by
  obtain ⟨i1, rc, m, -, hs⟩ := W.mma_seen hX D hw hl hc hg hn
  have hcc : c = ld t.1 + (c - ld c) := by rw [hc, ld_idem]; unfold ld; omega
  obtain ⟨e, i0, b, b0, ⟨v, h1⟩, D', he, h2, h3, -⟩ := W.mma_ev hX hs rfl (h := c - ld c) (by unfold ld; omega) (R := fun b0 => ∃ v, b0 = ⟨if β = 2 then scaleB c else scaleA c, .read .weak (.feed .tmem) v⟩) fun U hU => by
    obtain ⟨rs, ds, n, rfl, -, -, -, ⟨v, h1⟩, ⟨v', h2⟩⟩ := hU.parts
    rw [← hcc] at h1 h2
    rcases hβ with rfl | rfl
    · exact ⟨_, List.mem_append_left _ h2, _, rfl⟩
    · exact ⟨_, List.mem_append_left _ h1, _, rfl⟩
  subst h1
  refine ⟨_, i1, i0, e, b, v, rfl, rfl, D', he, h3 _ _ _ rfl, fun w hw4 => ?_⟩
  simp only [Exec.In, Exec.fp, he, h2]
  rcases hβ with rfl | rfl
  · refine ⟨32 * w, 256, by omega, by omega, by decide, by decide, ?_⟩
    simp only [↓reduceIte]
    unfold scaleB; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨w, hw4, 0, by decide, rfl⟩
  · refine ⟨32 * w, 260 + w, by omega, by omega, by unfold colOfB; omega, by unfold colOfB; omega, ?_⟩
    simp only [show ¬(3 = 2) by decide, ↓reduceIte]
    unfold scaleA; simp only [List.mem_map, List.mem_range]
    exact ⟨32 * w, by omega, by rw [show 32 * w / 32 = w by omega]⟩

/-- The copy of scales that a step's products use. -/
theorem cp_source (D : Doo t x i j y e) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hc' : c < 148) (hg : g < 16 * its k c) (h4 : g % 4 = 0) (hn : x.ph = 1 ∧ 64 * g + 10 < x.n) (hβ : β = 2 ∨ β = 3) (hr : r < 128) (hq : colOfB β ≤ q ∧ q < colOfB β + 4) :
    ∃ x1 i1 i0 e b w a, x1.ph = 1 ∧ x1.n = 64 * g + 6 + β ∧ Doo t x1 i1 0 (.issue (.tcCp true)) i0 ∧ H.ev e = .unit i0 b ∧ b.op = .copy a ∧ (w < 4 ∧ 32 * w ≤ r ∧ r < 32 * w + 32) ∧ b.fp = (List.range 32).flatMap (fun r => (List.range 4).map fun j => .cell c (32 * w + r) (colOfB β + j)) ∧ H.In e (.cell c r q) := by
  have hl' : ln t = Elected k t.1 (wp t) := hl
  obtain ⟨⟨_, hs0⟩, -⟩ := D
  obtain ⟨i1, rc, h, hs⟩ := W.past_ hs0 (x' := ⟨1, 64 * g + 6 + β, 6 + 8 * g + g / 16 + 3, .cp (offB β (g % 8)) (colOfB β)⟩) (in1 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw (by rw [hc]; unfold ld; omega) (g := g) (by rw [W.its_c hc]; exact hg) (by
      unfold step1 step1b MoeGemmSecond.only; rcases hβ with rfl | rfl <;> simp [hl', h4, offB, colOfB])) (lt_at rfl hn.1 (by simp only; omega))
  have hd := hs.is
  unfold Is at hd
  have hcc : c = ld t.1 + (c - ld c) := by rw [hc, ld_idem]; unfold ld; omega
  cases hd with
  | @cp _ _ us hl8 hu =>
    obtain ⟨v, s, h1, -, -⟩ := hu (c - ld c) (by unfold ld; omega) (r / 32) (by omega)
    rw [← hcc] at h1
    obtain ⟨e, i0, b, he, hi1, name, hb⟩ := hX.unit_event (t := t) (n := i1) (u := 4 * (c - ld c) + r / 32) (j := 1) (W.in_runs hs.rec_) (b0 := ⟨(List.range 32).flatMap fun r' => (List.range 4).map fun j => .cell c (32 * (r / 32) + r') (colOfB β + j), .copy 0⟩) (by simp only [h1]; rfl) (x := .issue (.tcCp true)) (by
      simp only [ownAt, W.in_runs hs.rec_, Option.bind_some, List.getElem?_cons_zero, List.getElem?_map, h1]; rfl)
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    cases op <;> simp [Op.mapR] at hb
    refine ⟨_, i1, i0, e, _, r / 32, _, rfl, rfl, ⟨⟨_, hs⟩, hi1⟩, he, rfl, by omega, rfl, ?_⟩
    simp only [Exec.In, Exec.fp, he, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨r % 32, by omega, q - colOfB β, by omega, by congr 1 <;> omega⟩

/-- The first product of a tile writes all of its cells. -/
theorem sum_source (D : Doo t x i j y e) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hc' : c < 148) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 12 < x.n) (hr : r < 128) (hq : 128 * (g / 16 % 2) ≤ q ∧ q < 128 * (g / 16 % 2) + 128) :
    ∃ x1 i1 i0 e b n, x1.ph = 1 ∧ x1.n = 64 * g + 12 ∧ i1 < i ∧ Doo t x1 i1 0 (.issue (.mma (128 * (g / 16 % 2)) (256, 128))) i0 ∧ H.ev e = .unit i0 b ∧ b.op = .write .weak n ∧ (∀ l, l ∈ b.fp ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * (g / 16 % 2) + q)) ∧ H.In e (.cell c r q) := by
  obtain ⟨i1, rc, m, hlt, hs⟩ := W.mma_seen hX D hw hl hc hg hn
  have hcc : c = ld t.1 + (c - ld c) := by rw [hc, ld_idem]; unfold ld; omega
  obtain ⟨e, i0, b, b0, ⟨n, h1, h2'⟩, D', he, h2, -, h3⟩ := W.mma_ev hX hs rfl (h := c - ld c) (by unfold ld; omega) (R := fun b0 => ∃ n, b0.op = .write .weak n ∧ ∀ l, l ∈ b0.fp ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * (g / 16 % 2) + q)) fun U hU => by
    obtain ⟨rs, ds, n, rfl, -, hds, -⟩ := hU.parts
    rw [← hcc] at hds
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), n, rfl, hds⟩
  refine ⟨_, i1, i0, e, b, n, rfl, rfl, hlt, D', he, h3 _ _ h1, by rw [h2]; exact h2', ?_⟩
  simp only [Exec.In, Exec.fp, he, h2]
  exact (h2' _).2 ⟨r, hr, q - 128 * (g / 16 % 2), by omega, by congr 1; omega⟩
end Play
end Lachesis.MoeGemmSecond
