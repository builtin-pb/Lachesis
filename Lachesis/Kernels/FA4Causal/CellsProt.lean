import Kernels.FA4Causal.CellsCell
import Proofs.Kit.ByLocation
import Proofs.Kit.Allocator.History

/-! # Every cell of Tensor Memory is used well -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c : Nat} {Wo : World} {w l t j u : Nat}
/-- The first product of a block's scores, and of a tile's sums, are there. -/
theorem first_score (hw : w = 12) (hl : l = Wo.lead w) (ht : t < Wo.T) (hj : j < Wo.n k q c t) (hu : u < 2) : (⟨t + 1, j, sAt j u + 0, .scores u (2 * (Wo.K k q c t + j) % 3) 0⟩ : Entry) ∈ prog k q c Wo w l := by
  have e8 : ∀ s st, (⟨t + 1, j, s + 0, .scores u st 0⟩ : Entry) ∈ eight Wo w l t j s u st := fun s st => mem_only.2 ⟨hl, List.mem_map.2 ⟨0, by simp, rfl⟩⟩
  refine in12 hw ht (.inl ⟨j, hj, ?_⟩)
  unfold part12; dsimp only
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl]
    unfold sAt; rw [ite_eq_left rfl]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _)))
  · rw [ite_eq_right h0]
    unfold sAt; rw [ite_eq_right h0]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _))))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _)))
theorem first_sum (hw : w = 12) (hl : l = Wo.lead w) (ht : t < Wo.T) (hu : u < 2) : ∃ st, (⟨t + 1, 1, mAt k q c Wo t 1 u + 6, .sums u st 0 false⟩ : Entry) ∈ prog k q c Wo w l := by
  have e6 : ∀ s st g p0 p1 p2 p3 vals, (⟨t + 1, 1, s + 6, .sums u st 0 false⟩ : Entry) ∈ weigh Wo w l t 1 s u st g (decide (1 ≠ 1)) p0 p1 p2 p3 vals := fun s st g p0 p1 p2 p3 vals => by
    unfold weigh
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_only.2 ⟨hl, List.mem_map.2 ⟨0, by simp, rfl⟩⟩)))
  have h1 := n_pos (k := k) (q := q) (c := c) (W := Wo) t
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · refine ⟨(2 * (Wo.K k q c t + 1) - 1) % 3, in12 hw ht (.inl ⟨1, h, ?_⟩)⟩
    unfold part12; dsimp only
    rw [ite_eq_right (by decide)]
    unfold mAt; rw [ite_eq_left h]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))))
  · refine ⟨(2 * (Wo.K k q c t + 1) - 1) % 3, in12 hw ht (.inr fun m => ?_)⟩
    unfold step12; dsimp only
    rw [show mAt k q c Wo t 1 u = 6 + 20 * u by unfold mAt; rw [ite_eq_right (by omega)], ← h]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H

theorem space_ (l : Loc) : H.space l = d.V.spaceOf l ∧ H.home l = l.home := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  exact ⟨by rw [hsp]; rfl, by rw [hh]; rfl⟩
theorem init_val (hi : H.IsInit e) (hl : H.In e l) : H.wv e = k.init d l := by
  obtain ⟨z, v, hz⟩ := hi
  obtain rfl : l = z := by simpa [Exec.In, Exec.fp, hz] using hl
  rw [show H.wv e = v by simp [Exec.wv, hz], W.he.initial_value hz]; rfl

/-! ## What the products write is there -/

/-- A product's issue comes with its write of the whole tile. -/
theorem writes_all (D : Doo t x i 0 (.issue op) i0) {a0 : Nat} (hx : (∃ u s n, x.act = .scores u s n ∧ a0 = 128 * u) ∨ ∃ u s n ac, x.act = .sums u s n ac ∧ a0 = 256 + 128 * u) : ∃ (a : E) (b1 : Access Loc E .unit) (v : Nat), H.ev a = .unit i0 b1 ∧ b1.op = .write .weak v ∧ b1.fp = plate t.1 a0 := by
  obtain ⟨⟨rc, hs⟩, hev⟩ := D
  obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own hev
  cases heq
  rw [hs.rec_] at hr1; cases hr1
  have hi := hs.is
  unfold Is at hi
  have last {A B : Fp} {tm ac : Bool} {U : List (Access Loc Nat .unit)} (hU : Product t.1 a0 A B tm ac U) : ∃ (j : Nat) (v : Nat), U[j]? = some ⟨plate t.1 a0, .write .weak v⟩ := by
    obtain ⟨vA, vB, vC, ws, f, -, rfl, -⟩ := hU
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_append_right ([⟨A, .read .weak (.feed (if tm then .tmem else .src)) vA⟩, ⟨B, .read .weak (.feed .src) vB⟩] ++ if ac then [⟨plate t.1 a0, .read .weak (.feed .acc) vC⟩] else []) (List.mem_singleton_self (⟨plate t.1 a0, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩ : Access Loc Nat .unit)))
    exact ⟨j, _, hj⟩
  obtain ⟨U, op1, h0, hu, j, v, hv⟩ : ∃ U op1, rc.own[0]? = some [.issue op1] ∧ rc.unit[0]? = some U ∧ ∃ (j : Nat) (v : Nat), U[j]? = some ⟨plate t.1 a0, .write .weak v⟩ := by
    rcases hx with ⟨u, s, n, hx, rfl⟩ | ⟨u, s, n, ac, hx, rfl⟩ <;> rw [hx] at hi <;> cases hi
    · rename_i hU; exact ⟨_, _, rfl, rfl, last hU⟩
    · rename_i hU; exact ⟨_, _, rfl, rfl, last hU⟩
  rw [h0] at hj1
  rcases j1 with _ | j1 <;> simp at hj1
  subst hj1
  obtain ⟨a, b1, ha, hfp, -, hw, -⟩ := W.V.units hev hs.rec_ h0 (n := 0) (j := j) (by rw [hu]; exact hv)
  exact ⟨a, b1, v, ha, hw _ _ rfl, hfp⟩

/-- What a write of a whole tile is to a cell of it. -/
theorem whole {a0 v : Nat} (ha : H.ev a = .unit i0 b1) (hw : b1.op = .write .weak v) (hf : b1.fp = plate c a0) (hr : r < 128) (hp : a0 ≤ p ∧ p < a0 + 128) : IsUnit H a ∧ H.Writes a ∧ ¬H.Reads a ∧ H.In a (.cell c r p) :=
  ⟨⟨_, _, ha⟩, by simp [Exec.Writes, acc?, ha, hw, Op.writes], by simp [Exec.Reads, acc?, ha, hw, Op.reads], by simp only [Exec.In, Exec.fp, ha, hf]; exact in_plate.2 ⟨r, hr, p - a0, by omega, by congr 1; omega⟩⟩

/-- The leading lane past the first product of a block's scores has them written. -/
theorem score_there (hl : Lead runs t) (hc : t.1.val = c) (D : Doo t x i j' y e) (ht : t1 < (world runs c).T) (hj : j < (world runs c).n k q c t1) (hh : h < 2) (hlt : (⟨t1 + 1, j, sAt j h + 0, .fence .tcAfter⟩ : Entry).lt x.toEntry) :
    ∃ (xs : Item) (is : Nat) (i2 a : E) (b1 : Access Loc E .unit) (v st : Nat), xs.toEntry = ⟨t1 + 1, j, sAt j h + 0, .scores h st 0⟩ ∧ is < i ∧ Doo t xs is 0 (.issue (.mma (128 * h) (128, 128))) i2 ∧ H.ev a = .unit i2 b1 ∧ b1.op = .write .weak v ∧ b1.fp = plate c (128 * h) := by
  subst hc
  obtain ⟨m, is, i2, hi, D2⟩ := W.sooner (y' := .issue (.mma (128 * h) (128, 128))) D (first_score (k := k) (q := q) (c := t.1) (Wo := world runs t.1) hl.1 hl.2 ht hj hh) hlt (j' := 0) (p := 0) fun m r' h => by unfold Is at h; cases h; rfl
  obtain ⟨a, b1, v, h1, h2, h3⟩ := W.writes_all D2 (a0 := 128 * h) (.inl ⟨_, _, _, rfl, rfl⟩)
  exact ⟨_, is, i2, a, b1, v, _, rfl, hi, D2, h1, h2, h3⟩
theorem sum_there (hl : Lead runs t) (hc : t.1.val = c) (D : Doo t x i j' y e) (ht : t1 < (world runs c).T) (hh : h < 2) (hlt : (⟨t1 + 1, 1, mAt k q c (world runs c) t1 1 h + 6, .fence .tcAfter⟩ : Entry).lt x.toEntry) :
    ∃ (xs : Item) (is : Nat) (i2 a : E) (b1 : Access Loc E .unit) (v st : Nat), xs.toEntry = ⟨t1 + 1, 1, mAt k q c (world runs c) t1 1 h + 6, .sums h st 0 false⟩ ∧ is < i ∧ Doo t xs is 0 (.issue (.mma (256 + 128 * h) (128, 128))) i2 ∧ H.ev a = .unit i2 b1 ∧ b1.op = .write .weak v ∧ b1.fp = plate c (256 + 128 * h) := by
  subst hc
  obtain ⟨st, hm⟩ := first_sum (k := k) (q := q) (c := t.1) (Wo := world runs t.1) hl.1 hl.2 ht hh
  obtain ⟨m, is, i2, hi, D2⟩ := W.sooner (y' := .issue (.mma (256 + 128 * h) (128, 128))) D hm hlt (j' := 0) (p := 0) fun m r' h => by unfold Is at h; cases h; rfl
  obtain ⟨a, b1, v, h1, h2, h3⟩ := W.writes_all D2 (a0 := 256 + 128 * h) (.inr ⟨_, _, _, _, rfl, rfl⟩)
  exact ⟨_, is, i2, a, b1, v, _, rfl, hi, D2, h1, h2, h3⟩

variable (hP : ∀ t, P t = runs t)
include hP

/-- What a work on a cell is as an access. -/
theorem cel_data (h : Celt c r p e) (hu : IsUnit H e) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) := by
  obtain ⟨i9, b9, h9⟩ := hu
  have tx : H.proxy e ≠ .texture := unit_ne_texture (i := i9) (by simp [issueOf, h9])
  have rd {i0 : E} {fp : Fp} {o : AsyncOperand} {v : Val} (he : H.ev e = .unit i0 ⟨fp, .read .weak (.feed o) v⟩) (ho : ∀ a, o ≠ .map a) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) :=
    ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simpa [Exec.operand?, acc?, he, Op.operand?] using ho⟩
  have wr {i0 : E} {fp : Fp} {v : Nat} (he : H.ev e = .unit i0 ⟨fp, .write .weak v⟩) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) :=
    ⟨.unit_write he, fun _ => ⟨v, by simp [Exec.wv, acc?, he]⟩, tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  have ad {i0 : E} {b1 : Access Loc E .unit} {ac : Bool} (he : H.ev e = .unit i0 b1) (hb : AddsTo ac b1.op) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) := by
    obtain ⟨fp, o⟩ := b1
    rcases hb with ⟨v, h⟩ | ⟨-, v, h⟩ <;> simp only at h <;> subst h
    · exact wr he
    · exact rd he nofun
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | score D he _ _ _ _ _ _ _ hb => exact ad he hb
  | @prob _ _ _ _ b1 _ _ _ _ _ _ _ D he _ _ _ _ _ _ _ _ hb => obtain ⟨fp, o⟩ := b1; simp only at hb; subst hb; exact rd he nofun
  | sum D he _ _ _ _ _ _ _ _ hb => exact ad he hb
  | ld D he => exact rd he nofun
  | st D he => exact wr he
  | @again _ _ _ _ _ _ _ _ _ _ _ w b1 D he _ _ _ _ _ _ _ _ _ hb =>
    obtain ⟨fp, o⟩ := b1
    cases w <;> obtain ⟨v, h⟩ := hb <;> simp only at h <;> subst h
    · exact rd he nofun
    · exact wr he
  | out D he => exact rd he nofun

theorem cel_cause (ha : ¬H.IsInit a) (hb : ¬H.IsInit b) (hla : H.In a (.cell c r p)) (hlb : H.In b (.cell c r p)) (h : H.BaseCause a b) (hne : a ≠ b) : H.Cause a b := by
  have side {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.cell c r p)) : H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) := by
    have hC := (W.cel_at hP hi hl).2.2
    rcases W.cel_kind hP hC with hu | ⟨t, x, i, s, v, b, D, -⟩ | ⟨t, x, i, s, v, D, -⟩
    · exact (W.cel_data hP hC hu).2.2
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
  exact h.on_cell hla hlb (by rw [(W.space_ _).1]; rfl) hne (side ha hla).2 (side hb hlb).2 (side ha hla).1 (side hb hlb).1

/-- **What a work reads was written after the grant.** -/
theorem cel_source (hr : r < 128) (hC : Celt c r p e) (hu : IsUnit H e) (hrd : H.Reads e) : ∃ a, IsUnit H a ∧ H.Writes a ∧ ¬H.Reads a ∧ H.In a (.cell c r p) ∧ H.BaseCause a e := by
  obtain ⟨i9, b9, h9⟩ := hu
  have rd {i0 : E} {b1 : Access Loc E .unit} (he : H.ev e = .unit i0 b1) : b1.op.reads = true := by simpa [Exec.Reads, acc?, he] using hrd
  have fin {a : E} {b1 : Access Loc E .unit} {i0 : E} {a0 v : Nat} (ha : H.ev a = .unit i0 b1) (hw : b1.op = .write .weak v) (hf : b1.fp = plate c a0) (hp : a0 ≤ p ∧ p < a0 + 128) (h : H.BaseCause a e) : ∃ a, IsUnit H a ∧ H.Writes a ∧ ¬H.Reads a ∧ H.In a (.cell c r p) ∧ H.BaseCause a e := by
    obtain ⟨h1, h2, h3, h4⟩ := W.whole ha hw hf hr hp; exact ⟨a, h1, h2, h3, h4, h⟩
  cases hC with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | st D he => have := rd he; cases this
  | @score t x i i0 b1 t1 j h n _ D he hc hl hx ht hj hh hn hb hf hp =>
    obtain ⟨hn0, v, hop⟩ : n ≠ 0 ∧ ∃ v, b1.op = .read .weak (.feed .acc) v := by
      rcases hb with ⟨_, h⟩ | ⟨h, h'⟩
      · have := rd he; rw [h] at this; cases this
      · exact ⟨by simpa using h, h'⟩
    obtain ⟨xs, is, i2, a, b2, v2, st, hxs, hlt, D2, h1, h2, h3⟩ := W.score_there hl hc D ht hj hh (lt_place rfl (place_of hx) (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
    exact fin h1 h2 h3 hp (W.piped D2 D ((W.idx D2 D).1 hlt) h1 he (by rw [h2, hop]; simp [Op.operand?, pipes]) nofun).reach
  | @sum t x i i0 b1 t1 j h n _ D he hc hl hx ht hj1 hj hh hn hb hf hp =>
    obtain ⟨hn0, v, hop⟩ : (n ≠ 0 ∨ j ≠ 1) ∧ ∃ v, b1.op = .read .weak (.feed .acc) v := by
      rcases hb with ⟨_, h⟩ | ⟨h, h'⟩
      · have := rd he; rw [h] at this; cases this
      · exact ⟨by simpa using h, h'⟩
    obtain ⟨xs, is, i2, a, b2, v2, st, hxs, hlt, D2, h1, h2, h3⟩ := W.sum_there hl hc D ht hh (lt_place rfl (place_of hx) (.inr ⟨rfl, by
      rcases Nat.lt_or_eq_of_le hj1 with h | h
      · exact .inl h
      · exact .inr ⟨h, by rw [← h]; plc⟩⟩))
    exact fin h1 h2 h3 hp (W.piped D2 D ((W.idx D2 D).1 hlt) h1 he (by rw [h2, hop]; simp [Op.operand?, pipes]) nofun).reach
  | @prob t x i i0 b1 t1 j h n _ _ _ D he hc hl hx ht hj1 hj hh hn hb hf hp =>
    -- the scores of the block of keys that the probabilities are of
    obtain ⟨xs, is, i2, a, b2, v2, st, hxs, hlt, D2, h1, h2, h3⟩ := W.score_there (j := j - 1) hl hc D ht (by omega) hh (lt_place rfl (place_of hx) (.inr ⟨rfl, .inl (by plc)⟩))
    exact fin h1 h2 h3 (by omega) ((W.score_prob hl hc D2 rfl h1 (by rw [h2]; rfl) hh (by omega) (by decide) (place_of hxs) D rfl ht hj1 hj (place_of hx) (by omega)).path (work_edge he (by rw [hb]; rfl)))
  | @ld t x i i0 t1 j n _ _ D he hc hw hx ht hj hn hr1 hp =>
    subst hc
    have hen : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.sc (wp t / 4)) ((world runs t.1).K k q t.1 t1 + j + 1) ⟨t1 + 1, j, 1, .wait (scored (wp t / 4)) (odd ((world runs t.1).K k q t.1 t1 + j + 1))⟩ := .sc hw ht hj
    obtain ⟨xw, iw, yw, b', hxw, hi, Dw, htc⟩ := W.waited D hen (lt_place rfl (place_of hx) (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
    obtain ⟨v, xa, ia, e0, sg, hv, hl, hs, Da, -, -⟩ := W.commit_of (n := (world runs t.1).K k q t.1 t1 + j) (by rw [hxw]; exact hen) Dw (by omega) (.inl ⟨_, rfl⟩)
    rw [show wld runs v = world runs t.1 from wld_eq hv, hv] at hs
    have hh : wp t / 4 < 2 := by omega
    have hdue := score_due (n := 0) hj (by decide) hh hs
    obtain ⟨xs, is, i2, a, b2, v2, st, hxs, hlt, D2, h1, h2, h3⟩ := W.score_there hl (congrArg Fin.val hv) Da ht hj hh (lt_place (y := xa.toEntry) rfl rfl hdue)
    refine fin h1 h2 h3 (by omega) ((W.to_lane hl D2 rfl h1 (by rw [h2]; rfl) (congrArg Fin.val hv) rfl hw ht hj D rfl (place_of hx) (by omega) le_rfl fun w l pl ha => ?_).path (work_edge he rfl))
    have := place_of hxs; simp only [Entry.place, Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3⟩ := this
    rw [e1, e2, e3]; exact score_due hj (by decide) hh ha
  | @again t x i i0 t1 j h n _ p2 p3 w b1 D he hc hw hx ht hj1 hj hh hn hs hb hf hr1 hp =>
    obtain rfl : w = false := by cases w <;> [rfl; (obtain ⟨_, e⟩ := hb; have := rd he; rw [e] at this; cases this)]
    obtain ⟨v1, hv1⟩ := hb
    subst hc
    have hen := Waits_.bar (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln t) (a := h) hw ht hj1 hj.le hh
    obtain ⟨v0, xa, ia, ya, sg, hv, ha, Da, hy, -⟩ := W.wait_in (.inr (.inr ⟨_, rfl⟩)) hen hs.1 (by dsimp only; omega) D rfl (lt_place rfl (place_of hx) (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (n := (world runs t.1).K k q t.1 t1 + t1 + j) (by omega) (p := 0) (by change 0 < 64; decide)
    generalize hpl : xa.place = pl at ha
    generalize hN : (world runs t.1).K k q t.1 t1 + t1 + j = N at ha
    obtain ⟨t3, j3, hw3, hZ, ht3, hj3, rfl, rfl⟩ := bar_seat ha (by omega)
    obtain ⟨rfl, rfl⟩ := K_eq2 hN hj.le hj3
    change xa.place = (t1 + 1, j, if j < (world runs t.1).n k q t.1 t1 then 8 else 2) at hpl
    rw [ite_eq_left hj] at hpl
    have hh4 : wp v0 / 4 = h := by omega
    have hen2 : Waits_ k q v0.1 (wld runs v0) (wp v0) (ln v0) (.sc (wp v0 / 4)) ((world runs t.1).K k q t.1 t1 + j + 1) ⟨t1 + 1, j, 1, .wait (scored (wp v0 / 4)) (odd ((world runs t.1).K k q t.1 t1 + j + 1))⟩ := by rw [show wld runs v0 = world runs t.1 from wld_eq hv, hv]; exact .sc hw3 ht hj
    obtain ⟨xw, iw, yw, b', hxw, hi, Dw, htc⟩ := W.waited Da hen2 (lt_place rfl hpl (by simp))
    obtain ⟨v, xb, ib, e0, sg', hv', hl, hs', Db, -, -⟩ := W.commit_of (n := (world runs t.1).K k q t.1 t1 + j) (by rw [hxw]; exact hen2) Dw (by omega) (.inl ⟨_, rfl⟩)
    have hvt : v.1 = t.1 := hv'.trans hv
    rw [show wld runs v = world runs t.1 from wld_eq hvt, hvt, hh4] at hs'
    have hdue := sum_due (t := t1) (j := 1) (n := 6) le_rfl (by decide) hh (by omega) hs'
    obtain ⟨xs, is, i2, a, b2, v2, st, hxs, hlt, D2, h1, h2, h3⟩ := W.sum_there hl (congrArg Fin.val hvt) Db ht hh (lt_place (y := xb.toEntry) rfl rfl hdue)
    exact fin h1 h2 h3 (by omega) ((W.sum_again hl (congrArg Fin.val hvt) D2 rfl h1 (by rw [h2]; rfl) hh le_rfl (by decide) (place_of hxs) rfl hw D rfl ht hj1 hj (n := 2 * n) (by rw [place_of hx]; rfl) hs.1 (by omega)).path (work_edge he (by rw [hv1]; rfl)))
  | @out t x i i0 t1 h n _ _ D he hc hw hx ht hh hn hr1 hp =>
    subst hc
    have hen := Waits_.sd (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln t) (u := h) hw ht hh
    obtain ⟨xw, iw, yw, b', hxw, hi, Dw, htc⟩ := W.waited D hen (lt_place rfl (place_of hx) (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
    obtain ⟨v, xa, ia, e0, sg, hv, hl, hs, Da, -, -⟩ := W.commit_of (n := t1) (by rw [hxw]; exact hen) Dw (by omega) (.inr ⟨_, rfl⟩)
    rw [show wld runs v = world runs t.1 from wld_eq hv, hv] at hs
    have hdue := sums_due (j := 1) (n := 6) (n_pos t1) (by decide) hh hs
    obtain ⟨xs, is, i2, a, b2, v2, st, hxs, hlt, D2, h1, h2, h3⟩ := W.sum_there hl (congrArg Fin.val hv) Da ht hh (lt_place (y := xa.toEntry) rfl rfl hdue)
    exact fin h1 h2 h3 (by omega) ((W.sum_out hl (congrArg Fin.val hv) D2 rfl h1 (by rw [h2]; rfl) hh (n_pos t1) (by decide) (place_of hxs) rfl hw D rfl ht (place_of hx) le_rfl).path (work_edge he rfl))

/-! ## The grant and the freeing -/

/-- Who is past barrier 2 finds the cells granted. -/
theorem grant_ex (D : Doo t x i j y e) (hw : wp t ≤ 12) (hlt : ∀ p, (⟨0, 30, 1, .bar p 2 416 true⟩ : Entry).lt x.toEntry) (hc : t.1.val = c) : ∃ (a : E) (u : Thread k) (x' : Item) (i' s : Nat) (v : Val) (b : Nat), Doo u x' i' 3 (.acc ⟨cells c, .rmw .weak (.alloc b 16) none v⟩) a ∧ x'.act = .alloc s ∧ ln u = 0 ∧ u.1.val = c := by
  subst hc
  obtain ⟨p, hb⟩ := bar2_in (k := k) (q := q) (c := t.1) (Wo := wld runs t) (l := ln t) hw
  obtain ⟨⟨_, hs⟩, hev⟩ := id D
  obtain ⟨ib, mb', rb, hib, hsb⟩ := W.done_ hs.came hb (hlt p)
  obtain ⟨u, hu, hu2⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = 384 := ⟨(t.1, ⟨384, by rw [W.set.nthreads]; decide⟩), rfl, rfl⟩
  have hwu : wp u = 12 := by change u.2.val / 32 = 12; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  obtain ⟨vb, vb', b, xa, ia, ua, a, s', n', ws, Db, Da, hxa, hp, -⟩ := W.gate2 hP hsb rfl hev hib hu (by omega)
  have hr' := (W.rare_ Da).bar hxa
  obtain ⟨⟨_, hsa⟩, hea⟩ := id Da
  have hm : (⟨0, 30, 0, .alloc 746⟩ : Entry) ∈ prog k q u.1 (wld runs u) (wp u) (ln u) := by
    rw [hwu]; exact in_before (List.mem_append_right _ (.head _))
  obtain ⟨i2, m2, r2, hi2, hs2⟩ := W.done_ hsa.came hm (by
    rcases hr'.2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact lt_place rfl h (by plc)
    · exact lt_place (y := xa.toEntry) rfl rfl (by dsimp only; omega))
  obtain ⟨b0, v, h3⟩ : ∃ b0 v, (r2.own[3]?).bind (·[0]?) = some (.acc ⟨cells u.1, .rmw .weak (.alloc b0 16) none v⟩) := by
    have hd := hs2.is
    unfold Is at hd
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocLead hl hb => exact ⟨_, _, rfl⟩
  obtain ⟨a2, D2⟩ := W.there hs2 hea (.inl hi2) h3
  rw [hu] at D2
  exact ⟨a2, u, _, i2, 746, v, b0, D2, rfl, h0, congrArg Fin.val hu⟩

/-- The issue of a work on a cell. -/
theorem cel_issue (h : Celt c r p e) (hu : IsUnit H e) : ∃ t x i i0 y, Doo t x i 0 y i0 ∧ t.1.val = c ∧ wp t ≤ 12 ∧ ∀ p, (⟨0, 30, 1, .bar p 2 416 true⟩ : Entry).lt x.toEntry := by
  obtain ⟨i9, b9, h9⟩ := hu
  have big {x : Item} {a b s : Nat} (hx : x.place = (a + 1, b, s)) : ∀ p, (⟨0, 30, 1, .bar p 2 416 true⟩ : Entry).lt x.toEntry := fun p => lt_place rfl hx (by plc)
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | score D he hc hl hx => exact ⟨_, _, _, _, _, D, hc, hl.1.le, big (place_of hx)⟩
  | prob D he hc hl hx => exact ⟨_, _, _, _, _, D, hc, hl.1.le, big (place_of hx)⟩
  | sum D he hc hl hx => exact ⟨_, _, _, _, _, D, hc, hl.1.le, big (place_of hx)⟩
  | ld D he hc hw hx => exact ⟨_, _, _, _, _, D, hc, by omega, big (place_of hx)⟩
  | st D he hc hw hx => exact ⟨_, _, _, _, _, D, hc, by omega, big (place_of hx)⟩
  | again D he hc hw hx => exact ⟨_, _, _, _, _, D, hc, by omega, big (place_of hx)⟩
  | out D he hc hw hx => exact ⟨_, _, _, _, _, D, hc, by omega, big (place_of hx)⟩

omit hP W in
theorem at_cells {k1 : Nat} {up : Upd} {v : Val} (hr : r < 128) (hp : p < 512) (D : Doo t x i k1 (.acc ⟨cells c, .rmw .weak up none v⟩) a) : H.In a (.cell c r p) := by
  simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact in_cells.2 ⟨r, hr, p, hp, rfl⟩

/-- What is granted was held by none. -/
theorem grant_cells {b0 : Nat} {w : Val} (D : Doo t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc b0 16) none w⟩) e) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c) : w = .unheld := by
  have mem {l : Loc} (hl : H.In e l) : ∃ r' < 128, ∃ p' < 512, l = .cell c r' p' := in_cells.1 (by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl)
  have hr := W.ha.read_initial (r := e) (v := .unheld) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.cell c 0 0, at_cells (by decide) (by decide) D⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨r', -, p', -, rfl⟩ := mem hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw hy hl hl' hne => by
      obtain ⟨r', h2, p', h3, rfl⟩ := mem hl'
      have hC := (W.cel_at hP hy hl).2.2
      refine W.cel_cause hP (not_init_own D.ev) hy hl' hl ?_ hne.symm
      rcases W.cel_kind hP hC with hu | ⟨t', x', i', s', v', b', D', hx', h0', hc'⟩ | ⟨t', x', i', s', v', D', hx', h0', hc'⟩
      · exact W.cel_first hP hC hu D hx hc
      · exact (hne (W.grant_one hP D' hx' h0' hc' D hx h0 hc)).elim
      · exact W.grant_free hP D hx h0 D' hx' h0' (hc.trans hc'.symm))
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

/-- What is freed holds numbers. -/
theorem free_cells {w : Val} (D : Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none w⟩) e) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c) : ∃ n, w = .num n := by
  have hr : ∃ n, H.rv e = .num n := by
    refine (W.ha.wf.rv_wf e (by simp [Exec.Reads, acc?, D.ev, Op.reads])).number fun y l hrf => ?_
    obtain ⟨hw, -, hyl, hl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨r, hr, p, hp, rfl⟩ := in_cells.1 (show l ∈ cells c by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl)
    have hR := W.rare_ D
    unfold Rarely at hR; rw [hx] at hR
    obtain ⟨a0, u, x', i', s', v', b', Da, hx', h0', hc'⟩ := W.grant_ex hP D hR.1.le (fun p => lt_place rfl hR.2 (by plc)) hc
    have hla : H.In a0 (.cell c r p) := at_cells hr hp Da
    have hne : a0 ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
    have hac : H.Cause a0 e := W.cel_cause hP (not_init_own Da.ev) (not_init_own D.ev) hla hl (W.grant_free hP Da hx' h0' D hx h0 (hc'.trans hc.symm)) hne
    by_cases hi : H.IsInit y
    · exact (W.ha.no_read_init hrf hi (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) hla (not_init_own Da.ev) hne hac).elim
    have hC := (W.cel_at hP hi hyl).2.2
    rcases W.cel_kind hP hC with hu | ⟨t', x1, i1, s1, v1, b1, D', hx1, h01, hc1⟩ | ⟨t', x1, i1, s1, v1, D', hx1, h01, hc1⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hP hC hu).2.1 hw
      rw [hn]; rfl
    · obtain rfl := W.grant_cells hP D' hx1 h01 hc1
      simp only [Exec.wv, acc?, D'.ev]; rfl
    · obtain rfl := W.free_one hP D' hx1 h01 hc1 D hx h0 hc
      exact (W.ha.rf_self hrf hi).elim
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

/-- **Every cell of Tensor Memory is used well.** -/
theorem protect_cell {done : Prop} (hr : r < 128) (hp : p < 512) : H.Protected (.cell c r p) done := by
  have hsp : H.space (.cell c r p) = .tmem := by rw [(W.space_ _).1]; rfl
  have at_ {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.cell c r p)) := (W.cel_at hP hi hl).2.2
  have cs {a b : E} (ha : ¬H.IsInit a) (hb : ¬H.IsInit b) (hla : H.In a (.cell c r p)) (hlb : H.In b (.cell c r p)) (h : H.BaseCause a b) (hne : a ≠ b) : H.Cause a b := W.cel_cause hP ha hb hla hlb h hne
  refine ⟨fun {a b} hne hw _ hi hi' hl hl' hu => .inr ?_, fun {e w} hread hi ho hl hw hl' => ?_, fun hfed {e} hi _ hl op hop => ?_, fun {a b} hco hadj hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [hsp]; exact nofun, fun hd e hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · exact (W.cel_order hP (at_ hi hl) (at_ hi' hl') hw hne fun h => W.own_unit (at_ hi hl) (at_ hi' hl') hw h (hu h)).imp (fun h => cs hi hi' hl hl' h hne) fun h => .inl (cs hi' hi hl' hl h hne.symm)
  · have hu : IsUnit H e := by
      rcases W.cel_kind hP (at_ hi hl) with hu | ⟨t, x, i, s, v, b, D, -⟩ | ⟨t, x, i, s, v, D, -⟩
      · exact hu
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
    obtain ⟨a, hua, hwa, hra, hla, hba⟩ := W.cel_source hP hr (at_ hi hl) hu hread
    have hia : ¬H.IsInit a := by obtain ⟨_, _, h⟩ := hua; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
    have hne : a ≠ e := by rintro rfl; exact hra hread
    have hca := cs hia hi hla hl hba hne
    by_cases hiw : H.IsInit w
    · exact .inr (.inr ⟨a, hwa, hla, W.ha.wf.co_init _ _ hiw hwa ⟨_, hl', hla⟩ (by rintro rfl; exact hia hiw), hne, hca⟩)
    rcases W.cel_kind hP (at_ hiw hl') with huw | ⟨t, x, i, s, v, b, D, hx, h0, hct⟩ | ⟨t, x, i, s, v, D, hx, h0, hct⟩
    · exact .inl ((W.cel_data hP (at_ hiw hl') huw).2.1 hw)
    · have hne' : w ≠ a := by rintro rfl; obtain ⟨_, _, h⟩ := hua; rw [D.ev] at h; cases h
      exact .inr (.inr ⟨a, hwa, hla, W.ha.co_of_cause hw hwa ⟨_, hl', hla⟩ hne' (cs hiw hia hl' hla (W.cel_first hP (at_ hia hla) hua D hx hct) hne'), hne, hca⟩)
    · have hne' : e ≠ w := by rintro rfl; obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
      exact .inr (.inl (cs hi hiw hl hl' (W.cel_last hP (at_ hi hl) hu D hx rfl hct) hne'))
  · rcases W.cel_kind hP (at_ hi hl) with hu | ⟨t, x, i, s, v, b, D, hx, h0, hct⟩ | ⟨t, x, i, s, v, D, hx, h0, hct⟩
    · obtain ⟨ho, -, hd⟩ := (W.cel_data hP (at_ hi hl) hu).1
      exact hd op hop fun hr => hfed.value W.ha hr ho
    · obtain rfl := W.grant_cells hP D hx h0 hct
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    · obtain ⟨n, rfl⟩ := W.free_cells hP D hx h0 hct
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · -- a unit writes: before it is the grant, or a unit's number
    obtain ⟨hwa, -, -⟩ := W.ha.wf.co_wf _ _ hco
    have hub : IsUnit H b := by
      rcases W.cel_kind hP (at_ hi hl') with hu | ⟨t, x, i, s, v, b, D, -⟩ | ⟨t, x, i, s, v, D, -⟩
      · exact hu
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
    by_cases hia : H.IsInit a
    · exfalso
      obtain ⟨t, x, i, i0, y, D, hct, hw12, hx⟩ := W.cel_issue hP (at_ hi hl') hub
      obtain ⟨a0, u, x', i', s', v', b', Da, hx', h0', hc'⟩ := W.grant_ex hP D hw12 hx hct
      have hla : H.In a0 (.cell c r p) := at_cells hr hp Da
      have hw0 : H.Writes a0 := by simp [Exec.Writes, acc?, Da.ev, Op.writes]
      have hi0 : ¬H.IsInit a0 := not_init_own Da.ev
      have hne : a0 ≠ b := by rintro rfl; obtain ⟨_, _, h⟩ := hub; rw [Da.ev] at h; cases h
      exact hadj a0 (W.ha.wf.co_init _ _ hia hw0 ⟨_, hl, hla⟩ (by rintro rfl; exact hi0 hia)) (W.ha.co_of_cause hw0 hwo.1 ⟨_, hla, hl'⟩ hne (cs hi0 hi hla hl' (W.cel_first hP (at_ hi hl') hub Da hx' hc') hne))
    rcases W.cel_kind hP (at_ hia hl) with hu | ⟨t, x, i, s, v, b, D, hx, h0, hct⟩ | ⟨t, x, i, s, v, D, hx, h0, hct⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hP (at_ hia hl) hu).2.1 hwa
      rw [hn] at hobj; cases hobj
    · obtain rfl := W.grant_cells hP D hx h0 hct
      simp [Exec.wv, acc?, D.ev, Op.mapR, Upd.eval, Val.obj] at hobj
    · have hne : b ≠ a := by rintro rfl; exact W.ha.wf.co_irrefl _ hco
      exact W.ha.co_cycle hco (W.ha.co_of_cause hwo.1 hwa ⟨_, hl', hl⟩ hne (cs hi hia hl' hl (W.cel_last hP (at_ hi hl') hub D hx rfl hct) hne))
  · -- each use is its own block's
    refine (hr.2.2.2 ?_).elim
    rw [show H.home (.cell c r p) = c by rw [(W.space_ _).2]; rfl]
    rcases W.cel_kind hP (at_ hr.not_init hr.2.1) with hu | ⟨t, x, i, s, v, b, D, hx, h0, hct⟩ | ⟨t, x, i, s, v, D, hx, h0, hct⟩
    · have hC := at_ hr.not_init hr.2.1
      have key {t : Thread k} {x : Item} {i : Nat} {y : Ev Loc} {i0 : E} {b1 : Access Loc E .unit} (D : Doo t x i 0 y i0) (he : H.ev e = .unit i0 b1) (hct : t.1.val = c) : H.originCta e = c := by
        rw [originCta, he]; exact (W.V.cta_own D.ev).trans hct
      obtain ⟨i9, b9, h9⟩ := hu
      cases hC with
      | grant D => rw [D.ev] at h9; cases h9
      | free D => rw [D.ev] at h9; cases h9
      | score D he hc | prob D he hc | sum D he hc | ld D he hc | st D he hc | again D he hc | out D he hc => exact key D he hc
    · rw [originCta, D.ev]; exact (W.V.cta_own D.ev).trans hct
    · rw [originCta, D.ev]; exact (W.V.cta_own D.ev).trans hct
  · rcases W.cel_kind hP (at_ hi hl) with hu | ⟨t, x, i, s, v, b, D, hx, h0, hct⟩ | ⟨t, x, i, s, v, D, hx, h0, hct⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hP (at_ hi hl) hu).2.1 hw
      rw [hn]; rfl
    · obtain rfl := W.grant_cells hP D hx h0 hct
      simp only [Exec.wv, acc?, D.ev]; rfl
    · obtain ⟨n, rfl⟩ := W.free_cells hP D hx h0 hct
      simp only [Exec.wv, acc?, D.ev]; rfl
end Play
end Lachesis.FA4Causal
