import Kernels.FA4Causal.CellsHand

/-! # The uses of a cell are in order -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem lt_place {x y : Entry} {a b s a' b' s' : Nat} (h : x.place = (a, b, s)) (h' : y.place = (a', b', s')) (hl : a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ s < s')) : x.lt y := by
  simp only [Entry.place, Prod.mk.injEq] at h h'
  obtain ⟨rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := h'; exact hl

/-- Places compared. -/
macro "plc" : tactic => `(tactic| first | omega | (dsimp only; omega) | (split_ifs <;> omega) | (dsimp only; split_ifs <;> omega))

theorem AddsTo.obj {E : Type} {ac : Bool} {o : Op E .unit} (h : AddsTo ac o) : o.obj = false := by rcases h with ⟨_, rfl⟩ | ⟨-, _, rfl⟩ <;> rfl

/-- The first half of a pair's barrier are the softmax lanes. -/
theorem bar_seat {k : KLaunch} {q : Call} {c : Nat} {Wo : World} {w l z n p : Nat} {pl : Place} (h : Arrives_ k q c Wo w l (.bar z) n p pl) (hp : p < 32) :
    ∃ t j, w < 8 ∧ w = z ∧ t < Wo.T ∧ j ≤ Wo.n k q c t ∧ n = Wo.K k q c t + t + j ∧ pl = (t + 1, j, if j < Wo.n k q c t then 8 else 2) := by
  cases h with
  | bar hw ht hj => exact ⟨_, _, hw, rfl, ht, hj, rfl, rfl⟩
  | bar0' => omega
  | bar' => omega

theorem rd_seat {k : KLaunch} {q : Call} {c : Nat} {Wo : World} {w l u n p : Nat} {pl : Place} (h : Arrives_ k q c Wo w l (.rd u) n p pl) (hp : p < 128) :
    ∃ t j, w < 8 ∧ w / 4 = u ∧ t < Wo.T ∧ j < Wo.n k q c t ∧ n = Wo.K k q c t + j ∧ pl = (t + 1, j, 14) := by
  cases h with
  | rd hw ht hj => exact ⟨_, _, hw, rfl, ht, hj, rfl, rfl⟩
  | rd0 => omega
  | rd' => omega

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' j1 m n p c g h s s' t1 t2 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {w : Bool}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "K_ " c => World.K k q c (world runs c)
set_option quotPrecheck false in
local notation "n_ " c => World.n k q c (world runs c)

/-- A product is over at the wait for the scores of its block or a later one. -/
theorem to_soft (hl : Lead runs t) (D : Doo t x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : t.1.val = c) (hcu : u.1.val = c) (hw : wp u < 8) (ht : t1 < (world runs c).T) (hj : j < (n_ c) t1)
    (D' : Doo u x' i' j' y' b) (hx' : x'.place = (t1 + 1, j, s)) (hs : 1 < s) (hn : n ≤ (K_ c) t1 + j) (hpl : ∀ w l pl, Arrives_ k q c (world runs c) w l (.sc (wp u / 4)) n 0 pl → x.t < pl.1 ∨ x.t = pl.1 ∧ (x.j < pl.2.1 ∨ x.j = pl.2.1 ∧ x.s < pl.2.2)) :
    ∃ (xw : Item) (iw : Nat) (yw : Ev Loc) (b' : E), xw.place = (t1 + 1, j, 1) ∧ Doo u xw iw 1 yw b' ∧ tcEv yw = false ∧ H.BaseCause e b' := by
  subst hc
  have hu : u.1 = t.1 := Fin.ext hcu
  have hen : Waits_ k q u.1 (wld runs u) (wp u) (ln u) (.sc (wp u / 4)) ((K_ t.1) t1 + j + 1) ⟨t1 + 1, j, 1, .wait (scored (wp u / 4)) (odd ((K_ t.1) t1 + j + 1))⟩ := by rw [wld_eq hu, hu]; exact .sc hw ht hj
  obtain ⟨xw, iw, yw, b', hxw, hi, Dw, htc⟩ := W.waited D' hen (lt_place rfl hx' (by plc))
  refine ⟨xw, iw, yw, b', by rw [Entry.place, hxw], Dw, Dw.tc.symm.trans htc, ?_⟩
  exact W.made hl D hop he ho hu (by rw [hxw]; exact hen) Dw (by omega) (.inl ⟨_, rfl⟩) hpl

/-- It comes before what a lane of the softmax does with its block or a later one. -/
theorem to_lane (hl : Lead runs t) (D : Doo t x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : t.1.val = c) (hcu : u.1.val = c) (hw : wp u < 8) (ht : t1 < (world runs c).T) (hj : j < (n_ c) t1)
    (D' : Doo u x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (hx' : x'.place = (t1 + 1, j, s)) (hs : 2 < s) (hn : n ≤ (K_ c) t1 + j) (hpl : ∀ w l pl, Arrives_ k q c (world runs c) w l (.sc (wp u / 4)) n 0 pl → x.t < pl.1 ∨ x.t = pl.1 ∧ (x.j < pl.2.1 ∨ x.j = pl.2.1 ∧ x.s < pl.2.2)) : H.BaseCause e i1 := by
  obtain ⟨xw, iw, yw, b', hxw, Dw, hy, h1⟩ := W.to_soft hl D hop he ho hc hcu hw ht hj D' hx' (by omega) hn hpl
  subst hcu
  obtain ⟨_, _, _, _, hf, -⟩ := soft_in (k := k) (q := q) (c := u.1) (l := ln u) hw ht hj
  exact h1.path (W.into_work Dw hy D' hop' hf (lt_place hxw rfl (by plc)) (lt_place rfl hx' (by plc)))

/-- A lane's loads, and all it stores, are over when its warp's leading lane says that the last quarter is there. -/
theorem to_tail (hP : ∀ t, P t = runs t) (D : Doo u x i 0 (.issue (if w then .tcSt else .tcLd)) i0) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : u.1.val = c) (hw : wp u < 8) (ht : t1 < (world runs c).T) (hj : j < (n_ c) t1) (hx : x.place = (t1 + 1, j, s)) (hs : s < 16)
    (Da : Doo v xa i' 0 y a) (hy : tcEv y = false) (hxa : xa.place = (t1 + 1, j, 22)) (hv : v.1 = u.1) (hwv : wp v = wp u) : H.BaseCause e a := by
  subst hc
  obtain ⟨_, p2, p3, p4, -, -, -, hw2, hw3, hf, -⟩ := soft_in (k := k) (q := q) (c := u.1) (l := ln u) hw ht hj
  obtain ⟨_, _, _, p5, -, -, -, -, -, -, hb⟩ := soft_in (k := k) (q := q) (c := u.1) (l := ln v) hw ht hj
  -- the leading lane's wait at the warp's barrier
  have hb' : (⟨t1 + 1, j, 19, .wbar p5⟩ : Entry) ∈ prog k q v.1 (wld runs v) (wp v) (ln v) := by rw [wld_eq hv, hv, hwv]; exact hb
  obtain ⟨⟨_, hsa⟩, heva⟩ := id Da
  obtain ⟨ib, mb', rb, hib, hsb⟩ := W.done_ hsa.came hb' (lt_place rfl hxa (by plc))
  obtain ⟨v', hv'⟩ : ∃ v', (rb.own[1]?).bind (·[0]?) = some (.acc ⟨[.meet v.1 (wp v) full mb'], .read (.strong .acquire .cta) (.wait (.reached 32)) v'⟩) := by
    have hd := hsb.is
    unfold Is at hd; cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, Db⟩ := W.there hsb heva (.inl hib) hv'
  obtain ⟨i2, j2, y2, a2, D2, hy2, hp2⟩ := W.warp_sync hP hsb rfl Db.ev hv.symm hwv.symm
  refine (BaseCause.path ?_ hp2).path (W.way Db Da (lt_place rfl hxa (by plc)) rfl hy)
  cases w with
  | true => exact W.out (w := true) D he ho hw2 hf (lt_place hx rfl (by plc)) (by plc) D2 hy2 (lt_place rfl rfl (by plc))
  | false => exact W.out (w := false) D he ho hw3 hf (lt_place hx rfl (by plc)) (by plc) D2 hy2 (lt_place rfl rfl (by plc))

/-- The waits before the scores' products of a block that is not the run's first. -/
theorem score_in (hl : Lead runs t) (hc : t.1.val = c) (ht : t1 < (world runs c).T) (hj : j < (n_ c) t1) (hh : h < 2) (hpos : 0 < (K_ c) t1 + j) (hx : x.place = (t1 + 1, j, sAt j h + n)) :
    ∃ en a3, Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.tl h) ((K_ c) t1 + j) en ∧ (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry) ∈ prog k q t.1 (wld runs t) (wp t) (ln t) ∧ en.s < a3 ∧ (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry).lt x.toEntry := by
  subst hc
  by_cases h0 : j = 0
  · subst h0
    cases t1 with
    | zero => exact absurd hpos (by simp [World.K, cum])
    | succ t1 =>
      obtain ⟨-, -, h1, h2⟩ := weigh_in (k := k) (q := q) (c := t.1) (Wo := world runs t.1) (l := ln t) (t := t1) (u := h) hl.1 (by omega) (n_pos t1) le_rfl hh
      exact ⟨_, _, h1, h2, by dsimp only; omega, lt_place rfl hx (by plc)⟩
  · obtain ⟨-, -, h1, h2⟩ := weigh_in (k := k) (q := q) (c := t.1) (Wo := world runs t.1) (l := ln t) (t := t1) (u := h) hl.1 ht (show 1 ≤ j by omega) hj.le hh
    refine ⟨_, _, h1, h2, by dsimp only; omega, lt_place rfl hx (.inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩)⟩
    unfold mAt sAt; rw [ite_eq_left hj, ite_eq_right h0]; plc

/-- A lane's work with a block of keys comes before the products of the scores of a later one. -/
theorem lane_score (hP : ∀ t, P t = runs t) (D : Doo u x i 0 (.issue (if w then .tcSt else .tcLd)) i0) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : u.1.val = c) (hw : wp u < 8) (hh : wp u / 4 = h) (ht : t1 < (world runs c).T) (hj : j < (n_ c) t1) (hx : x.place = (t1 + 1, j, s)) (hs : s < 16)
    (hl : Lead runs t) (hct : t.1.val = c) (D' : Doo t x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (ht2 : t2 < (world runs c).T) (hj1 : j1 < (n_ c) t2) (hx' : x'.place = (t2 + 1, j1, sAt j1 h + n)) (hlt : (K_ c) t1 + j < (K_ c) t2 + j1) : H.BaseCause e i1 := by
  have hh2 : h < 2 := by omega
  obtain ⟨en, a3, h1, h2, h3, h4⟩ := W.score_in hl hct ht2 hj1 hh2 (by omega) hx'
  subst hct
  obtain ⟨v, xa, ia, ya, a, hv, hwv, -, hpl, Da, hy, hp⟩ := W.from_lane (b' := true) (t1 := t1) (j := j) hh2 h1 h2 h3 D' hop' h4 (Fin.ext hc) ⟨hw, hh⟩ hj hlt
  exact (W.to_tail hP D he ho hc hw ht hj hx hs Da hy hpl (Fin.ext (by rw [hv, hc])) hwv).path hp

/-- A lane's store of probabilities comes before the products that read them, and those of later blocks. -/
theorem store_prob (hP : ∀ t, P t = runs t) (D : Doo u x i 0 (.issue .tcSt) i0) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : u.1.val = c) (hw : wp u < 8) (hh : wp u / 4 = h) (ht : t1 < (world runs c).T) (hj : j < (n_ c) t1) (hx : x.place = (t1 + 1, j, if s < 3 then 9 + s else 15)) (hs : s < 4)
    (hl : Lead runs t) (hct : t.1.val = c) (D' : Doo t x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (ht2 : t2 < (world runs c).T) (h1 : 1 ≤ j1) (hj1 : j1 ≤ (n_ c) t2) (hx' : x'.place = (t2 + 1, j1, mAt k q c (world runs c) t2 j1 h + if n < 6 then 6 + n else 8 + n)) (hsn : s = 3 → 6 ≤ n) (hlt : (K_ c) t1 + j < (K_ c) t2 + j1) :
    H.BaseCause e i1 := by
  have hh2 : h < 2 := by omega
  subst hct
  obtain ⟨w1, w2, w3, w4⟩ := weigh_in (k := k) (q := q) (c := t.1) (Wo := world runs t.1) (l := ln t) (t := t2) (u := h) hl.1 ht2 h1 hj1 hh2
  by_cases h3 : s = 3
  · obtain ⟨v, xa, ia, ya, a, hv, hwv, -, hpl, Da, hy, hp⟩ := W.from_lane (b' := true) (t1 := t1) (j := j) hh2 w3 w4 (by dsimp only; omega) D' hop' (lt_place rfl hx' (.inr ⟨rfl, .inr ⟨rfl, by have := hsn h3; plc⟩⟩)) (Fin.ext hc) ⟨hw, hh⟩ hj hlt
    exact (W.to_tail (w := true) hP D he ho hc hw ht hj hx (by plc) Da hy hpl (Fin.ext (by rw [hv, hc])) hwv).path hp
  · obtain ⟨v, xa, ia, ya, a, hv, hwv, hvu, hpl, Da, hy, hp⟩ := W.from_lane (b' := false) (t1 := t1) (j := j) hh2 w1 w2 (by dsimp only; omega) D' hop' (lt_place rfl hx' (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (Fin.ext hc) ⟨hw, hh⟩ hj hlt
    obtain rfl := hvu rfl
    obtain ⟨p1, _, _, _, -, s1, s2, -⟩ := soft_in (k := k) (q := q) (c := t.1) (Wo := world runs t.1) (l := ln v) hw ht hj
    rw [← show wld runs v = world runs t.1 from wld_eq hv, ← hv] at s1 s2
    exact (W.out (w := true) D he ho s1 s2 (lt_place hx rfl (by plc)) (by plc) Da hy (lt_place rfl hpl (by simp))).path hp

/-- A block's scores come before the products that read its probabilities, and those of later blocks. -/
theorem score_prob (hl : Lead runs t) (hct : t.1.val = c) (D : Doo t x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hh : h < 2) (hj : j < (n_ c) t1) (hs : s < 8) (hx : x.place = (t1 + 1, j, sAt j h + s))
    (D' : Doo t x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (ht2 : t2 < (world runs c).T) (h1 : 1 ≤ j1) (hj1 : j1 ≤ (n_ c) t2) (hx' : x'.place = (t2 + 1, j1, mAt k q c (world runs c) t2 j1 h + if n < 6 then 6 + n else 8 + n)) (hlt : (K_ c) t1 + j < (K_ c) t2 + j1) : H.BaseCause e i1 := by
  obtain ⟨w1, w2, -, -⟩ := weigh_in (k := k) (q := q) (c := t.1) (Wo := world runs t.1) (l := ln t) (t := t2) (u := h) hl.1 (by rw [hct]; exact ht2) h1 (by rw [hct]; exact hj1) hh
  -- any lane that says that the block's probabilities are there
  obtain ⟨v, xa, ia, ya, a, hv, ha, Da, hy, hp⟩ := W.wait_in (.inl ⟨h, rfl⟩) w1 w2 (by dsimp only; omega) D' hop' (lt_place rfl hx' (.inr ⟨rfl, .inr ⟨rfl, by rw [hct]; plc⟩⟩)) (n := (K_ t.1) t2 + j1 - 1) (by plc) (p := 0) (by change 0 < 256; decide)
  subst hct
  generalize hpl : xa.place = pl at ha
  generalize hN : (K_ t.1) t2 + j1 - 1 = N at ha
  obtain ⟨t3, j3, hw3, rfl, ht3, hj3, hN3, rfl⟩ := rd_seat ha (by omega)
  change N = (K_ t.1) t3 + j3 at hN3
  · obtain ⟨xw, iw, yw, b', hxw, Dw, hyw, h5⟩ := W.to_soft (n := (K_ t.1) t1 + j) hl D hop he ho rfl (congrArg Fin.val hv) hw3 ht3 hj3 Da hpl (by decide) (by omega) fun w l pl ha => by
      simp only [Entry.place, Prod.mk.injEq] at hx
      obtain ⟨hx1, hx2, hx3⟩ := hx
      rw [hx1, hx2, hx3]; exact score_due hj hs hh ha
    exact (h5.path (W.way Dw Da (lt_place hxw hpl (by simp)) hyw hy)).path hp

/-- The sums of earlier blocks of keys come before a lane's scaling of them. -/
theorem sum_again (hl : Lead runs t) (hct : t.1.val = c) (D : Doo t x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hh : h < 2) (h1 : 1 ≤ j) (hs : s < 16) (hx : x.place = (t1 + 1, j, mAt k q c (world runs c) t1 j h + s))
    (hcu : u.1.val = c) (hw : 8 ≤ wp u ∧ wp u < 12) (D' : Doo u x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (ht2 : t2 < (world runs c).T) (h2 : 1 ≤ j1) (hj1 : j1 < (n_ c) t2) (hx' : x'.place = (t2 + 1, j1, 50 * h + 5 + n)) (hf : (⟨t2 + 1, j1, 50 * h + 4, .fence .tcAfter⟩ : Entry) ∈ prog k q u.1 (wld runs u) (wp u) (ln u))
    (hle : (K_ c) t1 + j ≤ (K_ c) t2 + j1) : H.BaseCause e i1 := by
  subst hcu
  have hen := Waits_.bar (k := k) (q := q) (c := u.1) (W := world runs u.1) (l := ln u) (a := h) hw ht2 h2 hj1.le hh
  obtain ⟨v, xa, ia, ya, a, hv, ha, Da, hy, hp⟩ := W.wait_in (.inr (.inr ⟨_, rfl⟩)) hen hf (by dsimp only; omega) D' hop' (lt_place rfl hx' (by plc)) (n := (K_ u.1) t2 + t2 + j1) (by plc) (p := 0) (by change 0 < 64; decide)
  generalize hpl : xa.place = pl at ha
  generalize hN : (K_ u.1) t2 + t2 + j1 = N at ha
  obtain ⟨t3, j3, hw3, hZ, ht3, hj3, rfl, rfl⟩ := bar_seat ha (by omega)
  · obtain ⟨rfl, rfl⟩ := K_eq2 hN hj1.le hj3
    rw [ite_eq_left hj1] at hpl
    have hh4 : wp v / 4 = h := by omega
    obtain ⟨xw, iw, yw, b', hxw, Dw, hyw, h5⟩ := W.to_soft (n := (K_ u.1) t2 + j1) hl D hop he ho hct (congrArg Fin.val hv) hw3 ht3 hj1 Da hpl (by decide) le_rfl fun w l pl ha => by
      simp only [Entry.place, Prod.mk.injEq] at hx
      obtain ⟨hx1, hx2, hx3⟩ := hx
      rw [hh4] at ha
      rw [hx1, hx2, hx3]; exact sum_due h1 hs hh hle ha
    exact (h5.path (W.way Dw Da (lt_place hxw hpl (by simp)) hyw hy)).path hp

/-- A tile's sums, and those before, come before what a lane lays out of them. -/
theorem sum_out (hl : Lead runs t) (hct : t.1.val = c) (D : Doo t x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hh : h < 2) (hj : j ≤ (n_ c) t1) (hs : s < 16) (hx : x.place = (t1 + 1, j, mAt k q c (world runs c) t1 j h + s))
    (hcu : u.1.val = c) (hw : 8 ≤ wp u ∧ wp u < 12) (D' : Doo u x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (ht2 : t2 < (world runs c).T) (hx' : x'.place = (t2 + 1, (n_ c) t2, 50 * h + 7 + n)) (hle : t1 ≤ t2) : H.BaseCause e i1 := by
  subst hcu
  have hen := Waits_.sd (k := k) (q := q) (c := u.1) (W := world runs u.1) (l := ln u) (u := h) hw ht2 hh
  obtain ⟨_, hf, -, -⟩ := out_in (k := k) (q := q) (c := u.1) (l := ln u) hw ht2 hh
  obtain ⟨xw, iw, yw, b', hxw, hi, Dw, htc⟩ := W.waited D' hen (lt_place rfl hx' (by plc))
  refine (W.made hl D hop he ho (Fin.ext hct.symm) (by rw [hxw]; exact hen) Dw (n := t1) (by plc) (.inr ⟨_, rfl⟩) fun w l pl ha => ?_).path
    (W.into_work Dw (Dw.tc.symm.trans htc) D' hop' hf (lt_place (by rw [Entry.place, hxw]) rfl (by plc)) (lt_place rfl hx' (by plc)))
  simp only [Entry.place, Prod.mk.injEq] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  rw [hct] at ha
  rw [show wld runs t = world runs u.1 by unfold wld; rw [Fin.ext hct]] at ha
  rw [hx1, hx2, hx3]; exact sums_due hj hs hh ha

/-- A lane's work with the sums comes before later products add to them. -/
theorem lane_sum {a1 a2 s2 : Nat} (D : Doo u x i 0 (.issue (if w then .tcSt else .tcLd)) i0) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : u.1.val = c) (hw : 8 ≤ wp u ∧ wp u < 12) (hh : h < 2) (h0 : 1 ≤ j) (hj : j ≤ (n_ c) t1) (hx : x.place = (t1 + 1, j, s))
    (hw1 : (⟨t1 + 1, j, a1, .tcwait s2 w⟩ : Entry) ∈ prog k q u.1 (wld runs u) (wp u) (ln u)) (hf : (⟨t1 + 1, j, a2, .fence .tcBefore⟩ : Entry) ∈ prog k q u.1 (wld runs u) (wp u) (ln u)) (hs : s < a1 ∧ a1 < a2 ∧ a2 < 50 * h + if j < (n_ c) t1 then 28 else 43)
    (hl : Lead runs t) (hct : t.1.val = c) (D' : Doo t x' i' 0 (.issue op') i1) (hop' : op'.tcgen05 = true) (ht2 : t2 < (world runs c).T) (h1 : 1 ≤ j1) (hj1 : j1 ≤ (n_ c) t2) (hx' : x'.place = (t2 + 1, j1, mAt k q c (world runs c) t2 j1 h + if n < 6 then 6 + n else 8 + n)) (hlt : (K_ c) t1 + j < (K_ c) t2 + j1) : H.BaseCause e i1 := by
  subst hct
  obtain ⟨w1, w2, -, -⟩ := weigh_in (k := k) (q := q) (c := t.1) (Wo := world runs t.1) (l := ln t) (t := t2) (u := h) hl.1 ht2 h1 hj1 hh
  obtain ⟨xa, ia, ya, a, hpl, Da, hy, hp⟩ := W.from_lane8 (t1 := t1) (j := j) hh w1 w2 (by dsimp only; omega) D' hop' (lt_place rfl hx' (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (Fin.ext hc) hw h0 hj hlt
  exact (W.out D he ho hw1 hf (lt_place hx rfl (by plc)) hs.2.1 Da hy (lt_place rfl hpl (.inr ⟨rfl, .inr ⟨rfl, hs.2.2⟩⟩))).path hp
end Play
end Lachesis.FA4Causal
