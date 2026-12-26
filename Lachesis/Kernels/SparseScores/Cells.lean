import Kernels.SparseScores.Kept

/-! # The cells of Tensor Memory

Warp 14's first lane is granted them before the block's barrier 0, warp 0's first lane frees them after barrier 8. Between, one lane of warp 15 copies scales and has the products added, and the warps of a third read its sums between the commit of a split's products and the next split's.
-/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- Entry `x` is the `n`-th product of third `g` in split `j`, of task `T`. -/
structure Mm (k : KLaunch) (c T j g n : Nat) (x : Entry) : Prop where
  task : T < its k c
  of : Of k c T j
  third : g < 3
  num : n < 4
  ph : x.ph = 1
  at_ : x.n = 128 * sj T j + 10 * g + 6 + n

/-- A copy of scales to the four columns from `col` on stands at `B`. -/
def Cp (k : KLaunch) (c col B : Nat) : Prop :=
  (∃ T < its k c, 0 < sp k c T ∧ col = 384 + 4 * (T % 3) ∧ B = 128 * hd k c T + 2) ∨ ∃ T < its k c, ∃ j, Of k c T j ∧ ∃ a < 3, col = 396 + 12 * (j % 3) + 4 * a ∧ B = 128 * sj T j + 3 + a

/-- The scales' columns that the products of third `g` in split `j` of task `T` read: the keys' and the queries'. -/
def ScaleOf (T j g col : Nat) : Prop := col = 396 + 12 * (j % 3) + 4 * g ∨ col = 384 + 4 * (T % 3)

/-- A copy is before the products that read it, and they are before the next copy there. -/
theorem Cp.next {k : KLaunch} {c col B B' : Nat} (h : Cp k c col B) (h' : Cp k c col B') (hB : B < B') : ∃ T j g, ∀ x : Entry, x.ph = 1 → x.n = 128 * sj T j + 10 * g + 6 → Mm k c T j g 0 x ∧ ScaleOf T j g col ∧ B < x.n ∧ x.n < B' := by
  rcases h with ⟨T, hT, hs, rfl, rfl⟩ | ⟨T, hT, j, ho, a, ha, rfl, rfl⟩
  · have ho : Of k c T (pre k c T) := ⟨Nat.le_refl _, by rw [pre_succ]; omega⟩
    have h1 := hd_sj ho
    refine ⟨T, pre k c T, 0, fun x hx hn => ⟨⟨hT, ho, by decide, by decide, hx, hn⟩, .inr rfl, by simp only [sj] at hn; omega, ?_⟩⟩
    rcases h' with ⟨T', hT', hs', e, rfl⟩ | ⟨T', hT', j', ho', a', ha', e, rfl⟩
    · have : T < T' := by
        rcases Nat.lt_trichotomy T T' with h | rfl | h
        · exact h
        · omega
        · have := hd_lt (k := k) (c := c) h; have := hd_tl (k := k) (c := c) (i := T'); omega
      have := hd_lt (k := k) (c := c) this; simp only [sj] at hn; omega
    · omega
  · refine ⟨T, j, a, fun x hx hn => ⟨⟨hT, ho, ha, by decide, hx, hn⟩, .inl rfl, by omega, ?_⟩⟩
    rcases h' with ⟨T', hT', hs', e, rfl⟩ | ⟨T', hT', j', ho', a', ha', e, rfl⟩
    · omega
    · obtain rfl : a = a' := by omega
      have hj : j < j' := by
        rcases Nat.lt_trichotomy j j' with h | rfl | h
        · exact h
        · obtain rfl := ho.unique ho'; omega
        · have := sj_lt ho' ho h; omega
      have := sj_lt ho ho' hj; omega
/-- What a product reads was copied before it. -/
theorem ScaleOf.source {k : KLaunch} {c T j g n col : Nat} {x : Entry} (h : ScaleOf T j g col) (hm : Mm k c T j g n x) : ∃ B < x.n, Cp k c col B := by
  have h1 := hd_sj hm.of
  have h2 : sj T j = 2 * T + 1 + j := rfl
  have h3 := hm.at_; have h4 := hm.third
  have h5 := hm.of
  rcases h with rfl | rfl
  · exact ⟨128 * sj T j + 3 + g, by omega, .inr ⟨T, hm.task, j, hm.of, g, hm.third, rfl, rfl⟩⟩
  · exact ⟨128 * hd k c T + 2, by omega, .inl ⟨T, hm.task, by unfold Of at h5; rw [pre_succ] at h5; omega, rfl, rfl⟩⟩
theorem Mm.eq {k : KLaunch} {c T j g n T' j' g' n' : Nat} {x x' : Entry} (h : Mm k c T j g n x) (h' : Mm k c T' j' g' n' x') (e : x.n = x'.n) : T = T' ∧ j = j' ∧ g = g' ∧ n = n' := by
  have h1 := h.at_; have h2 := h'.at_; have := h.third; have := h'.third; have := h.num; have := h'.num
  obtain ⟨rfl, rfl⟩ := sj_inj h.of h'.of (by omega)
  refine ⟨rfl, rfl, ?_⟩; omega

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

/-- What an access of block `c`'s cell in row `r` and column `q` is: the grant, the free, a product's write or its read of the sum, its read of scales, a copy of scales, a lane's load. -/
inductive Cel (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c r q : Nat) (e : E) : Prop
  | grant {t x i n v p} (D : Do k d runs P ts H t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc n 16) none v⟩) e) (hq : x.act = .alloc p) (h0 : ln t = 0) (hc : t.1.val = c)
  | free {t x i v p} (D : Do k d runs P ts H t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩) e) (hq : x.act = .dealloc p) (h0 : ln t = 0) (hc : t.1.val = c)
  | sum {t x i i0 T j g n} {b : Access Loc E .unit} (D : Do k d runs P ts H t x i 0 (.issue (.mma (128 * g) (128, 128))) i0) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hm : Mm k c T j g n x) (he : H.ev e = .unit i0 b)
      (hq : 128 * g ≤ q ∧ q < 128 * g + 128) (hb : (∃ m, b.op = .write .weak m) ∨ 0 < n ∧ ∃ v, b.op = .read .weak (.feed .acc) v) : Cel k d runs P ts H c r q e
  | scale {t x i i0 T j g n col} {b : Access Loc E .unit} (D : Do k d runs P ts H t x i 0 (.issue (.mma (128 * g) (128, 128))) i0) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hm : Mm k c T j g n x) (he : H.ev e = .unit i0 b)
      (hr : ScaleOf T j g col) (hq : col ≤ q ∧ q < col + 4 ∧ 384 ≤ q) (hb : ∃ v, b.op = .read .weak (.feed .tmem) v) : Cel k d runs P ts H c r q e
  | cp {t x i i0 col w} {b : Access Loc E .unit} (D : Do k d runs P ts H t x i 0 (.issue (.tcCp true)) i0) (hw : wp t = 15) (hl : Lead t) (hc : t.1.val = c) (hn : x.ph = 1 ∧ Cp k c col x.n) (he : H.ev e = .unit i0 b)
      (hq : col ≤ q ∧ q < col + 4 ∧ 384 ≤ q) (hb : ∃ a, b.op = .copy a) (hw4 : w < 4 ∧ 32 * w ≤ r ∧ r < 32 * w + 32) (hf : b.fp = (List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * w + r) (col + j)) : Cel k d runs P ts H c r q e
  | load {t x i i0 T j a v} (D : Do k d runs P ts H t x i 0 (.issue .tcLd) i0) (hw : wp t < 12) (hc : t.1.val = c) (hi : T < its k c) (ho : Of k c T j) (hn : x.ph = 1 ∧ x.n = 128 * sj T j + 2 + 2 * a + a / 4 ∧ a < 8) (he : H.ev e = .unit i0 ⟨[.cell c r q], .read .weak (.feed .tmem) v⟩)
      (hq : 128 * (wp t / 4) ≤ q ∧ q < 128 * (wp t / 4) + 128) : Cel k d runs P ts H c r q e

variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' q r T : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

omit W in
theorem scaleA_in {c' sk : Nat} (h : Loc.cell c r q ∈ scaleA c' sk g) : c = c' ∧ r < 128 ∧ q = 396 + 12 * sk + 4 * g + r / 32 := by
  unfold scaleA at h; obtain ⟨r1, h1, h⟩ := List.mem_map.1 h; rw [List.mem_range] at h1; cases h; exact ⟨rfl, h1, rfl⟩
omit W in
theorem scaleB_in {c' sq : Nat} (h : Loc.cell c r q ∈ scaleB c' sq) : c = c' ∧ r < 128 ∧ 384 + 4 * sq ≤ q ∧ q < 384 + 4 * sq + 4 := by
  unfold scaleB at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h; obtain ⟨_, _, _, _, h⟩ := h; cases h; exact ⟨rfl, by omega, by omega, by omega⟩

variable (hP : ∀ t, P t = runs t)
include hP

/-- **What an access of a cell is.** -/
theorem cel_at (hi : ¬H.IsInit e) (hl : H.In e (.cell c r q)) : c < 148 ∧ r < 128 ∧ q < 512 ∧ Cel k d runs P ts H c r q e := by
  have nb {c' o n : Nat} (h : Loc.cell c r q ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : Loc.cell c r q ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have hct := W.set.cta t
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, rc, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have D : Doo t x i k1 (.acc b) e := ⟨⟨_, hs⟩, hev⟩
        generalize hx : x.act = a at ha
        cases ha
        case cells p v b h0 hb => obtain ⟨r', hr, q', hq, h⟩ := mem_cells.1 hl'; cases h; exact ⟨hct, hr, hq, .grant D hx h0 rfl⟩
        case freeCells p v h0 => obtain ⟨r', hr, q', hq, h⟩ := mem_cells.1 hl'; cases h; exact ⟨hct, hr, hq, .free D hx h0 rfl⟩
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl').elim
        case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hl'; cases h
        all_goals cases List.mem_singleton.1 hl'
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · subst h; cases List.mem_singleton.1 hl'
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl'] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : Loc.cell c r q ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, rc, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h, -, rc, hrc⟩
    · have hop := hw.op
      have hread := hw.read; have hcopy := hw.copy; have hwrite := hw.write
      have hfp := hw.fp
      have hct := W.set.cta t
      have hst := W.st hw.seen
      have ha := hw.acc
      have D : Doo t x i 0 (.issue c1) i0 := ⟨⟨_, hw.seen⟩, hw.issue⟩
      rw [hfp] at hl'
      generalize hx : x.act = a at ha hop
      cases ha
      case tcld p A q' v hq' =>
        obtain ⟨hw1, hph, T, hT, j1, ho, a1, ha1, hn, rfl⟩ := at_tcld hst hx
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        have e1 := hread _ _ _ rfl
        cases hop
        have e2 := List.mem_singleton.1 hl'; subst e2
        unfold rowCells at hq'
        obtain ⟨j2, hj2, h⟩ := List.mem_map.1 hq'
        rw [List.mem_range] at hj2
        simp only [Loc.cell.injEq] at h
        obtain ⟨rfl, h2, h3⟩ := h
        obtain ⟨fp, op⟩ := b
        simp only at hfp e1; subst hfp e1
        exact ⟨hct, by omega, by omega, .load D hw1 rfl hT ho ⟨hph, hn, ha1⟩ hev (by omega)⟩
      case loadS hs => obtain ⟨_, _, h⟩ := (hs _ hl').1; cases h
      case loadW hg => exact (nb (hg _ hl')).elim
      case loadZ hg _ => exact (nb (hg _ hl')).elim
      case loadE | commit => exact (nb hl').elim
      case cpS hs _ => exact (nb (hs _ hl')).elim
      case cpW o col hq =>
        obtain ⟨hw1, he, hph, h⟩ := at_cp hst hx
        have hC : Cp k t.1 col x.n := by
          rcases h with ⟨T, hT, h0, h1, -, h2⟩ | ⟨T, hT, j, ho, a, ha, h1, -, h2⟩
          · exact .inl ⟨T, hT, h0, h2, h1⟩
          · exact .inr ⟨T, hT, j, ho, a, ha, h2, h1⟩
        have hcol : 384 ≤ col ∧ col < 440 := by rcases h with ⟨T, hT, h0, h1, -, h2⟩ | ⟨T, hT, j, ho, a, ha, h1, -, h2⟩ <;> omega
        obtain ⟨a1, e1, -⟩ := hcopy _ rfl
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl'
        obtain ⟨r1, hr1, j1, hj1, h1⟩ := hl'
        cases h1
        cases hop
        exact ⟨hct, by omega, by omega, .cp (w := u) D hw1 he rfl ⟨hph, hC⟩ hev (by omega) ⟨a1, e1⟩ ⟨hq, by omega, by omega⟩ hfp⟩
      case mma sq sk g acc U hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
        obtain ⟨hw1, he, hph, T, hT, j1, ho, rfl, rfl, hg, b1, hb1, hn, rfl⟩ := at_mma hst hx
        cases hop
        have hM : Mm k t.1 T j1 g b1 x := ⟨hT, ho, hg, hb1, hph, hn⟩
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, hopr, hne, h7⟩ := hrs _ hj
          have e1 := hread _ _ _ hopr
          rcases h7 with ⟨-, h⟩ | ⟨rfl, hac, h⟩ | ⟨rfl, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'; rw [sm_eq] at h6; cases h6
          · obtain ⟨r1, hr1, q1, hq1, h8⟩ := (hds _).1 ((h _).1 hl')
            cases h8
            exact ⟨hct, hr1, by omega, .sum D hw1 he rfl hM hev ⟨by omega, by omega⟩ (.inr ⟨by simp at hac; omega, v, e1⟩)⟩
          · rcases h with h | h <;> rw [h] at hl'
            · obtain ⟨rfl, h3, h4⟩ := scaleA_in hl'
              exact ⟨hct, h3, by omega, .scale D hw1 he rfl hM hev (.inl rfl) (by omega) ⟨v, e1⟩⟩
            · obtain ⟨rfl, h3, h4⟩ := scaleB_in hl'
              exact ⟨hct, h3, by omega, .scale D hw1 he rfl hM hev (.inr rfl) (by omega) ⟨v, e1⟩⟩
        · obtain rfl := List.mem_singleton.1 hj
          obtain ⟨r1, hr1, q1, hq1, h8⟩ := (hds _).1 hl'
          cases h8
          exact ⟨hct, hr1, by omega, .sum D hw1 he rfl hM hev ⟨by omega, by omega⟩ (.inl ⟨n, hwrite _ _ rfl⟩)⟩
    · exfalso
      rw [hP] at hrc
      have := (List.getElem?_eq_some_iff.1 hrc).1; omega
end Play
end Lachesis.SparseScores.Pf
