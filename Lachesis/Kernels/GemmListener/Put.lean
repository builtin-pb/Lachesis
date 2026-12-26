import Kernels.GemmListener.PutReads
import Kernels.GemmListener.StoringBase
import Kernels.GemmListener.Sums

/-! # A word of a store buffer holds two of the results

Through a quarter the thread goes by its row's scale and its column's, loaded from the host's memory at the square's beginning, by the quarter's 32 columns' scales, which the block's threads have staged for each other, and by the sums that it has just loaded.
-/

namespace Lachesis.GemmListener.Put
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {u : Thread k} {i j v q c : Nat} {x : Entry} {y : Ev Loc} {e : E}

/-- Entry `x` lies in square `v`, at line `n` or behind it. -/
def Behind (v n : Nat) (x : Entry) : Prop := x.v = v + 1 ∧ x.j = 0 ∧ n ≤ x.i
theorem Behind.lt {n n' : Nat} {A : Act} {x0 : Entry} (h : Behind v n x) (hs : Sits v n' A x0) (hn : n' < n) : x0.lt x := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨h4, h5, h6, -⟩ := hs; unfold Entry.lt; omega
/-- What lies between two entries of a square is of it, and at a line between theirs. -/
theorem between {n n' v' : Nat} {A : Act} {x0 x' : Entry} (hs : Sits v n A x0) (hx : x.v = v + 1 ∧ x.j = 0) (h : On v' n' x') (h1 : x0.lt x') (h2 : x'.lt x) : v' = v ∧ n < n' ∧ n' < x.i := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨a4, a5, a6, -⟩ := hs; unfold Entry.lt at h1 h2; omega

/-- The row's scale. -/
theorem row_told (R : W.Right) (D : W.Do u i x j y e) (hw : 4 ≤ wp u) (hv : v < W.sq (World.clu u)) (hx : Behind v 1309 x) (hr : W.row u v < M k) : (W.told u i).row = rowScale k d (W.row u v) := by
  obtain ⟨x0, hx0, hs⟩ := (in_told (W := el u) (a := W.ans (World.clu u)) (c := u.1) (l := ln u) hv hw).2.1 (.inr hr)
  obtain ⟨i0, r, o, h⟩ := told_from R D hx0 hs (hx.lt hs (by unfold rowL; split <;> omega)) (·.row) fun {x' _ _} ht st => st.2.1 fun n hn => by
    obtain ⟨hm, h1, h2⟩ := ht (by rw [hn]; rfl)
    have T := tells hm
    unfold Tells at T; rw [hn] at T
    obtain ⟨_, -, T⟩ := T
    have := between hs ⟨hx.1, hx.2.1⟩ T h1 h2; omega
  exact h.trans (row_loaded R o hs.2.2.2.1)

/-- The thread's own column's scale, or the one of all. -/
theorem scale_told (R : W.Right) (D : W.Do u i x j y e) (hw : 4 ≤ wp u) (hv : v < W.sq (World.clu u)) (hx : Behind v 1321 x) (h : InCol k u.1 (W.ans (World.clu u)) v (seat u) ∨ field k 1304 1 ≠ 1) :
    (W.told u i).scale = columnScale k d (firstCol k u.1 (W.ans (World.clu u)) v + seat u) := by
  obtain ⟨x0, hx0, hs⟩ := (in_told (W := el u) (a := W.ans (World.clu u)) (c := u.1) (l := ln u) hv hw).2.2.1 h
  obtain ⟨i0, r, o, h⟩ := told_from R D hx0 hs (hx.lt hs (by unfold colL; split <;> omega)) (·.scale) fun {x' _ _} ht st => (st.2.2 fun n hn => by
    obtain ⟨hm, h1, h2⟩ := ht (by rw [hn]; rfl)
    have T := tells hm
    unfold Tells at T; rw [hn] at T
    obtain ⟨_, -, T⟩ := T
    have := between hs ⟨hx.1, hx.2.1⟩ T h1 h2; omega).1
  exact h.trans (col_loaded R o hs.2.2.2.1).1

theorem quarter_lines : ∀ q < 4, ldL q < putL q ∧ scL q + 8 ≤ ldL q ∧ 1361 ≤ scL q ∧ (∀ q' < 4, ldL q < ldL q' → putL q + 4 ≤ ldL q') ∧ ∀ q' < 4, q' < q ∧ scL q' + 8 ≤ scL q ∨ q' = q ∨ q < q' ∧ putL q + 4 ≤ scL q' := by decide

/-- **The scales of a quarter's columns.** -/
theorem col_told (R : W.Right) (D : W.Do u i x j y e) (hw : 4 ≤ wp u) (hv : v < W.sq (World.clu u)) (hq : q < 4) (hx : Behind v (putL q) x) (hx' : x.i < putL q + 4) (hr : W.row u v < M k) (hc : W.col u v q + c < N k) (hc' : c < 32) :
    (W.told u i).col c = columnScale k d (W.col u v q + c) := by
  obtain ⟨l1, l2, l3, -, l4⟩ := quarter_lines q hq
  obtain ⟨-, -, one, each⟩ := in_told (W := el u) (a := W.ans (World.clu u)) (c := u.1) (l := ln u) hv hw
  by_cases hf : field k 1304 1 = 1
  · obtain ⟨x0, hx0, hs⟩ := each hf q hq (c / 4) (by omega)
    obtain ⟨i0, r, o, h⟩ := told_from R D hx0 hs (hx.lt hs (by omega)) (·.col c) fun {x' _ _} ht st => (st.2.2 fun n hn => by
      obtain ⟨hm, h1, h2⟩ := ht (by rw [hn]; rfl)
      have T := tells hm
      unfold Tells at T; rw [hn] at T
      obtain ⟨_, -, T⟩ := T
      have := between hs ⟨hx.1, hx.2.1⟩ T h1 h2; have : colL k ≤ 1320 := by unfold colL; split <;> omega
      omega).2 c fun n hn => by
        obtain ⟨hm, h1, h2⟩ := ht (by rw [hn]; rfl)
        have T := stands hm
        unfold Stands at T; rw [hn] at T
        obtain ⟨-, -, -, q', hq', m, hm, rfl, _, -, T⟩ := T
        have := between hs ⟨hx.1, hx.2.1⟩ T h1 h2
        rcases l4 q' hq' with h | rfl | h <;> omega
    refine h.trans ?_
    obtain ⟨_, hd⟩ := o.did
    have h0 := o.ptr
    rw [hs.2.2.2.1] at hd
    generalize W.told u i0 = q0 at hd h0; generalize W.told u (i0 + 1) = q1 at hd ⊢
    cases hd with
    | bad hs => cases hs
    | loose hp => exact (hp h0).elim
    | @cols _ _ _ vs hl _ _ hv' =>
      have hvs : vs[c % 4]? = some vs[c % 4] := List.getElem?_eq_getElem (by omega)
      obtain ⟨e0, he0⟩ := o.all (j := 0) (n := c % 4) (y := .acc ⟨by_ u.1 (scaleAt (4 * (8 * q + c / 4) + c % 4)) 4, .read .weak .ret vs[c % 4]⟩) (by
        simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
        rw [show ((List.range 4).zip vs)[c % 4]? = some (c % 4, vs[c % 4]) from List.getElem?_zip_eq_some.2 ⟨List.getElem?_range (Nat.mod_lt c (by decide)), hvs⟩]; rfl)
      have es : 4 * (8 * q + c / 4) + c % 4 = 32 * q + c := by omega
      rw [es] at he0
      have hreal := R.real D hx.1 hv
      obtain ⟨b1, b2⟩ := real_small (t := u) W.set hreal
      have hz := W.set.host.columns
      unfold World.row at hr; unfold World.col at hc
      have inC : InCol k u.1 (W.ans (World.clu u)) v (32 * q + c) := ⟨.inr (by omega), by unfold Low2; omega⟩
      obtain ⟨t, i', x', _, _, h1, h2, h3, D', h4, h5⟩ := staged R hf ⟨o.tag, he0⟩ (by omega) hw hv hq (by omega) hs.on inC
      have hclu : World.clu t = World.clu u := by unfold World.clu; rw [h1]
      have S := scale_told R D' h3 (by rw [hclu]; exact hv) ⟨h4.1, h4.2.1, h4.2.2.ge⟩ (.inl (by rw [h1, h2, hclu]; exact inC))
      have := hv' (c % 4) (by omega) _ (hvs.trans (congrArg some h5))
      rw [show (8 * q + c / 4) % 8 = c / 4 by omega, Nat.div_add_mod] at this
      rw [this, S, h1, h2, hclu, Nat.mod_mod, World.col, Nat.add_assoc]
      exact Nat.mod_eq_of_lt (single_bits ..).1
  · obtain ⟨x0, hx0, hs⟩ := one (.inr hf)
    have hl : colL k = 1311 := by unfold colL; rw [ite_eq_right hf]
    rw [hl] at hs
    obtain ⟨i0, r, o, h⟩ := told_from R D hx0 hs (hx.lt hs (by omega)) (·.col c) fun {x' _ _} ht st => (st.2.2 fun n hn => by
      obtain ⟨hm, h1, h2⟩ := ht (by rw [hn]; rfl)
      have T := tells hm
      unfold Tells at T; rw [hn, hl] at T
      obtain ⟨_, -, T⟩ := T
      have := between hs ⟨hx.1, hx.2.1⟩ T h1 h2; omega).2 c fun n hn => by
        have T := stands (ht (by rw [hn]; rfl)).1
        unfold Stands at T; rw [hn] at T
        exact (hf T.2.2.1).elim
    obtain ⟨h1, h2⟩ := col_loaded R o hs.2.2.2.1
    refine h.trans ?_
    rw [h2, h1, columnScale, ite_eq_right hf, ite_eq_right hf]

/-- **A word of a store buffer holds two of the results**, each its sum, scaled by its column's and its row's scale. -/
theorem _root_.Lachesis.GemmListener.put_scaled {rc : Rec} (R : W.Right) (V : W.Over u i x rc) {o : Nat} {own : Bool} (hx : x.act = .put o q j own) (hv : x.v = v + 1) {n h : Nat} (hn : n < 4) (hh : h < 2) (hr : W.row u v < M k) (hc : W.col u v q + (8 * j + 2 * n + h) < N k) :
    ∃ z, (rc.own[0]?).bind (·[n]?) = some (.acc ⟨by_ u.1 (o + 4 * n) 4, .write .weak z⟩) ∧ ∀ y, sum k d (W.row u v) (W.col u v q + (8 * j + 2 * n + h)) = some y →
      Scaled y (rowScale k d (W.row u v)) (columnScale k d (W.col u v q + (8 * j + 2 * n + h))) (z / 2 ^ (16 * h) % 2 ^ 16) := by
  obtain ⟨_, hd⟩ := V.did
  have h0 := V.ptr
  rw [hx] at hd
  generalize hq0 : W.told u i = q0 at hd h0; generalize W.told u (i + 1) = q1 at hd
  cases hd with
  | bad hs => cases hs
  | loose hp => exact (hp h0).elim
  | @put _ _ _ _ _ r vs hl hown hvs =>
    have key {n : Nat} (hn : n < 4) : ((List.range 4).zip vs)[n]? = some (n, vs[n]) := List.getElem?_zip_eq_some.2 ⟨List.getElem?_range hn, List.getElem?_eq_getElem _⟩
    obtain ⟨e, he⟩ := V.all (j := 0) (n := 0) (y := .acc ⟨by_ u.1 (o + 4 * 0) 4, .write .weak vs[0]⟩) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]; rw [key (by decide)]; rfl)
    have D : W.Do u i x 0 _ e := ⟨V.tag, he⟩
    have S := stands (R.mem D).1
    unfold Stands at S; rw [hx] at S
    obtain ⟨hwp, -, hq, hj, -, v', hv', h1, h2, h3⟩ := S
    obtain rfl : v = v' := by omega
    have T := tells (R.mem D).1
    unfold Tells at T; rw [hx] at T
    obtain ⟨v', -, h4, h5⟩ := T
    obtain rfl : v = v' := by omega
    obtain ⟨l1, l2, l3, l4, -⟩ := quarter_lines q hq
    have hb : Behind v (putL q) x := ⟨h1, h2, by omega⟩
    refine ⟨vs[n], by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]; rw [key hn]; rfl, fun y hy => ?_⟩
    obtain ⟨w, two, hw'⟩ := hvs n hn _ (List.getElem?_eq_getElem (by omega))
    rw [hown (h5.trans (decide_eq_true fun _ => .inr hr)), ← hq0, row_told R D hwp hv' ⟨h1, h2, by omega⟩ hr] at two
    -- the sums
    obtain ⟨x0, hx0, hs⟩ := (in_told (W := el u) (a := W.ans (World.clu u)) (c := u.1) (l := ln u) hv' hwp).1 q hq
    obtain ⟨i0, r0, o0, hsum⟩ := told_from R D hx0 hs (hb.lt hs l1) (·.sums) fun {x' _ _} ht st => st.1 fun n hn => by
      obtain ⟨hm, g1, g2⟩ := ht (by rw [hn]; rfl)
      have T := tells hm
      unfold Tells at T; rw [hn] at T
      obtain ⟨_, -, q', hq', T⟩ := T
      have := between hs ⟨h1, h2⟩ T g1 g2; have := l4 q' hq' (by omega); omega
    have hy' := loaded_sum R o0 hs.2.2.2.1 hs.1 rfl hq (show 8 * j + 2 * n + h < 32 by omega) hr hc hy
    rw [← congrFun hsum] at hy'
    have hcol := col_told R D hwp hv' hq hb (by omega) hr hc (by omega)
    obtain ⟨t0, t1⟩ := two_scaled two
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · rw [Nat.add_zero] at hy' hcol ⊢
      rw [hy', hcol] at t0
      rwa [hw', show w % 2 ^ 32 / 2 ^ (16 * 0) % 2 ^ 16 = w % 2 ^ 16 by omega]
    · rw [hy', hcol] at t1
      rwa [hw', show w % 2 ^ 32 / 2 ^ (16 * 1) % 2 ^ 16 = w / 2 ^ 16 % 2 ^ 16 by omega]

end Lachesis.GemmListener.Put
