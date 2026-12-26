import Kernels.GemmListener.SumsReads
import Kernels.GemmListener.Values

/-! # The sums in the cells

By induction on a square's products: each reads the host's numbers from its stage, and adds to what the product before left. So the last leaves, in the cell of a row and a column, their whole sum, and that is what a storing thread loads.
-/

namespace Lachesis.GemmListener.Sums
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' v c p g : Nat} {x x' : Entry} {y y' : Ev Loc} {e a b r w i0 : E} {l : Loc}

/-- The sum over the first `32 n` numbers. -/
def upTo (k : KLaunch) (d : KDecoded) (i j n : Nat) : Option Nat :=
  (List.range n).foldlM (fun c s => Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 32).map fun q => token k d i (32 * s + q), Numerics.operand_length⟩ ⟨(List.range 32).map fun q => weight k d j (32 * s + q), Numerics.operand_length⟩ c) 0
theorem upTo_succ (i j n : Nat) : upTo k d i j (n + 1) = (upTo k d i j n).bind (Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 32).map fun q => token k d i (32 * n + q), Numerics.operand_length⟩ ⟨(List.range 32).map fun q => weight k d j (32 * n + q), Numerics.operand_length⟩) := by
  unfold upTo; rw [List.range_succ (n := n), List.foldlM_append]
  change (_ >>= fun c => _) = _
  simp only [List.foldlM_cons, List.foldlM_nil]
  exact bind_congr fun c => by exact bind_pure _

theorem Prod.num {n : Nat} (P : Prod W c v n w) : ∃ z, W.H.wv w = .num z := by
  obtain ⟨_, _, _, _, _, _, b1, _, _, _, z, U, -, -, -, -, h⟩ := P
  exact ⟨z, by simp [Exec.wv, acc?, U.ev, h]⟩

/-- What a product's unit reads from a stage: its own step's numbers. -/
theorem operand (R : W.Right) {α : Nat} {β : Nat × Nat} {s a' n h : Nat} {acc : Bool} (D : W.Do t i x 0 (.issue (.mma α β)) i0) (hx : x.act = .mma s a' acc n) (hg : x.g k = g) (hh : h < 2) (hc : bl k t.1 (lead (rk k t.1) + h) = c) (hcn : c < k.nctas) {fp : Fp} {z : Val}
    (he : W.H.ev r = .unit i0 ⟨fp, .read .weak (.feed .src) z⟩) (hf : (∀ l ∈ fp, l ∈ by_ c (rowsAt s) 16384) ∨ ∀ l ∈ fp, l ∈ by_ c (colsAt s) 8192) {q m : Nat} (hq : fp[q]? = some (sm c p)) (hl : ∀ {w}, Stg.Fills W c p g w → Leaves W w (sm c p) m) : z.part 8 q = some m := by
  have hrd : W.H.Reads r := by simp [Exec.Reads, acc?, he, Op.reads]
  have hfp : W.H.fp r = fp := by simp [Exec.fp, he]
  have T {l : Loc} (hl : l ∈ fp) : ∃ p, l = sm c p ∧ 33792 ≤ p ∧ Stg.Takes W c p g r := by
    have : ∃ p, l = sm c p ∧ 33792 ≤ p := by
      rcases hf with h | h <;> obtain ⟨p, e, h1, -⟩ := mem_by.1 (h l hl) <;> refine ⟨p, e, ?_⟩ <;> simp only [rowsAt, colsAt] at h1 <;> omega
    obtain ⟨p, rfl, hp⟩ := this
    exact ⟨p, rfl, hp, .mk D hx hg hh hc he hl fun l h => hf.imp (· l h) (· l h)⟩
  have hin := List.mem_of_getElem? hq
  obtain ⟨p', e, hp, T0⟩ := T hin
  obtain ⟨-, rfl⟩ := sm_inj e
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd (show sm c p ∈ W.H.fp r by rw [hfp]; exact hin)
  have := gets hrd (fun w l h => by
    obtain ⟨p, rfl, hp, T⟩ := T (show l ∈ fp by rw [← hfp]; exact (W.ha.wf.rf_wf _ _ _ h).2.2.2)
    exact (stage_from R hcn hp T h).num R) hrf (hl (stage_from R hcn hp T0 hrf)) (by rw [hfp]; exact hq)
  rwa [bits_sm, show W.H.rv r = z by simp [Exec.rv, acc?, he, Op.rv?]] at this

/-- **One product adds its 32 numbers to what it found.** -/
theorem prod_step (R : W.Right) (hc : c < k.nctas) {n : Nat} (P : Prod W c v n w) {r0 m0 c0 z : Nat} (hr : r0 < 128) (hm : m0 < 128) (hM : ownRow k c (W.ans (bl k c 0)) v + r0 < M k) (hN : firstCol k c (W.ans (bl k c 0)) v + m0 < N k)
    (h0 : upTo k d (ownRow k c (W.ans (bl k c 0)) v + r0) (firstCol k c (W.ans (bl k c 0)) v + m0) n = some c0) (h1 : upTo k d (ownRow k c (W.ans (bl k c 0)) v + r0) (firstCol k c (W.ans (bl k c 0)) v + m0) (n + 1) = some z)
    (before : ∀ n', n = n' + 1 → ∀ w, Prod W c v n' w → Leaves W w (.cell c r0 (128 * (v % 4) + m0)) c0) : Leaves W w (.cell c r0 (128 * (v % 4) + m0)) z := by
  obtain ⟨t, i, x, rc, b0, i0, b1, s, acc, q, zw, U, hx, hct, hv, hn, hop⟩ := P
  obtain ⟨-, hev, -, v1, hv1, j, hj, hq, hp, -, hacc⟩ := at_mma (R.mem U.doo).1 hx
  obtain ⟨-, -, -, v2, -, j2, -, hv2, hj2, -, -, hs⟩ := Stg.mma_step R U.doo hx
  obtain rfl : v1 = v := by omega
  obtain rfl : v2 = v1 := by omega
  obtain rfl : j2 = j := by omega
  have hg : x.g k = v2 * steps k + j2 := by unfold Entry.g; rw [hv2, hj2, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hS : 0 < steps k := by omega
  have hrc := W.set.rk_lt c
  have hrt : rk k t.1 = lead (rk k c) := by rw [hct]; exact rk_fst W.set hc
  have hll : lead (lead (rk k c)) = lead (rk k c) := by unfold lead; omega
  have hbt {q : Nat} (h : q < 4) : bl k t.1 q = bl k c q := by rw [hct]; exact bl_fst W.set hc h
  have hcl : bl k t.1 (lead (rk k t.1) + rk k c % 2) = c := by
    rw [hrt, hll, show lead (rk k c) + rk k c % 2 = rk k c by unfold lead; omega, hbt hrc, W.set.bl_rk hc]
  obtain ⟨_, _, _, hptr, hd⟩ := U.rcd.said
  rw [hx] at hd
  -- the block's unit
  obtain ⟨Un, hUn, hiss, hsum⟩ : ∃ Un, rc.unit[rk k c % 2]? = some Un ∧ (rc.own[0]?).bind (·[rk k c % 2]?) = some (.issue (.mma (128 * (v2 % 4)) (256, 128))) ∧ MmaSum c (rk k c % 2) (bl k t.1 (lead (rk k t.1))) (bl k t.1 (lead (rk k t.1) + 1)) s (v2 % 4) acc q Un := by
    cases hd with
    | bad hs => cases hs
    | loose hp => exact absurd hptr hp
    | mma _ hv0 hv1 =>
      rcases Nat.mod_two_eq_zero_or_one (rk k c) with hr | hr <;> rw [hr] at hcl ⊢
      · rw [Nat.add_zero] at hcl; exact ⟨_, rfl, rfl, by rw [hcl] at hv0 ⊢; exact hv0⟩
      · exact ⟨_, rfl, rfl, by rw [hcl] at hv1 ⊢; exact hv1⟩
  obtain ⟨A, B0, B1, vs, zz, hlen, hrd, hwr, hall, pA, pB, ⟨mA, mB0, mB1⟩, hprod⟩ := product hsum
  -- its write
  obtain ⟨hzw, hfw⟩ : zw = zz ∧ b0.fp = accFp c (v2 % 4) := by
    obtain ⟨n1, hn1⟩ := U.unit
    rw [hUn, Option.bind_some] at hn1
    rcases hall n1 _ hn1 with ⟨-, _, _, h⟩ | rfl
    · have := U.read h; rw [hop] at this; cases this
    · cases hwr.symm.trans hn1
      have := U.write rfl; rw [hop] at this; cases this; exact ⟨rfl, rfl⟩
  subst hzw
  -- its reads
  have rd {id : Nat} {fp : Fp} {op : AsyncOperand} (hi : (readList A B0 B1 c (v2 % 4) acc)[id]? = some (fp, op)) : ∃ v e i1, vs[id]? = some v ∧ W.Do t i x 0 (.issue (.mma (128 * (v2 % 4)) (256, 128))) i1 ∧ W.H.ev e = .unit i1 ⟨fp, .read .weak (.feed op) v⟩ := by
    obtain ⟨v, h2, h3⟩ := hrd id fp op hi
    obtain ⟨e, i1, b, he, hi1, name, hb⟩ := W.units U.issue U.rcd.rec_ hiss (b := ⟨fp, .read .weak (.feed op) v⟩) (n := id) (by rw [hUn]; exact h3)
    obtain ⟨fp', op'⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    have : op' = .read .weak (.feed op) v := by cases op' <;> simp [Op.mapR] at hb ⊢; exact hb
    subst this
    exact ⟨v, e, i1, h2, ⟨U.rcd.tag, hi1⟩, he⟩
  have hn4 : n = 4 * j2 + q := by omega
  obtain ⟨vA, eA, iA, hvA, DA, hA⟩ := rd (id := 0) rfl
  have xA : ∀ i < 32, vA.part 8 (32 * r0 + i) = some (token k d (ownRow k c (W.ans (bl k c 0)) v2 + r0) (32 * n + i)) := fun i hi =>
    operand R DA hx hg (Nat.mod_lt _ (by decide)) hcl hc hA (.inl mA) (pA r0 hr i hi) fun F => by
      rw [show 32 * n + i = 128 * j2 + (32 * q + i) by omega]
      exact (fill_leaves R F hj hc (by simp only [rowsAt]; omega)).1 r0 hr (32 * q + i) (by omega) (by rw [hs]) hM
  -- the columns: the first 64 lie in the pair's first block, the others in its second
  have hh2 : m0 / 64 < 2 := by omega
  have hq4 : lead (rk k c) + m0 / 64 < 4 := by unfold lead; omega
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = bl k c (lead (rk k c) + m0 / 64) := ⟨_, rfl⟩
  have hcb' : bl k t.1 (lead (rk k t.1) + m0 / 64) = cb := by rw [hrt, hll, hbt hq4, hcb]
  have hcbn : cb < k.nctas := by rw [hcb]; exact W.set.bl_lt hc hq4
  have hcbr : rk k cb = lead (rk k c) + m0 / 64 := by rw [hcb]; exact W.set.rk_bl hc hq4
  have hcb0 : bl k cb 0 = bl k c 0 := by rw [hcb]; exact W.set.bl_bl hc hq4 (by decide)
  obtain ⟨B, hrB, pB', mB⟩ : ∃ B, (readList A B0 B1 c (v2 % 4) acc)[1 + m0 / 64]? = some (B, .src) ∧ (∀ i < 32, B[32 * (m0 % 64) + i]? = some (sm cb (colsAt s + Arr.weight.spot (m0 % 64) (32 * q + i) 0))) ∧ ∀ l ∈ B, l ∈ by_ cb (colsAt s) 8192 := by
    have := pB m0 hm
    rcases (show m0 / 64 = 0 ∨ m0 / 64 = 1 by omega) with h | h <;> rw [h] at hcb' this ⊢ <;> simp only [↓reduceIte, one_ne_zero] at this
    · rw [Nat.add_zero] at hcb'; rw [hcb'] at this mB0; exact ⟨B0, rfl, this, mB0⟩
    · rw [hcb'] at this mB1; exact ⟨B1, rfl, this, mB1⟩
  obtain ⟨vB, eB, iB, hvB, DB, hB⟩ := rd hrB
  have hcol : firstCol k cb (W.ans (bl k c 0)) v2 + 64 * (rk k cb % 2) + m0 % 64 = firstCol k c (W.ans (bl k c 0)) v2 + m0 := by
    have hreal := R.real U.doo hv hv1
    have hclu : World.clu t = bl k c 0 := by unfold World.clu; exact hbt (by decide)
    rw [hclu] at hreal
    obtain ⟨_, _, h⟩ := square_at W.set hc hreal
    rw [(h c hc rfl).2.2.2, (h cb hcbn hcb0).2.2.2, hcbr]; unfold lead; omega
  have xB : ∀ i < 32, vB.part 8 (32 * (m0 % 64) + i) = some (weight k d (firstCol k c (W.ans (bl k c 0)) v2 + m0) (32 * n + i)) := fun i hi =>
    operand R DB hx hg hh2 hcb' hcbn hB (.inr mB) (pB' i hi) fun F => by
      rw [show 32 * n + i = 128 * j2 + (32 * q + i) by omega, ← hcol, ← hcb0]
      exact (fill_leaves R F hj hcbn (by simp only [colsAt]; omega)).2 (m0 % 64) (Nat.mod_lt _ (by decide)) (32 * q + i) (by omega) (by rw [hs]) (by rw [hcb0, hcol]; exact hN)
  have hC : (if acc then vs[3]?.bind (·.part 32 (128 * r0 + m0)) else some 0) = some c0 := by
    cases hacc' : acc with
    | false =>
      rw [hacc'] at hacc
      obtain ⟨rfl, rfl⟩ : j2 = 0 ∧ q = 0 := by simpa using hacc
      obtain rfl : n = 0 := by omega
      simpa [upTo] using h0
    | true =>
      rw [hacc'] at hacc
      have hjq : j2 ≠ 0 ∨ q ≠ 0 := by simpa using hacc
      obtain ⟨vC, eC, iC, hvC, DC, hC⟩ := rd (id := 3) (fp := accFp c (v2 % 4)) (op := .acc) (by rw [hacc']; rfl)
      simp only [↓reduceIte]
      rw [hvC, Option.bind_some]
      have hrC : W.H.Reads eC := by simp [Exec.Reads, acc?, hC, Op.reads]
      have hfC : W.H.fp eC = accFp c (v2 % 4) := by simp [Exec.fp, hC]
      have src {r1 m1 : Nat} {w : E} (hr1 : r1 < 128) (hm1 : m1 < 128) (hrf : W.H.rf w (.cell c r1 (128 * (v2 % 4) + m1)) eC) : Prod W c v2 (n - 1) w := by
        have hlC := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
        have same {t' : Thread k} {i' : Nat} {x' : Entry} {rc' : Rec} {n' : Nat} {c' : AsyncOp} {b0' : Access Loc Nat .unit} {i3 : E} {b2 : Access Loc E .unit} (U' : W.Unit t' i' x' rc' n' c' b0' i3 eC b2) : t = t' ∧ x = x' ∧ b2 = ⟨accFp c (v2 % 4), .read .weak (.feed .acc) vC⟩ := by
          obtain ⟨rfl, rfl⟩ := Event.unit.inj (hC.symm.trans U'.ev)
          obtain ⟨rfl, h, -⟩ := Event.own.inj (DC.ev.symm.trans U'.issue)
          obtain ⟨-, rfl⟩ := Prod.mk.inj h
          exact ⟨rfl, Option.some.inj (U.rcd.tag.symm.trans U'.rcd.tag), rfl⟩
        cases (World.cel_at R (not_init_unit hC) hlC).2.2 with
        | grant D | free D => have := D.ev.symm.trans hC; cases this
        | load U' hx' => obtain ⟨-, rfl, -⟩ := same U'; rw [hx] at hx'; cases hx'
        | sum U' hx' _ hv' _ =>
          obtain ⟨rfl, rfl, rfl⟩ := same U'
          obtain rfl := Nat.succ.inj (hv'.symm.trans hv)
          exact acc_from R hc U' hx hct hv rfl (n := n - 1) (by omega) hr1 hm1 hlC hrf
      have hcg := acc_get (a := v2 % 4) (c := c) hr hm
      obtain ⟨w', hrf⟩ := W.ha.wf.rf_total eC _ hrC (show Loc.cell c r0 (128 * (v2 % 4) + m0) ∈ W.H.fp eC by rw [hfC]; exact List.mem_of_getElem? hcg)
      have := gets hrC (fun w l h => by
        have hl := (W.ha.wf.rf_wf _ _ _ h).2.2.2
        rw [Exec.In, hfC] at hl
        obtain ⟨r1, hr1, m1, hm1, rfl⟩ := mem_acc.1 hl
        exact (src hr1 hm1 h).num) hrf (before (n - 1) (by omega) w' (src hr hm hrf)) (by rw [hfC]; exact hcg)
      rwa [bits_cell, show W.H.rv eC = vC by simp [Exec.rv, acc?, hC, Op.rv?]] at this
  rw [upTo_succ, h0, Option.bind_some] at h1
  refine ⟨128 * r0 + m0, by simp only [Exec.fp, U.ev, U.fp, hfw]; exact acc_get hr hm, ?_⟩
  rw [bits_cell, show W.H.wv w = .num zw by simp [Exec.wv, acc?, U.ev, hop]]
  exact hprod hr hm hvA hvB xA xB hC h1

/-- **The running sums.** -/
theorem prod_sum (R : W.Right) (hc : c < k.nctas) {r0 m0 : Nat} (hr : r0 < 128) (hm : m0 < 128) (hM : ownRow k c (W.ans (bl k c 0)) v + r0 < M k) (hN : firstCol k c (W.ans (bl k c 0)) v + m0 < N k) :
    ∀ n w, Prod W c v n w → ∀ z, upTo k d (ownRow k c (W.ans (bl k c 0)) v + r0) (firstCol k c (W.ans (bl k c 0)) v + m0) (n + 1) = some z → Leaves W w (.cell c r0 (128 * (v % 4) + m0)) z
  | 0, w, P, z, hz => prod_step R hc P hr hm hM hN (c0 := 0) rfl hz fun _ h => by cases h
  | n + 1, w, P, z, hz => by
    obtain ⟨c0, h0, -⟩ := Option.bind_eq_some_iff.1 (upTo_succ _ _ _ ▸ hz)
    exact prod_step R hc P hr hm hM hN h0 hz fun n' h w P' => by obtain rfl := Nat.succ.inj h; exact prod_sum R hc hr hm hM hN n w P' c0 h0

/-- **What a thread loads from Tensor Memory are its row's sums.** -/
theorem _root_.Lachesis.GemmListener.loaded_sum (R : W.Right) {q : Nat} {rc : Rec} (V : W.Over u i x rc) {A : Nat} (hx : x.act = .tcld A) (hv : x.v = v + 1) (hq : A = (wp u - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q) (hq4 : q < 4) (hj : j < 32)
    (hr : W.row u v < M k) (hc : W.col u v q + j < N k) {y : Nat} (hy : sum k d (W.row u v) (W.col u v q + j) = some y) : (W.told u (i + 1)).sums j = y := by
  have hl32 : ln u < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨_, hd⟩ := V.did
  have hp := V.ptr
  have hall := fun y => V.all (j := 0) (n := 0) (y := y)
  have hrec := V.rec_
  have hfine := V.fine
  rw [hx] at hd
  generalize W.told u i = p at hd hp; generalize W.told u (i + 1) = p' at hd ⊢
  cases hd with
  | loose h0 => exact (h0 hp).elim
  | bad _ _ _ _ h => exact (h A rfl).elim
  | badLd => simp [StepOut.fails] at hfine
  | @tcld _ _ _ _ vs h0 hlen hs =>
    obtain ⟨i0, hi0⟩ := hall _ rfl
    have hw : 4 ≤ wp u := (at_tcld (R.mem ⟨V.tag, hi0⟩).1 hx).1
    have hw8 : wp u < 8 := by have := W.set.tid u; change u.2.val / 32 < 8; omega
    have hjv := List.getElem?_eq_getElem (l := vs) (show j < vs.length by omega)
    generalize vs[j] = o at hjv
    -- the thread's read of its cell
    obtain ⟨r, i1, b, he, hi1, name, hb⟩ := W.units hi0 hrec (u := 0) rfl (n := j) (b := ⟨[.cell u.1 (32 * (wp u - 4) + ln u) (128 * (v % 4) + (32 * q + j))], .read .weak (.feed .tmem) o⟩) (by
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
      rw [(List.getElem?_zip_eq_some (z := (Loc.cell u.1 (32 * (wp u - 4) + ln u) (128 * (v % 4) + (32 * q + j)), o))).2 ⟨?_, hjv⟩]; · rfl
      unfold ldCells
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]
      congr 2 <;> omega)
    obtain ⟨fp', op'⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    have : op' = .read .weak (.feed .tmem) o := by cases op' <;> simp [Op.mapR] at hb ⊢; exact hb
    subst this
    obtain ⟨t', i', x', rc', n0, c', b0, U⟩ := World.unit_ R he
    obtain ⟨rfl, h, -, h'⟩ := Event.own.inj (hi1.symm.trans U.issue)
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    obtain rfl := Ev.issue.inj h'
    cases V.tag.symm.trans U.rcd.tag
    have hrd : W.H.Reads r := by simp [Exec.Reads, acc?, he, Op.reads]
    have hfp : W.H.fp r = [.cell u.1 (32 * (wp u - 4) + ln u) (128 * (v % 4) + (32 * q + j))] := by simp [Exec.fp, he]
    have hl : W.H.In r (.cell u.1 (32 * (wp u - 4) + ln u) (128 * (v % 4) + (32 * q + j))) := by rw [Exec.In, hfp]; exact .head _
    have hS : 0 < steps k := by have := W.set.host.depth.1; unfold steps; omega
    have src {w : E} (h : W.H.rf w (.cell u.1 (32 * (wp u - 4) + ln u) (128 * (v % 4) + (32 * q + j))) r) : Prod W u.1 v (4 * steps k - 1) w := load_from R U hx hv rfl (by omega) (by omega) (by omega) hl h
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hl
    have hcol : firstCol k u.1 (W.ans (bl k u.1 0)) v + (32 * q + j) = W.col u v q + j := (Nat.add_assoc _ _ _).symm
    have hz : (W.H.rv r).part _ 0 = some y := gets hrd (fun w l h => by
      have hl := (W.ha.wf.rf_wf _ _ _ h).2.2.2
      rw [Exec.In, hfp] at hl
      obtain rfl := List.mem_singleton.1 hl
      exact (src h).num) hrf (prod_sum R u.1.isLt (by omega) (by omega) hr (by rw [hcol]; exact hc) _ w (src hrf) y (by rw [show 4 * steps k - 1 + 1 = 4 * steps k by omega, hcol]; exact hy)) (by rw [hfp]; rfl)
    rw [bits_cell, show W.H.rv r = o by simp [Exec.rv, acc?, he, Op.rv?]] at hz
    cases o with
    | num z => exact (hs j z hjv).trans (by simpa [Val.part, bits] using hz)
    | _ => cases hz

end Lachesis.GemmListener.Sums
