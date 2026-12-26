import Kernels.FA4Causal.Right
import Kernels.FA4Causal.Reckon

/-! # What the multiplier reads of the inputs

A copy brings a tile of an input byte by byte, and zeros where the tile reaches over the input; the product that reads the stage reads what the copy before it wrote.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The host's byte. -/
theorem byte_at (hs : Setup k d q) {x : Input} {r h b o : Nat} (hr : r < q.rows x) (hh : h < q.heads) (hb : b < q.batches) (ho : o < 2 * q.cols x) :
    ∃ l n, k.allocLoc 1 (q.rowAt x r h b + o) = some l ∧ k.init d l = .num n ∧ n < 256 ∧ byte k d (q.rowAt x r h b + o) = n := by
  have hw := hs.host.inputs x r hr h hh b hb
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (buffer_at hs (KLaunch.Written.buffer hw) ho)
  obtain ⟨n, hn⟩ := Play.in_num hs ⟨x, r, h, b, o, hr, hh, hb, ho, hl⟩
  refine ⟨l, n, hl, hn, ?_, by unfold byte; rw [hl, Option.map_some, hn]⟩
  obtain ⟨a, A, hA, -, -, rfl⟩ := allocLoc_byte hl
  simp only [KLaunch.init, Loc.init] at hn
  split at hn
  · rename_i v _; cases hn; exact v.isLt
  · cases hn

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' m n p p' c : Nat} {x x' : Item} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

/-- A byte of a number read is the source's. -/
theorem read_byte {N n i j : Nat} (hr : H.Reads e) (hv : H.rv e = .num N) (hi : (H.fp e)[i]? = some l) (hrf : H.rf w l e) (hw : H.wv w = .num n) (hj : (H.fp w)[j]? = some l) (hs : (H.space l).bits = 8) : N / 256 ^ i % 256 = n / 256 ^ j % 256 := by
  rcases W.ha.wf.rv_wf e hr with ⟨ho, -⟩ | ⟨-, hp⟩
  · rw [hv] at ho; cases ho
  · have := (hp w l hrf).2 i j (n / 256 ^ j % 256) hi hj (by rw [hs, hw, part_eight])
    rw [hs, hv, part_eight] at this
    exact Option.some.inj this

/-- The writes of a load's unit: the copy, with its reading, or the zeros. -/
theorem load_unit {op : AsyncOp} {bb : Access Loc Nat .unit} {b' : Access Loc E .unit} {o o' col : Nat} {inp : Input} {row : Int} {h b0 : Nat} (hx : x.act = .load o o' inp col row h b0) (K : Work k q runs P ts F' H t x i j op bb b' i0 e) (hw : bb.op.writes = true) (ho : bb.op.obj = false) :
    ∃ (s g z : Fp), Moved k q t.1 o inp col row h b0 s g z ∧ ((∃ e' v, H.ev e = .unit i0 ⟨g, .copy e'⟩ ∧ H.ev e' = .unit i0 ⟨s, .read .weak (.feed .src) v⟩) ∨ H.ev e = .unit i0 ⟨z, .write .weak 0⟩) := by
  obtain ⟨⟨r, hs⟩, hi0⟩ := K.issue
  obtain ⟨t', i', n, j', r', y, b1, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, hcp⟩ := W.V.of_unit K.ev
  have h0 := h1.symm.trans hi0
  injection h0 with e1 e2; subst e1; injection e2 with _ e2; subst e2
  obtain rfl := Option.some.inj (h2.symm.trans hs.rec_)
  have hd := hs.is; unfold Is at hd; rw [hx] at hd
  have hwr : b1.op.writes = true := by rw [← h9, K.writes]; exact hw
  -- not the signal
  have hob : b'.op.obj = false := (W.fill_acc rfl ⟨_, _, _, _, _, _, _, hx⟩ K hw ho).2.1
  cases hd with
  | @load _ _ _ _ _ _ _ v u s g z hm =>
  refine ⟨s, g, z, hm, ?_⟩
  rcases n with _ | n <;> simp at h4
  obtain ⟨fp', op'⟩ := b'
  have hev := K.ev
  rcases j' with _ | _ | _ | j' <;> simp at h4
  · subst h4; cases hwr
  · subst h4
    left
    obtain ⟨e', b2, b3, h10, h11, h12, h13, h14⟩ := hcp _ rfl
    simp at h12; subst h12
    simp only at h5 h10; subst h5; subst h10
    obtain ⟨fp2, op2⟩ := b2
    have := h14 _ _ _ rfl
    simp only at h13 this; subst h13; subst this
    exact ⟨e', v, hev, h11⟩
  · subst h4
    exfalso
    have := h8 _ _ _ _ rfl
    simp only at this; subst this; cases hob
  · right
    split at h4
    · simp at h4
    · rcases j' with _ | j' <;> simp at h4; subst h4
      have := h7 _ _ rfl
      simp only at h5 this; subst h5; subst this; exact hev

/-- **What a load leaves in a byte of the stage**: a byte of the input, or a zero beyond it. -/
theorem fill_byte {op : AsyncOp} {bb : Access Loc Nat .unit} {b' : Access Loc E .unit} {o o' col : Nat} {inp : Input} {row : Int} {h b0 : Nat} (hx : x.act = .load o o' inp col row h b0) (K : Work k q runs P ts F' H t x i j op bb b' i0 e) (hw : bb.op.writes = true) (ho : bb.op.obj = false)
    (hh : h < q.heads) (hb : b0 < q.batches) {r e1 y1 : Nat} (hr : r < 128) (he : e1 < 64) (hy : y1 < 2) (hf : sm t.1 (o + spot r e1 y1) ∈ bb.fp) :
    ∃ N j', H.wv e = .num N ∧ (H.fp e)[j']? = some (sm t.1 (o + spot r e1 y1)) ∧ N / 256 ^ j' % 256 = cell k d q inp (row + r) (col + e1) h b0 / 256 ^ y1 % 256 := by
  have hf' : sm t.1 (o + spot r e1 y1) ∈ H.fp e := by simp only [Exec.fp, K.ev]; rw [K.fp]; exact hf
  obtain ⟨-, -, -, -, -, N, hN⟩ := W.fill_acc rfl ⟨_, _, _, _, _, _, _, hx⟩ K hw ho
  obtain ⟨s, g, z, hm, hcase⟩ := W.load_unit hx K hw ho
  by_cases hin : 0 ≤ row + r ∧ row + r < q.rows inp ∧ col + e1 < q.cols inp
  · -- a byte of the input
    obtain ⟨l, n, hl, hn, hn2, hbt⟩ := byte_at W.set (x := inp) (r := (row + r).toNat) (h := h) (b := b0) (o := 2 * (col + e1) + y1) (by omega) hh hb (by omega)
    obtain ⟨p, hs, hg⟩ := hm.inside r e1 y1 hr he hy l ⟨hin.1, hin.2.1, hin.2.2, hy, by rw [← hl]; congr 1; omega⟩
    rcases hcase with ⟨e', v, h1, h2⟩ | h1
    · have hwv : H.wv e = H.rv e' := by simp [Exec.wv, h1, acc?]
      have hr' : H.Reads e' := by simp [Exec.Reads, acc?, h2, Op.reads]
      have hfp : (H.fp e')[p]? = some l := by simp only [Exec.fp, h2]; exact hs
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e' l hr' (List.mem_of_getElem? hfp)
      obtain ⟨n', h3, h4, h5⟩ := W.in_reads ⟨inp, (row + r).toNat, h, b0, 2 * (col + e1) + y1, by omega, hh, hb, by omega, hl⟩ hrf
      rw [hn] at h4; cases h4
      have hsp : (H.space l).bits = 8 := by
        obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte hl
        rw [(W.space_ l).1, h]; rfl
      have := W.read_byte (j := 0) hr' (hwv ▸ hN) hfp hrf h3 (by rw [h5]; rfl) hsp
      refine ⟨N, p, hN, by simp only [Exec.fp, h1]; exact hg, ?_⟩
      rw [this, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hn2]
      unfold cell; rw [ite_eq_left hin]
      obtain ⟨-, m, -, -, hm2, hbt'⟩ := byte_at W.set (x := inp) (r := (row + r).toNat) (h := h) (b := b0) (o := 2 * (col + e1) + (1 - y1)) (by omega) hh hb (by omega)
      unfold bitsAt; dsimp only
      rcases (show y1 = 0 ∨ y1 = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero] at hbt
        rw [hbt]; omega
      · rw [← Nat.add_assoc] at hbt hbt'
        rw [hbt, show q.rowAt inp (row + r).toNat h b0 + 2 * (col + e1) = q.rowAt inp (row + r).toNat h b0 + 2 * (col + e1) + (1 - 1) from rfl, hbt']; omega
    · exfalso
      rw [Exec.fp, h1] at hf'
      exact hm.apart _ (List.mem_of_getElem? hg) hf'
  · -- a zero
    have hz := hm.outside r e1 y1 hr he hy hin
    rcases hcase with ⟨e', v, h1, -⟩ | h1
    · exfalso; rw [Exec.fp, h1] at hf'; exact hm.apart _ hf' hz
    · obtain ⟨j', hj⟩ := List.mem_iff_getElem?.1 hf'
      refine ⟨N, j', hN, hj, ?_⟩
      have : N = 0 := by simpa [Exec.wv, h1, acc?] using hN.symm
      unfold cell; rw [ite_eq_right hin, this]; simp

/-! ## The multiplier's reading -/

omit W in
theorem flat_at {α : Type} {g : Nat → List α} {L : Nat} (hg : ∀ a, (g a).length = L) : ∀ {A a i : Nat}, a < A → i < L → ((List.range A).flatMap g)[a * L + i]? = (g a)[i]?
  | 0, a, i, ha, _ => by omega
  | A + 1, a, i, ha, hi => by
    have hl : ((List.range A).flatMap g).length = A * L := by
      rw [List.length_flatMap]; simp [hg]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | rfl
    · rw [List.getElem?_append_left (by rw [hl]; exact nest h hi), flat_at hg h hi]
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
omit W in
/-- Number `f` of row `r` in what a product reads row by row, and column by column. -/
theorem rows_at {o n' r f y1 : Nat} (hr : r < 128) (hf : f < 16) (hy : y1 < 2) : (rowsOf c o n')[2 * (16 * r + f) + y1]? = some (sm c (spot2 o r (16 * n' + f) y1)) := by
  unfold rowsOf
  rw [show 2 * (16 * r + f) + y1 = r * 32 + (f * 2 + y1) by omega, flat_at (L := 32) (fun a => by rw [List.length_flatMap]; simp) hr (by omega), flat_at (L := 2) (fun a => by simp) hf hy]
  simp [hy]
omit W in
theorem cols_at {o n' r f y1 : Nat} (hr : r < 128) (hf : f < 16) (hy : y1 < 2) : (colsOf c o n')[2 * (16 * r + f) + y1]? = some (sm c (spot2 o (16 * n' + f) r y1)) := by
  unfold colsOf
  rw [show 2 * (16 * r + f) + y1 = r * 32 + (f * 2 + y1) by omega, flat_at (L := 32) (fun a => by rw [List.length_flatMap]; simp) hr (by omega), flat_at (L := 2) (fun a => by simp) hf hy]
  simp [hy]

theorem cell_lt {inp : Input} {r : Int} {e1 h b0 : Nat} (hh : h < q.heads) (hb : b0 < q.batches) : cell k d q inp r e1 h b0 < 2 ^ 16 := by
  unfold cell; split
  · rename_i hin
    obtain ⟨-, n, -, -, h1, h2⟩ := byte_at W.set (x := inp) (r := r.toNat) (h := h) (b := b0) (o := 2 * e1) (by omega) hh hb (by omega)
    obtain ⟨-, m, -, -, h3, h4⟩ := byte_at W.set (x := inp) (r := r.toNat) (h := h) (b := b0) (o := 2 * e1 + 1) (by omega) hh hb (by omega)
    unfold bitsAt; dsimp only
    rw [h2, show q.rowAt inp r.toNat h b0 + 2 * e1 + 1 = q.rowAt inp r.toNat h b0 + (2 * e1 + 1) by omega, h4]; omega
  · decide

/-- **What is read of a stage is the tile that was brought there.** -/
theorem fed_ {wd wd' : Wd} {B N0 : Nat} {fill : Nat → Nat → Place → Prop} {use : Nat → Place → Prop} (S : Stg k q c (world runs c) wd wd' B fill use) (hO : wd'.isBar = false) (hB : 68608 ≤ B) (hr : H.Reads e)
    (hT : ∀ p, H.In e (sm c p) → (B ≤ p ∧ p < B + 32768) ∧ InT k q runs P ts F' H c fill use B p (2 * N0 + 1) e) (hs : ∀ l ∈ H.fp e, ∃ p, l = sm c p) {inp : Input} {row : Int} {h b0 : Nat} (hh : h < q.heads) (hb : b0 < q.batches)
    (hact : ∀ (t : Thread k) (x : Item) (i v : Nat), t.1.val = c → wp t = 14 → Came P ts F' t i x → fill N0 v x.place → isData x.act = true → (∃ o1 o2 y c1 r1 h1 b1, x.act = .load o1 o2 y c1 r1 h1 b1) → ∃ o', x.act = .load (B + 16384 * v) o' inp (64 * v) row h b0) :
    ∃ N, H.rv e = .num N ∧ ∀ i r e1, r < 128 → e1 < 128 → (∀ y1 < 2, (H.fp e)[2 * i + y1]? = some (sm c (spot2 B r e1 y1))) → N / 2 ^ (16 * i) % 2 ^ 16 = cell k d q inp (row + (r : Int)) e1 h b0 := by
  have src {p : Nat} {w : E} (hp : H.In e (sm c p)) (hw : H.rf w (sm c p) e) : InT k q runs P ts F' H c fill use B p (2 * N0) w := (W.in_turns S hO hB (hT p hp).1).reads W.ha (hT p hp).2 (by omega) hw
  obtain ⟨N, hN⟩ : ∃ N, H.rv e = .num N := by
    refine (W.ha.wf.rv_wf e hr).number fun w l hw => ?_
    obtain ⟨h1, -, -, h2⟩ := W.ha.wf.rf_wf _ _ _ hw
    obtain ⟨p, rfl⟩ := hs l h2
    obtain ⟨n, hn⟩ := (W.in_turns S hO hB (hT p h2).1).num (src h2 hw) h1
    rw [hn]; rfl
  refine ⟨N, hN, fun i r e1 hr1 he1 hat => ?_⟩
  have key : ∀ y1 < 2, N / 256 ^ (2 * i + y1) % 256 = cell k d q inp (row + (r : Int)) e1 h b0 / 256 ^ y1 % 256 := fun y1 hy => by
    have hin : H.In e (sm c (spot2 B r e1 y1)) := List.mem_of_getElem? (hat y1 hy)
    obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hr hin
    have hsp := spot_lt hr1 (show e1 % 64 < 64 by omega) hy
    generalize hk : 2 * N0 = κ at src
    cases src hin hw with
    | use => omega
    | @fill t x i' j op bb b' i0 N1 v _ hc hwp hl hx hp hv K hwr ho hf =>
      obtain rfl : N0 = N1 := by omega
      obtain ⟨o', hx⟩ := hact t x i' v hc hwp K.issue.seen.choose_spec.came hp (by obtain ⟨_, _, _, _, _, _, h⟩ := hx; rw [h]; rfl) (by obtain ⟨_, _, _, _, _, _, h⟩ := hx; exact ⟨_, _, _, _, _, _, _, h⟩)
      subst hc
      obtain rfl : v = e1 / 64 := by unfold spot2 at hv; omega
      have hpos : spot2 B r e1 y1 = B + 16384 * (e1 / 64) + spot r (e1 % 64) y1 := rfl
      have hat1 := hat y1 hy
      rw [hpos] at hf hw hat1 hin
      obtain ⟨N', j', h1, h2, h3⟩ := W.fill_byte hx K hwr ho hh hb hr1 (show e1 % 64 < 64 by omega) hy hf
      have := W.read_byte hr hN hat1 hw h1 h2 (by rw [(W.home_sm _ _).1]; rfl)
      rw [this, h3, show 64 * (e1 / 64) + e1 % 64 = e1 by omega]
  have h0 := key 0 (by omega); have h1 := key 1 (by omega)
  have hlt := W.cell_lt (inp := inp) (r := row + (r : Int)) (e1 := e1) hh hb
  generalize cell k d q inp (row + (r : Int)) e1 h b0 = C at h0 h1 hlt
  rw [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.pow_one] at h1
  rw [show 2 ^ (16 * i) = 256 ^ (2 * i) by rw [show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul]; congr 1; omega]
  generalize N / 256 ^ (2 * i) = M at h0 h1
  omega

omit W in
theorem read_ev {op : AsyncOp} {b' : Access Loc E .unit} {fp : Fp} {o : AsyncOperand} {v : Val} (K : Work k q runs P ts F' H t x i j op ⟨fp, .read .weak (.feed o) v⟩ b' i0 e) : H.ev e = .unit i0 ⟨fp, .read .weak (.feed o) v⟩ := by
  have h1 := K.ev; have h2 := K.fp; have h3 := K.read _ _ _ rfl
  obtain ⟨fp', op'⟩ := b'; simp only at h2 h3; subst h2; subst h3; exact h1

/-- What the loader brings for the `N`-th filling of the stages of keys and values: the keys, or the values, of one block. -/
theorem key_load {t0 j0 a0 t3 j3 a3 v' : Nat} (hc : t.1.val = c) (hcm : Came P ts F' t i x) (hda : isData x.act = true) (hld : ∃ o1 o2 y c1 r1 h1 b1, x.act = .load o1 o2 y c1 r1 h1 b1)
    (h3 : t3 < (world runs c).T) (h4 : j3 < (world runs c).n k q c t3) (h5 : a3 < 2) (h6 : v' < 2) (h7 : x.place = (t3 + 1, j3, 30 * a3 + 5 + 2 * v')) (ha : a0 < 2) (ht : t0 < (world runs c).T) (hj : j0 < (world runs c).n k q c t0)
    (he : 2 * ((world runs c).K k q c t0 + j0) + a0 = 2 * ((world runs c).K k q c t3 + j3) + a3) :
    ∃ o', x.act = .load (kAt ((2 * ((world runs c).K k q c t0 + j0) + a0) % 3) + 16384 * v') o' (if a0 = 0 then .k else .v) (64 * v') (q.key0 ((world runs c).block k c t0) j0) (q.tileH ((world runs c).block k c t0)) (q.tileB ((world runs c).block k c t0)) := by
  have hj3 : t0 = t3 ∧ j0 = j3 ∧ a0 = a3 := by
    rcases K_cmp k q c (world runs c) t0 t3 with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; omega; omega]
  obtain ⟨rfl, rfl, rfl⟩ := hj3
  have hD' := W.data hcm hda
  rw [wd_c hc, hc] at hD'
  obtain ⟨_, _, _, _, _, _, _, hx'⟩ := hld
  rw [hx'] at hD' ⊢
  generalize hpl' : x.place = pl' at hD'
  rw [h7] at hpl'
  cases hD' with
  | loadQ => simp only [Prod.mk.injEq] at hpl'; omega
  | loadK _ _ _ _ _ _ =>
    simp only [Prod.mk.injEq] at hpl'
    obtain ⟨h1, rfl, h2⟩ := hpl'
    rename_i t2 a2 v2 _ _ _ _ _ _
    obtain rfl : t0 = t2 := by omega
    obtain rfl : a0 = a2 := by omega
    obtain rfl : v' = v2 := by omega
    exact ⟨_, rfl⟩

/-- The queries that a product reads: rows of half `u` of the tile, sixteen columns of each. -/
theorem fed_q {op : AsyncOp} {b' : Access Loc E .unit} {us s v : _} {t0 n' : Nat} (hx : x.act = .scores us s n') (ht : x.t = t0 + 1) (K : Work k q runs P ts F' H t x i j op ⟨rowsOf t.1 (qAt us) n', .read .weak (.feed .src) v⟩ b' i0 e) :
    ∃ N, H.rv e = .num N ∧ ∀ r < 128, ∀ f < 16, N / 2 ^ (16 * (16 * r + f)) % 2 ^ 16 = let L := (wld runs t).block k t.1 t0; cell k d q .q ((q.row0 L + 128 * us + r : Nat) : Int) (16 * n' + f) (q.tileH L) (q.tileB L) := by
  have hrec := K.issue.seen.choose_spec.rec_
  have hD := W.data K.issue.seen.choose_spec.came (by rw [hx]; rfl)
  rw [hx] at hD; generalize hpl : x.place = pl at hD
  cases hD with
  | @scores t1 j1 _ _ hw hln ht1 hj1 hu hn' =>
  obtain rfl : t1 = t0 := by simp only [Entry.place, Prod.mk.injEq] at hpl; omega
  have hfp : H.fp e = rowsOf t.1 (qAt us) n' := by simp only [Exec.fp, K.ev]; exact K.fp
  have hsm : ∀ l ∈ rowsOf t.1 (qAt us) n', ∃ p, l = sm t.1 p := fun l hl => by
    unfold rowsOf at hl; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨r, hr, e, he, y, hy, h⟩ := hl; exact ⟨_, h.symm⟩
  obtain ⟨N, hN, hv⟩ := W.fed_ (e := e) (c := t.1.val) (N0 := t1) (stgQ hu) rfl (by unfold qAt; omega) (by simp [Exec.Reads, acc?, read_ev K, Op.reads]) (fun p hp => by
      rw [Exec.In, hfp] at hp
      exact ⟨rowsOf_rng hn' hp, .use rfl hw (by rw [hln, hw]) (.inl ⟨_, _, _, hx⟩) (by rw [hpl]; exact ⟨ht1, _, _, hj1, hn', rfl⟩) K hp hsm⟩) (by rw [hfp]; exact hsm)
    (inp := .q) (row := ((q.row0 ((wld runs t).block k t.1 t1) + 128 * us : Nat) : Int)) (h := q.tileH ((wld runs t).block k t.1 t1)) (b0 := q.tileB ((wld runs t).block k t.1 t1)) (tileH_lt W.set) (tileB_lt W.set (W.blk hrec ht1))
    (fun t' x' i' v' hc hw' hcm hf hda hld => by
      obtain ⟨hf1, hf2, hf3⟩ := hf
      have hD' := W.data hcm hda
      rw [wd_c hc, hc] at hD'
      obtain ⟨_, _, _, _, _, _, _, hx'⟩ := hld
      rw [hx'] at hD' ⊢
      generalize hpl' : x'.place = pl' at hD'
      rw [hf3] at hpl'
      cases hD' with
      | loadQ _ _ _ _ _ =>
        simp only [Prod.mk.injEq] at hpl'
        obtain ⟨h1, -, h2⟩ := hpl'
        rename_i t2 u2 v2 _ _ _ _ _
        obtain rfl : t1 = t2 := by omega
        obtain rfl : us = u2 := by omega
        obtain rfl : v' = v2 := by omega
        exact ⟨_, rfl⟩
      | loadK => simp only [Prod.mk.injEq] at hpl'; omega)
  refine ⟨N, hN, fun r hr f hf => ?_⟩
  have := hv (16 * r + f) r (16 * n' + f) hr (by omega) fun y1 hy => by rw [hfp]; exact rows_at hr hf hy
  dsimp only; rw [this]; congr 1
/-- The keys. -/
theorem fed_k {op : AsyncOp} {b' : Access Loc E .unit} {us s v : _} {t0 n' : Nat} (hx : x.act = .scores us s n') (ht : x.t = t0 + 1) (K : Work k q runs P ts F' H t x i j op ⟨rowsOf t.1 (kAt s) n', .read .weak (.feed .src) v⟩ b' i0 e) :
    ∃ N, H.rv e = .num N ∧ ∀ r < 128, ∀ f < 16, N / 2 ^ (16 * (16 * r + f)) % 2 ^ 16 = let L := (wld runs t).block k t.1 t0; cell k d q .k (q.key0 L x.j + ((r : Nat) : Int)) (16 * n' + f) (q.tileH L) (q.tileB L) := by
  have hrec := K.issue.seen.choose_spec.rec_
  have hD := W.data K.issue.seen.choose_spec.came (by rw [hx]; rfl)
  rw [hx] at hD; generalize hpl : x.place = pl at hD
  cases hD with
  | @scores t1 j1 _ _ hw hln ht1 hj1 hu hn' =>
  obtain rfl : t1 = t0 := by simp only [Entry.place, Prod.mk.injEq] at hpl; omega
  obtain rfl : x.j = j1 := by simp only [Entry.place, Prod.mk.injEq] at hpl; omega
  have hfp : H.fp e = rowsOf t.1 (kAt (2 * ((wld runs t).K k q t.1 t1 + x.j) % 3)) n' := by simp only [Exec.fp, K.ev]; exact K.fp
  have hsm : ∀ l ∈ rowsOf t.1 (kAt (2 * ((wld runs t).K k q t.1 t1 + x.j) % 3)) n', ∃ p, l = sm t.1 p := fun l hl => by
    unfold rowsOf at hl; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨r, hr, e, he, y, hy, h⟩ := hl; exact ⟨_, h.symm⟩
  obtain ⟨N, hN, hv⟩ := W.fed_ (e := e) (c := t.1.val) (N0 := 2 * ((wld runs t).K k q t.1 t1 + x.j)) (stgK (Nat.mod_lt _ (by decide))) rfl (by unfold kAt; omega) (by simp [Exec.Reads, acc?, read_ev K, Op.reads]) (fun p hp => by
      rw [Exec.In, hfp] at hp
      exact ⟨rowsOf_rng hn' hp, .use rfl hw (by rw [hln, hw]) (.inl ⟨_, _, _, hx⟩) (by rw [hpl]; exact ⟨rfl, t1, x.j, us, n', ht1, hu, hn', .inl ⟨hj1, rfl, rfl⟩⟩) K hp hsm⟩) (by rw [hfp]; exact hsm)
    (inp := .k) (row := q.key0 ((wld runs t).block k t.1 t1) x.j) (h := q.tileH ((wld runs t).block k t.1 t1)) (b0 := q.tileB ((wld runs t).block k t.1 t1)) (tileH_lt W.set) (tileB_lt W.set (W.blk hrec ht1))
    (fun t' x' i' v' hc hw' hcm hf hda hld => by
      obtain ⟨-, hf2, t3, j3, a3, h3, h4, h5, h6, h7⟩ := hf
      exact W.key_load hc hcm hda hld h3 h4 h5 hf2 h7 (a0 := 0) (by omega) ht1 hj1 (by change 2 * ((wld runs t).K k q t.1 t1 + x.j) = 2 * ((wld runs t).K k q t.1 t3 + j3) + a3 at h6; exact h6))
  refine ⟨N, hN, fun r hr f hf => ?_⟩
  have := hv (16 * r + f) r (16 * n' + f) hr (by omega) fun y1 hy => by rw [hfp]; exact rows_at hr hf hy
  dsimp only; rw [this]
/-- The values, column by column, of the block of keys before. -/
theorem fed_v {op : AsyncOp} {b' : Access Loc E .unit} {us s v ac : _} {t0 n' : Nat} (hx : x.act = .sums us s n' ac) (ht : x.t = t0 + 1) (K : Work k q runs P ts F' H t x i j op ⟨colsOf t.1 (kAt s) n', .read .weak (.feed .src) v⟩ b' i0 e) :
    ∃ N, H.rv e = .num N ∧ ∀ c < 128, ∀ f < 16, N / 2 ^ (16 * (16 * c + f)) % 2 ^ 16 = let L := (wld runs t).block k t.1 t0; cell k d q .v (q.key0 L (x.j - 1) + ((16 * n' + f : Nat) : Int)) c (q.tileH L) (q.tileB L) := by
  have hrec := K.issue.seen.choose_spec.rec_
  have hD := W.data K.issue.seen.choose_spec.came (by rw [hx]; rfl)
  rw [hx] at hD; generalize hpl : x.place = pl at hD
  cases hD with
  | @sums t1 j1 _ _ _ hw hln ht1 h1j hj1 hu hn' =>
  obtain rfl : t1 = t0 := by simp only [Entry.place, Prod.mk.injEq] at hpl; omega
  obtain rfl : x.j = j1 := by simp only [Entry.place, Prod.mk.injEq] at hpl; omega
  have hfp : H.fp e = colsOf t.1 (kAt ((2 * ((wld runs t).K k q t.1 t1 + x.j) - 1) % 3)) n' := by simp only [Exec.fp, K.ev]; exact K.fp
  have hsm : ∀ l ∈ colsOf t.1 (kAt ((2 * ((wld runs t).K k q t.1 t1 + x.j) - 1) % 3)) n', ∃ p, l = sm t.1 p := fun l hl => by
    unfold colsOf at hl; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨r, hr, e, he, y, hy, h⟩ := hl; exact ⟨_, h.symm⟩
  obtain ⟨N, hN, hv⟩ := W.fed_ (e := e) (c := t.1.val) (N0 := 2 * ((wld runs t).K k q t.1 t1 + x.j) - 1) (stgK (Nat.mod_lt _ (by decide))) rfl (by unfold kAt; omega) (by simp [Exec.Reads, acc?, read_ev K, Op.reads]) (fun p hp => by
      rw [Exec.In, hfp] at hp
      exact ⟨colsOf_rng hn' hp, .use rfl hw (by rw [hln, hw]) (.inr ⟨_, _, _, _, hx⟩) (by rw [hpl]; exact ⟨rfl, t1, x.j, us, n', ht1, hu, hn', .inr ⟨h1j, hj1, rfl, rfl⟩⟩) K hp hsm⟩) (by rw [hfp]; exact hsm)
    (inp := .v) (row := q.key0 ((wld runs t).block k t.1 t1) (x.j - 1)) (h := q.tileH ((wld runs t).block k t.1 t1)) (b0 := q.tileB ((wld runs t).block k t.1 t1)) (tileH_lt W.set) (tileB_lt W.set (W.blk hrec ht1))
    (fun t' x' i' v' hc hw' hcm hf hda hld => by
      obtain ⟨-, hf2, t3, j3, a3, h3, h4, h5, h6, h7⟩ := hf
      rw [show 2 * ((wld runs t).K k q t.1 t1 + x.j) - 1 = 2 * ((wld runs t).K k q t.1 t1 + (x.j - 1)) + 1 by omega]
      exact W.key_load hc hcm hda hld h3 h4 h5 hf2 h7 (a0 := 1) (by omega) ht1 (j0 := x.j - 1) (by change x.j - 1 < (wld runs t).n k q t.1 t1; omega) (by change 2 * ((wld runs t).K k q t.1 t1 + x.j) - 1 = 2 * ((wld runs t).K k q t.1 t3 + j3) + a3 at h6; change 2 * ((wld runs t).K k q t.1 t1 + (x.j - 1)) + 1 = 2 * ((wld runs t).K k q t.1 t3 + j3) + a3; omega))
  refine ⟨N, hN, fun r hr f hf => ?_⟩
  have := hv (16 * r + f) (16 * n' + f) r (by omega) hr fun y1 hy => by rw [hfp]; exact cols_at hr hf hy
  dsimp only; rw [this]
end Play
end Lachesis.FA4Causal
