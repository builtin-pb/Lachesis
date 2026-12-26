import Kernels.MegaMoeEightGpus.UseE
import Kernels.MegaMoeEightGpus.EpiA
import Kernels.MegaMoeEightGpus.EpiO2

/-! # Who touches the numbers between the products, and their scales

The first epilogue's copies and its stores of scales; and the tokens' loader's copies. The other copies out of global memory take rows of a peer's tokens, of results, or the matrices. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The bytes asked about: the shared expert's numbers between its products, and the experts'; with their scales. -/
def Midway (o : Nat) : Prop := 325393152 ≤ o ∧ o < 391748352 ∨ 1493244672 ≤ o ∧ o < 1965103872

theorem mid_sites : (allL.all fun x => Nat.beq x.1 721 || Nat.beq x.1 5857 || midL.any (fun y => Nat.beq y.1 x.1) || (Nat.ble x.2.2.2 325393152 || Nat.ble 391748352 x.2.2.1) && (Nat.ble x.2.2.2 1493244672 || Nat.ble 1965103872 x.2.2.1)) = true := by decide +kernel
/-- The copies by their lines: the epilogue's to the device's memory; the loaders' from it, by the number of their map. -/
def copyLn (p : Nat) : Bool := match line p with
  | (_, .cpBulk (.sp .global) _ _ _ (.bytes _) _ _ _) => Nat.beq p 757
  | (_, .cpBulk (.sp .global) _ _ _ _ _ _ _) => inB rowCp p
  | (_, .cpBulk .cluster (.sp .global) _ _ (.bytes _) _ _ _) => [680, 5892, 6047].any (Nat.beq p)
  | (_, .cpBulk .cluster (.sp .global) _ src (.tile _) _ _ _) => Nat.beq p 1413 || Nat.beq p 1417 || (within [(1450, 1631), (1672, 1952)] p && Nat.blt p tlen && (rd (bankAt p) src).any fun t => (mapT t).any fun v => Nat.beq v 124064 || Nat.beq v 124832)
  | (_, .cpBulk ..) => false
  | _ => true
theorem copy_lns : ((List.range len).all copyLn) = true := by decide +kernel
theorem c124064 : constOk 124064 1659 [1835008, 4194304, 5505024, 3145728] = true ∧ domOk 1659 [(1450, 1631), (1660, 1952)] = true := by decide +kernel

/-- **The matrices' maps lie in no buffer.** -/
theorem matrix_map (W : World k C) {v g q o : Nat} {m : Tmap} (hv : v ∈ [1835008, 4194304, 5505024, 3145728] ∨ v ∈ [2097152, 4456448, 5767168, 3407872]) {t : Thread k} (hm : (env k t).tmap (2 ^ 42 + v) = some m) (h1 : m.base ≤ g) (h2 : g < m.base + m.extent) (hq : q < 8) : ¬Addr k g q o := by
  intro ha
  have key : ∃ x : Arr, m.base = x.addr k.g ∧ m.extent ≤ x.size k.rows := by
    have at_ : ∀ {i : Nat} {m' : Tmap}, (MegaMoeEightGpus.placed (C.buffer k.r k.r) (Arr.addr k.g))[i]? = some (2 ^ 42 + v, m') → m = m' := fun h => Option.some.inj (hm.symm.trans (W.set.tmap t (List.mem_of_getElem? h)))
    have se : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (sharedMap b n m).extent = n * m := by
      rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (sharedMap 0 _ _).extent = _; decide +kernel)
    have ee : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (expertMap b n m).extent = 48 * n * m / 2 := by
      rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (expertMap 0 _ _).extent = _; decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · obtain rfl := at_ (i := 2) rfl
      exact ⟨.first, rfl, by rw [ee _ _ _ (.inl ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · obtain rfl := at_ (i := 11) rfl
      exact ⟨.sharedFirst, rfl, by rw [se _ _ _ (.inl ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · obtain rfl := at_ (i := 16) rfl
      exact ⟨.sharedSecond, rfl, by rw [se _ _ _ (.inr ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · obtain rfl := at_ (i := 7) rfl
      exact ⟨.second, rfl, by rw [ee _ _ _ (.inr ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · obtain rfl := at_ (i := 3) rfl
      exact ⟨.firstScale, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 48 * 6144 * 7168 / 32; decide⟩
    · obtain rfl := at_ (i := 12) rfl
      exact ⟨.sharedFirstScale, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 6144 * 7168 / 32; decide⟩
    · obtain rfl := at_ (i := 17) rfl
      exact ⟨.sharedSecondScale, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 7168 * 3072 / 32; decide⟩
    · obtain rfl := at_ (i := 8) rfl
      exact ⟨.secondScale, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 48 * 7168 * 3072 / 32; decide⟩
  obtain ⟨x, h3, h4⟩ := key
  obtain ⟨A, hA, h8, h9⟩ := tensor_alloc W.set x
  have h10 := (ha.alloc W.set hA (by omega) (by omega)).1
  exact tensor_ne (k := k) (x := x) hq ((tensor_mem W.set x).symm.trans h10.symm)

/-- A row's copy into the ring stays there. -/
theorem ring_copy {e : W.E} {t : Thread k} {i o : Nat} (L : Copies W e k.r o t i) (hw : W.H.Writes e) (hpc : W.pc t i = 757) : 391748352 ≤ o ∧ o < 1272552192 := by
  obtain ⟨dw, sw, dst, src, sz, mb, hl, vd, vs, hvd, hvs, h⟩ := L.at_
  have N := W.nx (List.getElem?_eq_getElem L.lt)
  have ok := List.all_eq_true.1 copies_ok _ (List.mem_range.2 N.lt)
  have hln := List.all_eq_true.1 copy_lns _ (List.mem_range.2 N.lt)
  rw [show (W.st t i).pc = W.pc t i from rfl, hl] at ok
  rw [show (W.st t i).pc = W.pc t i from rfl] at hln
  rcases h with ⟨-, h, -⟩ | ⟨M, ps, hc, hM, h⟩
  · exact absurd hw h
  rcases h with ⟨-, hd, h⟩ | ⟨h, -⟩
  swap
  · exact absurd hw h
  simp only [hd, Bool.not_true, Bool.false_or, copyOk, Bool.and_eq_true, Option.isNone_iff_eq_none, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl, hlt⟩, ok⟩ := ok
  simp only [ne_eq, not_true, or_false] at h
  obtain ⟨p, hp, ha⟩ := h
  cases sz with
  | im2col cs os => cases ok
  | tile bs => simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at ok; omega
  | bytes n =>
    simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at ok
    obtain ⟨⟨-, h1⟩, h2⟩ := ok
    obtain ⟨t1, h3, h4⟩ := (Option.any_eq_true _ _).1 h1
    obtain ⟨t2, h5, h6⟩ := (Option.any_eq_true _ _).1 h2
    have e1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 757 from hpc]; exact h3)
    have e2 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 757 from hpc]; exact h5)
    rw [sameT_eq h4] at e1
    rw [sameT_eq h6, hvd] at e2
    obtain ⟨z, h7, h8, h9⟩ := ring_at L.lt.le L.past hpc
    obtain ⟨j, hj, rfl⟩ := copies_bytes hc e1 p hp
    have hj : j < 7168 := hj
    have h64 := (buf_room W W.set.gpu).2.1
    have e2 : vd = C.buffer k.r k.r + z := by
      rw [Option.some.inj e2]
      simp only [Term.eval, h7]
      unfold At.size at h64
      change (C.buffer k.r k.r + z) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨-, rfl⟩ := ha.same W.set W.set.gpu (z := z + j) (by rw [e2]; exact Nat.add_assoc ..) (by unfold At.size; omega)
    omega

/-- The second part of a row's scales in the ring: its lanes are 0 to 23, so it ends before the numbers between. -/
theorem line721 : (∃ g q, line 711 = (some (g, true), .bra q) ∧ (look (bankAt 711) g) = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)) (.lit 55))) ∧ headOf 721 ≤ 711 ∧
    ((gtaps (line 721).2).all fun y => Nat.beq y.2 4 && (rd (bankAt 721) y.1).any fun t => sameT t (.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.binary (.add 32) (.binary (.add 32) (.binary (.mulLo 32) (.unary .mov (.var 2)) (.lit 983040)) (.var 5692)) (.lit 31457280)) (.lit 4))) 64 1272552192)) = true := by
  refine ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem scale_far {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 721) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) : y.2 = 4 ∧ ∃ z, (1272552192 ≤ z ∧ z + 4 ≤ 1493244672) ∧ (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + z) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨⟨g, q, b1, b2⟩, b3, b4⟩ := line721
  rw [h] at hy
  have h1 := List.all_eq_true.1 b4 y hy
  rw [Bool.and_eq_true, Nat.beq_eq] at h1
  obtain ⟨tm, c1, c2⟩ := (Option.any_eq_true _ _).1 h1.2
  obtain rfl := sameT_eq c2
  have hv := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 721 from h]; exact c1)
  have hln := ln_num (W := W) (t := t) hi.le
  have hb : W.ρ t i 1036 = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  have h64 := (buf_room W W.set.gpu).2.1
  have hg := (W.way t).passed1 (i := i) (p := 721) (q := 711) hi.le h (by decide) b3 (by decide) b1 b2 (by decide)
  simp only [Term.eval, op_gt, op_add, op_mov, hln] at hg
  have hl32 := ln_lt t
  have h24 : ln t < 24 := by by_contra h3; rw [ite_eq_left (by omega)] at hg; cases hg
  have h5 := (inIv_zero (starts_ok W t) (put_in hi.le hp (5692, ⟨0, 0, 262143, 1, 0⟩) (List.mem_append_left _ (.tail _ (.head _)))) rfl).2.1
  refine ⟨h1.1, 1272552192 + 4 * (983040 * ln t + W.ρ t i 5692 + 31457280), by change W.ρ t i 5692 ≤ 262143 at h5; omega, hv.trans (congrArg some ?_)⟩
  change W.ρ t i 5692 ≤ 262143 at h5
  unfold At.size at h64
  rw [show (1272552192 : Int) = ((1272552192 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_mov, op_add, op_mul, op_wide32, hb, hln]
  generalize W.ρ t i 5692 = c at *
  generalize C.buffer k.r k.r = B at *
  generalize ln t = l at *
  have e1 : ((l * 983040 % 2 ^ 32 + c) % 2 ^ 32 + 31457280) % 2 ^ 32 % 2 ^ 32 = 983040 * l + c + 31457280 := by omega
  rw [e1]
  omega

/-- The word of a rank at 5857. -/
theorem K_site (K : Fetches W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5857) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) : ∃ r < 8, y.2 = 8 ∧ (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + 128 + 8 * r) := by
  obtain ⟨r, h1, h2⟩ := K hi hp h
  have h3 : gtaps (line 5857).2 = [(.disp 5204 64 0, 8)] := by decide +kernel
  rw [h, h3] at hy
  obtain rfl := List.mem_singleton.1 hy
  exact ⟨r, h1, rfl, h2⟩

/-- **A use of one of these bytes**: a store of scales of the first epilogue's; -/
inductive MidUse (W : World k C) (e : W.E) (o : Nat) : Prop
  | scale (t : Thread k) (i j u : Nat) (a : Access Loc Empty .thread) (L : Lands W e k.r o t i j a) (hx : (W.pc t i, u) ∈ midL)
  /-- its copy of rows; -/
  | copy (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp) (q : W.E) (L : Copies W e k.r o t i) (hm : W.pc t i ∈ rowCp) (ev : W.H.ev e = .unit i0 b) (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (shape : b.op = .copy q)
  /-- a copy of the tokens' loader's, which reads. -/
  | take (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp) (lt : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1413 ∨ W.pc t i = 1417) (ev : W.H.ev e = .unit i0 b) (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (shape : ∃ v, b.op = .read .weak (.feed .src) v)

/-- **Who touches these bytes.** -/
theorem mid_use (TN : ToldAll W) (K : Fetches W) (F : Tails W) {e : W.E} {o : Nat} (me : W.Mine e) (hm : W.H.IsMemOp e) (hl : W.H.In e (buf k o)) (hR : Midway o) : MidUse W e o := by
  rcases W.reaches me hm hl with ⟨t0, i0, j0, b0, rc0, st0, ev, -⟩ | ⟨t, i, i0, b, c, dst, src, sz, mb, ev, ev0, -, lt, hp, ln, shape, src_, all, fp⟩ | ⟨t, i, i0, b, c, q, un, rc, dst, src, sz, ev, ev0, -, hr, hu, hp, one, ln, shape, -, -⟩
  · rcases lands me hm hl with ⟨t, i, j, a, L⟩ | ⟨t, i, L⟩
    swap
    · obtain ⟨_, _, _, h, -⟩ := L.ev; rw [ev] at h; cases h
    obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
    have hg : tapG (line (W.pc t i)).2 = true := by
      have := List.all_eq_true.1 taps_tap _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem L.lt)).lt)
      rw [Bool.or_eq_true] at this
      exact this.resolve_left fun h => by rw [List.isEmpty_iff] at h; rw [show line (W.pc t i) = line (W.st t i).pc from rfl, h] at hy; cases hy
    rcases tap_where L.lt L.past (TN t i L.lt L.past) hg hy hv with ⟨x, hx, h1, h2, q, hq, h3, z, rfl, h4, h5⟩ | ⟨h1, h2, n, hn, rfl⟩
    · obtain ⟨-, rfl⟩ := ha.same W.set hq (Nat.add_assoc ..) (by omega)
      have h6 := List.all_eq_true.1 mid_sites x hx
      simp only [Bool.or_eq_true, Nat.beq_eq] at h6
      rcases h6 with ((h6 | h6) | h6) | h6
      · exfalso
        obtain ⟨h7, z, h8, h9⟩ := scale_far L.lt L.past (by rw [← h1, h6]) hy
        rw [hv] at h9
        obtain ⟨-, h11⟩ := ha.same W.set W.set.gpu (z := z + j') (by rw [Option.some.inj h9]; exact Nat.add_assoc ..) (by unfold At.size; omega)
        unfold Midway at hR; omega
      · exfalso
        obtain ⟨r, h7, h8, h9⟩ := K_site K L.lt L.past (by rw [← h1, h6]) hy
        rw [hv] at h9
        obtain ⟨-, h11⟩ := ha.same W.set W.set.gpu (z := 128 + 8 * r + j') (by rw [Option.some.inj h9]; omega) (by unfold At.size; omega)
        unfold Midway at hR; omega
      · obtain ⟨⟨p, u⟩, h7, h8⟩ := List.any_eq_true.1 h6
        exact .scale t i j u a L (by rw [← h1, ← Nat.eq_of_beq_eq_true h8]; exact h7)
      · exfalso
        simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h6
        unfold Midway at hR; omega
    · exfalso
      obtain ⟨B, hB, h3, h4, -⟩ := out_alloc W
      have h5 := (ha.alloc W.set hB (by omega) (by omega)).1
      rw [W.set.host.memories 8 (by decide)] at h5
      exact tensor_ne (k := k) (x := .output) W.set.gpu (h5.trans (ite_eq_right (by decide))).symm
  · -- a loader's
    refine .take t i i0 b c lt hp ?_ ev ev0 shape
    have hin := hl
    unfold Exec.In at hin
    rw [fp] at hin
    obtain ⟨l, h1, h2⟩ := List.mem_map.1 hin
    obtain ⟨a, o', rfl⟩ := all l h1
    rw [k.byte_heap] at h2
    obtain ⟨hr1, rfl⟩ : k.g.memory a = k.r ∧ o' = o := Front.Loc.heap.inj (Prod.mk.inj h2).2
    obtain ⟨n, h3, h4⟩ := copy_read F lt hp (TN t i lt hp) ln src_ h1
    have ha := Addr.of (locate_heap h3).2
    rw [hr1] at ha
    have N := W.nx (List.getElem?_eq_getElem lt)
    have hln := List.all_eq_true.1 copy_lns _ (List.mem_range.2 N.lt)
    rw [show (W.st t i).pc = W.pc t i from rfl] at hln
    unfold copyLn at hln
    rw [ln] at hln
    obtain ⟨vd, vs, ps, hvd, hvs, hps, hf⟩ := src_
    cases sz with
    | im2col => cases hln
    | bytes n' =>
      exfalso
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hln
      obtain ⟨p, hpp, g, hg, hloc⟩ := hf _ h1
      have ha' := Addr.of (locate_heap hloc).2
      rw [hr1] at ha'
      have h80 : ∀ {q z}, q < 8 → vs = C.buffer k.r q + z → (165449472 ≤ z ∧ z + 7168 ≤ 325393152 ∨ 1965103872 ≤ z ∧ z + 7168 ≤ At.size) → (W.st t i).val (env k t) n' = some 7168 → False := fun {q z} hq h7 h8 h9 => by
        obtain ⟨j, hj, rfl⟩ := copies_bytes hps h9 p hpp
        cases hg
        have hj : j < 7168 := hj
        have hsz : At.size = 3699186432 := rfl
        obtain ⟨-, h11⟩ := ha'.same W.set hq (z := z + j) (by rw [h7]; exact Nat.add_assoc ..) (by omega)
        unfold Midway at hR; omega
      rcases hln with h5 | h5
      · have ok := List.all_eq_true.1 loads_ok _ (List.mem_range.2 N.lt)
        rw [show (W.st t i).pc = W.pc t i from rfl, ln] at ok
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_dec, blt_dec, decide_eq_true_eq, Lachesis.MegaMoeEightGpus.loadOk] at ok
        obtain ⟨hlt, ok⟩ := ok
        obtain ⟨⟨-, ok1⟩, ok2⟩ := ok.resolve_left (by omega)
        obtain ⟨t1, h3', h4'⟩ := (Option.any_eq_true _ _).1 ok1
        obtain ⟨t2, h5', h6'⟩ := (Option.any_eq_true _ _).1 ok2
        obtain ⟨r, h7, h8⟩ := (Option.any_eq_true _ _).1 h6'
        have e1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 680 from h5]; exact h3')
        have e2 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 680 from h5]; exact h5')
        rw [sameT_eq h4'] at e1
        rw [hvs] at e2
        have Kn := known_at lt hp (TN t i lt hp).owed ⟨by omega, by omega⟩
        rw [h5] at Kn
        obtain ⟨q, hq, -, z, h9, h10, h11⟩ := site_of (n := 7168) (lo := 165449472) (hi := 180129536) (by decide) (.inr rfl) W.set (le_ok (Kn.at_ (starts_ok W t) (by simp) h7) h8)
        exact h80 hq ((Option.some.inj e2).trans h9) (.inl (by omega)) e1
      · obtain ⟨⟨n1, h6, h7⟩, p1, hp1, h, hh, h8⟩ := F lt hp h5 ln
        cases h6
        rw [hvs] at h8
        have h9 := W.set.rows_le
        exact h80 W.set.gpu (z := 1965103872 + 247726080 * p1 + 7168 * h) (by rw [Option.some.inj h8]; omega) (.inr (by unfold At.size; omega)) h7
    | tile bs =>
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true] at hln
      rcases hln with (h5 | h5) | ⟨⟨h5, h5'⟩, h6⟩
      · exact .inl h5
      · exact .inr h5
      exfalso
      obtain ⟨tm, a1, a2⟩ := (Option.any_eq_true _ _).1 h6
      obtain ⟨v, a3, a4⟩ := (Option.any_eq_true _ _).1 a2
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at a4
      rw [blt_dec, decide_eq_true_eq] at h5'
      have hw : W.ρ t i v ∈ [1835008, 4194304, 5505024, 3145728] ∨ W.ρ t i v ∈ [2097152, 4456448, 5767168, 3407872] := by
        rcases a4 with rfl | rfl
        · exact .inl ((W.way t).consts c124064.1 lt.le (.inl ((W.way t).dom c124064.2 lt.le (by
            change within _ (W.pc t i) = true
            simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h5 ⊢; omega) h5')))
        · exact .inr ((W.way t).consts c1721 lt.le (.inl ((W.way t).dom dom1721 lt.le h5 h5')))
      have e1 := rd_ok N.win N.lt32 N.on.2 a1
      rw [(mapT_ok a3 (W.ρ t i)).2 (by
        generalize W.ρ t i v = x at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega), hvs] at e1
      obtain rfl := Option.some.inj e1
      obtain ⟨p, hpp, g, hg, hloc⟩ := hf _ h1
      obtain ⟨m, hm', h7⟩ := copies_tile hps
      have h8 := h7 p hpp g hg
      have ha' := Addr.of (locate_heap hloc).2
      rw [hr1] at ha'
      exact matrix_map W hw hm' h8.1 h8.2 W.set.gpu ha'
  · -- the epilogue's
    rcases lands me hm hl with ⟨t', i', j, a, L⟩ | ⟨t', i', L⟩
    · have := L.ev; rw [ev] at this; cases this
    obtain ⟨i0', a', x', g1, g2⟩ := L.ev
    rw [ev] at g1; cases g1
    rw [ev0] at g2; cases g2
    have hw : W.H.Writes e := by
      obtain ⟨f, op⟩ := b
      simp only at shape; subst shape
      simp [Exec.Writes, Exec.acc?, ev, Op.writes]
    refine .copy t i i0 b c q L ?_ ev ev0 shape
    have hln := List.all_eq_true.1 copy_lns _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem L.lt)).lt)
    rw [show (W.st t i).pc = W.pc t i from rfl] at hln
    unfold copyLn at hln
    rw [ln] at hln
    cases sz with
    | bytes n =>
      exfalso
      have := ring_copy L hw (Nat.eq_of_beq_eq_true hln)
      unfold Midway at hR; omega
    | _ => exact inB_iff.1 hln
end Lachesis.MegaMoeEightGpus.Epi
