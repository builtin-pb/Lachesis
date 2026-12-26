import Kernels.MegaMoe.EpiO2
import Kernels.MegaMoe.Slices2
import Kernels.MegaMoe.PoolA

/-! # Where the epilogue writes in the device's memory, by its task -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- Byte `z` of row `y` of block of rows `b`, of the 64 that rank `r` makes for slice `s`, among the numbers between the products. -/
def midB (b s r y z : Nat) : Nat := 246465792 + 2048 * (240 * b + y) + (64 * (2 * s + r) + z)
/-- Byte `z` of that row's scale for that slice and rank. -/
def scaB (b s r y z : Nat) : Nat := 289719552 + 4 * (168960 * s + (256 * b + (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4))) + 2 * r + z
/-- Byte `z` of the 256 that rank `r` makes for slice `s`, in row `v` of the results. -/
def outB (v s r z : Nat) : Nat := 300532992 + 4096 * v + 256 * (2 * s + r) + z

/-! ## The task -/

/-- **The task of a lane at a line of it**, by its path: a slice of the first matrix, or of the second, for a block of rows. -/
theorem epi_job (TN : Totals W N) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within path1 (W.pc t i) = true ∨ within path2 (W.pc t i) = true) :
    ∃ n, World.rnd W t i = n + 1 ∧ Job W t.1 n (if within path1 (W.pc t i) = true then 1 else 2) (W.ρ t i 23468) (W.ρ t i 23532) ∧ W.ρ t i 23468 ≤ 87 ∧ W.ρ t i 23532 ≤ 15 ∧ (within path1 (W.pc t i) = false → W.ρ t i 23532 ≤ 7) ∧ 8 ≤ wp t ∧ wp t < 16 := by
  have T := W.way t
  have hr : 2960 ≤ W.pc t i ∧ W.pc t i < 4899 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5391 := by
    simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
  have hw : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (by omega), W.wp_lt t⟩
  obtain ⟨n, u, iu, h1, h2, h3, h4⟩ := epi_task hi hp (by omega)
  have q0 := (word_low TN h2).1 rfl
  have q3 := (word_low TN h4).2.1 rfl
  have q4 := (word_low TN h3).2.2 rfl
  obtain ⟨w, -, -, p1, p2⟩ := kind_of hi hp hw h
  -- the kind is not 0: the lane went on
  have hne : W.ρ t i 23460 ≠ 0 := by
    obtain ⟨o1, o2, -⟩ := ways
    obtain ⟨-, -, ⟨a1, a2, a3⟩, -⟩ := stops
    have hd : ∃ j < i, W.pc t j = 2959 ∧ ∀ m, j < m → m ≤ i → within [(2960, 4899), (4924, 5391)] (W.pc t m) = true := by
      have sub : ∀ q, (within path1 q = true → within [(2960, 4899), (4924, 5391)] q = true) ∧ (within path2 q = true → within [(2960, 4899), (4924, 5391)] q = true) := fun q => by
        simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
      rcases h with h | h
      · obtain ⟨j, b1, b2, b3⟩ := T.since_dom o1 hi.le h (T.pc_lt hi); exact ⟨j, b1, b2, fun m c1 c2 => (sub _).1 (b3 m c1 c2)⟩
      · obtain ⟨j, b1, b2, b3⟩ := T.since_dom o2 hi.le h (T.pc_lt hi); exact ⟨j, b1, b2, fun m c1 c2 => (sub _).2 (b3 m c1 c2)⟩
    obtain ⟨j, hj, hK, hs⟩ := hd
    have hc := T.passed1 (i := j) (p := 2959) (q := 2923) (r := 2288) (u := 5395) (by omega) hK (by decide) a3 (by decide) a1 a2 (by decide)
    simp only [Term.eval, op_eq] at hc
    have e3 : W.ρ t i 23460 = W.ρ t j 23460 := T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) hj.le hi.le fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
      · have := hs q h1 h2.le; rw [show W.pc t q = 2920 from h3] at this; revert this; decide
      · rw [show (W.st t j).pc = 2959 from hK] at h3; cases h3
    rw [e3]; exact eq0_no hc
  have hcases : ∀ x ≤ 2, x ≠ 0 → (x &&& 4294967293 = 1 → x = 1) ∧ (x &&& 4294967293 ≠ 1 → x = 2) := by decide
  obtain ⟨c1, c2⟩ := hcases _ q0 hne
  refine ⟨n, h1, ?_, q4, q3, fun hf => ?_, hw⟩
  · refine ⟨⟨u, iu, ?_⟩, ⟨u, iu, h3⟩, ⟨u, iu, h4⟩⟩
    split
    · rename_i hh; rw [← c1 (p1 hh)]; exact h2
    · rename_i hh; rw [← c2 (p2 (h.resolve_left hh))]; exact h2
  · have hh := p2 (h.resolve_left (by rw [hf]; decide))
    exact word_slice h2 h4 ⟨hne, fun h1 => hh (by rw [h1]; decide)⟩

/-! ## The rows copied out -/

/-- A tile of a pool of rows, byte by byte. -/
theorem pool_bytes {B x y sh : Nat} {ps : List (Option Nat × Nat)} (h : (poolMap 64 B 40).bytes [(x : Int), (y : Int)] sh = some ps) (hx : x + 64 ≤ 2048) (hy : y + 40 ≤ 21120) (g : Nat) :
    (∃ p ∈ ps, p.1 = some g) ↔ ∃ z < 64, ∃ j < 40, g = B + (x + z) + 2048 * (y + j) := by
  unfold Tmap.bytes at h
  have ha : (poolMap 64 B 40).axes = [⟨2048, 1, 64, 1⟩, ⟨21120, 2048, 40, 1⟩] := rfl
  have hp : (poolMap 64 B 40).pack = 1 := rfl
  have hb : (poolMap 64 B 40).base = B := rfl
  rw [ha, hp, hb] at h
  simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  have h := (Option.some.inj h).symm
  rw [h]
  constructor
  · rintro ⟨p, h1, h2⟩
    obtain ⟨⟨q, i⟩, h3, h4⟩ := List.mem_flatMap.1 h1
    obtain ⟨b, h5, rfl⟩ := List.mem_map.1 h4
    obtain rfl : b = 0 := Nat.lt_one_iff.1 (List.mem_range.1 h5)
    have h6 := List.fst_mem_of_mem_zipIdx h3
    simp only [List.foldr_cons, List.foldr_nil, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton] at h6
    obtain ⟨_, ⟨_, rfl, j, hj, rfl⟩, z, hz, rfl⟩ := h6
    simp only [List.modifyHead_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Option.map_eq_some_iff] at h2
    obtain ⟨g0, h7, rfl⟩ := h2
    split at h7
    swap
    · cases h7
    have hz : z < 64 := by simpa using hz
    have hj : j < 40 := by simpa using hj
    refine ⟨z, hz, j, hj, ?_⟩
    have h7 := Option.some.inj h7
    simp only [List.sum_cons, List.sum_nil] at h7
    rw [← h7]
    have e1 : ((x : Int) / ((1 : Nat) : Int) + ((z * 1 : Nat) : Int)).toNat = x + z := by simp; omega
    have e2 : ((y : Int) + ((j * 1 : Nat) : Int)).toNat = y + j := by omega
    rw [e1, e2]; omega
  · rintro ⟨z, hz, j, hj, rfl⟩
    have e1 : ((x : Int) / ((1 : Nat) : Int) + ((z * 1 : Nat) : Int)).toNat = x + z := by simp; omega
    have e2 : ((y : Int) + ((j * 1 : Nat) : Int)).toNat = y + j := by omega
    have hq : [z, j] ∈ ([⟨2048, 1, 64, 1⟩, ⟨21120, 2048, 40, 1⟩] : List Axis).foldr (fun a qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [([] : List Nat)] := by
      simp only [List.foldr_cons, List.foldr_nil, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton]
      exact ⟨[j], ⟨[], rfl, j, by simpa using hj, rfl⟩, z, by simpa using hz, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    refine ⟨_, List.mem_flatMap.2 ⟨([z, j], i), mem_zipIdx_of_getElem? hi, List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩⟩, ?_⟩
    simp only [List.modifyHead_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
    rw [ite_eq_left]
    · simp only [List.sum_cons, List.sum_nil, Option.map_some, Option.some.injEq]
      rw [e1, e2]; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by simp; omega, by simp; omega⟩, by omega, by omega⟩

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, f x = some y
  | [], _, _, _, h => by cases h
  | a :: xs, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    replace h := bind_iff.1 h; obtain ⟨z, h1, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨zs, h2, h⟩ := h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨z, .head _, h1⟩
    · obtain ⟨y, h3, h4⟩ := mapM_get h2 hx; exact ⟨y, .tail _ h3, h4⟩

/-- The slice and the rank, as the text puts them together. -/
def orT : Term := .binary (.or 32) (.binary (.shl 32) (.var 23532) (.lit 1)) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 0) (.lit 0)))
theorem or_num : ∀ s < 16, ∀ r < 2, AluOp.apply (.or 32) [AluOp.apply (.shl 32) [s, 1], AluOp.apply .selp [1, 0, AluOp.apply (.setp .ne 32 false) [r, 0]]] = 2 * s + r := by decide +kernel
theorem orT_eval {ρ : Valuation} {s r : Nat} (hs : ρ 23532 = s) (hr : ρ 0 = r) (h1 : s < 16) (h2 : r < 2) : orT.eval ρ = 2 * s + r := by
  simp only [orT, Term.eval, hs, hr]; exact or_num s h1 r h2
/-- The round of a copy: which 40 rows of its half. -/
def cpRow (p : Nat) : Nat := bif Nat.beq p 3622 then 0 else bif Nat.beq p 4257 then 40 else 80
def rowsT (c : Nat) : Term := let z := Term.binary (.add 32) (b240 true) hfT; bif Nat.beq c 0 then z else .binary (.add 32) z (.lit c)
theorem copy_terms : (rowCp.all fun p => match line p with
  | (none, .cpBulk _ _ _ _ (.tile [[c0, c1]]) _ _ _) => (rd (bankAt p) c0).any (fun t => sameT (strip t) (.binary (.shl 32) orT (.lit 6))) && (rd (bankAt p) c1).any fun t => sameT (strip t) (rowsT (cpRow p))
  | _ => false) = true := by decide +kernel
/-- What a thread's rank is, as it reads it. -/
theorem rank_at {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i) : W.ρ t i 0 = rk t := (fit hi.le hp h).1.base 0 rfl

/-- **What a copy of rows writes**: 40 rows of the task's block, from the round's first on, and of each the 64 bytes of the task's slice and the lane's rank. -/
theorem cp_places (TN : Totals W N) {i p r : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (p, 7, r) ∈ useL) (hpc : W.pc t i = p) :
    ∃ ls ld v, rc = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩ ∧
      ∀ l, l ∈ ld ↔ ∃ y z, 120 * ((wp t - 8) / 4) + cpRow p ≤ y ∧ y < 120 * ((wp t - 8) / 4) + cpRow p + 40 ∧ z < 64 ∧ k.allocLoc 1 (bufA k + midB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) y z) = some l := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨ls, ld, v, h1, -, cs, ps, ⟨c0, c1, ⟨dst, src, h2⟩, h3⟩, h4, h5⟩ := cp_rec hr hp hv hx hpc
  refine ⟨ls, ld, v, h1, ?_⟩
  have hm : p ∈ rowCp := by
    have : (useL.all fun x => !Nat.beq x.2.1 7 || inB rowCp x.1) = true := by decide +kernel
    exact inB_iff.1 (by simpa using List.all_eq_true.1 this _ hx)
  have hpath : within path1 (W.pc t i) = true := by
    rw [hpc]; have : ∀ p ∈ rowCp, within path1 p = true := by decide
    exact this _ hm
  obtain ⟨n, -, -, hb, hs, -, hw⟩ := epi_job TN hi hp (.inl hpath)
  have h24 : 24 ≤ W.pc t i := by rw [hpc]; have : ∀ p ∈ rowCp, 24 ≤ p := by decide
                                 exact this _ hm
  have hf := (fit hi.le hp h24).1
  have h284 : W.ρ t i 284 = wp t := hf.base 284 rfl
  have hrk := rk_lt t
  -- the coordinates
  have hc := List.all_eq_true.1 copy_terms p hm
  rw [h2] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨t0, a1, a2⟩, t1, a3, a4⟩ := And.imp (Option.any_eq_true _ _).1 (Option.any_eq_true _ _).1 hc
  have hrow : cpRow p ≤ 80 := by unfold cpRow; cases Nat.beq p 3622 <;> cases Nat.beq p 4257 <;> decide
  have v0 : (W.st t i).val (env k d t) c0 = some (64 * (2 * W.ρ t i 23532 + rk t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) c0 = some t0 by rw [show (W.st t i).pc = p from hpc]; exact a1), ← strip_eval, sameT_eq a2]
    simp only [Term.eval, orT_eval rfl (rank_at hi hp h24) (show W.ρ t i 23532 < 16 by omega) hrk, op_shl _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
    congr 1; omega
  have v1 : (W.st t i).val (env k d t) c1 = some (240 * W.ρ t i 23468 + (120 * ((wp t - 8) / 4) + cpRow p)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) c1 = some t1 by rw [show (W.st t i).pc = p from hpc]; exact a3), ← strip_eval, sameT_eq a4]
    unfold rowsT
    cases h0 : Nat.beq (cpRow p) 0 with
    | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Term.eval, hfT_eval h284 hw, b240_eval true rfl hb, op_add]; congr 1; omega
    | false => simp only [Bool.cond_false, Term.eval, hfT_eval h284 hw, b240_eval true rfl hb, op_add]; congr 1; omega
  have hcs : cs = [((64 * (2 * W.ρ t i 23532 + rk t) : Nat) : Int), ((240 * W.ρ t i 23468 + (120 * ((wp t - 8) / 4) + cpRow p) : Nat) : Int)] := by
    simp only [List.mapM_cons, List.mapM_nil, v0, v1, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h3
    rw [← h3, toInt_small (by decide) (by omega), toInt_small (by decide) (by omega)]
  rw [hcs] at h4
  have hB := pool_bytes h4 (by omega) (by omega)
  intro l
  have hnum : ∀ {z j : Nat}, Arr.addr k .buffer + 246465792 + (64 * (2 * W.ρ t i 23532 + rk t) + z) + 2048 * (240 * W.ρ t i 23468 + (120 * ((wp t - 8) / 4) + cpRow p) + j) = bufA k + midB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) (120 * ((wp t - 8) / 4) + cpRow p + j) z := fun {z j} => by
    unfold midB; change bufA k + _ + _ + _ = _; omega
  constructor
  · intro hl
    obtain ⟨g, g1, g2⟩ := mapM_mem h5 l hl
    obtain ⟨q, g3, g4⟩ := List.mem_filterMap.1 g1
    obtain ⟨z, hz, j, hj, rfl⟩ := (hB g).1 ⟨q, g3, g4⟩
    rw [W.set.global, hnum] at g2
    exact ⟨_, z, by omega, by omega, hz, g2⟩
  · rintro ⟨y, z, y1, y2, hz, hl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le y1
    rw [← hnum, ← W.set.global t] at hl
    obtain ⟨q, g3, g4⟩ := (hB _).2 ⟨z, hz, j, by omega, rfl⟩
    obtain ⟨l', g5, g6⟩ := mapM_get h5 (List.mem_filterMap.2 ⟨q, g3, g4⟩)
    rw [hl] at g6; cases g6; exact g5
end Lachesis.MegaMoe.Epi
