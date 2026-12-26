import Kernels.MegaMoe.EpiO1
import Kernels.MegaMoe.EpiG2

/-! # The uses of the epilogue's bytes, each with its place in its task -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- **What a copy out of the rows' buffer records**: that it began, what it reads, and what it writes in the device's memory. -/
theorem cp_rec {i p r : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (p, 7, r) ∈ useL) (hpc : W.pc t i = p) :
    ∃ ls ld v, rc = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩ ∧ (∀ l ∈ ls, ∃ o, l = sm t.1 o ∧ 17408 + 5120 * ((wp t - 8) / 4) + 2560 * r ≤ o ∧ o < 17408 + 5120 * ((wp t - 8) / 4) + 2560 * r + 2560) ∧
      ∃ cs ps, (∃ c0 c1 : Src Nat, (∃ dst src, line p = (none, .cpBulk (.sp .global) (.sp .shared) dst src (.tile [[c0, c1]]) none none false)) ∧ ([c0, c1].mapM fun c => ((W.st t i).val (env k d t) c).map (toInt 32)) = some cs) ∧
        (poolMap 64 (Arr.addr k .buffer + 246465792) 40).bytes cs (adr t.1 (17408 + 5120 * ((wp t - 8) / 4) + 2560 * r)) = some ps ∧ (ps.filterMap (·.1)).mapM (env k d t |>.locate (.sp .global) 1) = some ld := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨hw, -, h24⟩ := comes_at hi hp hx hpc
  have h := List.all_eq_true.1 ops_ok _ hx
  unfold opOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  dsimp only at h
  split at h <;> rename_i hkd hl <;> try cases hkd
  swap
  · cases h
  rename_i dst a cs0
  have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
  have ha := val hi hp hpc (hpc ▸ h24) _ _ h (fun _ => rfl)
  have hst := List.all_eq_true.1 stores_ok p (List.mem_range.2 (hpc ▸ N.lt))
  unfold MegaMoe.storeOk at hst
  rw [hl] at hst
  simp only [Bool.and_eq_true] at hst
  obtain ⟨-, hst⟩ := hst
  split at hst
  swap
  · cases hst
  rename_i c0 c1 hcs
  simp only [List.cons.injEq, and_true] at hcs
  subst hcs
  simp only [Bool.and_eq_true, Option.any_eq_true] at hst
  obtain ⟨⟨⟨⟨td, a1, a2⟩, -⟩, -⟩, -⟩ := hst
  have hvd : (W.st t i).val (env k d t) dst = some (2 ^ 42 + 2359296) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact a1), ← strip_eval, sameT_eq a2]; rfl
  obtain ⟨m, hm, hlen, hroom, hmm⟩ := mid_map (k := k) (C := C)
  have htm := Setup.tmap (t := t) W.set hm
  obtain ⟨vd, vs, vm, ps, ls, ld, lf, sg, u0, u1, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := N.rec_bulk hl' hv (.inr fun v hvv => by rw [ite_eq_right (by decide), hvd] at hvv; cases hvv; rw [htm]; rfl)
  rw [hvd] at b1; cases b1
  rw [ha] at b2; cases b2
  cases b3
  cases b8
  rw [ite_eq_right (by decide), htm, Env.copies_tile] at b4
  simp only [show ¬(Win.sp Space.shared = Win.sp Space.global) by decide, ite_false] at b4
  replace b4 := bind_iff.1 b4; obtain ⟨cs, c2, b4⟩ := b4
  replace b4 := bind_iff.1 b4; obtain ⟨m', c3, b4⟩ := b4
  cases c3
  replace b4 := bind_iff.1 b4; obtain ⟨_, -, b4⟩ := b4
  replace b4 := bind_iff.1 b4; obtain ⟨_, c4, b4⟩ := b4
  replace b4 := bind_iff.1 b4; obtain ⟨ps0, c5, b4⟩ := b4
  cases b4
  have hsome : ∀ x ∈ ps0.filterMap (fun (x : Option Nat × Nat) => x.1.map (some x.2, ·)), x.1.isSome := fun x hx => by
    obtain ⟨y, -, h2⟩ := List.mem_filterMap.1 hx
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 h2; rfl
  generalize hL : ps0.filterMap (fun (x : Option Nat × Nat) => x.1.map (some x.2, ·)) = L at b5 b6 b7 b9 hsome
  have f1 : L.filter (fun x => x.1.isSome) = L := List.filter_eq_self.2 hsome
  have f2 : L.filter (fun x => !x.1.isSome) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hsome x hx]
  rw [f1] at b5 b6
  rw [f2] at b7
  cases b7
  refine ⟨ls, ld, u0, by rw [b9]; rfl, fun l hl2 => ?_, cs, ps0, ⟨c0, c1, ⟨_, _, hl⟩, ?_⟩, by rw [show adr t.1.val (17408 + 5120 * ((wp t - 8) / 4) + 2560 * r) = sa (rk t) (17408 + 5120 * ((wp t - 8) / 4) + 2560 * r) by rw [adr_def]; rfl]; exact hmm ▸ c5, ?_⟩
  · obtain ⟨x, g1, g2⟩ := mapM_mem b5 l hl2
    obtain ⟨y, g3, g4⟩ := List.mem_filterMap.1 g1
    rw [← hL] at g3
    obtain ⟨z, g5, g6⟩ := List.mem_filterMap.1 g3
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 g6
    cases g4
    obtain ⟨o', g7, g8, g9⟩ := W.set.own_inv t g2
    obtain ⟨g10, g11⟩ := tile_room c5 (by change sa (rk t) _ % 128 = 0; unfold sa; omega) z g5
    change sa (rk t) _ ≤ _ at g10
    change _ < sa (rk t) _ + _ at g11
    rw [g8, adr_def] at g10 g11
    unfold sa at g10 g11
    refine ⟨o', g9, ?_⟩
    have : t.1.val % 2 = rk t := rfl
    omega
  · rw [← c2]
  · rw [← b6, ← hL]
    generalize ps0 = l
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨g, a⟩ := x
      cases g with
      | none => simpa using ih
      | some g =>
        simp only [List.filterMap_cons, Option.map_some, List.mapM_cons]
        rw [ih]

theorem tops : ((List.range 10).all fun r => (List.range 8).all fun w => (List.range 8).all fun q => Nat.ble 17408 (row5 (8 + w) q r) && Nat.ble (row5 (8 + w) q r + 16) 27648) = true ∧ ((List.range 5).all fun r => (List.range 8).all fun w => (List.range 32).all fun q => Nat.ble 17408 (row6 (8 + w) q r) && Nat.ble (row6 (8 + w) q r + 16) 37888) = true := by decide +kernel
/-- **What a byte says of who touches it**: the half, and, of a store, all. -/
theorem geo {kd r w l x n o : Nat} (hkd : kd < 7) (hr : r < lns kd) (hw : 8 ≤ w ∧ w < 16) (hl : l < 32) (hc : comes kd w l = true) (hx : x < 40) (hx0 : kd ≠ 3 → x = 0) (hn : n < num kd) (h1 : plc kd r w l x n ≤ o) (h2 : o < plc kd r w l x n + wid kd) :
    halfOf (two kd) o = (w - 8) / 4 ∧ (puts kd = true → who (two kd) o = (kd, r, w, l, n)) ∧ (puts kd = false → (who (two kd) o).1 = (bif Nat.beq kd 1 then 0 else bif Nat.beq kd 3 then 2 else 6) ∧ (kd ≠ 3 → (who (two kd) o).2.1 = r)) ∧
      (if two kd then 17408 ≤ o ∧ o < 37888 else (17408 ≤ o ∧ o < 27808) ∨ (204288 ≤ o ∧ o < 205568)) := by
  obtain ⟨w0, rfl⟩ : ∃ w0, w = 8 + w0 := ⟨w - 8, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, o = plc kd r (8 + w0) l x n + j := ⟨o - plc kd r (8 + w0) l x n, by omega⟩
  have hj : j < wid kd := by omega
  have ew : (8 + w0 - 8) / 4 = w0 / 4 := by rw [Nat.add_sub_cancel_left]
  rw [ew]
  have st : storeOk kd = true → puts kd = true → kd ≠ 3 → _ := fun h hp h3 => by
    obtain rfl := hx0 h3
    have g1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) l (List.mem_range.2 hl)
    rw [hc, Bool.not_true, Bool.false_or] at g1
    have g2 := List.all_eq_true.1 (List.all_eq_true.1 g1 n (List.mem_range.2 hn)) j (List.mem_range.2 hj)
    dsimp only at g2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, blt_dec, Nat.beq_eq] at g2
    exact (show halfOf (two kd) (plc kd r (8 + w0) l 0 n + j) = w0 / 4 ∧ who (two kd) (plc kd r (8 + w0) l 0 n + j) = (kd, r, 8 + w0, l, n) ∧ Ours (plc kd r (8 + w0) l 0 n + j) from ⟨g2.1.2, g2.1.1, g2.2⟩)
  have ld : loadOk kd 1 = true → (kd = 1 ∨ kd = 4) → _ := fun h h3 => by
    obtain rfl := hx0 (by omega)
    have g1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) l (List.mem_range.2 hl)) 0 (List.mem_range.2 (by decide))) n (List.mem_range.2 hn)) j (List.mem_range.2 hj)
    dsimp only at g1
    simp only [Bool.and_eq_true, Nat.beq_eq] at g1
    exact g1
  have hcase : kd = 0 ∨ kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a, b, c⟩ := st stores0 rfl (by decide)
    obtain rfl := hx0 (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have hr : r < 5 := hr
    change (17408 ≤ 203008 + 160 * (8 + w0) + 32 * r + 8 * l + 4 * n + j ∧ _) ∨ (204288 ≤ 203008 + 160 * (8 + w0) + 32 * r + 8 * l + 4 * n + j ∧ 203008 + 160 * (8 + w0) + 32 * r + 8 * l + 4 * n + j < 205568)
    unfold Ours at c
    change (_ ∧ 203008 + 160 * (8 + w0) + 32 * r + 8 * l + 4 * n + j < _) ∨ (204288 ≤ 203008 + 160 * (8 + w0) + 32 * r + 8 * l + 4 * n + j ∧ 203008 + 160 * (8 + w0) + 32 * r + 8 * l + 4 * n + j < 205568) at c
    omega
  · have g := ld loads1 (.inl rfl)
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
    obtain rfl := hx0 (by decide)
    refine ⟨g1, fun h => absurd h (by decide), fun _ => ⟨g2, fun _ => by simpa using g3⟩, ?_⟩
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g4
    exact .inr g4
  · obtain ⟨a, b, c⟩ := st stores2 rfl (by decide)
    obtain rfl := hx0 (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have hr : r < 10 := hr
    have hl4 : l < 4 := by
      simp only [comes, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hc; exact hc.1
    have hj : j < 1 := hj
    left
    change 17408 ≤ 27648 + 80 * ((8 + w0 - 8) / 4) + (8 + w0) % 4 / 2 + 4 * l + 16 * (r / 2) + 2 * (r % 2) + j ∧ 27648 + 80 * ((8 + w0 - 8) / 4) + (8 + w0) % 4 / 2 + 4 * l + 16 * (r / 2) + 2 * (r % 2) + j < 27808
    omega
  · have hn : n < 1 := hn
    obtain rfl : n = 0 := by omega
    have hr : r < 1 := hr
    obtain rfl : r = 0 := by omega
    have g := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 loads3 w0 (List.mem_range.2 (by omega))) x (List.mem_range.2 hx)) j (List.mem_range.2 hj)
    dsimp only at g
    simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at g
    refine ⟨g.1.1.1, fun h => absurd h (by decide), fun _ => ⟨g.1.1.2, fun h => absurd rfl h⟩, .inl ⟨by have := g.1.2; exact le_trans (by decide) this, g.2⟩⟩
  · have g := ld loads4 (.inr rfl)
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
    obtain rfl := hx0 (by decide)
    refine ⟨g1, fun h => absurd h (by decide), fun _ => ⟨g2, fun _ => by simpa using g3⟩, ?_⟩
    simp only [show Nat.beq 4 1 = false by rfl, show Nat.beq 4 3 = false by rfl, Bool.cond_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g4
    exact g4
  · obtain ⟨a, b, c⟩ := st stores5 rfl (by decide)
    obtain rfl := hx0 (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have g := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tops.1 r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) (2 * (l % 4) + n % 2) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at g
    have hn : n < 4 := hn
    have hj : j < 1 := hj
    left
    change 17408 ≤ row5 (8 + w0) (2 * (l % 4) + n % 2) r + (l / 4 + 8 * (n / 2)) + j ∧ row5 (8 + w0) (2 * (l % 4) + n % 2) r + (l / 4 + 8 * (n / 2)) + j < 27808
    omega
  · obtain ⟨a, b, c⟩ := st stores6 rfl (by decide)
    obtain rfl := hx0 (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have hn : n < 8 := hn
    have hj : j < 2 := hj
    have hr : r < 5 := hr
    have g := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tops.2 r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) (8 * (n / 2) + (2 * (l % 4) + n % 2)) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at g
    change 17408 ≤ row6 (8 + w0) (8 * (n / 2) + (2 * (l % 4) + n % 2)) r + 2 * (l / 4) + j ∧ row6 (8 + w0) (8 * (n / 2) + (2 * (l % 4) + n % 2)) r + 2 * (l / 4) + j < 37888
    omega
end Lachesis.MegaMoe.Epi
