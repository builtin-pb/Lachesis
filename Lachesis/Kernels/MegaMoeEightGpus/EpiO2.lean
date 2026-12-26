import Kernels.MegaMoeEightGpus.EpiO1
import Kernels.MegaMoeEightGpus.EpiG2
import Kernels.MegaMoeEightGpus.OwedT
import Kernels.MegaMoeEightGpus.EpiW4

/-! # The uses of the epilogue's bytes, each with its place in its task -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- The map by which the copies store the numbers between the products: the shared expert's, or the experts'. -/
def midMap (k : Job) (C : Calls) (sh : Bool) : Tmap := lineMap (C.buffer k.r k.r + bif sh then At.sharedInner else At.inner) 3072 (bif sh then 17280 else 122880) 64 32
/-- The copies' operands. -/
def cpForm (p : Nat) : Bool := match line p with
  | (none, .cpBulk (.sp .global) (.sp .shared) dst _ (.tile [[_, _]]) none none false) => Nat.ble 3489 p && Nat.blt p 5189 && (rd (bankAt p) dst).any fun t => (mapT t).any fun v => Nat.beq v 144802
  | _ => false
theorem cp_forms : (useL.all fun x => !Nat.beq x.2.1 7 || cpForm x.1) = true := by decide +kernel

/-- **What a copy out of the rows' buffer records**: that it began, what it reads, and what it writes in the device's memory. -/
theorem cp_rec {i p r : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : (p, 7, r) ∈ useL) (hpc : W.pc t i = p) :
    ∃ ls ld v, rc = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩ ∧ (∀ l ∈ ls, ∃ o, l = sm k t.1 o ∧ 30720 + 4096 * ((wp t - 8) / 4) + 2048 * r ≤ o ∧ o < 30720 + 4096 * ((wp t - 8) / 4) + 2048 * r + 2048) ∧
      ∃ (sh : Bool) (cs : List Int) (ps : List (Option Nat × Nat)), W.ρ t i 144802 = (bif sh then 4718592 else 2359296) ∧ (∃ c0 c1 : Src Nat, (∃ dst src, line p = (none, .cpBulk (.sp .global) (.sp .shared) dst src (.tile [[c0, c1]]) none none false)) ∧ ([c0, c1].mapM fun c => ((W.st t i).val (env k t) c).map (toInt 32)) = some cs) ∧
        (midMap k C sh).bytes cs (adr t.1 (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r)) = some ps ∧ (ps.filterMap (·.1)).mapM (env k t |>.locate (.sp .global) 1) = some ld := by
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
  have hst := List.all_eq_true.1 cp_forms _ hx
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, cpForm] at hst
  rw [hl] at hst
  split at hst
  swap
  · cases hst
  rename_i c0 c1 hcs
  cases hcs
  simp only [Bool.and_eq_true, Option.any_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hst
  obtain ⟨⟨h1, h2⟩, td, a1, v1, a2, a3⟩ := hst
  obtain rfl := Nat.eq_of_beq_eq_true a3
  obtain ⟨sh, hsh⟩ : ∃ sh : Bool, W.ρ t i 144802 = bif sh then 4718592 else 2359296 := (tile_base hi.le hp (by rw [hpc]; exact ⟨h1, h2⟩)).elim (fun h => ⟨true, h.2.2⟩) fun h => ⟨false, h.2.2⟩
  have hvd : (W.st t i).val (env k t) dst = some (2 ^ 42 + bif sh then 4718592 else 2359296) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact a1), (mapT_ok a2 (W.ρ t i)).2 (by rw [hsh]; cases sh <;> decide), hsh]
  have htm : (env k t).tmap (2 ^ 42 + bif sh then 4718592 else 2359296) = some (midMap k C sh) := by
    cases sh
    · exact W.set.tmap t (List.mem_of_getElem? (i := 4) rfl)
    · exact W.set.tmap t (List.mem_of_getElem? (i := 13) rfl)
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
  refine ⟨ls, ld, u0, by rw [b9]; rfl, fun l hl2 => ?_, sh, cs, ps0, hsh, ⟨c0, c1, ⟨_, _, hl⟩, ?_⟩, by rw [show adr t.1.val (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r) = sa (rk t) (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r) by rw [adr_def]; rfl]; exact c5, ?_⟩
  · obtain ⟨x, g1, g2⟩ := mapM_mem b5 l hl2
    obtain ⟨y, g3, g4⟩ := List.mem_filterMap.1 g1
    rw [← hL] at g3
    obtain ⟨z, g5, g6⟩ := List.mem_filterMap.1 g3
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 g6
    cases g4
    obtain ⟨o', g7, g8, g9⟩ := W.set.own_inv t g2
    obtain ⟨g10, g11⟩ := tile_room c5 (by change sa (rk t) _ % 128 = 0; unfold sa; omega) z g5
    have hroom : (midMap k C sh).room = 2048 := by unfold midMap; rw [line_room]
    rw [hroom] at g11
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

theorem tops : ((List.range 8).all fun r => (List.range 8).all fun w => (List.range 8).all fun q => Nat.ble 30720 (row5 (8 + w) q r) && Nat.ble (row5 (8 + w) q r + 16) 38912) = true ∧ ((List.range 4).all fun r => (List.range 8).all fun w => (List.range 32).all fun q => Nat.ble 30720 (row6 (8 + w) q r) && Nat.ble (row6 (8 + w) q r + 16) 47104) = true := by decide +kernel
/-- **What a byte says of who touches it**: the half, and, of a store, all. -/
theorem geo {kd r w l n o : Nat} (hkd : kd < 7) (hr : r < lns kd) (hw : 8 ≤ w ∧ w < 16) (hl : l < 32) (hc : comes kd w l = true) (hn : n < num kd) (h1 : plc kd r w l n ≤ o) (h2 : o < plc kd r w l n + wid kd) :
    halfOf (two kd) o = (w - 8) / 4 ∧ (puts kd = true → who (two kd) o = (kd, r, w, l, n)) ∧ (puts kd = false → (who (two kd) o).1 = (bif Nat.beq kd 1 then 0 else bif Nat.beq kd 3 then 2 else 6) ∧ (kd ≠ 3 → (who (two kd) o).2.1 = r)) ∧
      (if two kd then 30720 ≤ o ∧ o < 47104 else (30720 ≤ o ∧ o < 39040) ∨ (228352 ≤ o ∧ o < 229376)) := by
  obtain ⟨w0, rfl⟩ : ∃ w0, w = 8 + w0 := ⟨w - 8, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, o = plc kd r (8 + w0) l n + j := ⟨o - plc kd r (8 + w0) l n, by omega⟩
  have hj : j < wid kd := by omega
  have ew : (8 + w0 - 8) / 4 = w0 / 4 := by rw [Nat.add_sub_cancel_left]
  rw [ew]
  have st : storeOk kd = true → puts kd = true → kd ≠ 3 → _ := fun h hp h3 => by
    have g1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) l (List.mem_range.2 hl)
    rw [hc, Bool.not_true, Bool.false_or] at g1
    have g2 := List.all_eq_true.1 (List.all_eq_true.1 g1 n (List.mem_range.2 hn)) j (List.mem_range.2 hj)
    dsimp only at g2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, blt_dec, Nat.beq_eq] at g2
    exact (show halfOf (two kd) (plc kd r (8 + w0) l n + j) = w0 / 4 ∧ who (two kd) (plc kd r (8 + w0) l n + j) = (kd, r, 8 + w0, l, n) ∧ Ours (plc kd r (8 + w0) l n + j) from ⟨g2.1.2, g2.1.1, g2.2⟩)
  have ld : loadOk kd = true → _ := fun h => by
    have g1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) l (List.mem_range.2 hl)) n (List.mem_range.2 hn)) j (List.mem_range.2 hj)
    dsimp only at g1
    simp only [Bool.and_eq_true, Nat.beq_eq] at g1
    exact g1
  have hcase : kd = 0 ∨ kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a, b, c⟩ := st stores0 rfl (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have hr : r < 4 := hr
    change (30720 ≤ 227328 + 128 * (8 + w0) + 32 * r + 8 * l + 4 * n + j ∧ _) ∨ (228352 ≤ 227328 + 128 * (8 + w0) + 32 * r + 8 * l + 4 * n + j ∧ 227328 + 128 * (8 + w0) + 32 * r + 8 * l + 4 * n + j < 229376)
    unfold Ours at c
    change (_ ∧ 227328 + 128 * (8 + w0) + 32 * r + 8 * l + 4 * n + j < _) ∨ (228352 ≤ 227328 + 128 * (8 + w0) + 32 * r + 8 * l + 4 * n + j ∧ 227328 + 128 * (8 + w0) + 32 * r + 8 * l + 4 * n + j < 229376) at c
    omega
  · have g := ld loads1
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
    refine ⟨g1, fun h => absurd h (by decide), fun _ => ⟨g2, fun _ => by simpa using g3⟩, ?_⟩
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g4
    exact .inr g4
  · obtain ⟨a, b, c⟩ := st stores2 rfl (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have hr : r < 8 := hr
    have hl4 : l < 4 := by
      simp only [comes, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hc; exact hc.1
    have hj : j < 1 := hj
    left
    change 30720 ≤ 38912 + 64 * ((8 + w0 - 8) / 4) + (8 + w0) % 4 / 2 + 4 * l + 16 * (r / 2) + 2 * (r % 2) + j ∧ 38912 + 64 * ((8 + w0 - 8) / 4) + (8 + w0) % 4 / 2 + 4 * l + 16 * (r / 2) + 2 * (r % 2) + j < 39040
    omega
  · have g := ld loads3
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
    refine ⟨g1, fun h => absurd h (by decide), fun _ => ⟨g2, fun h => absurd rfl h⟩, ?_⟩
    simp only [show Nat.beq 3 1 = false by rfl, show Nat.beq 3 3 = true by rfl, Bool.cond_false, Bool.cond_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g4
    exact .inl ⟨le_trans (by decide) g4.1, g4.2⟩
  · have g := ld loads4
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
    refine ⟨g1, fun h => absurd h (by decide), fun _ => ⟨g2, fun _ => by simpa using g3⟩, ?_⟩
    simp only [show Nat.beq 4 1 = false by rfl, show Nat.beq 4 3 = false by rfl, Bool.cond_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g4
    exact g4
  · obtain ⟨a, b, c⟩ := st stores5 rfl (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have g := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tops.1 r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) (2 * (l % 4) + n % 2) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at g
    have hn : n < 4 := hn
    have hj : j < 1 := hj
    left
    change 30720 ≤ row5 (8 + w0) (2 * (l % 4) + n % 2) r + (l / 4 + 8 * (n / 2)) + j ∧ row5 (8 + w0) (2 * (l % 4) + n % 2) r + (l / 4 + 8 * (n / 2)) + j < 39040
    omega
  · obtain ⟨a, b, c⟩ := st stores6 rfl (by decide)
    refine ⟨a, fun _ => b, fun h => absurd h (by decide), ?_⟩
    have hn : n < 8 := hn
    have hj : j < 2 := hj
    have hr : r < 4 := hr
    have g := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tops.2 r (List.mem_range.2 hr)) w0 (List.mem_range.2 (by omega))) (8 * (n / 2) + (2 * (l % 4) + n % 2)) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at g
    change 30720 ≤ row6 (8 + w0) (8 * (n / 2) + (2 * (l % 4) + n % 2)) r + 2 * (l / 4) + j ∧ row6 (8 + w0) (8 * (n / 2) + (2 * (l % 4) + n % 2)) r + 2 * (l / 4) + j < 47104
    omega
end Lachesis.MegaMoeEightGpus.Epi
