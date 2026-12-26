import Kernels.MegaMoeEightGpus.StageC1

/-!
# The records at a stage's words

A copy into a stage reads the device's memory, writes the stage's bytes of its kind, copied or cleared, and signals them (`put_rec`). An arrival announces the bytes of its loader's two copies (`full_rec`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- As many places as a tile has bytes are all different. -/
theorem lays_nodup {ps : List (Option Nat × Nat)} {n s q sh : Nat} (h : ps.length = n * s) (h' : ∀ o < n * (s + q), o % (s + q) < s → ∃ p ∈ ps, p.2 = sh + o) : (ps.map (·.2)).Nodup := by
  have key : ∀ x < n * s, x / s * (s + q) + x % s < n * (s + q) ∧ (x / s * (s + q) + x % s) % (s + q) = x % s ∧ x % s < s := fun x hx => by
    have hs : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h] at hx; omega
    have h1 := Nat.mod_lt x hs
    have h2 : x / s < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have h3 := Nat.mul_le_mul_right (s + q) (show x / s + 1 ≤ n from h2)
    rw [Nat.add_mul, Nat.one_mul] at h3
    refine ⟨by omega, ?_, h1⟩
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have n1 : ((List.range (n * s)).map fun x => sh + (x / s * (s + q) + x % s)).Nodup := by
    refine List.nodup_range.map_on fun a ha b hb e => ?_
    obtain ⟨-, a1, a2⟩ := key a (List.mem_range.1 ha)
    obtain ⟨-, b1, b2⟩ := key b (List.mem_range.1 hb)
    have e : a / s * (s + q) + a % s = b / s * (s + q) + b % s := by omega
    have e1 : a % s = b % s := by rw [← a1, ← b1, e]
    have e2 : a / s = b / s := Nat.eq_of_mul_eq_mul_right (show 0 < s + q by omega) (by omega)
    rw [← Nat.div_add_mod a s, ← Nat.div_add_mod b s, e1, e2]
  have n2 : ((List.range (n * s)).map fun x => sh + (x / s * (s + q) + x % s)) ⊆ ps.map (·.2) := fun x hx => by
    obtain ⟨o, h3, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a1, a2, a3⟩ := key o (List.mem_range.1 h3)
    obtain ⟨p, h4, h5⟩ := h' _ a1 (by rw [a2]; exact a3)
    exact List.mem_map.2 ⟨p, h4, h5⟩
  exact ((n1.subperm n2).perm_of_length_le (by simp [h])).nodup_iff.1 n1
theorem stage_num {B s q : Nat} (hr : B < 2 ^ 25) (hs : q ≤ 1048576) (h : s ≤ 6 * 16384) : ((B + (1024 + q)) % 2 ^ 32 + s % 2 ^ 32) % 2 ^ 32 % 2 ^ 32 = B + 1024 + (q + s) := by omega
theorem said1418 : ∃ sem sp y a tx, line 1418 = (none, .arrive sem sp y a (.imm 1) tx) ∧ rd (bankAt 1418) tx = some (.binary (.add 32) (.binary (.and 32) (.binary (.shl 32) (.binary (.add 32) (.var 10404) (.lit 15)) (.lit 6)) (.lit 4294966272)) (.lit 1024)) := ⟨_, _, _, _, _, rfl, by decide +kernel⟩
theorem said_num : ∀ r < 193, (((((r + 15) % 2 ^ 32 * 2 ^ 6) % 2 ^ 32 &&& 4294966272) % 2 ^ 32 + 1024) % 2 ^ 32) % 2 ^ 32 = 64 * ((r + 15) / 16 * 16) + 1024 := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **Where a copy into a stage writes**: from the beginning of its kind's place in the step's stage. -/
theorem put_place {t : Thread k} {i j g : Nat} (hx : (W.pc t i, j) ∈ putCp) (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : stp W t i = g + 1) :
    wp t = (if j = 3 ∨ j = 4 then 4 else 5) ∧ ∃ dst src bs mb0, line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.tile [bs]) (some mb0) none false) ∧ (W.st t i).val (env k t) dst = some (adr t.1 (stOff j (g % 6))) ∧ (rd (bankAt (W.pc t i)) src).bind mapT = some (putV j) := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have hj : 3 ≤ j ∧ j ≤ 6 := (puts_full _ hx).2
  obtain ⟨e1, e2, -, -, e5, -, -⟩ := stOff_eq hj (g % 6)
  have hok := List.all_eq_true.1 dsts_ok _ hx
  unfold dstOk at hok
  simp only at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  split at hok
  swap
  · cases hok
  rename_i dst src bs mb0 hln
  have hln' : line (W.st t i).pc = _ := hln
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hV, hok⟩ := hok
  have hok := List.all_eq_true.1 (List.all_eq_true.1 hok (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h24, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨hw, hok⟩ := hok
  split at hok
  swap
  · cases hok
  rename_i T F hT hF
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by rw [hw]; split <;> omega
  have hl := laps hw' hi hp h24.2 hF
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := (fit hi.le hp h24).1.base 4 rfl
  refine ⟨hw, _, _, _, _, hln, ?_, hV⟩
  rw [rd_ok N0.win N0.lt32 N0.on.2 hT, eq_at hi hp h24 hok]
  have hrk := rk_lt t
  have h9 : (stp W t i % 12 + 5) % 2 ^ 32 % 2 ^ 32 % 6 = g % 6 := by omega
  have h10 : g % 6 * stLen j ≤ 6 * 16384 := Nat.mul_le_mul (Nat.mod_lt _ (by decide)).le e5
  simp only [addT, mulT, remT, Term.eval, op_add, op_mul, op_rem _ 6 (by decide), hl, h4, h9]
  rw [stage_num (by omega) (by omega) h10, adr_def, e1, Nat.mul_comm (stLen j)]

/-- **Which map a copy into a stage names**, and that it lays the stage's bytes of its kind. -/
theorem put_map (TN : Sums W) {t : Thread k} {i j g : Nat} (hx : (W.pc t i, j) ∈ putCp) (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : stp W t i = g + 1) :
    ∃ s q n, (W.ρ t i (putV j), s, q, n) ∈ mapsL ∧ n * s = W.bytesOf t.1 g j ∧ n * (s + q) % 128 = 0 ∧ n * (s + q) ≤ stLen j ∧ ∀ o, W.InStage t.1 g j o ↔ ∃ y, o = stOff j (g % 6) + y ∧ y < n * (s + q) ∧ y % (s + q) < s := by
  have hj : 3 ≤ j ∧ j ≤ 6 := (puts_full _ hx).2
  have h128 := (stOff_eq hj (g % 6)).2.2.2.2.2.1
  obtain ⟨hw, -⟩ := put_place hx hi hp hg
  obtain ⟨h24, -, n, g', h1, h2, h3⟩ := act_round (List.mem_append_left _ (List.mem_append_left _ (puts_full _ hx).1)) hi hp rfl
  obtain rfl : g' = g := by omega
  have easy : ∀ {o N : Nat}, stOff j (g' % 6) ≤ o ∧ o < stOff j (g' % 6) + N ↔ ∃ y, o = stOff j (g' % 6) + y ∧ y < N := fun {o N} => ⟨fun h => ⟨o - stOff j (g' % 6), by omega, by omega⟩, fun ⟨y, h1, h2⟩ => by omega⟩
  have hj4 : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl
  · have hpc : 1317 ≤ W.pc t i ∧ W.pc t i < 1450 := (by decide : ∀ y ∈ putCp, y.2 = 3 → 1317 ≤ y.1 ∧ y.1 < 1450) _ hx rfl
    have hm := la_map TN hw hi.le hp hpc
    obtain ⟨n', h4, h5, h6, h7⟩ := la_rows TN hw hi.le hp ⟨by omega, hpc.2⟩
    obtain rfl : n = n' := by omega
    have e : 64 * ((W.ρ t i (ans 1288 0) + 15) / 16 * 16) = tileB W t.1 (turnOf W t.1 g') := by rw [h3, tileB, rowsAt_eq h6 h7 h5]
    rw [e] at hm
    have ht := tileB_in W t.1 (turnOf W t.1 g')
    refine ⟨1, 0, _, hm, Nat.mul_one _, by omega, by change _ ≤ 12288; omega, fun o => ?_⟩
    simp only [InStage, ite_true, Nat.add_zero, Nat.mul_one, Nat.mod_one, Nat.zero_lt_one, and_true, show ¬(3 : Nat) = 5 by decide, false_implies]
    exact easy
  · have hpc : 1328 < W.pc t i ∧ W.pc t i < 1450 := (by decide : ∀ y ∈ putCp, y.2 = 4 → 1328 < y.1 ∧ y.1 < 1450) _ hx rfl
    obtain ⟨-, -, -, hk, -, -, hf⟩ := la_task hw hi.le hp ⟨by omega, hpc.2⟩
    have hf := hf hpc.1
    refine ⟨4, 0, 256, ?_, rfl, by decide, by decide, fun o => ?_⟩
    · change (W.ρ t i 119200, _) ∈ _
      rw [hf]; generalize W.ρ t i (ans 1223 0) = y at hk
      exact (by decide : ∀ y ∈ sorts, ([0, 1572864, 2883584, 3932160, 5242880].getD y 0, 4, 0, 256) ∈ mapsL) _ hk
    · simp only [InStage, show ¬(4 : Nat) = 5 by decide, show ¬(4 : Nat) = 3 by decide, ite_false, false_implies, and_true]
      exact easy.trans ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, h2, by omega⟩, fun ⟨y, h1, h2, _⟩ => ⟨y, h1, h2⟩⟩
  · have hpc : 1659 < W.pc t i ∧ W.pc t i < 1952 := (by decide : ∀ y ∈ putCp, y.2 = 5 → 1659 < y.1 ∧ y.1 < 1952) _ hx rfl
    obtain ⟨n', h4, h5, hk, -, hf, -⟩ := lb_task hw hi.le hp ⟨by omega, hpc.2⟩
    have hf := hf hpc.1
    obtain rfl : n = n' := by omega
    have hh := half_iff h5
    generalize W.ρ t i (ans 1638 0) = y at hk hh hf
    rw [← h3] at hh
    simp only [sorts, List.mem_cons, List.not_mem_nil, or_false] at hk
    by_cases hc : y = 1 ∨ y = 2
    · have hc' := hh.2 hc
      refine ⟨8, 8, 1024, ?_, ?_, by decide, by decide, fun o => ?_⟩
      · change (W.ρ t i 124064, _) ∈ _
        rw [hf]; rcases hc with rfl | rfl <;> decide
      · simp only [bytesOf, show ¬(5 : Nat) = 3 by decide, ite_false, ite_true, matB, hc']
      · simp only [InStage, show ¬(5 : Nat) = 3 by decide, ite_false, true_implies, hc']
        constructor
        · rintro ⟨a1, a2, a3⟩; exact ⟨o - stOff 5 (g' % 6), by omega, by change _ < 16384; change o < _ + 16384 at a2; omega, by omega⟩
        · rintro ⟨y, rfl, a2, a3⟩; exact ⟨by omega, by change _ < _ + 16384; omega, by omega⟩
    · have hc' : ¬halfAt W t.1 (turnOf W t.1 g') := fun h => hc (hh.1 h)
      refine ⟨1, 0, 16384, ?_, ?_, by decide, by decide, fun o => ?_⟩
      · change (W.ρ t i 124064, _) ∈ _
        rw [hf]; rcases hk with rfl | rfl | rfl | rfl <;> first | (exfalso; omega) | decide
      · simp only [bytesOf, show ¬(5 : Nat) = 3 by decide, ite_false, ite_true, matB, hc']
      · simp only [InStage, show ¬(5 : Nat) = 3 by decide, ite_false, true_implies, hc', false_implies, and_true]
        exact easy.trans ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, h2, by omega⟩, fun ⟨y, h1, h2, _⟩ => ⟨y, h1, h2⟩⟩
  · have hpc : 1671 < W.pc t i ∧ W.pc t i < 1952 := (by decide : ∀ y ∈ putCp, y.2 = 6 → 1671 < y.1 ∧ y.1 < 1952) _ hx rfl
    obtain ⟨-, -, -, hk, -, -, hf⟩ := lb_task hw hi.le hp ⟨by omega, hpc.2⟩
    have hf := hf hpc.1
    refine ⟨4, 0, 128, ?_, rfl, by decide, by decide, fun o => ?_⟩
    · change (W.ρ t i 124832, _) ∈ _
      rw [hf]; generalize W.ρ t i (ans 1638 0) = y at hk
      exact (by decide : ∀ y ∈ sorts, ([0, 2097152, 3407872, 4456448, 5767168].getD y 0, 4, 0, 128) ∈ mapsL) _ hk
    · simp only [InStage, show ¬(6 : Nat) = 5 by decide, show ¬(6 : Nat) = 3 by decide, ite_false, false_implies, and_true]
      exact easy.trans ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, h2, by omega⟩, fun ⟨y, h1, h2, _⟩ => ⟨y, h1, h2⟩⟩

/-- **The record of a copy into a stage**, in step `g`: it reads the device's memory, writes the stage's bytes of its kind, copied or cleared, and signals them. -/
theorem put_rec (TN : Sums W) {t : Thread k} {i j g : Nat} (hx : (W.pc t i, j) ∈ putCp) (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hg : stp W t i = g + 1) :
    ∃ (ls ld lf : List Loc) (u0 u1 : Val), rc = ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩, .signal (mb k t.1 (229472 + 8 * (g % 6))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩])]⟩ ∧
      (∀ l ∈ ls, ∃ v l', k.ℓ.allocLoc 1 v = some l' ∧ l = k.own l') ∧ (∀ l, l ∈ ld ∨ l ∈ lf ↔ ∃ o, l = sm k t.1 o ∧ W.InStage t.1 g j o) ∧ ∀ l ∈ ld, l ∉ lf := by
  have N0 := W.nx hr
  have hj : 3 ≤ j ∧ j ≤ 6 := (puts_full _ hx).2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := stOff_eq hj (g % 6)
  have hg5 : g % 6 < 6 := Nat.mod_lt _ (by decide)
  obtain ⟨hw, dst, src, bs, mb0, hln, hdst, hV⟩ := put_place hx hi hp hg
  obtain ⟨s, q, n, hm, hn1, hn2, hn3, hn4⟩ := put_map TN hx hi hp hg
  obtain ⟨m1, m2, m, m3, m4⟩ := map_laid hm (C.buffer k.r k.r) (Arr.addr k.g)
  have hln' : line (W.st t i).pc = _ := hln
  -- the map
  obtain ⟨ts, s1, s2⟩ := Option.bind_eq_some_iff.1 hV
  have vs := rd_ok N0.win N0.lt32 N0.on.2 s1
  rw [(mapT_ok s2 (W.ρ t i)).2 m1] at vs
  have htm : (env k t).tmap (2 ^ 42 + W.ρ t i (putV j)) = some m := Setup.tmap (t := t) W.set m3
  obtain ⟨vd, vs', vm, ps, ls, ld', lf, sg, u0, u1, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := N0.rec_bulk hln' hv (.inr fun v hv' => by rw [ite_eq_left rfl, vs] at hv'; cases hv'; rw [htm]; rfl)
  rw [hdst] at k1; cases k1
  rw [vs] at k2; cases k2
  -- its signal
  have hmb : (W.st t i).val (env k t) mb0 = some (sa (rk t) (229472 + 8 * (g % 6))) := by
    have hpl : (W.pc t i, false, 229472, 5) ∈ placeL := (by decide : ∀ y ∈ putCp, (y.1, false, 229472, 5) ∈ placeL) _ hx
    obtain ⟨-, a, h3, h4⟩ := place_at hpl hi hp rfl
    rw [hln] at h3
    obtain rfl : mb0 = a := Option.some.inj h3
    rw [h4, show (stp W t i + 5) % 6 = g % 6 by omega]; rfl
  have hmbar : (env k t).mbar .cluster (sa (rk t) (229472 + 8 * (g % 6))) = some (mb k t.1 (229472 + 8 * (g % 6))) := mb_both W.set t (c := t.1) rfl (by unfold smBytes; omega) (by omega)
  simp only [Option.mapM_some, hmb] at k3; cases k3
  simp only [Option.mapM_some, hmbar] at k8; cases k8
  -- its bytes
  rw [Env.copies_tile, ite_eq_left rfl, htm] at k4
  obtain ⟨cs', -, k4⟩ := bind_iff.1 k4
  obtain ⟨m', hm', k4⟩ := bind_iff.1 k4
  cases hm'
  obtain ⟨_, -, k4⟩ := bind_iff.1 k4
  rw [ite_eq_left rfl] at k4
  obtain ⟨_, -, k4⟩ := bind_iff.1 k4
  have h128 : adr t.1 (stOff j (g % 6)) % 128 = 0 := by rw [adr_def]; omega
  obtain ⟨f0, f1, f2⟩ := tile_lays m4 m2 hn2 k4 h128
  have hsm : smBytes = 229764 := rfl
  have htop : stOff j (g % 6) + n * (s + q) ≤ smBytes := by
    have := Nat.mul_le_mul_left (stLen j) (show g % 6 + 1 ≤ 6 by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 6] at this; omega
  have loc : ∀ y < n * (s + q), (env k t).locate .cluster 1 (adr t.1 (stOff j (g % 6)) + y) = some (sm k t.1 (stOff j (g % 6) + y)) := fun y h => by
    have := W.set.both t (c := t.1) (al := 1) (o := stOff j (g % 6) + y) rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)
    rw [adr_def] at this ⊢; rw [Nat.add_assoc]; exact this
  have at_ : ∀ p ∈ ps, ∀ l, (env k t).locate .cluster 1 p.2 = some l → ∃ y, p.2 = adr t.1 (stOff j (g % 6)) + y ∧ l = sm k t.1 (stOff j (g % 6) + y) ∧ W.InStage t.1 g j (stOff j (g % 6) + y) := fun p hp0 l h => by
    obtain ⟨y, h1, h2, h3⟩ := f1 p hp0
    rw [h1, loc y h2] at h
    exact ⟨y, h1, (Option.some.inj h).symm, (hn4 _).2 ⟨y, rfl, h2, h3⟩⟩
  refine ⟨ls, ld', lf, u0, u1, by rw [k9, f0, hn1]; rfl, ?_, fun l => ⟨fun h => ?_, ?_⟩, fun l h1 h2 => ?_⟩
  · intro l hl
    obtain ⟨x, -, h⟩ := mapM_mem k5 l hl
    rw [W.set.global] at h
    obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨x, l', h1, h2.symm⟩
  · obtain ⟨p, hp0, h⟩ : ∃ p ∈ ps, (env k t).locate .cluster 1 p.2 = some l := by
      rcases h with h | h
      · obtain ⟨p, h1, h2⟩ := mapM_mem k6 l h; exact ⟨p, (List.mem_filter.1 h1).1, h2⟩
      · obtain ⟨p, h1, h2⟩ := mapM_mem k7 l h; exact ⟨p, (List.mem_filter.1 h1).1, h2⟩
    obtain ⟨y, -, h1, h2⟩ := at_ p hp0 l h; exact ⟨_, h1, h2⟩
  · rintro ⟨o, rfl, h1⟩
    obtain ⟨y, rfl, h1, h2⟩ := (hn4 o).1 h1
    obtain ⟨p, h3, h4⟩ := f2 y h1 h2
    have back : ∀ {ps' : List (Option Nat × Nat)} {ls : List Loc}, ps'.mapM (fun p => (env k t).locate .cluster 1 p.2) = some ls → p ∈ ps' → sm k t.1 (stOff j (g % 6) + y) ∈ ls := fun h h' => by
      obtain ⟨z, hz⟩ := List.mem_iff_getElem?.1 h'
      have h7 := mapM_getElem h z
      rw [hz, Option.bind_some, h4, loc y h1] at h7
      exact List.mem_of_getElem? h7
    cases hc : p.1.isSome with
    | true => exact .inl (back k6 (List.mem_filter.2 ⟨h3, hc⟩))
    | false => exact .inr (back k7 (List.mem_filter.2 ⟨h3, by simp [hc]⟩))
  · -- no place comes twice
    have nd : (ps.map (·.2)).Nodup := lays_nodup f0 f2
    obtain ⟨p, h3, h4⟩ := mapM_mem k6 l h1
    obtain ⟨p', h5, h6⟩ := mapM_mem k7 l h2
    obtain ⟨h3, h7⟩ := List.mem_filter.1 h3
    obtain ⟨h5, h8⟩ := List.mem_filter.1 h5
    obtain ⟨y, h9, h10, -⟩ := at_ p h3 l h4
    obtain ⟨y', h9', h10', -⟩ := at_ p' h5 l h6
    obtain ⟨-, h11⟩ := sm_inj (h10.symm.trans h10')
    obtain rfl : y = y' := by omega
    obtain rfl := List.inj_on_of_nodup_map nd h3 h5 (h9.trans h9'.symm)
    simp [h7] at h8

theorem _root_.Lachesis.MegaMoeEightGpus.full_roles : (fullL.all fun (p, j) => Nat.ble 24 p && Nat.blt p 6503 && placeL.any (fun y => Nat.beq y.1 p && (y.2.1 == Nat.beq j 2) && Nat.beq y.2.2.1 229472 && Nat.beq y.2.2.2 5) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w (if j = 2 then 6 else if j = 0 ∨ j = 3 ∨ j = 4 then 4 else 5) && (!Nat.beq j 2 || Nat.beq r 1))) = true := by decide +kernel
theorem full_role {p j : Nat} (hx : (p, j) ∈ fullL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    (24 ≤ p ∧ p < 6503) ∧ (p, Nat.beq j 2, 229472, 5) ∈ placeL ∧ wp t = (if j = 2 then 6 else if j = 0 ∨ j = 3 ∨ j = 4 then 4 else 5) ∧ (j = 2 → rk t = 1) := by
  have h := List.all_eq_true.1 full_roles _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨p', l', b', n'⟩, h4, h5⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h5
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h5
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 h3 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h7 := role hi hp (by rw [hpc]; exact h1)
  rw [hpc] at h7
  rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h6
  exact ⟨h1, h4, h6.1, fun hj => h6.2.resolve_left fun h => h hj⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- What each arrival announces, and with which kinds of tasks a thread comes to the weights' loader's. -/
theorem _root_.Lachesis.MegaMoeEightGpus.arrive_kinds : ∀ y ∈ fullL, y.2 < 3 → ∃ x ∈ [0, 8704, 16896], (y.1, Nat.beq y.2 2, 229472, x) ∈ (1418, false, 229472, 0) :: arrL ∧ (y.1 = 1418 ↔ y.2 = 0) ∧ (y.2 = 1 → (1643 ≤ y.1 ∧ y.1 < 1952) ∧ (x = 8704 ∧ sortAt lbS.T y.1 = some [1, 2] ∨ x = 16896 ∧ sortAt lbS.T y.1 = some [3, 4])) ∧ (y.2 = 2 → x = 0) := by decide +kernel
/-- **The record of an update of a word that says a stage is full**, in step `g`. -/
theorem full_rec (TN : Sums W) {p j : Nat} (hx : (p, j) ∈ fullL) {t : Thread k} {i g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hg : stp W t i = g + 1) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    (∃ sem u, (j < 3 ∧ sem = semA (Nat.beq j 2)) ∧ rc = ⟨[[.acc ⟨mb k (if j = 2 then ld t.1 else t.1) (229472 + 8 * (g % 6)), .rmw sem (updOf W t.1 g j) (some .ret) u⟩]], []⟩) ∨
    3 ≤ j ∧ ∃ a1 a2 rest u, rc = ⟨[[.issue .bulkMb]], [[a1, a2, .signal (mb k t.1 (229472 + 8 * (g % 6))) (updOf W t.1 g j) u] ++ rest]⟩ ∧ a1.op.writes = false ∧ (∀ s q w v, a2.op ≠ .rmw s q w v) ∧ (∀ a ∈ rest, ∀ s q w v, a.op ≠ .rmw s q w v) ∧ ∀ a, a = a2 ∨ a ∈ rest → ∀ c o, 229376 ≤ o → o < 229760 → sm k c o ∉ a.fp := by
  obtain ⟨h24, hpl, hw, hrk⟩ := full_role hx hi hp hpc
  have hoff : (stp W t i + 5) % 6 = g % 6 := by omega
  by_cases hj : j < 3
  · left
    obtain ⟨-, -, n, g', b1, b2, b3⟩ := act_round (List.mem_append_left _ (List.mem_append_left _ hx)) hi hp hpc
    obtain rfl : g' = g := by omega
    have ha : ∃ x, (p, Nat.beq j 2, 229472, x) ∈ (1418, false, 229472, 0) :: arrL ∧ (p = 1418 ↔ j = 0) ∧ (j = 1 → (1643 ≤ p ∧ p < 1952) ∧ (x = 8704 ∧ sortAt lbS.T p = some [1, 2] ∨ x = 16896 ∧ sortAt lbS.T p = some [3, 4])) ∧ (j = 2 → x = 0) := by
      obtain ⟨x, -, h⟩ := arrive_kinds _ hx hj; exact ⟨x, h⟩
    obtain ⟨x, h1, h2, h3, h4⟩ := ha
    obtain ⟨sem, sp, y, a, tx, vt, u, h5, h6, h7, h8⟩ := stage_arr h1 hi hp hpc hr hv
    refine ⟨_, u, ⟨hj, rfl⟩, ?_⟩
    rw [h8, hoff]
    have e1 : (if Nat.beq j 2 = true then ld t.1.val else t.1.val) = if j = 2 then ld t.1.val else t.1.val := by simp only [Nat.beq_eq]
    have e2 : Upd.mb 1 ((vt % 2 ^ 32 : Nat) : Int) = updOf W t.1 g' j := by
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj3 with rfl | rfl | rfl
      · obtain rfl := h2.2 rfl
        obtain ⟨sem', sp', y', a', tx', k1, k2⟩ := said1418
        rw [h5] at k1; cases k1
        have N' := W.nx hr
        have k3 := rd_ok N'.win N'.lt32 N'.on.2 (by rw [show (W.st t i).pc = 1418 from hpc]; exact k2)
        rw [h6] at k3
        obtain ⟨n', c1, c2, c3, c4⟩ := la_rows TN hw hi.le hp (by rw [hpc]; decide)
        obtain rfl : n = n' := by omega
        have k4 := said_num _ (show W.ρ t i (ans 1288 0) < 193 by omega)
        rw [Option.some.inj k3]
        simp only [Term.eval, op_add, op_and, op_shl _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
        rw [show W.ρ t i 10404 = W.ρ t i (ans 1288 0) from rfl, k4, updOf, b3, tileB, rowsAt_eq c3 c4 c2]
      · obtain ⟨h31, h32⟩ := h3 rfl
        obtain ⟨n', c1, c2, -, ⟨s, c3, c4⟩, -⟩ := lb_task hw hi.le hp (by rw [hpc]; exact h31)
        obtain rfl : n = n' := by omega
        rw [hpc] at c3
        have hh := half_iff c2
        rw [h7 (fun h => by have := h2.1 h; omega)]
        rcases h32 with ⟨rfl, h33⟩ | ⟨rfl, h33⟩ <;> rw [h33] at c3 <;> cases c3 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at c4 <;> simp only [updOf, matB, b3, hh]
        · rw [ite_eq_left c4]; rfl
        · rw [ite_eq_right (by omega)]; rfl
      · rw [h7 (fun h => by have := h2.1 h; omega), h4 rfl]; rfl
    rw [e1, e2]
  · right
    refine ⟨by omega, ?_⟩
    have hput : (W.pc t i, j) ∈ putCp := by rw [hpc]; exact put_lines _ hx (by simp only; omega)
    have hj' : 3 ≤ j ∧ j ≤ 6 := (puts_full _ hput).2
    obtain ⟨ls, ld', lf, u0, u1, h1, h2, h3, -⟩ := put_rec TN hput hi hp hr hv hg
    refine ⟨_, _, _, u1, by rw [h1, (bytes_upd W hj').1], rfl, by intros; simp, ?_, ?_⟩
    · intro a ha s q w v
      split at ha
      · cases ha
      · rw [List.mem_singleton.1 ha]; simp
    · intro a ha c o h4 h5 hm
      have key : ∀ l, l ∈ ld' ∨ l ∈ lf → l ≠ sm k c o := fun l hl e => by
        obtain ⟨o', e1, e2⟩ := (h3 l).1 hl
        obtain ⟨-, rfl⟩ := sm_inj (e.symm.trans e1)
        have := (in_stage W hj' e2).2
        obtain ⟨e3, e4, -⟩ := stOff_eq hj' (g % 6)
        have := Nat.mul_le_mul_left (stLen j) (show g % 6 + 1 ≤ 6 by omega)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 6] at this; omega
      rcases ha with rfl | ha
      · exact key _ (.inl hm) rfl
      · split at ha
        · cases ha
        · rw [List.mem_singleton.1 ha] at hm; exact key _ (.inr hm) rfl
end World
end Lachesis.MegaMoeEightGpus
