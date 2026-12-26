import Kernels.MegaMoe.MidA
import Kernels.MegaMoe.Slices

/-! # Which copy touches these bytes -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The full map of the numbers between the products. -/
theorem mid_full {H : Bool} {a : Arr → Nat} {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed H a) (hn : n = 2 ^ 42 + 2621440) : m = poolMap 128 (a .buffer + 246465792) 120 := by
  unfold placed at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    simp only [nine, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    have hpl : place i = 2 ^ 42 + 2 ^ 18 * (i + 1) := rfl
    rw [hpl] at h4
    rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> obtain ⟨rfl, rfl⟩ := h3 <;> first | rfl | omega
  · exfalso
    obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    have hpl : place 22 = 2 ^ 42 + 6029312 := rfl
    rw [hpl] at h4; omega
theorem col1518 : ∃ ra, (∃ d s b mb, line 1518 = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg ra, .reg b]]) mb none false)) ∧ (rd (bankAt 1518) (.reg ra)).any (fun t => sameT (strip t) (.binary (.shl 32) (.var 123809) (.lit 7))) = true := ⟨1157, ⟨_, _, _, _, rfl⟩, by decide +kernel⟩
theorem col1522 : ∃ rb, (∃ d s a mb, line 1522 = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg a, .reg rb]]) mb none false)) ∧ (rd (bankAt 1522) (.reg rb)).any (fun t => sameT (strip t) (.var 123809)) = true := ⟨1125, ⟨_, _, _, _, rfl⟩, by decide +kernel⟩
/-- The copies of rows into the pool stay in it. -/
theorem row_to : ∀ p ∈ [537, 804, 823], ∃ s q X, (p, s, q, X) ∈ rowL ∧ 118 ≤ s ∧ (rngAt (allAt facts (ranges ++ owed) s) s [] X).any (·.le ⟨1, 192314112, 235565824, 16, 0⟩) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨_, _, _, List.mem_of_getElem? (i := 1) rfl, by decide, by decide +kernel⟩
  · exact ⟨_, _, _, List.mem_of_getElem? (i := 4) rfl, by decide, by decide +kernel⟩
  · exact ⟨_, _, _, List.mem_of_getElem? (i := 5) rfl, by decide, by decide +kernel⟩
theorem cp_tiles : ((List.range len).all fun p => match line p with | (_, .cpBulk (.sp .global) _ _ _ (.tile _) _ _ _) => Epi.rowCp.any (Nat.beq p) | _ => true) = true := by decide +kernel
theorem cp_use : ∀ p ∈ Epi.rowCp, ∃ r, (p, 7, r) ∈ Epi.useL := by
  have : (Epi.rowCp.all fun p => Epi.useL.any fun x => Nat.beq x.1 p && Nat.beq x.2.1 7) = true := by decide +kernel
  intro p hp
  obtain ⟨⟨p', kd, r⟩, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 this p hp)
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h2
  obtain ⟨rfl, rfl⟩ := h2; exact ⟨r, h1⟩

namespace World
/-- **Which copy touches these bytes**: the epilogue's, which brings 40 rows of its slice; the tokens' loader's in a task of the second kind, which takes the slice of its step from its block's 240 rows, or their scales; or the last part's, of a row of results. -/
theorem mid_copy (TN : Totals W N) {e i0 : W.E} {b : Access Loc W.E .unit} {a x o : Nat} (he : W.H.ev e = .unit i0 b) (hl : W.H.In e (.heap a x)) (ho : k.allocLoc 1 (bufA k + o) = some (.heap a x)) (hR : Midway o) :
    ∃ (t : Thread k) (i : Nat) (y : Ev Loc), W.H.ev i0 = .own t (t, i) 0 y ∧ i < (W.runs t).length ∧ W.Past t i ∧
      (b.op.writes = true ∧ W.pc t i ∈ Epi.rowCp ∧ (∃ y z, 120 * ((wp t - 8) / 4) + Epi.cpRow (W.pc t i) ≤ y ∧ y < 120 * ((wp t - 8) / 4) + Epi.cpRow (W.pc t i) + 40 ∧ z < 64 ∧ o = Epi.midB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) y z) ∨ b.op.writes = false ∧
        (W.ρ t i 11132 = 2 ∧ W.pc t i = 1518 ∧ (∃ z < 240, ∃ q < 128, o = 246465792 + 2048 * (240 * (W.ρ t i 11140 % 88) + z) + (128 * W.ρ t i 123809 + q)) ∨
          W.ρ t i 11132 = 2 ∧ W.pc t i = 1522 ∧ (∃ z < 256, ∃ q < 4, o = 289719552 + 4 * (168960 * W.ρ t i 123809 + (256 * (W.ρ t i 11140 % 88) + z)) + q) ∨ W.pc t i = 5507 ∧ 300532992 ≤ o)) := by
  obtain ⟨t, i, rc, un, b0, y, dw, sw, dst, src, sz, mb, hr, hv, hp, hun, hb, h1, hlb, hln, hwr⟩ := unit_copy he hl
  have GO := owed_all TN
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N0 := W.nx hr
  refine ⟨t, i, y, h1, hi, hp, ?_⟩
  rw [hwr]
  have hF := List.all_eq_true.1 copyF_ok _ (List.mem_range.2 N0.lt)
  change copyF (W.pc t i) = true at hF
  have hL := List.all_eq_true.1 copy_lines _ (List.mem_range.2 N0.lt)
  unfold copyF at hF
  rw [show line (W.st t i).pc = _ from hln] at hL
  rw [hln] at hF
  have hw : dw = .cluster ∧ sw = .sp .global ∨ dw = .sp .global ∧ sw = .sp .shared := by
    split at hF
    · rename_i heq; cases heq; exact .inl ⟨rfl, rfl⟩
    · rename_i heq; cases heq; exact .inr ⟨rfl, rfl⟩
    · cases hF
    · rename_i h1 h2 h3; exact absurd rfl (h3 _ _ _ _ _ _ _ _ _)
  obtain ⟨told, pick, hst⟩ := N0.step_of (show line (W.st t i).pc = _ from hln) hv
  obtain ⟨vd, vs, vm, k1, k2, hvm, -, M, hM, hu⟩ := Lie.bulk_units hst
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have H := hu un hun b0 hb
  have at_ : ∀ {g}, k.allocLoc 1 g = some (.heap a x) → g = bufA k + o := fun h => (KLaunch.allocLoc_inj h ho)
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right
    simp only [ite_true, Bool.and_eq_true, Option.isNone_none, true_and] at hF hM H
    obtain ⟨ps, h3, ⟨⟨_, _, hop⟩, h4⟩⟩ : ∃ ps, (env k d t).copies (W.st t i) .cluster (.sp .global) vd vs M sz = some ps ∧ (∃ o v, b0.op = .read .weak (.feed o) v) ∧ ∃ p ∈ ps, ∃ g, p.1 = some g ∧ k.allocLoc 1 g = some (.heap a x) := by
      rcases H with ⟨-, hs, hby⟩ | ⟨ps, h3, ⟨h4, h5⟩ | ⟨-, h5⟩⟩ | ⟨m, _, _, -, h3, -⟩
      · exfalso
        cases sz with
        | bytes n => exact hs n rfl
        | im2col _ => cases hF
        | tile bs =>
          rcases bs with _ | ⟨c, _ | _⟩ <;> try cases hF
          obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hF
          obtain ⟨tm, a1, a2⟩ := Option.bind_eq_some_iff.1 hv'
          have a3 := rd_ok N0.win N0.lt32 N0.on.2 a1
          rw [k2] at a3; cases a3
          have := mapT_ok a2 (W.ρ t i)
          exact noglobal W.set this.1 (by decide) hby
      · obtain ⟨p, h6, g, h7, h8⟩ := h5 _ hlb
        exact ⟨ps, h3, h4, p, h6, g, h7, (locGl W.set).1 h8⟩
      · exfalso; obtain ⟨p, -, h6⟩ := h5 _ hlb; exact pair_heap W.set h6
      · exfalso; obtain ⟨j, -, h4⟩ := mem_bytes h3 hlb; exact pair_heap W.set h4
    refine ⟨by rw [hop]; rfl, ?_⟩
    obtain ⟨p, h5, g, h6, h7⟩ := h4
    obtain rfl := at_ h7
    cases sz with
    | im2col _ => cases hF
    | bytes n =>
      have hlow : 155611392 ≤ o ∧ o < 192314112 ∨ W.pc t i = 5507 ∧ 300532992 ≤ o := by
        unfold Env.copies at h3
        obtain ⟨kv, hkv, h3⟩ := bind_iff.1 h3
        obtain ⟨_, -, h3⟩ := bind_iff.1 h3
        cases h3
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h5
        rw [List.mem_range] at hj
        simp only [Option.some.injEq] at h6
        by_cases hx : ∃ y ∈ rowL, y.1 = W.pc t i
        · obtain ⟨⟨p0, s, q, X⟩, g1, rfl⟩ := hx
          have hrg := List.all_eq_true.1 rowRg_ok _ g1
          simp only [rowRg, hln, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hrg
          obtain ⟨y, f5, f6, y3, y4⟩ := row_val GO hi hp hln g1 hrg.1 hrg.2 (by decide)
          rw [hkv] at f6
          obtain rfl : kv = 2048 := Option.some.inj f6
          rw [ite_eq_left rfl, k2] at f5
          obtain rfl := Option.some.inj f5
          have hj : j < 2048 := hj
          left; omega
        · right
          have hc : W.pc t i = 5507 := by
            have hF : copies.any (Nat.beq (W.pc t i)) = true := hF
            simp only [copies, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hF
            rcases hF with h | h | h | h | h | h | h | h
            · exact absurd ⟨_, List.mem_of_getElem? (i := 0) rfl, h.symm⟩ hx
            · exact absurd ⟨_, List.mem_of_getElem? (i := 1) rfl, h.symm⟩ hx
            · exact absurd ⟨_, List.mem_of_getElem? (i := 2) rfl, h.symm⟩ hx
            · exact absurd ⟨_, List.mem_of_getElem? (i := 3) rfl, h.symm⟩ hx
            · exact absurd ⟨_, List.mem_of_getElem? (i := 4) rfl, h.symm⟩ hx
            · exact absurd ⟨_, List.mem_of_getElem? (i := 5) rfl, h.symm⟩ hx
            · exact h
            · exact ((late_done i hi.le hp).2.2 (by rw [h]; decide)).elim
          have h := line5507
          rw [← hc, hln] at h
          simp only [Bool.and_eq_true] at h
          obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h.1
          obtain rfl := sameT_eq g2
          have f5 := rd_ok N0.win N0.lt32 N0.on.2 g1
          rw [k2] at f5
          have hrw := row_out hi.le hp (by rw [hc]; decide)
          have hr' := (out_room W).2.2.2
          have h0 := late_place i hi.le hp
          have hbf := buf hi.le hp (by rw [hc]; decide) (by rw [hc]; decide)
          have e : (lateT 161184 160416).eval (W.ρ t i) = bufA k + (4096 * W.ρ t i 160416 + 300532992) := by
            rw [lateT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
            simp only [Term.eval, op_add, op_wide32, h0, hbf]
            generalize W.ρ t i 160416 = r at *
            generalize bufA k = B at *
            omega
          rw [e] at f5
          obtain rfl := Option.some.inj f5
          exact ⟨hc, by omega⟩
      rcases hlow with h | h
      · unfold Midway at hR; omega
      · exact .inr (.inr h)
    | tile bs =>
      rcases bs with _ | ⟨cs, _ | _⟩ <;> try cases hF
      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hF
      obtain ⟨tm, a1, a2⟩ := Option.bind_eq_some_iff.1 hv'
      have a3 := rd_ok N0.win N0.lt32 N0.on.2 a1
      rw [k2] at a3; cases a3
      have hmt := mapT_ok a2 (W.ρ t i)
      rcases hM with rfl | ⟨-, l, hby⟩
      swap
      · exact (noglobal W.set hmt.1 (by decide) hby).elim
      rw [Env.copies_tile] at h3
      obtain ⟨cs', hcs, h3⟩ := bind_iff.1 h3
      obtain ⟨m, hm, h3⟩ := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      rw [ite_eq_left rfl] at h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      have hext := tile_ext h3 p h5 _ h6
      -- the map by its number
      have hT := List.all_eq_true.1 tiles_ok _ (List.mem_range.2 N0.lt)
      change tileOk (W.pc t i) = true at hT
      unfold tileOk at hT
      rw [hln] at hT
      split at hT
      rotate_left
      · cases hT
      · rename_i hne; exact absurd rfl (hne _ _ _ _ _ _ _)
      rename_i c cs0 mb0 heq
      cases heq
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hT
      obtain ⟨-, hT⟩ := hT
      split at hT
      swap
      · cases hT
      rename_i v0 L n R hk
      unfold tileK at hk
      split at hk
      swap
      · cases hk
      rename_i v' hmv
      obtain ⟨xk, hkv, hx⟩ := Option.map_eq_some_iff.1 hk
      cases hx
      have hvv : mapv (W.pc t i) src = some v := hv'
      rw [hvv] at hmv
      obtain rfl := Option.some.inj hmv
      have hnum := tile_num hi (named_ok TN.toLanes (sums_given TN) hi hp) hT hkv
      obtain ⟨-, -, -, -, hsmall⟩ := kind_map (k := k) (C := C) (tileC_kind hT) hkv hnum
      rw [hmt.2 hsmall] at hm
      have hmap := map_by (tmap_placed W.set hm)
      -- a matrix is another allocation
      have hHost : ∀ y ∈ Host, m.base = y.addr k → m.extent = extOf y → False := fun y hy e1 e2 => by
        have hj : bufA k + o - y.addr k < y.size k := by
          have : extOf y = y.size k := by simp only [Host, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> rfl
          omega
        have h8 := W.set.arr_loc y hj
        rw [show y.addr k + (bufA k + o - y.addr k) = bufA k + o by omega, h7] at h8
        have h9 := W.set.arr_loc .buffer (show o < Arr.size k .buffer by change o < 371311872; unfold Midway at hR; omega)
        rw [show Arr.addr k .buffer + o = bufA k + o from rfl, h7] at h9
        rw [h9] at h8
        have := (Loc.heap.inj (Option.some.inj h8)).1
        simp only [Host, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> cases this
      have hpool : m.base = bufA k + 192314112 → m.extent ≤ 43253760 → False := fun h h' => by unfold Midway at hR; omega
      have hpool2 : m.base = bufA k + 235567872 → m.extent ≤ 10813440 → False := fun h h' => by unfold Midway at hR; omega
      simp only [hvv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hL
      have hT2 := hT
      simp only [tileC, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hT2
      have hB2 : ∀ {span off box : Nat}, (poolMap span (Arr.addr k .buffer + off) box).base = bufA k + off := fun {_ _ _} => rfl
      have coord : ∀ {a b : Nat} {d s : Src Nat} {mb' : Option (Src Nat)}, line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg a, .reg b]]) mb' none false) → ∃ x0 x1, (W.st t i).regs a = some x0 ∧ (W.st t i).regs b = some x1 ∧ cs' = [toInt 32 x0, toInt 32 x1] := fun {a b d s mb'} hl' => by
        rw [hln] at hl'
        cases hl'
        simp only [List.mapM_cons, List.mapM_nil, TState.val, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hcs
        obtain ⟨_, ⟨x0, e0, rfl⟩, _, ⟨_, ⟨x1, e1, rfl⟩, _, rfl, rfl⟩, rfl⟩ := hcs
        exact ⟨x0, x1, e0, e1, rfl⟩
      rcases hT2.2 with ((⟨rfl, hpc⟩ | ⟨rfl, hpc⟩) | ⟨rfl, hpc⟩) | ⟨rfl, hpc⟩
      · -- rows
        obtain ⟨x1, x2, x3⟩ := loader_map TN hi hp (by omega)
        obtain ⟨n0, -, -, r1, r2, -⟩ := token_rows TN hi hp (by rw [hpc]; decide)
        have hb32 := loader_block TN hi hp (by omega)
        have hrest := rest_eval (v := 11140) (ρ := W.ρ t i) hb32
        have hm8 := Nat.mod_lt (W.ρ t i 11140) (show 0 < 88 by decide)
        have hstep := step_low hi hp (by omega)
        have rows : ∀ {box : Nat}, m = poolMap 128 (bufA k + 246465792) box → box ≤ 120 → ((W.ρ t i (ans 1383 0) + 15) / 16 * 8 + box ≤ 240) → ∃ z < 240, ∃ q < 128, o = 246465792 + 2048 * (240 * (W.ρ t i 11140 % 88) + z) + (128 * W.ρ t i 123809 + q) := fun {box} hm' hbox hsum => by
          obtain ⟨_, _, ra, rb, mb', q1, q2⟩ := line1518
          obtain ⟨x0, y0, e0, e1, rfl⟩ := coord ((congrArg line hpc).trans q1)
          obtain ⟨ty, q3, q4⟩ := (Option.any_eq_true _ _).1 q2
          have e2 := rd_ok N0.win N0.lt32 N0.on.2 (a := .reg rb) (show rd (bankAt (W.st t i).pc) _ = some ty by rw [show (W.st t i).pc = 1518 from hpc]; exact q3)
          rw [show (W.st t i).val (env k d t) (.reg rb) = some y0 from e1, ← strip_eval, sameT_eq q4] at e2
          have e2 := Option.some.inj e2
          have hx0 : x0 = 128 * W.ρ t i 123809 := by
            obtain ⟨w1, w2, w3⟩ := col1518
            obtain ⟨tx, w4, w5⟩ := (Option.any_eq_true _ _).1 w3
            obtain rfl : ra = w1 := by have := q1.symm.trans w2.choose_spec.choose_spec.choose_spec.choose_spec; cases this; rfl
            have e3 := rd_ok N0.win N0.lt32 N0.on.2 (a := .reg ra) (show rd (bankAt (W.st t i).pc) _ = some tx by rw [show (W.st t i).pc = 1518 from hpc]; exact w4)
            rw [show (W.st t i).val (env k d t) (.reg ra) = some x0 from e0, ← strip_eval, sameT_eq w5] at e3
            have e3 := Option.some.inj e3
            simp only [Term.eval, op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)] at e3
            omega
          have hr1 : W.ρ t i 11164 = W.ρ t i (ans 1383 0) := rfl
          have hy : ∃ z0, y0 = 240 * (W.ρ t i 11140 % 88) + z0 ∧ z0 ≤ (W.ρ t i (ans 1383 0) + 15) / 16 * 8 := by
            simp only [firstT, Term.eval, hrest, hr1, op_mad, op_sel, op_and, op_add, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), half_rows _ (show W.ρ t i (ans 1383 0) < 241 by omega)] at e2
            split at e2
            · exact ⟨0, by omega, Nat.zero_le _⟩
            · exact ⟨_, by omega, le_rfl⟩
          obtain ⟨z0, hz0, hz1⟩ := hy
          subst hm'
          obtain ⟨x, y, b', f1, f2, f3, f4, f5, f6, f7, f8⟩ := tile_two h3 (a0 := ⟨2048, 1, 128, 1⟩) (a1 := ⟨21120, 2048, box, 1⟩) rfl rfl rfl p h5 _ h6
          have f6 := f6 rfl
          rw [toInt_low (show y0 < 2 ^ 31 by omega)] at f3 f4
          rw [toInt_low (show x0 < 2 ^ 31 by omega)] at f5 f6
          have f8 : bufA k + o = bufA k + 246465792 + (x * 1 + y * 2048) + b' := f8
          have f1 : x < 2048 := f1
          have f7 : b' < 1 := f7
          have f4 : (y : Int) < y0 + (box : Int) := f4
          have f6 : (x : Int) < x0 + 128 := f6
          exact ⟨y - 240 * (W.ρ t i 11140 % 88), by omega, x - 128 * W.ρ t i 123809, by omega, by omega⟩
        rcases hmap with ⟨g1, g2⟩ | ⟨g1, -⟩ | ⟨_, _, g1, g2⟩ | ⟨g1, -⟩ | ⟨y, g1, g2, g3, -⟩ | ⟨q, g1, g2, g3⟩ | ⟨q, g1, g2, g3⟩
        · exact (hpool (by rw [g2]; rfl) (by rw [g2]; exact pool_extent _ _ _ |>.le)).elim
        · exfalso; rcases x3 with x3 | ⟨q, q1, -, x3⟩
          · split at x3 <;> omega
          · omega
        · have hv2 : W.ρ t i 11132 = 2 ∧ W.ρ t i 122272 = 2621440 := by
            rcases x3 with x3 | ⟨q, q1, -, x3⟩
            · split at x3 <;> rename_i h11
              · omega
              · exact ⟨x1.resolve_left h11, x3⟩
            · omega
          exact .inl ⟨hv2.1, hpc, rows (mid_full (tmap_placed W.set hm) (by omega)) le_rfl (by omega)⟩
        · exfalso; rcases x3 with x3 | ⟨q, q1, -, x3⟩
          · split at x3 <;> omega
          · omega
        · exact (hHost y g1 g2 g3).elim
        · exact (hpool (by rw [g3]; rfl) (by rw [g3]; exact (pool_extent _ _ _).le)).elim
        · have hk1 : W.ρ t i 11132 = 2 ∧ (W.ρ t i (ans 1383 0) + 15) / 16 = q + 1 := by
            rcases x3 with x3 | ⟨q', q1, q2, x3⟩
            · split at x3 <;> omega
            · rcases x1 with e | e <;> rw [e] at x3 <;> omega
          exact .inl ⟨hk1.1, hpc, rows g3 (by omega) (by omega)⟩
      · -- their scales
        have hpc : W.pc t i = 1522 := hL.2.resolve_left (by simp)
        obtain ⟨x1, x2, -⟩ := loader_map TN hi hp (by omega)
        have hb32 := loader_block TN hi hp (by omega)
        have hrest := rest_eval (v := 11140) (ρ := W.ρ t i) hb32
        have hm8 := Nat.mod_lt (W.ρ t i 11140) (show 0 < 88 by decide)
        have hstep := step_low hi hp (by omega)
        rcases hmap with ⟨g1, -⟩ | ⟨g1, g2⟩ | ⟨_, _, g1, -⟩ | ⟨g1, g2⟩ | ⟨y, g1, g2, g3, -⟩ | ⟨q, g1, g2, -⟩ | ⟨q, g1, g2, -⟩
        · exfalso; split at x2 <;> omega
        · exact (hpool2 (by rw [g2]; rfl) (by rw [g2]; exact (scale_extent (by decide) (by decide)).le)).elim
        · exfalso; split at x2 <;> omega
        · have hk1 : W.ρ t i 11132 = 2 := by
            rcases x1 with h | h
            · rw [ite_eq_left h] at x2; omega
            · exact h
          refine .inr (.inl ⟨hk1, hpc, ?_⟩)
          obtain ⟨_, _, ra, rb, mb', q1, q2⟩ := line1522
          obtain ⟨x0, y0, e0, e1, rfl⟩ := coord ((congrArg line hpc).trans q1)
          obtain ⟨ty, q3, q4⟩ := (Option.any_eq_true _ _).1 q2
          have e2 := rd_ok N0.win N0.lt32 N0.on.2 (a := .reg ra) (show rd (bankAt (W.st t i).pc) _ = some ty by rw [show (W.st t i).pc = 1522 from hpc]; exact q3)
          rw [show (W.st t i).val (env k d t) (.reg ra) = some x0 from e0, ← strip_eval, sameT_eq q4] at e2
          have e2 := Option.some.inj e2
          simp only [Term.eval, hrest, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)] at e2
          have hy0 : y0 = W.ρ t i 123809 := by
            obtain ⟨w1, w2, w3⟩ := col1522
            obtain ⟨tx, w4, w5⟩ := (Option.any_eq_true _ _).1 w3
            obtain rfl : rb = w1 := by have := q1.symm.trans w2.choose_spec.choose_spec.choose_spec.choose_spec; cases this; rfl
            have e3 := rd_ok N0.win N0.lt32 N0.on.2 (a := .reg rb) (show rd (bankAt (W.st t i).pc) _ = some tx by rw [show (W.st t i).pc = 1522 from hpc]; exact w4)
            rw [show (W.st t i).val (env k d t) (.reg rb) = some y0 from e1, ← strip_eval, sameT_eq w5] at e3
            exact Option.some.inj e3
          have g2 : m = scaleMap (bufA k + 289719552) 168960 16 256 := g2
          subst g2
          obtain ⟨x, y, b', f1, f2, f3, f4, f5, f6, f7, f8⟩ := tile_two h3 (a0 := ⟨168960, 4, 256, 1⟩) (a1 := ⟨16, 4 * 168960, 1, 1⟩) rfl rfl rfl p h5 _ h6
          have f6 := f6 rfl
          rw [toInt_low (show x0 < 2 ^ 31 by omega)] at f5 f6
          rw [toInt_low (show y0 < 2 ^ 31 by omega)] at f3 f4
          have f8 : bufA k + o = bufA k + 289719552 + (x * 4 + y * (4 * 168960)) + b' := f8
          have f2 : y < 16 := f2
          have f7 : b' < 4 := f7
          have f6 : (x : Int) < x0 + 256 := f6
          have f4 : (y : Int) < y0 + 1 := f4
          exact ⟨x - 256 * (W.ρ t i 11140 % 88), by omega, b', f7, by omega⟩
        · exact (hHost y g1 g2 g3).elim
        · exfalso; split at x2 <;> omega
        · exfalso; split at x2 <;> omega
      · exfalso
        cases hkv
        simp only [matL, List.mem_cons, List.not_mem_nil, or_false] at hnum
        rcases hmap with ⟨g1, -⟩ | ⟨g1, -⟩ | ⟨_, _, g1, -⟩ | ⟨g1, -⟩ | ⟨y, g1, g2, g3, -⟩ | ⟨q, -, g1, -⟩ | ⟨q, -, g1, -⟩ <;> first | omega | exact hHost y g1 g2 g3
      · exfalso
        cases hkv
        simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hnum
        rcases hmap with ⟨g1, -⟩ | ⟨g1, -⟩ | ⟨_, _, g1, -⟩ | ⟨g1, -⟩ | ⟨y, g1, g2, g3, -⟩ | ⟨q, -, g1, -⟩ | ⟨q, -, g1, -⟩ <;> first | omega | exact hHost y g1 g2 g3
  · left
    simp only [reduceCtorEq, Win.sp.injEq, ite_false, Bool.and_eq_true, Option.isNone_none, true_and] at hF hM H
    have hw2 : b0.op.writes = true := by
      rcases H with ⟨-, hs, hby⟩ | ⟨ps, h3, ⟨h4, h5⟩ | ⟨h4, -⟩⟩ | ⟨m, _, _, h3, h4, -⟩
      · exfalso
        cases sz with
        | bytes n => exact hs n rfl
        | im2col _ => cases hF
        | tile bs =>
          rcases bs with _ | ⟨c, _ | _⟩ <;> try cases hF
          obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 hF
          have f3 := rd_ok N0.win N0.lt32 N0.on.2 f1
          rw [k1, ← strip_eval, sameT_eq f2] at f3
          rw [Option.some.inj f3] at hby
          exact noglobal W.set (A := 4398048870400) (.inl (by decide)) (by decide) hby
      · exfalso; obtain ⟨p, -, g, -, h8⟩ := h5 _ hlb; exact shared_heap W.set h8
      · rcases h4 with ⟨c, _, _, _, h4, -⟩ | h4 <;> rw [h4] <;> rfl
      · exfalso
        have ho := List.all_eq_true.1 outs_ok' _ (List.mem_range.2 N0.lt)
        change outOk (W.pc t i) = true at ho
        unfold outOk at ho
        rw [hln] at ho
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ho
        rw [ho.1.2] at hvm; cases hvm; cases h3
    refine ⟨hw2, ?_⟩
    cases sz with
    | im2col _ => cases hF
    | bytes n =>
      exfalso
      obtain ⟨p0, h3, h4⟩ := List.any_eq_true.1 hL
      rw [Nat.beq_eq] at h4
      obtain ⟨s0, q0, X0, y1, y2, y3⟩ := row_to _ (show W.pc t i ∈ [537, 804, 823] by rw [show W.pc t i = p0 from h4]; exact h3)
      obtain ⟨g, f5, f6, f7, f8⟩ := row_val GO hi hp hln y1 y2 y3 (by decide)
      rw [ite_eq_right (by simp), k1] at f5
      obtain rfl := Option.some.inj f5
      have hin : ∃ ps, (env k d t).copies (W.st t i) (.sp .global) (.sp .shared) (bufA k + g) vs M (.bytes n) = some ps ∧ ∃ p ∈ ps, k.allocLoc 1 p.2 = some (.heap a x) := by
        rcases H with ⟨h4, -, -⟩ | ⟨ps, h3, ⟨h4, -⟩ | ⟨-, h5⟩⟩ | ⟨m, _, _, h3, h4, -⟩
        · obtain ⟨_, _, h4⟩ := h4; rw [h4] at hw2; cases hw2
        · obtain ⟨_, _, h4⟩ := h4; rw [h4] at hw2; cases hw2
        · obtain ⟨p, h6, h7⟩ := h5 _ hlb; exact ⟨ps, h3, p, h6, (locGl W.set).1 h7⟩
        · exfalso
          have ho := List.all_eq_true.1 outs_ok' _ (List.mem_range.2 N0.lt)
          change outOk (W.pc t i) = true at ho
          unfold outOk at ho
          rw [hln] at ho
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ho
          rw [ho.1.2] at hvm; cases hvm; cases h3
      obtain ⟨ps, h3, p, h5, h7⟩ := hin
      unfold Env.copies at h3
      obtain ⟨kv, hkv, h3⟩ := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      cases h3
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h5
      rw [List.mem_range] at hj
      rw [hkv] at f6
      obtain rfl : kv = 2048 := Option.some.inj f6
      have hj : j < 2048 := hj
      have := at_ h7
      unfold Midway at hR; omega
    | tile bs =>
      have hcp : W.pc t i ∈ Epi.rowCp := by
        have h3 := List.all_eq_true.1 cp_tiles _ (List.mem_range.2 N0.lt)
        rw [show line (W.st t i).pc = _ from hln] at h3
        obtain ⟨p0, h4, h5⟩ := List.any_eq_true.1 h3
        rw [Nat.beq_eq] at h5; rw [show W.pc t i = p0 from h5]; exact h4
      refine ⟨hcp, ?_⟩
      obtain ⟨r, hx⟩ := cp_use _ hcp
      obtain ⟨ls, ld, v, h3, h4⟩ := Epi.cp_places TN hr hp hv hx rfl
      rw [h3] at hun
      rw [List.mem_singleton.1 hun] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · cases hw2
      · obtain ⟨y', z, g1, g2, g3, g4⟩ := (h4 _).1 hlb
        exact ⟨y', z, g1, g2, g3, by have := at_ g4; omega⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.mid_copy
