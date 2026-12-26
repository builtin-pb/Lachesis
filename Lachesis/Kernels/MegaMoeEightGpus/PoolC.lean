import Kernels.MegaMoeEightGpus.UseE
import Kernels.MegaMoeEightGpus.EpiD
import Kernels.MegaMoeEightGpus.PoolP
import Kernels.MegaMoeEightGpus.SlicesE
import Kernels.MegaMoeEightGpus.StageF
import Kernels.MegaMoeEightGpus.OwnRow

/-! # Which copies touch the ring of rows -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## The weights' maps -/

/-- The maps that the weights' loader names by its task's kind are of a tensor beside the buffer. -/
theorem weight_maps (b : Nat) (a : Arr → Nat) (n : Nat) {x : Nat} (hx : x ∈ [1835008, 3145728, 4194304, 5505024, 2097152, 3407872, 4456448, 5767168]) : ∃ m, ∃ y : Arr, (2 ^ 42 + x, m) ∈ placed b a ∧ y ≠ .output ∧ m.base = a y ∧ m.extent ≤ y.size n := by
  have go : ∀ {i : Nat} {m : Tmap}, (eighteen b a)[i]? = some m → (2 ^ 42 + 2 ^ 18 * (i + 5), m) ∈ placed b a := fun {i m} h => by
    refine List.mem_append_left _ (List.mem_map.2 ⟨(m, 4 + i), ?_, ?_⟩)
    · rw [List.mk_mem_zipIdx_iff_le_and_getElem?_sub, Nat.add_sub_cancel_left]; exact ⟨Nat.le_add_right .., h⟩
    · show (place (4 + i), m) = _
      unfold place paramGeneric
      rw [show 4 + i + 1 = i + 5 by omega]
  have se : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (sharedMap b n m).extent = n * m := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (sharedMap 0 _ _).extent = _; decide +kernel)
  have ee : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (expertMap b n m).extent = 48 * n * m / 2 := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (expertMap 0 _ _).extent = _; decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, .first, go (i := 2) rfl, by decide, rfl, (ee _ _ _ (.inl ⟨rfl, rfl⟩)).le⟩
  · exact ⟨_, .second, go (i := 7) rfl, by decide, rfl, (ee _ _ _ (.inr ⟨rfl, rfl⟩)).le⟩
  · exact ⟨_, .sharedFirst, go (i := 11) rfl, by decide, rfl, (se _ _ _ (.inl ⟨rfl, rfl⟩)).le⟩
  · exact ⟨_, .sharedSecond, go (i := 16) rfl, by decide, rfl, (se _ _ _ (.inr ⟨rfl, rfl⟩)).le⟩
  · exact ⟨_, .firstScale, go (i := 3) rfl, by decide, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 48 * 6144 * 7168 / 32; decide⟩
  · exact ⟨_, .secondScale, go (i := 8) rfl, by decide, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 48 * 7168 * 3072 / 32; decide⟩
  · exact ⟨_, .sharedFirstScale, go (i := 12) rfl, by decide, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 6144 * 7168 / 32; decide⟩
  · exact ⟨_, .sharedSecondScale, go (i := 17) rfl, by decide, rfl, by rw [scale_extent (by decide) (by decide)]; change _ ≤ 7168 * 3072 / 32; decide⟩

/-- A copy through a map out of global memory is one of the tokens' loader's two, or one of the weights' loader's, by its two maps, or in the lines that are never come to. -/
def ringTakeOk (p : Nat) (src : Src Nat) : Bool := Nat.beq p 1413 || Nat.beq p 1417 || within restL p || Nat.ble 1672 p && Nat.blt p 1952 && (rd (bankAt p) src).any fun t => (mapT t).any fun v => Nat.beq v 124064 || Nat.beq v 124832
theorem ringTakes_ok : ((List.range len).all fun p => match line p with | (_, .cpBulk .cluster (.sp .global) _ src (.tile _) _ _ _) => ringTakeOk p src | _ => true) = true := by decide +kernel
theorem weight_warp : ((List.range' 1643 309).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq w 5) = true := by decide +kernel
theorem weight_vals : ∀ y ∈ sorts, [0, 1835008, 3145728, 4194304, 5505024].getD y 0 ∈ [1835008, 3145728, 4194304, 5505024, 2097152, 3407872, 4456448, 5767168] ∧ [0, 2097152, 3407872, 4456448, 5767168].getD y 0 ∈ [1835008, 3145728, 4194304, 5505024, 2097152, 3407872, 4456448, 5767168] := by decide

theorem read_kinds : ((List.range len).all fun p => match line p with | (_, .cpBulk .cluster (.sp .global) _ src (.bytes n) _ _ _) => Nat.beq p 5892 || Nat.beq p 6047 || Nat.beq p 680 && decide (src = .disp 517 64 0) && (rd (bankAt 680) n).any fun t => sameT t (.lit 7168) | _ => true) = true := by decide +kernel

namespace World
/-- **What reads the ring is one of the tokens' loader's two copies.** -/
theorem copy_take (F : Tails W) (TN : ToldAll W) {e : W.E} {o : Nat} (me : W.Mine e) (hm : W.H.IsMemOp e) (hl : W.H.In e (buf k o)) (hR : Pooled o) (hu : ∃ i0 b, W.H.ev e = .unit i0 b) (hw : ¬W.H.Writes e) :
    ∃ (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp), W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 (.issue c) ∧ W.Past t i ∧ i < (W.runs t).length ∧ Dev W e t i b ∧ W.H.address e = some (C.buffer k.r k.r) ∧ (W.pc t i = 1413 ∨ W.pc t i = 1417) := by
  obtain ⟨_, _, hu⟩ := hu
  rcases W.reaches me hm hl with ⟨_, _, _, _, _, _, ev, _⟩ | ⟨t, i, i0, b, c, dst, src, sz, mb, ev, ev0, -, lt, hp, ln, shape, src_, all, fp⟩ | ⟨t', i', i0, b, c, q, un, rc, dst, src, sz, ev, ev0, -, -, -, -, -, -, shape, -, -⟩
  · rw [hu] at ev; cases ev
  swap
  · refine absurd ?_ hw
    obtain ⟨f, op⟩ := b
    simp only at shape; subst shape
    simp [Exec.Writes, Exec.acc?, ev, Op.writes]
  have hin := hl
  unfold Exec.In at hin
  rw [fp] at hin
  obtain ⟨l, h1, h2⟩ := List.mem_map.1 hin
  obtain ⟨a, o', rfl⟩ := all l h1
  rw [k.byte_heap] at h2
  have D : Dev W e t i b := ⟨⟨i0, ev, c, ev0, copy_issue ev ev0 ln⟩, .inl shape, all⟩
  suffices H : (∃ bs, sz = .tile bs) ∧ (W.pc t i = 1413 ∨ W.pc t i = 1417) by
    obtain ⟨⟨bs, rfl⟩, H⟩ := H
    have hl' : (none, .heap k.r o) ∈ b.fp.map k.byte := hin
    exact ⟨t, i, i0, b, c, ev, ev0, hp, lt, D, D.address (load_side W src_ hl') fun h => (by rw [h] at hl'; cases hl'), H⟩
  obtain ⟨vd, vs, ps, hvd, hvs, hps, hf⟩ := src_
  obtain ⟨p, hpp, n, hn, h3⟩ := hf _ h1
  have ha := Addr.of (locate_heap h3).2
  obtain ⟨h4, rfl⟩ : k.g.memory a = k.r ∧ o' = o := by
    have h5 := (Prod.mk.inj h2).2
    injection h5 with h4 h5; exact ⟨h4, h5⟩
  rw [h4] at ha
  have hs' : At.scale = 289312512 := rfl
  have hsz : At.size = 3699186432 := rfl
  have ht' : At.token = 165449472 := rfl
  unfold Pooled at hR
  have N := W.nx (List.getElem?_eq_getElem lt)
  cases sz with
  | im2col cs os =>
    have ok := List.all_eq_true.1 loads_ok _ (List.mem_range.2 N.lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, ln, Bool.and_eq_true] at ok
    cases ok.2
  | bytes x =>
    exfalso
    have ok := List.all_eq_true.1 read_kinds _ (List.mem_range.2 N.lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, ln] at ok
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_dec, decide_eq_true_eq, or_assoc] at ok
    by_cases h5 : W.pc t i = 5892 ∨ W.pc t i = 6047
    · obtain ⟨⟨x', hx', hv⟩, q, hq, h', hh, h6⟩ := F lt hp h5 ln
      cases hx'
      obtain ⟨j, hj, rfl⟩ := copies_bytes hps hv p hpp
      cases hn
      rw [hvs] at h6
      have hr := W.set.host.rows
      have h7 := tail_num hq (by omega : k.rows ≤ 17280) hh hj
      obtain ⟨-, rfl⟩ := ha.same W.set W.set.gpu (z := 1965103872 + 247726080 * q + 7168 * h' + j) (by rw [Option.some.inj h6]; omega) h7.2
      omega
    · obtain ⟨⟨h680, h7⟩, h8⟩ := (or_assoc.2 ok).resolve_left h5
      subst h7
      obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h8
      have e1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 680 from h680]; exact g1)
      rw [sameT_eq g2] at e1
      obtain ⟨q, hq, z, g3, g4, g5⟩ := from_at TN lt hp h680
      rw [hvs] at g3
      obtain ⟨j, hj, rfl⟩ := copies_bytes hps e1 p hpp
      cases hn
      have hj : j < 7168 := hj
      obtain ⟨-, rfl⟩ := ha.same W.set hq (z := z + j) (by rw [Option.some.inj g3, Nat.add_assoc]) (by omega)
      omega
  | tile bs =>
    have ok := List.all_eq_true.1 ringTakes_ok _ (List.mem_range.2 N.lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, ln] at ok
    simp only [ringTakeOk, rest_no lt hp, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_dec, ble_dec, blt_dec, decide_eq_true_eq] at ok
    rcases ok with ok | ⟨h6, h7⟩
    · exact ⟨⟨_, rfl⟩, ok⟩
    exfalso
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h7
    obtain ⟨v, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
    have e1 := rd_ok N.win N.lt32 N.on.2 g1
    rw [hvs] at e1
    have hw5 : wp t = 5 := by simpa using role_in weight_warp lt hp (by rw [List.mem_range'_1]; omega) (by omega)
    obtain ⟨-, -, -, hk, -, f1, f2⟩ := lb_task hw5 lt.le hp (by omega)
    obtain ⟨m1, m2⟩ := weight_vals _ hk
    rw [← f1 (by omega)] at m1
    rw [← f2 (by omega)] at m2
    have hv : W.ρ t i v ∈ [1835008, 3145728, 4194304, 5505024, 2097152, 3407872, 4456448, 5767168] := by
      simp only [Bool.or_eq_true, beq_dec, decide_eq_true_eq] at g4
      rcases g4 with rfl | rfl <;> [exact m1; exact m2]
    obtain ⟨m, y, y1, y2, y3, y4⟩ := weight_maps (C.buffer k.r k.r) (Arr.addr k.g) k.rows hv
    have hv24 : W.ρ t i v < 2 ^ 24 := (by decide : ∀ x ∈ [1835008, 3145728, 4194304, 5505024, 2097152, 3407872, 4456448, 5767168], x < 2 ^ 24) _ hv
    rw [Option.some.inj e1, (mapT_ok g3 (W.ρ t i)).2 hv24, W.set.tmap t y1] at hps
    obtain ⟨m', hm', h8⟩ := copies_tile hps
    cases hm'
    obtain ⟨h9, h10⟩ := h8 p hpp n hn
    obtain ⟨A, hA, h11, h12⟩ := tensor_alloc W.set y
    have h13 := (ha.alloc W.set hA (by omega) (by omega)).1
    rw [tensor_mem W.set y] at h13
    exact tensor_ne W.set.gpu h13.symm

/-- **What copies into the ring is a turn's copy**, line 757. -/
theorem copy_put {e : W.E} {t : Thread k} {i o : Nat} (L : Copies W e k.r o t i) (hw : W.H.Writes e) (hR : Pooled o) : W.pc t i = 757 := by
  obtain ⟨dw, sw, dst, src, sz, mb, hl, vd, vs, hvd, hvs, h⟩ := L.at_
  rcases h with ⟨-, h, -⟩ | ⟨M, ps, hc, hM, h⟩
  · exact absurd hw h
  rcases h with ⟨-, hd, h⟩ | ⟨h, -⟩
  swap
  · exact absurd hw h
  have N := W.nx (List.getElem?_eq_getElem L.lt)
  have ok := List.all_eq_true.1 copies_ok _ (List.mem_range.2 N.lt)
  rw [show (W.st t i).pc = W.pc t i from rfl, hl] at ok
  simp only [hd, Bool.not_true, Bool.false_or, copyOk, Bool.and_eq_true, Option.isNone_iff_eq_none, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl, hlt⟩, ok⟩ := ok
  simp only [ne_eq, not_true, or_false] at h
  obtain ⟨p, hp, ha⟩ := h
  cases sz with
  | im2col cs os => cases ok
  | bytes n =>
    simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at ok
    exact ok.1.1
  | tile bs =>
    exfalso
    simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
    have hs : sw ≠ .sp .global := by rintro rfl; cases h3
    obtain ⟨t1, h5, h6⟩ := (Option.any_eq_true _ _).1 h4
    obtain ⟨v, h7, h8⟩ := (Option.any_eq_true _ _).1 h6
    obtain rfl := Nat.eq_of_beq_eq_true h8
    have e1 := rd_ok N.win N.lt32 N.on.2 h5
    rw [hvd] at e1
    rw [ite_eq_right hs] at hM
    obtain ⟨h9, h10⟩ := mapT_ok h7 (W.ρ t i)
    have hv := (base_at L.lt.le L.past ⟨h1, h2⟩).2.2
    have h11 := h10 (by rcases hv with h | h <;> rw [h] <;> decide)
    rw [← Option.some.inj e1] at h9 h11
    obtain rfl | ⟨-, l, hl'⟩ := hM
    swap
    · exact absurd hl' (noglobal W.set h9 (by decide))
    simp only [Env.copies] at hc
    obtain ⟨cs, -, hc⟩ := bind_iff.1 hc
    obtain ⟨M, hM, hc⟩ := bind_iff.1 hc
    obtain ⟨_, -, hc⟩ := bind_iff.1 hc
    rw [ite_eq_right hs] at hc
    obtain ⟨_, -, hc⟩ := bind_iff.1 hc
    obtain ⟨qs, hq, hc⟩ := bind_iff.1 hc
    cases hc
    obtain ⟨⟨g, a⟩, h12, h13⟩ := List.mem_filterMap.1 hp
    obtain ⟨g', rfl, rfl⟩ := Option.map_eq_some_iff.1 h13
    obtain ⟨h14, h15⟩ := rows_ext hq _ h12 g' rfl
    obtain ⟨off, w, hM', h17⟩ : ∃ off w, M = lineMap (C.buffer k.r k.r + off) 3072 w 64 32 ∧ (off = 325393152 ∧ w = 17280 ∨ off = 1493244672 ∧ w = 122880) := by
      rw [h11] at hM
      rcases hv with hv | hv <;> rw [hv] at hM
      · exact ⟨_, _, Option.some.inj (hM.symm.trans (W.set.tmap t (List.mem_of_getElem? (i := 13) rfl))), .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, Option.some.inj (hM.symm.trans (W.set.tmap t (List.mem_of_getElem? (i := 4) rfl))), .inr ⟨rfl, rfl⟩⟩
    subst hM'
    rw [line_extent (by decide) (by omega)] at h15
    simp only [lineMap] at h14 h15
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (show C.buffer k.r k.r ≤ g' by omega)
    have hsz : At.size = 3699186432 := rfl
    obtain ⟨-, rfl⟩ := ha.same W.set W.set.gpu rfl (by omega)
    unfold Pooled at hR; omega

/-- No bulk copy touches the words below the lists. -/
theorem no_copy (F : Tails W) (TN : ToldAll W) {e : W.E} {o : Nat} (me : W.Mine e) (hm : W.H.IsMemOp e) (ho : 37632 ≤ o ∧ o < 21140224) (hl : W.H.In e (buf k o)) : ¬∃ t i, Copies W e k.r o t i := by
  rintro ⟨t, i, L⟩
  obtain ⟨i0, a, x, h, -⟩ := L.ev
  have h1 : At.token = 165449472 := rfl
  rcases touches F TN me hm hl with ⟨_, _, _, _, L', -⟩ | ⟨_, _, _, _, L', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h2 | h2 | h2 | ⟨x, -, h2⟩⟩ | ⟨_, _, _, _, _, h2⟩
  · have := L'.ev; rw [h] at this; cases this
  · have := L'.ev; rw [h] at this; cases this
  · omega
  · omega
  · omega
  · exact tensor_ne W.set.gpu h2.symm
  · omega
end World
end Lachesis.MegaMoeEightGpus
