import Kernels.MegaMoe.PoolO
import Kernels.MegaMoe.PoolK
import Kernels.MegaMoe.Places7

/-! # Which copies touch the pool, and where a tile lies in it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- **A byte of a tile of two coordinates** lies in the tile's box. -/
theorem tile_two {m : Tmap} {c0 c1 : Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes [c0, c1] sh = some ps) {a0 a1 : Axis} (ha : m.axes = [a0, a1]) (h1 : a1.step = 1) (hp : m.pack = 1) : ∀ p ∈ ps, ∀ g, p.1 = some g →
    ∃ x y b : Nat, x < a0.size ∧ y < a1.size ∧ c1 ≤ y ∧ (y : Int) < c1 + a1.box ∧ c0 ≤ x ∧ (a0.step = 1 → (x : Int) < c0 + a0.box) ∧ b < a0.stride ∧ g = m.base + (x * a0.stride + y * a1.stride) + b := by
  unfold Tmap.bytes at h
  simp only [ha, List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro p hpm g hg
  obtain ⟨⟨q, i⟩, h2, h3⟩ := List.mem_flatMap.1 hpm
  obtain ⟨b, h4, rfl⟩ := List.mem_map.1 h3
  rw [List.mem_range] at h4
  have h5 := List.fst_mem_of_mem_zipIdx h2
  simp only [List.foldr_cons, List.foldr_nil, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h5
  obtain ⟨q1, ⟨_, rfl, j1, h6, rfl⟩, j0, h7, rfl⟩ := h5
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨g0, h8, rfl⟩ := hg
  simp only [hp, List.modifyHead_cons, Nat.cast_one, Int.ediv_one, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons, List.sum_nil, Nat.add_zero] at h8
  split at h8
  swap
  · cases h8
  rename_i hall
  cases h8
  rw [h1] at hall h6
  refine ⟨(c0 + (j0 * a0.step : Nat)).toNat, (c1 + (j1 * 1 : Nat)).toNat, b, by omega, by omega, by omega, by omega, ?_, fun h0 => ?_, h4, by rw [h1]⟩
  · have := Int.natCast_nonneg (j0 * a0.step); omega
  · rw [h0] at h7 hall ⊢; omega

/-- The bytes of a matrix, or of its scales. -/
def extOf : Arr → Nat | .first => 16 * 4096 * 2048 | .second => 16 * 2048 * 2048 | .firstScale => 4 * 4096 * 256 | .secondScale => 4 * 2048 * 256 | _ => 0
/-- **The maps by their places**: of the pool, of its scales, of the numbers between the products, of their scales, of a matrix or its scales. -/
theorem map_by {H : Bool} {a : Arr → Nat} {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed H a) :
    ((n = 2 ^ 42 + 1310720 ∨ n = 2 ^ 42 + 3670016) ∧ m = poolMap 128 (a .buffer + 192314112) 120) ∨ ((n = 2 ^ 42 + 1572864 ∨ n = 2 ^ 42 + 3932160) ∧ m = scaleMap (a .buffer + 235567872) 168960 16 256) ∨
    (∃ span box, (n = 2 ^ 42 + 2359296 ∨ n = 2 ^ 42 + 4718592 ∨ n = 2 ^ 42 + 2621440 ∨ n = 2 ^ 42 + 4980736) ∧ m = poolMap span (a .buffer + 246465792) box) ∨ ((n = 2 ^ 42 + 2883584 ∨ n = 2 ^ 42 + 5242880) ∧ m = scaleMap (a .buffer + 289719552) 168960 16 256) ∨
    (∃ y ∈ Host, m.base = a y ∧ m.extent = extOf y ∧ (n = 2 ^ 42 + 1835008 ∨ n = 2 ^ 42 + 2097152 ∨ n = 2 ^ 42 + 3145728 ∨ n = 2 ^ 42 + 3407872 ∨ n = 2 ^ 42 + 4194304 ∨ n = 2 ^ 42 + 4456448 ∨ n = 2 ^ 42 + 5505024 ∨ n = 2 ^ 42 + 5767168)) ∨
    (∃ q < 14, n = 2 ^ 42 + 6029312 + 128 * q ∧ m = poolMap 128 (a .buffer + 192314112) (8 * (q + 1))) ∨ ∃ q < 14, n = 2 ^ 42 + 6029312 + 128 * (14 + q) ∧ m = poolMap 128 (a .buffer + 246465792) (8 * (q + 1)) := by
  unfold placed at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    simp only [nine, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    have hpl : place i = 2 ^ 42 + 2 ^ 18 * (i + 1) := rfl
    rw [hpl] at h4
    rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> obtain ⟨rfl, rfl⟩ := h3
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨.first, by simp [Host], rfl, matrix_extent _ (.inl rfl), by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨.firstScale, by simp [Host], rfl, scale_extent (by decide) (by decide), by omega⟩))))
    · exact .inr (.inr (.inl ⟨_, _, by omega, rfl⟩))
    · exact .inr (.inr (.inl ⟨_, _, by omega, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨.second, by simp [Host], rfl, matrix_extent _ (.inr rfl), by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨.secondScale, by simp [Host], rfl, scale_extent (by decide) (by decide), by omega⟩))))
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨.first, by simp [Host], rfl, matrix_extent _ (.inl rfl), by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨.firstScale, by simp [Host], rfl, scale_extent (by decide) (by decide), by omega⟩))))
    · exact .inr (.inr (.inl ⟨_, _, by omega, rfl⟩))
    · exact .inr (.inr (.inl ⟨_, _, by omega, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨.second, by simp [Host], rfl, matrix_extent _ (.inr rfl), by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨.secondScale, by simp [Host], rfl, scale_extent (by decide) (by decide), by omega⟩))))
  · obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    obtain ⟨⟨off, s⟩, h5, h6⟩ := List.mem_flatMap.1 h3
    obtain ⟨q, h7, h8⟩ := List.mem_map.1 h6
    rw [List.mem_range] at h7
    injection h8 with h8 h9
    subst h9
    have hpl : place 22 = 2 ^ 42 + 6029312 := rfl
    rw [hpl] at h4
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨q, h7, by omega, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨q, h7, by omega, rfl⟩)))))

namespace World
/-- **A copy's own record**, for whatever a unit does in the device's memory. -/
theorem unit_copy {e i0 : W.E} {b : Access Loc W.E .unit} {a x : Nat} (he : W.H.ev e = .unit i0 b) (hl : W.H.In e (.heap a x)) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec) (un : List (Access Loc Nat .unit)) (b0 : Access Loc Nat .unit) (y : Ev Loc) (dw sw : Win) (dst src : Src Nat) (sz : Span Nat) (mb : Option (Src Nat)), (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ un ∈ rc.unit ∧ b0 ∈ un ∧
      W.H.ev i0 = .own t (t, i) 0 y ∧ Loc.heap a x ∈ b0.fp ∧ line (W.pc t i) = (none, .cpBulk dw sw dst src sz mb none false) ∧ b.op.writes = b0.op.writes := by
  obtain ⟨t, n, u, j, rc, b0, y, hr, h1, h2, h3, h4, h5, h6, h7, h7', -⟩ := unit_pos he
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
  have Nx := W.nx hr
  have hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) := by
    rcases Nx.next with hv | hf
    · exact hv
    · rw [(Nx.fails rfl hf).1] at h8; simp at h8
  have h8 := List.mem_of_getElem? h8
  have h9 := List.mem_of_getElem? h9
  have hl : Loc.heap a x ∈ b0.fp := by simp only [Exec.In, Exec.fp, he] at hl; rwa [h4] at hl
  have hk := List.all_eq_true.1 dev_ok _ (List.mem_range.2 Nx.lt)
  have none_ : rc.unit = [] → False := fun h => by rw [h] at h8; cases h8
  have hF := List.all_eq_true.1 copyF_ok _ (List.mem_range.2 Nx.lt)
  change copyF (W.pc t n) = true at hF
  suffices ∃ dw sw dst src sz mb cm gg, line (W.pc t n) = (none, .cpBulk dw sw dst src sz mb cm gg) by
    obtain ⟨dw, sw, dst, src, sz, mb, cm, gg, hln⟩ := this
    obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
      unfold copyF at hF
      rw [hln] at hF
      split at hF
      · rename_i heq; cases heq; exact ⟨rfl, rfl⟩
      · rename_i heq; cases heq; exact ⟨rfl, rfl⟩
      · cases hF
      · rename_i h1 h2 h3; exact absurd rfl (h3 _ _ _ _ _ _ _ _ _)
    exact ⟨t, n, rc, un, b0, y, dw, sw, dst, src, sz, mb, hr, hv, past_of h2, h8, h9, h2, hl, hln, h7⟩
  split at hk
  · rename_i hln
    obtain ⟨_, _, _, _, -, -, h10, -⟩ := Nx.rec_ld hln hv
    exact (none_ (by rw [h10])).elim
  · rename_i hln; exact ⟨_, _, _, _, _, _, _, _, hln⟩
  · rename_i hln
    obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
    simp only [Instr.step] at hst
    obtain ⟨_, -, hst⟩ := bind_iff.1 hst
    obtain ⟨_, -, hst⟩ := bind_iff.1 hst
    exact (none_ (by rw [← (Prod.mk.inj (Option.some.inj hst)).1])).elim
  · rename_i g i' _ _ _ hln
    exfalso
    have hln : line (W.pc t n) = (g, i') := hln
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
    by_cases hw : Lie.words (line (W.pc t n)).2 = true
    · exact none_ (words_rec Nx hv (g := (line (W.st t n).pc).1) rfl hw).1
    rw [hln] at hw
    rcases hk with (h | h) | h
    · exact hw h
    · have hL := Lie.lies (shut_nh W.set t) W.set (fun g0 i0 hg => by
        have e1 : i0 = i' := by rw [show line (W.st t n).pc = (g, i') from hln] at hg; exact (Prod.mk.inj hg).2.symm
        rw [e1]; exact ⟨Bool.eq_false_iff.2 hw, h⟩) hv
      exact hL.1 un h8 b0 h9 _ hl _ _ rfl
    · exact unit_plain hr hv (by rw [hln]; exact h.2) h8 h9 hl

theorem _root_.Lachesis.MegaMoe.copy_lines : ((List.range len).all fun p => match line p with
    | (_, .cpBulk .cluster (.sp .global) _ src (.tile _) _ _ _) => (!(mapv p src == some 122272) || Nat.beq p 1518) && (!(mapv p src == some 123040) || Nat.beq p 1522)
    | (_, .cpBulk (.sp .global) _ _ _ (.bytes _) _ _ _) => [537, 804, 823].any (Nat.beq p)
    | _ => true) = true := by decide +kernel
/-- A tile's first row in the pool: the block's, or for the pair's second block the middle of what it has. -/
def _root_.Lachesis.MegaMoe.firstT : Term := .ternary (.madLo 32) (restT 11140) (.lit 240) (.ternary .selp (.binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 11164) (.lit 15)) (.lit 1)) (.lit 2147483640)) (.lit 0) (.binary (.setp .ne 32 false) (.var 0) (.lit 0)))
theorem _root_.Lachesis.MegaMoe.line1518 : ∃ d s a b mb, line 1518 = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg a, .reg b]]) mb none false) ∧ (rd (bankAt 1518) (.reg b)).any (fun t => sameT (strip t) firstT) = true := ⟨_, _, _, _, _, rfl, by decide +kernel⟩
theorem _root_.Lachesis.MegaMoe.line1522 : ∃ d s a b mb, line 1522 = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg a, .reg b]]) mb none false) ∧ (rd (bankAt 1522) (.reg a)).any (fun t => sameT (strip t) (.binary (.shl 32) (restT 11140) (.lit 8))) = true := ⟨_, _, _, _, _, rfl, by decide +kernel⟩
theorem _root_.Lachesis.MegaMoe.half_rows : ∀ r < 241, ((r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 1 &&& 2147483640) % 2 ^ 32 = (r + 15) / 16 * 8 := by decide +kernel
theorem _root_.Lachesis.MegaMoe.toInt_low {x : Nat} (h : x < 2 ^ 31) : toInt 32 x = x := by unfold toInt; rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]

/-- The block of a loader's task. -/
theorem loader_block (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1381 ≤ W.pc t i ∧ W.pc t i < 1545) : W.ρ t i 11140 < 2 ^ 32 := by
  obtain ⟨_, _, _, -, b2⟩ := la_word (p := 1380) (x := 4) (by simp) hi hp h
  obtain ⟨-, -, -, -, -, -, ⟨-, tm, -, h3⟩ | ⟨-, h3⟩⟩ := b2
  · rw [show W.ρ t i 11140 = _ from h3]; exact Nat.mod_lt _ (by decide)
  · rw [show W.ρ t i 11140 = _ from h3]; decide

/-- **Which copy touches the pool or its scales**: a turn's, out of shared memory; or the tokens' loader's in a task of the first kind, which takes rows, or their scales, from its block's 240. -/
theorem pool_copy (TN : Totals W N) {e i0 : W.E} {b : Access Loc W.E .unit} {a x o : Nat} (he : W.H.ev e = .unit i0 b) (hl : W.H.In e (.heap a x)) (ho : k.allocLoc 1 (bufA k + o) = some (.heap a x)) (hR : Pooled o) :
    ∃ (t : Thread k) (i : Nat) (y : Ev Loc), W.H.ev i0 = .own t (t, i) 0 y ∧ i < (W.runs t).length ∧ W.Past t i ∧
      (W.pc t i ∈ [537, 804, 823] ∧ b.op.writes = true ∨ b.op.writes = false ∧ W.ρ t i 11132 = 1 ∧
        (W.pc t i = 1518 ∧ (∃ z < 240, ∃ q < 2048, o = 192314112 + 2048 * (240 * (W.ρ t i 11140 % 88) + z) + q) ∨ W.pc t i = 1522 ∧ ∃ c < 16, ∃ z < 256, ∃ q < 4, o = 235567872 + 4 * (168960 * c + (256 * (W.ρ t i 11140 % 88) + z)) + q)) := by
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
      exfalso
      have hlow : 155611392 ≤ o ∧ o < 192314112 ∨ 300532992 ≤ o := by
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
          omega
      unfold Pooled at hR; omega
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
        have h9 := W.set.arr_loc .buffer (show o < Arr.size k .buffer by change o < 371311872; unfold Pooled at hR; omega)
        rw [show Arr.addr k .buffer + o = bufA k + o from rfl, h7] at h9
        rw [h9] at h8
        have := (Loc.heap.inj (Option.some.inj h8)).1
        simp only [Host, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> cases this
      have hmid : m.base ≥ bufA k + 246465792 → False := fun h => by unfold Pooled at hR; omega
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
        have rows : ∀ {box : Nat}, m = poolMap 128 (bufA k + 192314112) box → box ≤ 120 → ((W.ρ t i (ans 1383 0) + 15) / 16 * 8 + box ≤ 240) → ∃ z < 240, ∃ q < 2048, o = 192314112 + 2048 * (240 * (W.ρ t i 11140 % 88) + z) + q := fun {box} hm' hbox hsum => by
          obtain ⟨_, _, ra, rb, mb', q1, q2⟩ := line1518
          obtain ⟨x0, y0, e0, e1, rfl⟩ := coord ((congrArg line hpc).trans q1)
          obtain ⟨ty, q3, q4⟩ := (Option.any_eq_true _ _).1 q2
          have e2 := rd_ok N0.win N0.lt32 N0.on.2 (a := .reg rb) (show rd (bankAt (W.st t i).pc) _ = some ty by rw [show (W.st t i).pc = 1518 from hpc]; exact q3)
          rw [show (W.st t i).val (env k d t) (.reg rb) = some y0 from e1, ← strip_eval, sameT_eq q4] at e2
          have e2 := Option.some.inj e2
          have hr1 : W.ρ t i 11164 = W.ρ t i (ans 1383 0) := rfl
          have hy : ∃ z0, y0 = 240 * (W.ρ t i 11140 % 88) + z0 ∧ z0 ≤ (W.ρ t i (ans 1383 0) + 15) / 16 * 8 := by
            simp only [firstT, Term.eval, hrest, hr1, op_mad, op_sel, op_and, op_add, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), half_rows _ (show W.ρ t i (ans 1383 0) < 241 by omega)] at e2
            split at e2
            · exact ⟨0, by omega, Nat.zero_le _⟩
            · exact ⟨_, by omega, le_rfl⟩
          obtain ⟨z0, hz0, hz1⟩ := hy
          subst hm'
          obtain ⟨x, y, b', f1, f2, f3, f4, f5, f6, f7, f8⟩ := tile_two h3 (a0 := ⟨2048, 1, 128, 1⟩) (a1 := ⟨21120, 2048, box, 1⟩) rfl rfl rfl p h5 _ h6
          rw [toInt_low (show y0 < 2 ^ 31 by omega)] at f3 f4
          have f8 : bufA k + o = bufA k + 192314112 + (x * 1 + y * 2048) + b' := f8
          have f1 : x < 2048 := f1
          have f7 : b' < 1 := f7
          have f4 : (y : Int) < y0 + (box : Int) := f4
          exact ⟨y - 240 * (W.ρ t i 11140 % 88), by omega, x, f1, by omega⟩
        rcases hmap with ⟨g1, g2⟩ | ⟨g1, -⟩ | ⟨_, _, -, g2⟩ | ⟨-, g2⟩ | ⟨y, g1, g2, g3, -⟩ | ⟨q, g1, g2, g3⟩ | ⟨q, -, -, g2⟩
        · have hk1 : W.ρ t i 11132 = 1 := by
            by_contra hc
            rw [ite_eq_right hc] at x3
            have := x1.resolve_left hc
            rw [this] at x3
            rcases x3 with x3 | ⟨q, q1, -, x3⟩ <;> omega
          exact ⟨hk1, .inl ⟨hpc, rows g2 (by decide) (by omega)⟩⟩
        · exfalso; rcases x3 with x3 | ⟨q, q1, -, x3⟩
          · split at x3 <;> omega
          · omega
        · exact (hmid (by rw [g2]; exact le_rfl)).elim
        · exact (hmid (by rw [g2]; exact (show bufA k + 246465792 ≤ bufA k + 289719552 by omega))).elim
        · exact (hHost y g1 g2 g3).elim
        · have hk1 : W.ρ t i 11132 = 1 ∧ (W.ρ t i (ans 1383 0) + 15) / 16 = q + 1 := by
            rcases x3 with x3 | ⟨q', q1, q2, x3⟩
            · split at x3 <;> omega
            · rcases x1 with e | e <;> rw [e] at x3 <;> omega
          exact ⟨hk1.1, .inl ⟨hpc, rows g3 (by omega) (by omega)⟩⟩
        · exact (hmid (by rw [g2]; exact le_rfl)).elim
      · -- their scales
        have hpc : W.pc t i = 1522 := hL.2.resolve_left (by simp)
        obtain ⟨x1, x2, -⟩ := loader_map TN hi hp (by omega)
        have hb32 := loader_block TN hi hp (by omega)
        have hrest := rest_eval (v := 11140) (ρ := W.ρ t i) hb32
        have hm8 := Nat.mod_lt (W.ρ t i 11140) (show 0 < 88 by decide)
        rcases hmap with ⟨g1, -⟩ | ⟨g1, g2⟩ | ⟨_, _, -, g2⟩ | ⟨-, g2⟩ | ⟨y, g1, g2, g3, -⟩ | ⟨q, g1, g2, -⟩ | ⟨q, -, -, g2⟩
        · exfalso; split at x2 <;> omega
        · have hk1 : W.ρ t i 11132 = 1 := by
            by_contra hc
            rw [ite_eq_right hc] at x2; omega
          refine ⟨hk1, .inr ⟨hpc, ?_⟩⟩
          obtain ⟨_, _, ra, rb, mb', q1, q2⟩ := line1522
          obtain ⟨x0, y0, e0, e1, rfl⟩ := coord ((congrArg line hpc).trans q1)
          obtain ⟨ty, q3, q4⟩ := (Option.any_eq_true _ _).1 q2
          have e2 := rd_ok N0.win N0.lt32 N0.on.2 (a := .reg ra) (show rd (bankAt (W.st t i).pc) _ = some ty by rw [show (W.st t i).pc = 1522 from hpc]; exact q3)
          rw [show (W.st t i).val (env k d t) (.reg ra) = some x0 from e0, ← strip_eval, sameT_eq q4] at e2
          have e2 := Option.some.inj e2
          simp only [Term.eval, hrest, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)] at e2
          have g2 : m = scaleMap (bufA k + 235567872) 168960 16 256 := g2
          subst g2
          obtain ⟨x, y, b', f1, f2, f3, f4, f5, f6, f7, f8⟩ := tile_two h3 (a0 := ⟨168960, 4, 256, 1⟩) (a1 := ⟨16, 4 * 168960, 1, 1⟩) rfl rfl rfl p h5 _ h6
          have f6 := f6 rfl
          rw [toInt_low (show x0 < 2 ^ 31 by omega)] at f5 f6
          have f8 : bufA k + o = bufA k + 235567872 + (x * 4 + y * (4 * 168960)) + b' := f8
          have f2 : y < 16 := f2
          have f7 : b' < 4 := f7
          have f6 : (x : Int) < x0 + 256 := f6
          exact ⟨y, f2, x - 256 * (W.ρ t i 11140 % 88), by omega, b', f7, by omega⟩
        · exact (hmid (by rw [g2]; exact le_rfl)).elim
        · exact (hmid (by rw [g2]; exact (show bufA k + 246465792 ≤ bufA k + 289719552 by omega))).elim
        · exact (hHost y g1 g2 g3).elim
        · exfalso; split at x2 <;> omega
        · exact (hmid (by rw [g2]; exact le_rfl)).elim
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
    refine ⟨?_, hw2⟩
    cases sz with
    | im2col _ => cases hF
    | bytes n =>
      obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hL
      rw [Nat.beq_eq] at h2; rw [show W.pc t i = p from h2]; exact h1
    | tile bs =>
      exfalso
      rcases bs with _ | ⟨cs, _ | _⟩ <;> try cases hF
      obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 hF
      have f3 := rd_ok N0.win N0.lt32 N0.on.2 f1
      rw [k1, ← strip_eval, sameT_eq f2] at f3
      have hvd : vd = 2 ^ 42 + 2359296 := Option.some.inj f3
      obtain ⟨m, hm, -, -, hmm⟩ := mid_map (k := k) (C := C)
      have htm := Setup.tmap (t := t) W.set hm
      have hwrite : ∃ ps, (env k d t).copies (W.st t i) (.sp .global) (.sp .shared) vd vs M (.tile [cs]) = some ps ∧ ∃ p ∈ ps, k.allocLoc 1 p.2 = some (.heap a x) := by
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
      obtain ⟨ps, h3, p, h5, h7⟩ := hwrite
      rcases hM with rfl | ⟨-, l, hby⟩
      swap
      · rw [hvd] at hby; exact (noglobal W.set (.inl (by decide)) (by decide) hby).elim
      rw [hvd, htm, Env.copies_tile] at h3
      obtain ⟨cs', -, h3⟩ := bind_iff.1 h3
      simp only [Option.bind_eq_bind, Option.bind_some] at h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      rw [ite_eq_right (by decide)] at h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      obtain ⟨bs, h8, h3⟩ := bind_iff.1 h3
      cases h3
      obtain ⟨⟨g0, a0⟩, h9, h10⟩ := List.mem_filterMap.1 h5
      obtain ⟨g1, rfl, rfl⟩ := Option.map_eq_some_iff.1 h10
      have h11 := tile_ext h8 _ h9 _ rfl
      rw [hmm, pool_extent] at h11
      change bufA k + 246465792 ≤ g1 ∧ g1 < bufA k + 246465792 + _ at h11
      have := at_ h7
      unfold Pooled at hR; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.pool_copy
