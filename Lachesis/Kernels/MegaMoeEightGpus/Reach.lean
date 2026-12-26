import Kernels.MegaMoeEightGpus.Spots
import Kernels.MegaMoeEightGpus.Stm
import Kernels.MegaMoeEightGpus.Still
import Kernels.MegaMoeEightGpus.Smsp
import Kernels.MegaMoeEightGpus.Moves
import Kernels.MegaMoeEightGpus.GenericFar

/-! # Who writes the control words of shared memory -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem datum_rd {i : Instr Nat} (h : datum i = true) : ∀ x ∈ taps i, x.wr = false := by
  intro x hx
  cases i with
  | ld _ w | spin _ w => rcases w with _ | sp | _ <;> [cases hx; (cases sp <;> first | (cases hx; done) | (rw [List.mem_singleton.1 hx])); rw [List.mem_singleton.1 hx]]
  | _ => cases h
theorem outside_sub {lo hi lo' hi' n v : Nat} (h : outside lo hi n v = true) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : outside lo' hi' n v = true := by
  simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h ⊢; omega

theorem al128 (h : Setup k C) {t : Thread k} {v : Nat} {l : Loc} (hl : (env k t).locate .cluster 128 v = some l) : v % 128 = 0 := by
  rw [env_at] at hl
  obtain ⟨p, hl, -⟩ := Option.map_eq_some_iff.1 hl
  change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 .cluster 128 v = _ at hl
  simp only [Vars.locateIn, show PTX.vol k.ℓ.clusters.shape = 2 from h.vol] at hl
  split at hl
  · rw [Vars.locate, h.alone.sharedVars] at hl
    simp [smemVar] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    change (v % 2 ^ 24 - 1024) % 128 = 0 at h2
    have h1' : 1024 ≤ v % 2 ^ 24 := h1.1
    omega
  · cases hl

theorem early_none : ((List.range len).all fun p => Nat.ble 24 p && Nat.blt p tlen || (taps (line p).2).isEmpty && !special (line p).2) = true := by decide +kernel
theorem in_text {p : Nat} {g : Guard Nat} {i : Instr Nat} (hp : p < len) (hl : line p = (g, i)) (h : (∃ x, x ∈ taps i) ∨ special i = true) : 24 ≤ p ∧ p < 6503 := by
  have h1 := List.all_eq_true.1 early_none _ (List.mem_range.2 hp)
  rw [hl] at h1
  simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at h1
  refine h1.resolve_right fun ⟨h2, h3⟩ => ?_
  rcases h with ⟨x, h⟩ | h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h

theorem far_out {r a x : Nat} (hr : r < 2) (h1 : r * 2 ^ 24 + 1024 ≤ a) (h2 : a < r * 2 ^ 24 + 1024 + 16384) (hx : x ≤ 65536) : outside 229376 229764 16 ((a + x) % 2 ^ 32) = true := by
  simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq]; omega

namespace World

/-- What is tried of an operand's place holds of its value. -/
theorem apart {t : Thread k} {i lo hi n v : Nat} {a : Src Nat} {b b' : Bool} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : awayFrom lo hi (W.pc t i) ⟨a, n, b, b'⟩ = true) (hv : (W.st t i).val (env k t) a = some v) : outside lo hi n v = true := by
  unfold awayFrom at hc
  split at hc
  · rename_i tm htm
    obtain ⟨σ, h1, -⟩ := tried hi' hp h hc
    have N := W.nx (List.getElem?_eq_getElem hi')
    rw [rd_ok N.win N.lt32 N.on.2 htm] at hv
    rw [Option.some.inj hv] at h1; exact h1
  · cases hc

/-- The two lines that count by an expert's number. -/
theorem counting {t : Thread k} {i v : Nat} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 312 ∨ W.pc t i = 460) {a : Tp} (ha : a ∈ taps (line (W.pc t i)).2) (hv : (W.st t i).val (env k t) a.src = some v) : a.n = 4 ∧ v % 2 ^ 24 ≤ 1024 + 1532 ∧ 1024 ≤ v % 2 ^ 24 := by
  have T := W.way t
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by omega
  have hb := (fit hi'.le hp h24).1.base 4 rfl
  have hb' : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [hb]; rfl
  have hr := rk_lt t
  have N := W.nx (List.getElem?_eq_getElem hi')
  rcases h with h | h
  · rw [h] at ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨.disp 207 32 0, 4, false, true⟩ : Tp)] from ha)
    refine ⟨rfl, ?_⟩
    have h1 := T.passed1 (i := i) (p := 312) (q := 308) (r := 204) (u := 313) (c := .binary (.setp .gt 32 false) (.var 2548) (.lit 383)) hi'.le h (by decide) (by decide +kernel) (by decide) rfl (by rfl) (by rfl)
    have h2 : W.ρ t i 2548 % 2 ^ 32 ≤ 383 := by
      simp only [Term.eval, op_gt] at h1
      by_contra h3
      rw [ite_eq_left (by omega)] at h1; cases h1
    have h3 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 207 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.var 2548) (.lit 2))) 32 0) by rw [show (W.st t i).pc = 312 from h]; rfl)
    rw [hv] at h3
    have h4 := Option.some.inj h3
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl] at h4
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb'] at h4
    omega
  · rw [h] at ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨.disp 329 32 0, 4, false, true⟩ : Tp)] from ha)
    refine ⟨rfl, ?_⟩
    have h1 := T.passed1 (i := i) (p := 460) (q := 456) (r := 326) (u := 481) (c := .binary (.setp .gt 32 false) (.unary (.cvt 32 64 false) (.var 3724)) (.lit 383)) hi'.le h (by decide) (by decide +kernel) (by decide) rfl (by rfl) (by rfl)
    have h2 : W.ρ t i 3724 % 2 ^ 32 ≤ 383 := by
      simp only [Term.eval, op_gt, op_cvt] at h1
      by_contra h3
      rw [ite_eq_left (by omega)] at h1; cases h1
    have h3 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 329 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.unary (.cvt 32 64 false) (.var 3724)) (.lit 2))) 32 0) by rw [show (W.st t i).pc = 460 from h]; rfl)
    rw [hv] at h3
    have h4 := Option.some.inj h3
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl] at h4
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb'] at h4
    omega

/-- **Who writes a word of control, or the word that tells where the columns are**: an arrival, an initialization or an asynchronous store at an address of `taps`; a commit's signal; a copy's; or, the last word, the allocation. No generic store does (`generic_far`). -/
theorem reach {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 229376 ≤ o) (h2 : o < 229764) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧
      ((ctl.any (Nat.beq (W.pc t i)) = true ∧ ∃ x ∈ taps (line (W.pc t i)).2, x.wr = true ∧ ∃ v j, (W.st t i).val (env k t) x.src = some v ∧ j < x.n ∧ v + j = adr c o ∧ (x.pair = false → c = t.1)) ∨
        (∃ a m v v' p j, line (W.pc t i) = (none, .commit a (some m)) ∧ (W.st t i).val (env k t) a = some v ∧ j < 8 ∧ (env k t).mapa v p = some v' ∧ v' + j = adr c o) ∨
        (∃ dw sw dst src sz q v j, line (W.pc t i) = (none, .cpBulk dw sw dst src sz (some q) none false) ∧ (W.st t i).val (env k t) q = some v ∧ j < 8 ∧ v + j = adr c o) ∨ W.pc t i = 146 ∧ 229760 ≤ o) := by
  have ho : o < smBytes := by unfold smBytes; omega
  obtain ⟨t, i, rc, fp, hr, hv, hh, hm, hp, hroot⟩ := source (sm_def (k := k) c o ▸ hl) (by intro _ _ h; cases h) hi (w := true) (by simp [hw]) (.inr hw)
  rw [← sm_def] at hm
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  cases hk : special i' with
  | false =>
    obtain ⟨x, hx, hxw, v, j, hval, hj, he, hld, hc⟩ := tap_ok W.set N hln hk hh hm
    refine ⟨t, i, rc, hr, hv, hp, hroot, hld, .inl ⟨?_, x, by rw [hln]; exact hx, hxw rfl, v, j, hval, hj, he, hc⟩⟩
    have h24 := in_text hlen hln (.inl ⟨x, hx⟩)
    have hrole := role hil hp h24
    have := away_ok hlen
    unfold awayOk at this
    simp only [Bool.or_eq_true, List.isEmpty_iff, Nat.beq_eq, blt_dec, decide_eq_true_eq] at this
    rcases this with ((((((h3 | h3) | h3) | h3) | h3) | h3) | h3) | h3
    · rw [hln] at h3; have := datum_rd h3 x hx; rw [hxw rfl] at this; cases this
    · rw [hln] at h3; rw [h3] at hx; cases hx
    · rw [h3, Nat.zero_testBit] at hrole; cases hrole
    · omega
    · exfalso
      obtain ⟨h4, h5, h6⟩ := counting hil hp (.inl h3) (by rw [hln]; exact hx) hval
      rw [adr_def] at he; omega
    · exfalso
      obtain ⟨h4, h5, h6⟩ := counting hil hp (.inr h3) (by rw [hln]; exact hx) hval
      rw [adr_def] at he; omega
    · exact h3
    · exfalso
      rw [hln] at h3
      have h4 := apart hil hp h24 (List.all_eq_true.1 h3 x hx) hval
      have h5 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 hlen)) x (by rw [hln]; exact hx)
      rw [ble_dec, decide_eq_true_eq] at h5
      exact outside_no h4 (by omega) hj he h1 h2 ho
  | true =>
    obtain ⟨rfl, h3⟩ := sm_special W.set N hv hln hk hh hm
    have hb := List.all_eq_true.1 bulks _ (List.mem_range.2 hlen)
    have hs := List.all_eq_true.1 spots_away _ (List.mem_range.2 hlen)
    have h24 := in_text hlen hln (.inr hk)
    unfold bulkOk at hb
    rw [hln] at hb hs
    cases i' with
    | cpBulk dw sw dst src sz mb cm g =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, -⟩, hb⟩ := hb
      obtain ⟨vd, vs, hvd, hvs, h3⟩ := h3
      have hdw : dw = .cluster ∧ sw = .sp .global ∧ spanOk (W.pc t i) src sz = true := by
        rcases hb with rfl | ⟨⟨rfl, rfl⟩, hb⟩
        · exfalso
          rcases h3 with ⟨_, _, _, _, p, _, h4⟩ | ⟨_, v, j, _, _, _, h4⟩ <;> exact W.set.global_ne t h4
        · exact ⟨rfl, rfl, hb⟩
      obtain ⟨rfl, rfl, hb'⟩ := hdw
      rcases h3 with ⟨M, ps, h4, h5, p, h6, h7⟩ | ⟨q, v, j, rfl, h4, h5, h6⟩
      · exfalso
        obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h7
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        have key : ∀ n, (dst, n) ∈ spots' (W.pc t i) → n ≤ 16384 → vd ≤ p.2 → p.2 < vd + n → False := fun n h13 h14 h15 h16 => by
          have h17 := List.all_eq_true.1 hs _ h13
          exact outside_no (apart hil hp h24 h17 hvd) (by omega) (show p.2 - vd < n by omega) (by omega : vd + (p.2 - vd) = adr c o) h1 h2 ho
        cases sz with
        | bytes x =>
          simp only [spanOk, Option.any_eq_true] at hb'
          obtain ⟨tm, h13, h14⟩ := hb'
          obtain ⟨σ, h15, -⟩ := tried hil hp h24 h14
          rw [ble_dec, decide_eq_true_eq] at h15
          unfold Env.copies at h4
          replace h4 := bind_iff.1 h4
          obtain ⟨kv, h16, h4⟩ := h4
          rw [rd_ok N.win N.lt32 N.on.2 h13] at h16
          cases h16
          replace h4 := bind_iff.1 h4
          obtain ⟨_, -, h4⟩ := h4
          cases h4
          obtain ⟨j, h17, rfl⟩ := List.mem_map.1 h6
          rw [List.mem_range] at h17
          exact key 7168 (by unfold spots'; rw [hln]; exact .head _) (by decide) (Nat.le_add_right _ _) (by simp only; omega)
        | tile bs =>
          match bs, hb', h4 with
          | [cs], hb', h4 =>
          simp only [spanOk, Option.any_eq_true, mapv, Option.bind_eq_some_iff] at hb'
          obtain ⟨φ, ⟨tm, h13, h14⟩, h15⟩ := hb'
          have h16 := rd_ok N.win N.lt32 N.on.2 h13
          rw [hvs] at h16
          cases h16
          obtain ⟨h17, h19⟩ := mapT_ok h14 (W.ρ t i)
          rcases h5 with rfl | ⟨-, l, h5⟩
          swap
          · exact noglobal W.set h17 (by decide) h5
          rw [Env.copies_tile] at h4
          simp only [ite_true] at h4
          replace h4 := bind_iff.1 h4
          obtain ⟨cs', -, h4⟩ := h4
          replace h4 := bind_iff.1 h4
          obtain ⟨m, h20, h4⟩ := h4
          replace h4 := bind_iff.1 h4
          obtain ⟨_, -, h4⟩ := h4
          replace h4 := bind_iff.1 h4
          obtain ⟨_, h21, h4⟩ := h4
          obtain ⟨l0, h21⟩ := Option.isSome_iff_exists.1 (guard_iff.1 h21)
          obtain ⟨h22, h23⟩ := tile_room h4 (al128 W.set h21) p h6
          obtain ⟨h24', h25, h26⟩ := placed_room (tmap_placed W.set h20)
          have T := W.way t
          refine key (bif big (W.pc t i) then 16384 else 1024) (by unfold spots'; rw [hln]; exact .head _) (by cases big (W.pc t i) <;> decide) h22 (h23.trans_le (Nat.add_le_add_left ?_ _))
          cases hbig : big (W.pc t i) with
          | true => exact h24'
          | false =>
            simp only [hbig, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h15
            have pl := place_eq
            rcases h15 with ⟨h27, rfl⟩ | ⟨h27, rfl⟩
            · have h29 := T.consts c1423 hil.le (.inl (T.dom dom1423 hil.le (by rw [show (W.st t i).pc = 1417 from h27]; decide) h24.2))
              refine (h25 ?_).le
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
            · have h29 := T.consts c1721 hil.le (.inl (T.dom dom1721 hil.le h27 h24.2))
              refine (h26 ?_).le.trans (by decide)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
        | im2col _ _ => cases hb'
      · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h6
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        exact ⟨t, i, rc, hr, hv, hp, hroot, h8, .inr (.inr (.inl ⟨_, _, _, _, _, _, v, j, hln, h4, h5, h11⟩))⟩
    | commit a m =>
      obtain ⟨q, vm, v, p, j, rfl, h4, h5, h6, h7, v', h8, h9⟩ := h3
      obtain ⟨c', o', h10, h11, h12, h13, h14⟩ := W.set.both_inv t h9
      obtain ⟨rfl, rfl⟩ := sm_inj h14
      exact ⟨t, i, rc, hr, hv, hp, hroot, h10, .inr (.inl ⟨_, _, v, v', p, j, hln, h5, h7, h8, h13⟩)⟩
    | alloc a n =>
      obtain ⟨v, j, h4, h5, h6⟩ := h3
      obtain ⟨o', h7, h8, h9⟩ := W.set.own_inv t h6
      obtain ⟨rfl, rfl⟩ := sm_inj h9
      simp only [Bool.and_eq_true, Nat.beq_eq] at hs
      refine ⟨t, i, rc, hr, hv, hp, hroot, rfl, .inr (.inr (.inr ⟨hs.1, ?_⟩))⟩
      by_contra h10
      exact outside_no (apart hil hp h24 hs.2 h4) (show 4 ≤ 1024 + 229376 by decide) h5 h8 h1 (by omega) ho
    | st sem sp n a xs =>
      exfalso
      obtain ⟨rfl, v, j, h4, h5, h6⟩ := h3
      exact generic_far hil hp hln h4 h5 h6
    | stmatrix n tr a xs =>
      exfalso
      obtain ⟨told, mm, q, hq, f, off, ⟨v, pick, rest, so, ok, h4, h5⟩, h6, ⟨y, h7, h8⟩, h9, h10, j, h11, h12⟩ := h3
      have hq := List.all_eq_true.1 stm_lines _ (List.mem_range.2 hlen)
      rw [hln] at hq
      simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq, Nat.beq_eq] at hq
      obtain ⟨⟨⟨⟨⟨⟨rfl, hn⟩, hx⟩, -⟩, -⟩, h28⟩, hq⟩ := hq
      obtain ⟨o', h13, h14, h15⟩ := W.set.own_inv t h12
      obtain ⟨rfl, rfl⟩ := sm_inj h15
      -- the event's stage
      obtain ⟨k', x, he, hk'⟩ : ∃ k' x, W.H.ev e = .own t (t, i) k' x ∧ 2 ≤ k' ∧ x ≠ .fail := by
        obtain ⟨e0, j0, y0, h16, rfl | h17⟩ := hroot
        · obtain ⟨i', n, rc', h18, h19, h20⟩ := own_pos h16
          cases h18
          obtain rfl := Option.some.inj (hr.symm.trans h19)
          cases y0 with
          | acc b =>
            refine ⟨j0, _, h16, (meet_stages h5 h20).elim (fun h21 => ?_) (·.1), by simp⟩
            rw [in_own h16] at hl
            rw [show (Ev.acc b).fp = _ from h21, List.mem_singleton] at hl
            exact absurd hl.symm (ns_far.1 _ _ _ _ _)
          | _ =>
            exfalso
            unfold Exec.Writes at hw; rw [h16] at hw
            simp [Exec.acc?, h16] at hw
        · exfalso
          obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
            unfold Exec.issueOf at h17; split at h17
            · rename_i b hb; cases h17; exact ⟨b, hb⟩
            · cases h17
          obtain ⟨t', n, u, j', rc', b0, x, h18, h19, h20, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, h16⟩)
          rw [h16] at h20
          cases h20
          obtain rfl := Option.some.inj (hr.symm.trans h18)
          rw [meet_unit h5] at h19; simp at h19
      obtain ⟨u, i', h16, h17, h18, h19, h20, h21, h22⟩ := stm_offer hr hln h5 he hk'.1 hk'.2 h9 h10
      have hoff : off + j < 16 := by
        have h23 := congrArg Prod.snd h8
        simp only [matrixCoord, ite_true] at h23
        have := (env k t).lane.isLt
        rcases hn with rfl | rfl <;> omega
      have hrk : rk u = rk t := by unfold rk; rw [h16]
      have out : outside 229376 229764 16 f.arg = true := by
        rcases hq with hq | ⟨h23, h24'⟩
        · rw [← h21] at hq; exact apart h19 h20 (by omega) hq h22
        · obtain ⟨x, h24'⟩ := Option.isSome_iff_exists.1 h24'
          obtain ⟨tm, h25, h26⟩ := Option.bind_eq_some_iff.1 h24'
          have N' := W.nx (List.getElem?_eq_getElem h19)
          rw [← h21] at h25 h23 h28
          have h27 := rd_ok N'.win N'.lt32 N'.on.2 h25
          obtain ⟨h26, hx2⟩ := stmFar_ok h26 (W.ρ u i')
          rw [h22, h26, held held2818 h19 h20 h23] at h27
          obtain ⟨σ, h29, -⟩ := tried h19 h20 (by omega) h28
          rw [decide_eq_true_eq] at h29
          have h30 := W.wp_lt u
          have h31 : wp u ∈ [8, 9, 10, 11, 12, 13, 14, 15] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have h32 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 at2818_low _ h31) _ (List.mem_range.2 (rk_lt u))) _ (List.mem_range.2 (ln_lt u))
          rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h32
          rw [Option.some.inj h27]
          exact far_out (rk_lt u) h32.1 h32.2 hx2
      exact outside_no out (by decide) hoff (by rw [← Nat.add_assoc]; exact h14) h1 h2 ho
    | _ => exact h3.elim

/-- **Who writes a control word**: the same but for the allocation. -/
theorem control {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 229376 ≤ o) (h2 : o < 229760) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧
      ((ctl.any (Nat.beq (W.pc t i)) = true ∧ ∃ x ∈ taps (line (W.pc t i)).2, x.wr = true ∧ ∃ v j, (W.st t i).val (env k t) x.src = some v ∧ j < x.n ∧ v + j = adr c o ∧ (x.pair = false → c = t.1)) ∨
        (∃ a m v v' p j, line (W.pc t i) = (none, .commit a (some m)) ∧ (W.st t i).val (env k t) a = some v ∧ j < 8 ∧ (env k t).mapa v p = some v' ∧ v' + j = adr c o) ∨
        ∃ dw sw dst src sz q v j, line (W.pc t i) = (none, .cpBulk dw sw dst src sz (some q) none false) ∧ (W.st t i).val (env k t) q = some v ∧ j < 8 ∧ v + j = adr c o) := by
  obtain ⟨t, i, rc, a1, a2, a3, a4, a5, h | h | h | h⟩ := reach hl hi hw h1 (by omega)
  · exact ⟨t, i, rc, a1, a2, a3, a4, a5, .inl h⟩
  · exact ⟨t, i, rc, a1, a2, a3, a4, a5, .inr (.inl h)⟩
  · exact ⟨t, i, rc, a1, a2, a3, a4, a5, .inr (.inr h)⟩
  · omega
end World
end Lachesis.MegaMoeEightGpus
