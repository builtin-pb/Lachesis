import Kernels.MegaMoe.Spots
import Kernels.MegaMoe.Stm
import Kernels.MegaMoe.Ops

/-! # Who writes the control words of shared memory -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A branch passed was not taken, whatever its condition. -/
theorem Way.passed1 {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {i p q r u : Nat} {c : Term} (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) (hq : line q = (some (r, true), .bra u))
    (hc : look (bankAt q) r = some c) (ha : c.avoids (ans q 0) (ans p 8) = true) : c.eval (ρ i) = 0 := by
  obtain ⟨-, h3, h4, h5⟩ := T.at_ hi hp hl h1 h2
  have N := T.nx h4
  rw [T.still' hi hp hl h1 h2.le ha]
  obtain ⟨v, h6, h7, -⟩ := N.branch (by rw [h3]; exact hq)
  have h8 := N.on.2 (by rw [h3]; exact hc)
  rw [h6] at h8
  rw [← Option.some.inj h8]
  by_contra hv
  rw [h5, ite_eq_left hv] at h7
  have h9 := List.all_eq_true.1 targets _ (List.mem_range.2 (by omega : q < len))
  rw [hq] at h9
  simp only at h9
  rw [← h7] at h9
  exact absurd (no_head (p := p) (q := q + 1) (by omega) (by omega)) (by intro hn; rw [hn] at h9; cases h9)

theorem datum_rd {i : Instr Nat} (h : datum i = true) : ∀ x ∈ taps i, x.wr = false := by
  intro x hx
  cases i with
  | ld _ w | spin _ w => rcases w with _ | sp | _ <;> [cases hx; (cases sp <;> first | (cases hx; done) | (rw [List.mem_singleton.1 hx])); rw [List.mem_singleton.1 hx]]
  | _ => cases h
theorem outside_sub {lo hi lo' hi' n v : Nat} (h : outside lo hi n v = true) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : outside lo' hi' n v = true := by
  simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h ⊢; omega

theorem al128 (h : Setup k d C) {t : Thread k} {v : Nat} {l : Loc} (hl : (env k d t).locate .cluster 128 v = some l) : v % 128 = 0 := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster 128 v = _ at hl
  simp only [Vars.locateIn, show PTX.vol k.clusters.shape = 2 from h.vol] at hl
  split at hl
  · rw [Vars.locate, h.sharedVars] at hl
    simp [smemVar] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    change (v % 2 ^ 24 - 1024) % 128 = 0 at h2
    have h1' : 1024 ≤ v % 2 ^ 24 := h1.1
    omega
  · cases hl

theorem stm_warp : ((List.range len).all fun p => match (line p).2 with | .stmatrix .. => tryAt p (.lit 0) (fun w _ _ _ _ => Nat.ble 8 w) | _ => true) = true := by decide +kernel

/-- A meeting's accesses elsewhere than at its word come after the wait. -/
theorem meet_stage {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) {j n : Nat} {b : Access Loc Empty .thread}
    (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) (hf : b.fp ≠ [e.meet (i.maskAt e s) s.meets]) : 2 ≤ j ∧ r.unit = [] := by
  have h0 := meet_acc h (w := b.op.writes) (.inl ⟨_, List.mem_of_getElem? (Option.bind_eq_some_iff.1 hb).choose_spec.1, b, List.mem_of_getElem? (Option.bind_eq_some_iff.1 hb).choose_spec.2, rfl, Iff.rfl⟩)
  obtain ⟨_, rfl, h1, -⟩ := meet_any h
  refine ⟨?_, by split at h1 <;> split at h1 <;> rw [← h1] <;> rfl⟩
  by_contra hj
  have hj : j = 0 ∨ j = 1 := by omega
  split at h1 <;> split at h1 <;> rw [← h1] at hb <;> rcases hj with rfl | rfl <;> rcases n with _ | _ | n <;>
    simp [syncEvs, StepOut.fail, meetEv] at hb <;> first | (exact hf (by rw [← hb])) | (rw [← hb] at hf; exact hf rfl)

theorem early_none : ((List.range 24).all fun p => (taps (line p).2).isEmpty && !special (line p).2) = true := by decide +kernel

namespace World

/-- What is tried of an operand's place holds of its value. -/
theorem apart {t : Thread k} {i lo hi n v : Nat} {a : Src Nat} {b b' : Bool} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i) (hc : awayFrom lo hi (W.pc t i) ⟨a, n, b, b'⟩ = true) (hv : (W.st t i).val (env k d t) a = some v) : outside lo hi n v = true := by
  unfold awayFrom at hc
  split at hc
  · rename_i tm htm
    obtain ⟨σ, h1, -⟩ := tried hi' hp h hc
    have N := W.nx (List.getElem?_eq_getElem hi')
    rw [rd_ok N.win N.lt32 N.on.2 htm] at hv
    rw [Option.some.inj hv] at h1; exact h1
  · cases hc

/-- The two lines that count by a number under 16. -/
theorem counting {t : Thread k} {i v : Nat} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 273 ∨ W.pc t i = 326) {a : Tp} (ha : a ∈ taps (line (W.pc t i)).2) (hv : (W.st t i).val (env k d t) a.src = some v) : a.n = 4 ∧ v % 2 ^ 24 ≤ 1024 + 60 ∧ 1024 ≤ v % 2 ^ 24 := by
  have T := W.way t
  have h24 : 24 ≤ W.pc t i := by omega
  have hb := (fit hi'.le hp h24).1.base 4 rfl
  have hb' : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [hb]; rfl
  have hr := rk_lt t
  have N := W.nx (List.getElem?_eq_getElem hi')
  rcases h with h | h
  · rw [h] at ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨.disp 193 32 0, 4, false, true⟩ : Tp)] from ha)
    refine ⟨rfl, ?_⟩
    have h1 := T.passed1 (i := i) (p := 273) (q := 268) (r := 189) (u := 274) (c := .binary (.setp .ne 64 false) (.binary (.and 64) (.var 2220) (.lit 4294967280)) (.lit 0)) hi'.le h (by decide) (by decide +kernel) (by decide) rfl (by rfl) (by rfl)
    have h2 : W.ρ t i 2220 % 2 ^ 32 < 16 := low4 (by
      simp only [Term.eval, op_ne, op_and, Nat.mod_mod] at h1
      by_contra h3
      rw [ite_eq_left (by simpa using h3)] at h1; cases h1)
    have h3 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 193 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.unary (.cvt 32 64 false) (.var 2220)) (.lit 2))) 32 0) by rw [show (W.st t i).pc = 273 from h]; rfl)
    rw [hv] at h3
    have h4 := Option.some.inj h3
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl] at h4
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb'] at h4
    omega
  · rw [h] at ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨.disp 233 32 0, 4, false, true⟩ : Tp)] from ha)
    refine ⟨rfl, ?_⟩
    have h1 := T.passed1 (i := i) (p := 326) (q := 322) (r := 230) (u := 336) (c := .binary (.setp .gt 32 false) (.var 2660) (.lit 15)) hi'.le h (by decide) (by decide +kernel) (by decide) rfl (by rfl) (by rfl)
    have h2 : W.ρ t i 2660 % 2 ^ 32 < 16 := by
      simp only [Term.eval, op_gt] at h1
      by_contra h3
      rw [ite_eq_left (by omega)] at h1; cases h1
    have h3 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 233 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.var 2660) (.lit 2))) 32 0) by rw [show (W.st t i).pc = 326 from h]; rfl)
    rw [hv] at h3
    have h4 := Option.some.inj h3
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl] at h4
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb'] at h4
    omega

/-- **Who writes a control word**: an arrival, an initialization or an asynchronous store at an address of `taps`; a commit's signal; or a copy's. -/
theorem control {e : W.E} {c o : Nat} (hl : W.H.In e (sm c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 205568 ≤ o) (h2 : o < 205936) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧
      ((ctl.any (Nat.beq (W.pc t i)) = true ∧ ∃ x ∈ taps (line (W.pc t i)).2, x.wr = true ∧ ∃ v j, (W.st t i).val (env k d t) x.src = some v ∧ j < x.n ∧ v + j = adr c o ∧ (x.pair = false → c = t.1)) ∨
        (∃ a m v v' p j, line (W.pc t i) = (none, .commit a (some m)) ∧ (W.st t i).val (env k d t) a = some v ∧ j < 8 ∧ (env k d t).mapa v p = some v' ∧ v' + j = adr c o) ∨
        ∃ dw sw dst src sz q v j, line (W.pc t i) = (none, .cpBulk dw sw dst src sz (some q) none false) ∧ (W.st t i).val (env k d t) q = some v ∧ j < 8 ∧ v + j = adr c o) := by
  have ho : o < smBytes := by unfold smBytes; omega
  obtain ⟨t, i, rc, fp, hr, hv, hh, hm, hp, hroot⟩ := source hl hi (w := true) (by simp [hw]) (.inr hw)
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  cases hk : special i' with
  | false =>
    obtain ⟨x, hx, hxw, v, j, hval, hj, he, hld, hc⟩ := tap_ok W.set N hln hk hh hm
    refine ⟨t, i, rc, hr, hv, hp, hroot, hld, .inl ⟨?_, x, by rw [hln]; exact hx, hxw rfl, v, j, hval, hj, he, hc⟩⟩
    have h24 : 24 ≤ W.pc t i := by
      by_contra h
      have := List.all_eq_true.1 early_none _ (List.mem_range.2 (show W.pc t i < 24 by omega))
      rw [hln, Bool.and_eq_true, List.isEmpty_iff] at this
      rw [this.1] at hx; cases hx
    have hrole := role hil hp h24
    have := away_ok hlen
    unfold awayOk at this
    simp only [Bool.or_eq_true, List.isEmpty_iff, Nat.beq_eq, blt_dec, decide_eq_true_eq] at this
    have bad : ∀ lo hi : Nat, lo ≤ 205568 → 205568 ≤ lo → 205936 ≤ hi → x.n ≤ 16384 → outside lo hi x.n v = true → False := fun lo hi h3 h4 h5 h6 h7 =>
      outside_no h7 (by omega) hj he (by omega) (by omega) ho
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
      exact outside_no (outside_sub h4 (le_refl _) (show 205936 ≤ 205940 by decide)) (by omega) hj he h1 h2 ho
  | true =>
    obtain ⟨rfl, h3⟩ := sm_special W.set N hv hln hk hh hm
    have hb := List.all_eq_true.1 bulks _ (List.mem_range.2 hlen)
    have hs := List.all_eq_true.1 spots_away _ (List.mem_range.2 hlen)
    unfold bulkOk at hb
    unfold spots' at hs
    rw [hln] at hb hs
    cases i' with
    | cpBulk dw sw dst src sz mb cm g =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨rfl, rfl⟩, h24⟩, hb⟩ := hb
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
          have h17 := List.all_eq_true.1 (List.all_eq_true.1 spots_away _ (List.mem_range.2 hlen)) _ h13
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
          exact key 4096 (by unfold spots'; rw [hln]; exact .head _) (by decide) (Nat.le_add_right _ _) (by simp only; omega)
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
            have pl : ∀ x, place x = 2 ^ 42 + 2 ^ 18 * (x + 1) := fun _ => rfl
            rcases h15 with ⟨h27, rfl⟩ | ⟨h27, rfl⟩
            · have h29 := T.consts c1423 hil.le (.inl (T.dom dom1423 hil.le (by rw [show (W.st t i).pc = 1522 from h27]; decide) (T.pc_lt hil)))
              refine (h25 ?_).le
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
            · have h29 := T.consts c1721 hil.le (.inl (T.dom dom1721 hil.le h27 (T.pc_lt hil)))
              refine (h26 ?_).le.trans (by decide)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
        | im2col _ _ => cases hb'
      · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h6
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        exact ⟨t, i, rc, hr, hv, hp, hroot, h8, .inr (.inr ⟨_, _, _, _, _, _, v, j, hln, h4, h5, h11⟩)⟩
    | commit a m =>
      obtain ⟨q, vm, v, p, j, rfl, h4, h5, h6, h7, v', h8, h9⟩ := h3
      obtain ⟨c', o', h10, h11, h12, h13, h14⟩ := W.set.both_inv t h9
      obtain ⟨rfl, rfl⟩ := sm_inj h14
      exact ⟨t, i, rc, hr, hv, hp, hroot, h10, .inr (.inl ⟨_, _, v, v', p, j, hln, h5, h7, h8, h13⟩)⟩
    | alloc a n =>
      exfalso
      obtain ⟨v, j, h4, h5, h6⟩ := h3
      obtain ⟨o', h7, h8, h9⟩ := W.set.own_inv t h6
      obtain ⟨rfl, rfl⟩ := sm_inj h9
      rw [ble_dec, decide_eq_true_eq] at hb
      exact outside_no (apart hil hp hb (List.all_eq_true.1 hs (a, 4) (.head _)) h4) (show 4 ≤ 1024 + 205568 by decide) h5 h8 h1 h2 ho
    | stmatrix n tr a xs =>
      exfalso
      obtain ⟨told, mm, q, hq, f, off, ⟨v, pick, rest, so, ok, h4, h5⟩, h6, ⟨y, h7, h8⟩, h9, h10, j, h11, h12⟩ := h3
      simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨rfl, hn⟩, hx⟩, h24⟩, hb⟩ := hb
      obtain ⟨o', h13, h14, h15⟩ := W.set.own_inv t h12
      obtain ⟨rfl, rfl⟩ := sm_inj h15
      -- the event's stage
      obtain ⟨k', x, he, hk'⟩ : ∃ k' x, W.H.ev e = .own t (t, i) k' x ∧ 2 ≤ k' ∧ x ≠ .fail := by
        have hne : ∀ c o c' w' μ m', sm c o ∉ [Loc.meet c' w' μ m'] := fun c o c' w' μ m' h => ns_far.1 c' w' μ m' c o (List.mem_singleton.1 h).symm
        obtain ⟨e0, j0, y0, h16, rfl | h17⟩ := hroot
        · obtain ⟨i', n, rc', h18, h19, h20⟩ := own_pos h16
          cases h18
          obtain rfl := Option.some.inj (hr.symm.trans h19)
          cases y0 with
          | acc b =>
            refine ⟨j0, _, h16, (meet_stage h5 h20 fun h21 => ?_).1, by simp⟩
            have hl' : sm t.1 o ∈ b.fp := by have hl := hl; unfold Exec.In Exec.fp at hl; rw [h16] at hl; exact hl
            rw [h21] at hl'; exact hne _ _ _ _ _ _ hl'
          | _ =>
            exfalso
            unfold Exec.Writes at hw; rw [h16] at hw
            simp [Exec.acc?, h16] at hw
        · exfalso
          obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
            unfold Exec.issueOf at h17; split at h17
            · rename_i b hb; cases h17; exact ⟨b, hb⟩
            · cases h17
          obtain ⟨t', n, u, j', rc', b0, x, h18, h19, h20, -⟩ := unit_pos hb
          rw [h16] at h20
          cases h20
          obtain rfl := Option.some.inj (hr.symm.trans h18)
          have : rc.unit = [] := by
            obtain ⟨_, -, h1, -⟩ := meet_any h5
            split at h1 <;> split at h1 <;> rw [← h1] <;> rfl
          rw [this] at h19; simp at h19
      obtain ⟨u, i', h16, h17, h18, h19, h20, h21, h22⟩ := stm_offer hr hln h5 he hk'.1 hk'.2 h9 h10
      have hoff : off + j < 16 := by
        have h23 := congrArg Prod.snd h8
        simp only [matrixCoord, ite_true] at h23
        have := (env k d t).lane.isLt
        rcases hn with rfl | rfl <;> omega
      have hrk : rk u = rk t := by unfold rk; rw [h16]
      have out : outside 205568 205936 16 f.arg = true := by
        rcases hb with hb | ⟨h23, h24'⟩
        · rw [← h21] at hb; exact apart h19 h20 (by omega) hb h22
        · rw [Option.any_eq_true] at h24'
          obtain ⟨tm, h25, h26⟩ := h24'
          rw [Bool.and_eq_true] at h26
          have N' := W.nx (List.getElem?_eq_getElem h19)
          rw [← h21] at h25 h23
          have h27 := rd_ok N'.win N'.lt32 N'.on.2 h25
          rw [h22, only_eval h26.1, held held2818 h19 h20 h23] at h27
          have h28 := List.all_eq_true.1 stm_warp _ (List.mem_range.2 hlen)
          rw [hln] at h28
          obtain ⟨σ, h29, -⟩ := tried h19 h20 (by omega) (by rw [h21]; exact h28)
          rw [ble_dec, decide_eq_true_eq] at h29
          have h30 := W.wp_lt u
          have h31 : wp u ∈ [8, 9, 10, 11, 12, 13, 14, 15] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          rw [Option.some.inj h27]
          exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h26.2 _ h31) _ (List.mem_range.2 (rk_lt u))) _ (List.mem_range.2 (ln_lt u))
      exact outside_no out (by decide) hoff (by rw [← Nat.add_assoc]; exact h14) h1 h2 ho
    | _ => exact h3.elim
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.control
