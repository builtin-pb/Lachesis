import Kernels.MegaMoe.PtrT
import Kernels.MegaMoe.Free

/-! # Every thread past the opening reads 0 in the allocation's word -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem map_low (h : Setup k d C) {t : Thread k} {v p v' : Nat} (hm : (env k d t).mapa v p = some v') : v' % 2 ^ 24 = v % 2 ^ 24 := by
  change mapaOf (PTX.vol k.cluster) v p = some v' at hm
  unfold mapaOf at hm
  split at hm
  · have := Option.some.inj hm
    rw [← this]
    change (p * 2 ^ 24 + v % 2 ^ 24) % 2 ^ 24 = _
    omega
  · cases hm

namespace World
/-- **Who writes the allocation's word** (its line). Before: who writes a control word: an arrival, an initialization or an asynchronous store at an address of `taps`; a commit's signal; or a copy's. -/
theorem ptr_write {e : W.E} {c o : Nat} (hl : W.H.In e (sm c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 205936 ≤ o) (h2 : o < 205940) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ W.pc t i = 146 := by
  have ho : o < smBytes := by unfold smBytes; omega
  obtain ⟨t, i, rc, fp, hr, hv, hh, hm, hp, hroot⟩ := source hl hi (w := true) (by simp [hw]) (.inr hw)
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  cases hk : special i' with
  | false =>
    obtain ⟨x, hx, hxw, v, j, hval, hj, he, hld, hc⟩ := tap_ok W.set N hln hk hh hm
    exfalso
    have h24 : 24 ≤ W.pc t i := by
      by_contra h
      have := List.all_eq_true.1 early_none _ (List.mem_range.2 (show W.pc t i < 24 by omega))
      rw [hln, Bool.and_eq_true, List.isEmpty_iff] at this
      rw [this.1] at hx; cases hx
    have hrole := role hil hp h24
    have := away_ok hlen
    unfold awayOk at this
    simp only [Bool.or_eq_true, List.isEmpty_iff, Nat.beq_eq, blt_dec, decide_eq_true_eq] at this
    have bad : ∀ lo hi : Nat, lo ≤ 205568 → 205568 ≤ lo → 205940 ≤ hi → x.n ≤ 16384 → outside lo hi x.n v = true → False := fun lo hi h3 h4 h5 h6 h7 =>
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
    · obtain ⟨p, h4, h5⟩ := List.any_eq_true.1 h3
      rw [Nat.beq_eq] at h5
      have h6 := List.all_eq_true.1 ctl_ptr _ (h5 ▸ h4)
      rw [Bool.or_eq_true] at h6
      rcases h6 with h6 | h6
      · obtain ⟨p', h6, h7⟩ := List.any_eq_true.1 h6
        rw [Nat.beq_eq] at h7
        have key : ∀ a b y sm n tx, (p', a, b, y) ∈ freeL → (line p').2 = .arrive sm .cluster n (.disp y 32 0) (.imm 1) tx → False := fun a b y sm' n tx h8 h9 => by
          have h10 := free_at hil hp h7 h8
          have h9 : i' = _ := (congrArg Prod.snd (hln.symm.trans (congrArg line h7))).trans h9
          rw [h9] at hx
          obtain rfl := List.mem_singleton.1 hx
          rw [show _ = _ from hval] at h10
          cases h10
          rw [adr_def] at he
          simp only at hj; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl | rfl | rfl
        · exact key _ _ _ _ _ _ (.head _) rfl
        · exact key _ _ _ _ _ _ (.tail _ (.head _)) rfl
        · exact key _ _ _ _ _ _ (.tail _ (.tail _ (.head _))) rfl
        · exact key _ _ _ _ _ _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl
      have h6 := List.all_eq_true.1 h6 x (by rw [hln]; exact hx)
      rw [Bool.or_eq_true, Bool.not_eq_true', hxw rfl] at h6
      have h7 := apart hil hp h24 (h6.resolve_left (by simp)) hval
      have h5 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 hlen)) x (by rw [hln]; exact hx)
      rw [ble_dec, decide_eq_true_eq] at h5
      exact outside_no h7 (by omega) hj he h1 h2 ho
    · rw [hln] at h3
      have h4 := apart hil hp h24 (List.all_eq_true.1 h3 x hx) hval
      have h5 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 hlen)) x (by rw [hln]; exact hx)
      rw [ble_dec, decide_eq_true_eq] at h5
      exact outside_no h4 (by omega) hj he (by omega) h2 ho
  | true =>
    obtain ⟨rfl, h3⟩ := sm_special W.set N hv hln hk hh hm
    have hb := List.all_eq_true.1 bulks_ptr _ (List.mem_range.2 hlen)
    have hs := List.all_eq_true.1 spots_ptr _ (List.mem_range.2 hlen)
    unfold bulkPtr at hb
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
          have h17a := List.all_eq_true.1 spots_ptr _ (List.mem_range.2 hlen)
          rw [hln] at h17a
          have h17 := List.all_eq_true.1 (show ((spots' (W.pc t i)).all fun x => awayFrom 205568 205940 (W.pc t i) ⟨x.1, x.2, true, true⟩) = true from h17a) _ h13
          exact outside_no (apart hil hp h24 h17 hvd) (by omega) (show p.2 - vd < n by omega) (by omega : vd + (p.2 - vd) = adr c o) (by omega) h2 ho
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
        exfalso
        have h13 := List.all_eq_true.1 sig_ptr _ (List.mem_range.2 hlen)
        rw [hln] at h13
        exact outside_no (apart hil hp h24 h13 h4) (by decide) h5 h11 h1 h2 ho
    | commit a m =>
      obtain ⟨q, vm, v, p, j, rfl, h4, h5, h6, h7, v', h8, h9⟩ := h3
      obtain ⟨c', o', h10, h11, h12, h13, h14⟩ := W.set.both_inv t h9
      obtain ⟨rfl, rfl⟩ := sm_inj h14
      exfalso
      have h15 := List.all_eq_true.1 sig_ptr _ (List.mem_range.2 hlen)
      rw [hln, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h15
      have h16 := apart hil hp h15.1 h15.2 h5
      have h17 : v' % 2 ^ 24 = v % 2 ^ 24 := map_low W.set h8
      have h18 : outside 205936 205940 8 v' = true := by unfold outside at h16 ⊢; rw [h17]; exact h16
      exact outside_no h18 (by decide) h7 h13 h1 h2 ho
    | alloc a n =>
      refine ⟨t, i, rc, hr, hv, hp, hroot, ?_⟩
      have h4 := List.all_eq_true.1 alloc_lines.1 _ (List.mem_range.2 hlen)
      rw [hln, Nat.beq_eq] at h4; exact h4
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
      have out : outside 205568 205940 16 f.arg = true := by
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
      exact outside_no out (by decide) hoff (by rw [← Nat.add_assoc]; exact h14) (by omega) h2 ho
    | _ => exact h3.elim
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.ptr_write
