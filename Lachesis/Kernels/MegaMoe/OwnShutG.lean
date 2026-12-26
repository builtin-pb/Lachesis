import Kernels.MegaMoe.OwnShut

/-! # Who uses a region of shared memory, the 16 counters too -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
/-- **Who uses a byte of a region of shared memory**, from the first byte on, that the tables shut to all lines but `Ls`: one of these, or a unit that only reads. (`shut`, of which this is the proof, asks that the region begin behind the 16 counters.) -/
theorem shut_all {N : Nat → Nat} (TN : Totals W N) {lo hi : Nat} {Ls : List Nat} (OK : ∀ p < len, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true) (h64 : 273 ∈ Ls ∧ 326 ∈ Ls) (hsm : hi ≤ smBytes) {e : W.E} {c o : Nat} (hl : W.H.In e (sm c o)) (hi0 : ¬W.H.IsInit e) (hw : W.H.IsMemOp e) (h1 : lo ≤ o) (h2 : o < hi) :
    (∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ Ls ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∨ ∃ i0 b, W.H.ev e = .unit i0 b ∧ b.op.writes = false := by
  have ho : o < smBytes := by omega
  have hsm' : smBytes = 205940 := rfl
  by_cases hur : ∃ i0 b, W.H.ev e = .unit i0 b ∧ b.op.writes = false
  · exact .inr hur
  left
  obtain ⟨w, hwr⟩ : ∃ w : Bool, W.H.Writes e ↔ w = true := by
    by_cases h : W.H.Writes e
    · exact ⟨true, by simp [h]⟩
    · exact ⟨false, by simp [h]⟩
  obtain ⟨t, i, rc, fp, hr, hv, hh, hm, hp, hroot⟩ := source hl hi0 (w := w) hwr hw
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  by_cases hLs : W.pc t i ∈ Ls
  · exact ⟨t, i, hil, hp, hLs, hroot⟩
  exfalso
  have h24 : 24 ≤ W.pc t i := by
    by_contra h
    have := List.all_eq_true.1 early_none _ (List.mem_range.2 (show W.pc t i < 24 by omega))
    rw [hln, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at this
    obtain ⟨x, hx, -⟩ := tap_ok W.set N hln this.2 hh hm
    rw [this.1] at hx; cases hx
  have hrole := role hil hp h24
  obtain ⟨Z, hZ, hT⟩ := (OK _ hlen).resolve_left hLs
  unfold shutL at hT
  simp only [Bool.or_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq, or_assoc] at hT
  rcases hT with hT | hT | hT | hT | hT | hT
  · cases hT
  · omega
  · rw [hT, Nat.zero_testBit] at hrole; cases hrole
  · exact hLs (hT ▸ h64.1)
  · exact hLs (hT ▸ h64.2)
  unfold shutP at hT
  rw [Bool.and_eq_true, Bool.and_eq_true] at hT
  obtain ⟨⟨hA, hS⟩, hM⟩ := hT
  cases hk : special i' with
  | false =>
    obtain ⟨x, hx, -, v, j, hval, hj, he, -⟩ := tap_ok W.set N hln hk hh hm
    have h4 : clearB lo hi x.n v = true := hZ _ _ <| by
      rw [Bool.or_eq_true] at hA
      rcases hA with hA | hA
      · exact odd_addr TN hil hp hA (by rw [hln]; exact hx) hval
      · exact apartB hil hp h24 (List.all_eq_true.1 hA x (by rw [hln]; exact hx)) hval
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 hlen)) x (by rw [hln]; exact hx)
    rw [ble_dec, decide_eq_true_eq] at h5
    exact shut_no h4 h5 hj he h1 h2 ho
  | true =>
    cases w with
    | false =>
      have hnw : ¬W.H.Writes e := by simp [hwr]
      cases hev : W.H.ev e with
      | init l v => exact hi0 ⟨_, _, hev⟩
      | unit i0 b =>
        refine hur ⟨i0, b, hev, ?_⟩
        rcases b with ⟨f, op⟩
        unfold Exec.Writes at hnw
        cases op <;> simp [Exec.acc?, hev, Op.writes] at hnw ⊢
      | own t' r0 j y =>
        obtain ⟨i1, n, rc', h3, h4, h5⟩ := own_pos hev
        obtain ⟨e0, j0, y0, h6, h7 | h7⟩ := hroot
        swap
        · simp [Exec.issueOf, hev] at h7
        subst h7
        rw [hev] at h6
        cases h6
        obtain ⟨-, rfl⟩ := Prod.mk.inj h3
        obtain rfl := Option.some.inj (hr.symm.trans h4)
        cases y with
        | acc b =>
          obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
          have hg := bare N hv hln (List.mem_of_getElem? h8)
          subst hg
          have hbw : b.op.writes = false := by
            rcases b with ⟨f, op⟩
            unfold Exec.Writes at hnw
            cases op <;> simp [Exec.acc?, hev, Op.writes, Op.mapR] at hnw ⊢
          rcases own_reads W.set N hv hln (List.mem_of_getElem? h8) (List.mem_of_getElem? h9) hbw (c := c) (o := o) (by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; exact h) with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, w0, _, _, _, rfl⟩ | ⟨a, n1, v, j1, rfl, h10, h11, h12⟩
          · cases hk
          · have := List.all_eq_true.1 special_kinds _ (List.mem_range.2 hlen)
            rw [hln] at this
            simp only [hk, Bool.not_true, Bool.false_or] at this; cases this
          · obtain ⟨o', -, h13, h14⟩ := W.set.own_inv t h12
            obtain ⟨rfl, rfl⟩ := sm_inj h14
            unfold spots' at hS
            rw [hln] at hS
            exact shut_no (hZ _ _ (apartB hil hp h24 (List.all_eq_true.1 hS (a, 4) (.head _)) h10)) (show 4 ≤ 16384 by decide) h11 h13 h1 h2 ho
        | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hw
    | true =>
    obtain ⟨rfl, h3⟩ := sm_special W.set N hv hln hk hh hm
    have hb := List.all_eq_true.1 bulks _ (List.mem_range.2 hlen)
    unfold bulkOk at hb
    rw [hln] at hb
    cases i' with
    | cpBulk dw sw dst src sz mb cm g =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hb⟩ := hb
      obtain ⟨vd, vs, hvd, hvs, h3⟩ := h3
      have hdw : dw = .cluster ∧ sw = .sp .global ∧ spanOk (W.pc t i) src sz = true := by
        rcases hb with rfl | ⟨⟨rfl, rfl⟩, hb⟩
        · exfalso
          rcases h3 with ⟨_, _, _, _, p, _, h4⟩ | ⟨_, v, j, _, _, _, h4⟩ <;> exact W.set.global_ne t h4
        · exact ⟨rfl, rfl, hb⟩
      obtain ⟨rfl, rfl, hb'⟩ := hdw
      rcases h3 with ⟨M, ps, h4, h5, p, h6, h7⟩ | ⟨q, v, j, rfl, h4, h5, h6⟩
      · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h7
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        have key : ∀ n, (dst, n) ∈ spots' (W.pc t i) → n ≤ 16384 → vd ≤ p.2 → p.2 < vd + n → False := fun n h13 h14 h15 h16 => by
          have h17 := List.all_eq_true.1 hS _ h13
          exact shut_no (hZ _ _ (apartB hil hp h24 h17 hvd)) h14 (show p.2 - vd < n by omega) (by omega : vd + (p.2 - vd) = adr c o) h1 h2 ho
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
            have pl : ∀ x, Lachesis.MegaMoe.place x = 2 ^ 42 + 2 ^ 18 * (x + 1) := fun _ => rfl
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
        rw [hln] at hM
        simp only [Bool.or_eq_true, decide_eq_true_eq, Option.all_some] at hM
        exact shut_no (hZ _ _ (apartB hil hp h24 (hM.resolve_left (by decide)) h4)) (by decide) h5 h11 h1 h2 ho
    | commit a m =>
      obtain ⟨q, vm, v, p, j, rfl, h4, h5, h6, h7, v', h8, h9⟩ := h3
      obtain ⟨c', o', h10, h11, h12, h13, h14⟩ := W.set.both_inv t h9
      obtain ⟨rfl, rfl⟩ := sm_inj h14
      rw [hln] at hM
      obtain ⟨tm, h15, h16⟩ := (Option.any_eq_true _ _).1 hM
      obtain ⟨σ, h17, -⟩ := tried hil hp h24 h16
      have h18 := rd_ok N.win N.lt32 N.on.2 h15
      rw [h5] at h18
      rw [← Option.some.inj h18, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h17
      have h19 : p < 2 := by by_contra h; rw [W.set.mapa_none t (by omega)] at h8; cases h8
      rw [W.set.hmap t _ _ h17.1 h19] at h8
      cases h8
      exact shut_map (hZ _ _ h17.2) h17.1 h19 h7 h13 h1 h2 ho
    | alloc a n =>
      obtain ⟨v, j, h4, h5, h6⟩ := h3
      obtain ⟨o', h7, h8, h9⟩ := W.set.own_inv t h6
      obtain ⟨rfl, rfl⟩ := sm_inj h9
      unfold spots' at hS
      rw [hln] at hS
      exact shut_no (hZ _ _ (apartB hil hp h24 (List.all_eq_true.1 hS (a, 4) (.head _)) h4)) (show 4 ≤ 16384 by decide) h5 h8 h1 h2 ho
    | stmatrix n tr a xs =>
      obtain ⟨told, mm, q, hq, f, off, ⟨v, pick, rest, so, ok, h4, h5⟩, h6, ⟨y, h7, h8⟩, h9, h10, j, h11, h12⟩ := h3
      simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨rfl, hn⟩, hx⟩, -⟩, -⟩ := hb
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
            unfold Exec.IsMemOp Exec.Writes Exec.Reads at hw; rw [h16] at hw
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
      have out : clearB lo hi 16 f.arg = true := hZ _ _ <| by
        rw [hln] at hM
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hM
        rcases hM with hb | ⟨h23, h24'⟩
        · rw [← h21] at hb; exact apartB h19 h20 (by omega) hb h22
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
      exact shut_no out (by decide) hoff (by rw [← Nat.add_assoc]; exact h14) h1 h2 ho
    | _ => exact h3.elim
end World
end Lachesis.MegaMoe
