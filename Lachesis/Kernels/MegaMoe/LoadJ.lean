import Kernels.MegaMoe.LoadG
import Kernels.MegaMoe.Store

/-! # Whose units read the stages -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A copy out of shared memory takes from below the stages; every other line that reads there by its units is the matrix unit's. -/
def srcOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk dw sw dst src sz _ cm gg) => g.isNone && cm.isNone && !gg && (decide (sw = .sp .global) || decide (sw = .sp .shared ∧ dw = .sp .global) && Nat.ble 24 p && ((rd (bankAt p) src).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble 1024 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24 + 4096) (1024 + 37888)) && match sz with
      | .bytes n => (rd (bankAt p) n).any fun t => sameT (strip t) (.lit 2048)
      | .tile [_] => (rd (bankAt p) dst).any fun t => sameT (strip t) (.lit 4398048870400)
      | _ => false) && (match sz with | .im2col .. => false | _ => true)
  | (_, .mma ..) | (_, .tcCp ..) => takeL.any (fun x => Nat.beq x.1 p) || within restL p
  | _ => true
theorem srcs_ok : ((List.range len).all srcOk) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
theorem src_num {v z j c o : Nat} (h1 : 1024 ≤ v % 2 ^ 24) (h2 : v % 2 ^ 24 + 4096 ≤ 1024 + 37888) (hz : z ≤ 4096) (h3 : v ≤ j) (h4 : j < v + z) (h5 : j = adr c o) (h6 : o < smBytes) : o < 37888 := by
  have hsm : smBytes = 205940 := rfl
  rw [adr_def] at h5; omega

namespace World
/-- **A unit that reads a stage is the matrix unit's**, of a line that `take_at` describes. -/
theorem read_line {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {n : Nat} {rc : Rec} (hr : (W.runs t)[n]? = some rc) (hp : W.Past t n) (hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1))) {un : List (Access Loc Nat .unit)} (h10 : un ∈ rc.unit) {b0 : Access Loc Nat .unit} (h11 : b0 ∈ un) (hw : b0.op.writes = false) {c o : Nat} (hm : sm c o ∈ b0.fp) (ho : 37888 ≤ o) :
    ∃ δ, (W.pc t n, δ) ∈ takeL := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  cases hk : special (line (W.pc t n)).2 with
  | false => rw [unit_writes hr hv hk h10 h11] at hw; cases hw
  | true =>
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t n) = (g, i') := ⟨_, _, rfl⟩
  have hln' : line (W.st t n).pc = (g, i') := hln
  have hlt : W.pc t n < len := N.lt
  have hkk := List.all_eq_true.1 special_kinds _ (List.mem_range.2 hlt)
  have hw0 := List.all_eq_true.1 wr_forms _ (List.mem_range.2 hlt)
  have hg0 := List.all_eq_true.1 special_plain _ (List.mem_range.2 hlt)
  have hs := List.all_eq_true.1 srcs_ok _ (List.mem_range.2 hlt)
  unfold srcOk at hs
  rw [hk] at hkk hg0
  rw [hln] at hkk hw0 hg0 hs
  simp only [Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at hkk hg0
  subst hg0
  have meets : rc.unit = [] → False := fun h => by rw [h] at h10; cases h10
  have ours : (takeL.any (fun x => Nat.beq x.1 (W.pc t n)) || within restL (W.pc t n)) = true → ∃ δ, (W.pc t n, δ) ∈ takeL := fun h => by
    rw [rest_no hi hp, Bool.or_false] at h
    obtain ⟨⟨p, δ⟩, h1, h2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h2; exact ⟨δ, h2 ▸ h1⟩
  cases i' with
  | mma => exact ours hs
  | tcCp => exact ours hs
  | cpBulk dw sw dst src sz mb cm gg =>
    exfalso
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true', ble_dec] at hs
    obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, hb⟩, hsz⟩ := hs
    obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, hvd, hvs, -, hps, hls, -, -, hsg, rfl⟩ := N.rec_bulk hln' hv (by
      cases sz with
      | bytes n => exact .inl ⟨n, rfl⟩
      | im2col => cases hsz
      | tile bs =>
        refine .inr fun v hv' => ?_
        have := tile_map hi (told' TN hi hp).named hln
        unfold TState.num at this
        rwa [hv'] at this)
    rw [List.mem_singleton.1 h10] at h11
    have hb0 : b0 = ⟨ls, .read .weak (.feed .src) u0⟩ := by
      rcases List.mem_append.1 h11 with h11 | h11
      · rcases List.mem_append.1 h11 with h11 | h11
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
          rcases h11 with rfl | rfl
          · rfl
          · cases hw
        · exfalso
          rw [Option.mem_toList] at h11
          cases vm with
          | none => cases hsg; cases h11
          | some m =>
            simp only [Option.mapM_some, Option.bind_eq_bind] at hsg
            obtain ⟨l1, h12, rfl⟩ := Option.map_eq_some_iff.1 hsg
            obtain ⟨l2, -, rfl⟩ := Option.map_eq_some_iff.1 h12
            cases h11; cases hw
      · split at h11
        · cases h11
        · rw [List.mem_singleton.1 h11] at hw; cases hw
    subst hb0
    rcases hb with rfl | ⟨⟨⟨⟨rfl, rfl⟩, h24⟩, hb⟩, hz⟩
    · obtain ⟨a, -, h12⟩ := mapM_mem hls _ hm
      exact W.set.global_ne t h12
    · obtain ⟨a, h13, h12⟩ := mapM_mem hls _ hm
      obtain ⟨o1, h14, h15, h16⟩ := W.set.own_inv t h12
      obtain ⟨rfl, rfl⟩ := sm_inj h16
      obtain ⟨tm, h18, h19⟩ := (Option.any_eq_true _ _).1 hb
      obtain ⟨σ, h20, -⟩ := tried hi hp h24 h19
      have h21 := rd_ok N.win N.lt32 N.on.2 h18
      rw [hvs] at h21
      rw [← Option.some.inj h21] at h20
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h20
      have lit : ∀ {q : Src Nat} {m : Nat}, ((rd (bankAt (W.pc t n)) q).any fun t => sameT (strip t) (.lit m)) = true → (W.st t n).val (env k d t) q = some m := fun h => by
        obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
        rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
      suffices h : ∃ z, z ≤ 4096 ∧ vs ≤ a ∧ a < vs + z by
        obtain ⟨z, h1, h2, h3⟩ := h
        have := src_num h20.1 h20.2 h1 h2 h3 h15 h14
        omega
      cases sz with
      | im2col => cases hsz
      | bytes n =>
        unfold Env.copies at hps
        obtain ⟨kv, hk1, hps⟩ := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        rw [lit hz] at hk1; cases hk1
        cases hps
        obtain ⟨p, h26, h27⟩ := List.mem_filterMap.1 h13
        obtain ⟨j, h28, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h26).1
        cases h27
        exact ⟨2048 % 2 ^ 32, by decide, Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.1 h28) _⟩
      | tile bs =>
        match bs, hz, hps with
        | [cs], hz, hps =>
          have hvd' := lit hz
          rw [hvd] at hvd'
          rw [Env.copies_tile] at hps
          obtain ⟨cs', -, hps⟩ := bind_iff.1 hps
          obtain ⟨m, h22, hps⟩ := bind_iff.1 hps
          obtain ⟨_, -, hps⟩ := bind_iff.1 hps
          rw [ite_eq_right (by decide)] at hps
          obtain ⟨_, h23, hps⟩ := bind_iff.1 hps
          obtain ⟨l0, h23⟩ := Option.isSome_iff_exists.1 (guard_iff.1 h23).1
          obtain ⟨qs, h25, hps⟩ := bind_iff.1 hps
          cases hps
          obtain ⟨p, h26, h27⟩ := List.mem_filterMap.1 h13
          obtain ⟨⟨g1, a1⟩, h28, h29⟩ := List.mem_filterMap.1 (List.mem_filter.1 h26).1
          obtain ⟨g2, -, rfl⟩ := Option.map_eq_some_iff.1 h29
          cases h27
          obtain ⟨h30, h31⟩ := tile_room h25 (own128 W.set h23) _ h28
          obtain ⟨m', hm', -, h32, -⟩ := mid_map (k := k) (C := C)
          have htm := Setup.tmap (t := t) W.set hm'
          rw [ite_eq_right (by decide), Option.some.inj hvd', show (4398048870400 : Nat) = 2 ^ 42 + 2359296 by norm_num, htm] at h22
          cases h22
          exact ⟨_, h32.trans (by decide), h30, h31⟩
        | [], hz, _ => cases hz
        | _ :: _ :: _, hz, _ => cases hz
  | commit a m =>
    exfalso
    cases m with
    | none => cases hw0
    | some m =>
      obtain ⟨_, _, _, -, -, h12, -⟩ := N.rec_commit hln' hv
      obtain ⟨⟨⟨dw, ad⟩, u⟩, -, h13⟩ := mapM_mem h12 _ h10
      obtain ⟨_, -, h13⟩ := bind_iff.1 h13
      obtain ⟨_, -, h13⟩ := bind_iff.1 h13
      cases h13
      rw [List.mem_singleton.1 h11] at hw; cases hw
  | tcLd sh pk ds a o1 hh0 =>
    exfalso
    cases pk with
    | true => cases hw0
    | false =>
    obtain ⟨v, ls, u, r1, -, h12, rfl, -⟩ := N.rec_tcLd hln' hv
    rw [List.mem_singleton.1 h10] at h11
    obtain ⟨⟨l, _⟩, h13, rfl⟩ := List.mem_map.1 h11
    unfold Env.tcCells at h12
    obtain ⟨a', -, h14⟩ := mapM_mem h12 _ (List.fst_mem_of_mem_zipIdx h13)
    split at h14
    · exact tmem_ns h14 _ _ (List.mem_singleton.1 hm).symm
    · cases h14
  | stmatrix n' tr a xs =>
    obtain ⟨_, _, _, _, _, _, -, h12, -⟩ := N.rec_stm hln' hv
    exact (meets (meet_unit h12)).elim
  | alloc a n' =>
    obtain ⟨told, pick, h⟩ := N.step_of hln' hv
    simp only [Instr.step] at h
    iterate 6 (obtain ⟨_, -, h⟩ := bind_iff.1 h)
    obtain ⟨rs, -, h1⟩ := tcStep_iff h
    exact (meets (meet_unit h1)).elim
  | dealloc a n' =>
    obtain ⟨told, pick, h⟩ := N.step_of hln' hv
    simp only [Instr.step] at h
    iterate 4 (obtain ⟨_, -, h⟩ := bind_iff.1 h)
    obtain ⟨rs, -, h1⟩ := tcStep_iff h
    exact (meets (meet_unit h1)).elim
  | prefetchMap a =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln' hv
    simp only [Instr.step] at h1
    obtain ⟨_, -, h1⟩ := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := bind_iff.1 h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    exact (meets (by rw [← h1])).elim
  | _ => cases hkk
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.read_line
