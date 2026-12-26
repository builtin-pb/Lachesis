import Kernels.FA4Causal.KeepOff

/-! # All lines but a few miss the scheduler's words: the proof -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s z : State} {r : Rec}

/-! ## Tiles and products -/

/-- Whatever its place, a tile's bytes in shared memory are the 16 KiB from its address on. -/
theorem tile_shared (q : Call) {base cols rows row head batch sh : Nat} {cs : List Int} {ps : List (Option Nat × Nat)} (h : (q.view base cols rows row head batch).bytes cs sh = some ps) (hsh : sh % 128 = 0) : ∀ p ∈ ps, sh ≤ p.2 ∧ p.2 < sh + 16384 := by
  unfold Tmap.bytes at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨a0, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl : (⟨cols, 2, 64, 1⟩ : Axis) = a0 := Option.some.inj ha
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  intro p hp
  obtain ⟨⟨qs, i⟩, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  have hb := List.mem_range.1 hb
  change b < 2 at hb
  have hq : (qs, i) ∈ _ := hq
  rw [show (q.view base cols rows row head batch).axes = [⟨cols, 2, 64, 1⟩, ⟨rows, row, 128, 1⟩, ⟨q.heads, head, 1, 1⟩, ⟨q.batches, batch, 1, 1⟩] from rfl, box_eq cols rows row head batch q.heads q.batches] at hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨e, he, hq⟩ := List.mem_map.1 hq
  cases hq
  rw [List.mem_range] at hr he
  have hpitch : (q.view base cols rows row head batch).pitch = 128 := by simp [Tmap.pitch, Call.view]
  dsimp only
  rw [hpitch, show (q.view base cols rows row head batch).span / (q.view base cols rows row head batch).atom = 8 from (show (128 : Nat) / 16 = 8 from rfl), show (q.view base cols rows row head batch).atom = 16 from rfl, show (q.view base cols rows row head batch).pad = 0 from rfl]
  have e1 : (64 * r + e) / ((64 + 1 - 1) / 1) = r := by rw [show (64 + 1 - 1) / 1 = 64 from rfl]; omega
  have e2 : (64 * r + e) % ((64 + 1 - 1) / 1) = e := by rw [show (64 + 1 - 1) / 1 = 64 from rfl]; omega
  rw [e1, e2]
  have e3 : sh + r * 128 + e * (2 + 0) + b = 128 * (sh / 128 + r) + (2 * e + b) := by omega
  rw [e3, xor_split (by omega) (by omega)]
  have : (2 * e + b) ^^^ (128 * (sh / 128 + r) + (2 * e + b)) / 128 % 8 * 16 < 2 ^ 7 := Nat.xor_lt_two_pow (by omega) (by omega)
  omega

theorem map_known (h : Setup k d q) {n : Nat} (hn : n = mapAt 0 ∨ n = mapAt 1 ∨ n = mapAt 2 ∨ n = mapAt 3) : ∃ base cols rows row head batch, (env k d t).tmap n = some (q.view base cols rows row head batch) := by
  rcases hn with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, h.tmap t rfl⟩

/-- The thread's environment with shared and Tensor Memory alone. -/
def nearEnv (ev : Env Reg Loc) : Env Reg Loc := { ev with locate := fun w al n => match w with | .sp .tmem | .sp .shared => ev.locate w al n | _ => none, bar := fun _ => .alloc 0 1 }

theorem mma_clear (h : Setup k d q) {kd : MmaKind} {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)} {sc : Option ((Src Reg × Nat) × (Src Reg × Nat))} {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick (.mma kd rd o ra aT rb ri ms sc en) = some (r, z)) : Clear t.1 r := by
  -- no access is at a barrier
  have hF : Warp.Fp (Warp.Placed (nearEnv (env k d t)) (.mma kd rd o ra aT rb ri ms sc en)) (nearEnv (env k d t)) s (Instr.maskAt (nearEnv (env k d t)) s (.mma kd rd o ra aT rb ri ms sc en)) r := by
    refine Warp.instr_fp (told := told) (pick := pick) (s' := z) (show (nearEnv (env k d t)).pair = none from no_pair h) ?_
    rw [← hs]
    have e1 : (nearEnv (env k d t)).sides = some [.own] := by unfold Env.sides; rw [show (nearEnv (env k d t)).pair = none from no_pair h]
    simp only [Instr.step, e1, sides_eq h, Option.bind_eq_bind, Option.bind_some]
    rfl
  have bar : ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, ∀ b, l ≠ .bar t.1 b := fun u hu a ha l hl b => by
    rcases hF.1 u hu a ha l hl with ⟨w, al, n, hl, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
    · simp only [nearEnv] at hl
      split at hl
      · exact (tmem_else hl).2 _ _
      · obtain ⟨c, p, rfl⟩ := shared_byte h (.inl rfl) hl; rw [sm_eq]; nofun
      · cases hl
    · nofun
    · change Loc.cround _ _ ≠ _; nofun
    · rw [show (nearEnv (env k d t)).alloc = (env k d t).alloc from rfl, alloc_eq h] at hl; cases hl; nofun
    · change some (Loc.wg _ _) = _ at hl; cases hl; nofun
  simp only [Instr.step, sides_eq h, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨x, -, ss, rfl, _, -, f, -, us, hus, rfl, -⟩ := hs
  refine ⟨fun st hst a ha => ?_, fun u hu a ha l hl => ⟨bar u hu a ha l hl, fun hw => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hst; simp at ha
  · obtain ⟨j, -, hu⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hu
    obtain ⟨rs, -, c, hc, ds, hds, rfl⟩ := hu
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨⟨⟨fp, op⟩, j'⟩, -, rfl⟩ := List.mem_map.1 ha; cases hw
    · split at ha
      · cases ha
      · obtain rfl := List.mem_singleton.1 ha
        have hc := List.mem_singleton.1 (List.mem_of_getElem? hc)
        subst hc
        unfold Env.mmaCells at hds
        obtain ⟨_, -, hl⟩ := mapM_mem hds l hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
        obtain ⟨l', hl, e⟩ := hl
        cases e
        exact (tmem_else hl).mildU (c := t.1) (wr := true) |>.2 rfl

theorem meet_unit {ev : Env Reg Loc} {i : Instr Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State} (h : meetStep ev s i x ord told pick rest s' ok = some (r, z)) : r.unit = [] := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
  cases MeetOk s told.ins && ok <;> cases s' <;> rfl

theorem bar_id {b : Src Reg} {i : Nat} (hi : i < 16) (hb : s.val (env k d t) b = some i) : s.barId (env k d t) b = some ⟨i, hi⟩ := by
  have : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  simp only [TState.barId, hb, Option.bind_eq_bind, Option.bind_some, this, hi, ↓reduceDIte]

theorem bar_clear (h : Setup k d q) {p v : Nat} (hv : v < 3) (hk : Known p t.2.val v s.regs) (hx : (zone p).has t.2.val = true) {b n : Src Reg} {f : BarForm Reg} (hc : (addrs p b fun y => Nat.blt y 16 && !Nat.beq y 0 && !Nat.beq y 2) = true) (hf : f = .sync ∨ f = .arrive)
    {told : Told} {pick : Pick} (hs : Instr.step (env k d t) s told pick (.bar b n f) = some (r, z)) : Clear t.1 r := by
  obtain ⟨i, vb, h1⟩ := addrs_at h hv hk hx hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true, nbeq] at h1
  obtain ⟨⟨h1, h2⟩, h3⟩ := h1
  have at_ {wr : Bool} : Mild t.1 (.bar t.1 ⟨i, h1⟩) wr := ⟨fun p e => by rw [sm_eq] at e; simp at e, by simpa [Fin.ext_iff] using h2, by simpa [Fin.ext_iff] using h3⟩
  let P : Ev Loc → Prop := fun e => ∀ a, e = .acc a → ∀ l ∈ a.fp, Mild t.1 l a.op.writes
  have tail {w : Bool} {m : Nat × Option AluOp} {y c wt : Nat} {u v : Val} : ∀ e ∈ (barEvs ((env k d t).bar ⟨i, h1⟩) m y c wt w u v).flatten, P e := fun e he a ha l hl => by
    subst ha
    obtain ⟨st, hst, he⟩ := List.mem_flatten.1 he
    unfold barEvs at hst
    rcases List.mem_append.1 hst with hst | hst
    · obtain rfl := List.mem_singleton.1 hst; cases List.mem_singleton.1 he
      obtain rfl := List.mem_singleton.1 hl; exact at_
    · split at hst
      · obtain rfl := List.mem_singleton.1 hst; cases List.mem_singleton.1 he
        obtain rfl := List.mem_singleton.1 hl; exact at_
      · cases hst
  have sync {j : Instr Reg} {x : Nat} {o : Bool} : ∀ e ∈ (syncEvs (env k d t) s (j.maskAt (env k d t) s) x o told).flatten, P e := fun e he a ha l hl => by
    subst ha
    simp only [syncEvs, meetEv, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Ev.acc.injEq, false_or] at he
    rcases he with rfl | rfl <;> (rw [List.mem_singleton.1 hl]; exact (meet_else (k := k) (d := d) (t := t) _ _).mild)
  have fin {j : Instr Reg} {x : Nat} {o ok : Bool} {rest : List (List (Ev Loc))} {s' : Option State} (hs : meetStep (env k d t) s j x o told pick rest s' ok = some (r, z)) (hr : ∀ e ∈ rest.flatten, P e) : Clear t.1 r :=
    ⟨fun st hst a ha l hl => meetStep_own hs sync hr (fun _ e => by cases e) _ (List.mem_flatten.2 ⟨st, hst, ha⟩) a rfl l hl, by rw [meet_unit hs]; simp⟩
  simp only [Instr.step, bar_id h1 vb, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
  obtain ⟨_, rfl, _, -, _, -, hs⟩ := hs
  rcases hf with rfl | rfl <;> (simp only [Option.pure_def, Option.bind_some] at hs; exact fin hs tail)

/-! ## Every line but the special ones -/

theorem clear_step (h : Setup k d q) {p v : Nat} (hv : v < 3) (hk : Known p t.2.val v s.regs) (hx : (zone p).has t.2.val = true) {i : Instr Reg} (hc : clearAt p i = true) {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick i = some (r, z)) : Clear t.1 r := by
  -- one or two stages of accesses to the same eight bytes
  have word {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {wr : Bool} {n A : Nat} {ls : Fp} (ho : off wr n A = true) (hl : (env k d t).bytes w 8 n A = some ls) : ∀ l ∈ ls, ∀ b, (b = true → wr = true) → Mild t.1 l b ∧ MildU t.1 l b := fun l hm b hb => by
    obtain ⟨j, hj, hl⟩ := bytes_at hl l hm
    obtain ⟨p, rfl, h1, h2⟩ := off_at h hw ho hj hl
    exact ⟨mild_of h1 fun e => h2 (hb e), mildU_of h1 fun e => h2 (hb e)⟩
  unfold clearAt at hc
  split at hc
  · -- a tile stored
    rename_i dst src cs
    obtain ⟨y, h1, h2⟩ := opt_any hc
    rw [nbeq] at h2; subst h2
    have vd := rowS_known (t := t) h hk (ok_fixed _ v) h1
    obtain ⟨b, c, rw_, ro, he, ba, hm⟩ := map_known (t := t) h (n := mapAt 3) (.inr (.inr (.inr rfl)))
    obtain ⟨m, ps, ls, ld, u, -, -, hls, hld, rfl, -⟩ := step_cpTileStore (by rw [TState.num_of_val vd, hm]; rfl) hs
    refine ⟨fun st hst a ha => by obtain rfl := List.mem_singleton.1 hst; simp at ha, fun us hu a ha l hl => ?_⟩
    obtain rfl := List.mem_singleton.1 hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · obtain ⟨n, -, hl⟩ := mapM_mem hls l hl
      obtain ⟨c, p, rfl⟩ := shared_byte h (.inl rfl) hl
      exact ⟨fun b => by rw [sm_eq]; nofun, fun hw => by cases hw⟩
    · obtain ⟨n, -, hl⟩ := mapM_mem hld l hl
      exact (heap_else h hl).mildU
  · -- a tile brought
    rename_i dst src cs mb
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    obtain ⟨y, h1, h4⟩ := opt_any h1
    simp only [Bool.or_eq_true, nbeq] at h4
    have vs := rowS_known (t := t) h hk (ok_fixed _ v) h1
    obtain ⟨A, va, h5⟩ := addrs_at h hv hk hx h2
    obtain ⟨B, vb, h6⟩ := addrs_at h hv hk hx h3
    rw [Bool.and_eq_true, nbeq] at h5
    obtain ⟨b, c, rw_, ro, he, ba, hm⟩ := map_known (t := t) h (n := y) (by omega)
    obtain ⟨m, ps, ls, ld, lf, lm, u, w, hm', hps, hls, hld, hlf, hlm, rfl, -⟩ := step_cpTile (by rw [TState.num_of_val vs, hm]; rfl) hs
    rw [TState.num_of_val vs, hm] at hm'; cases hm'
    rw [TState.num_of_val va] at hps
    rw [TState.num_of_val vb] at hlm
    have sh : ∀ {qs : List (Option Nat × Nat)} {fp : Fp}, (∀ p ∈ qs, p ∈ ps) → qs.mapM (fun p => (env k d t).locate (.sp .shared) 1 p.2) = some fp → ∀ l ∈ fp, MildU t.1 l true := fun {qs fp} hq hf l hl => by
      obtain ⟨p, hp, hl⟩ := mapM_mem hf l hl
      obtain ⟨g1, g2⟩ := tile_shared q hps h5.1 p (hq p hp)
      rw [show p.2 = A + (p.2 - A) by omega] at hl
      obtain ⟨p', rfl, g3, g4⟩ := off_at h (.inl rfl) h5.2 (by omega) hl
      exact mildU_of g3 g4
    refine ⟨fun st hst a ha => by obtain rfl := List.mem_singleton.1 hst; simp at ha, fun us hu a ha l hl => ?_⟩
    obtain rfl := List.mem_singleton.1 hu
    rcases List.mem_append.1 ha with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · obtain ⟨n, -, hl⟩ := mapM_mem hls l hl
        exact (heap_else h hl).mildU
      · exact sh (fun p hp => (List.mem_filter.1 hp).1) hld l hl
      · exact (word (.inl rfl) h6 hlm l hl _ fun _ => rfl).2
    · split at ha
      · cases ha
      · obtain rfl := List.mem_singleton.1 ha
        exact sh (fun p hp => (List.mem_filter.1 hp).1) hlf l hl
  -- the words that one address gives
  · rename_i a c
    obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
    exact (word (.inl rfl) h1 hl l hm _ fun _ => rfl).1
  · obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, _, -, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
    exact (word (.inl rfl) h1 hl l hm _ fun _ => rfl).1
  · obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, _, -, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
    exact (word (.inr rfl) h1 hl l hm _ fun _ => rfl).1
  · obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.mapM_none, Option.pure_def, Env.dests_none, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, us, ⟨u, ⟨ls, hl, rfl⟩, rfl⟩, rfl, -⟩ := hs
    refine ⟨fun st hst a ha => by obtain rfl := List.mem_singleton.1 hst; simp at ha, fun us hu a ha l hm => ?_⟩
    obtain rfl := List.mem_singleton.1 hu
    obtain rfl := List.mem_singleton.1 ha
    exact (word (.inr rfl) h1 hl l hm _ fun _ => rfl).2
  · obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, _, -, _, -, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> (simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha; exact (word (.inl rfl) h1 hl l hm _ fun _ => rfl).1)
  · obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, loadStep, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, j⟩, hf, ha⟩ := List.mem_map.1 ha
    cases ha
    obtain ⟨j, hj, hl⟩ := elems_at hl fp (List.fst_mem_of_mem_zipIdx hf) l hm
    obtain ⟨p, rfl, h2, h3⟩ := off_at h (.inl rfl) h1 hj hl
    exact mild_of h2 nofun
  · obtain ⟨A, va, h1⟩ := addrs_at h hv hk hx hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, j⟩, hf, ha⟩ := List.mem_map.1 ha
    cases ha
    obtain ⟨j, hj, hl⟩ := elems_at hl fp (List.of_mem_zip hf).1 l hm
    obtain ⟨p, rfl, h2, h3⟩ := off_at h (.inl rfl) h1 hj hl
    exact mild_of h2 h3
  · exact bar_clear h hv hk hx hc (.inl rfl) hs
  · exact bar_clear h hv hk hx hc (.inr rfl) hs
  · exact mma_clear h hs
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, rfl, -⟩ := hs
    exact .nil
  · exact easy_clear h hc hs
end Lachesis.FA4Causal
