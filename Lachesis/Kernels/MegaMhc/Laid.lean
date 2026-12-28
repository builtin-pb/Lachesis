import Kernels.MegaMhc.SharedSafe
import Kernels.MegaMhc.Stores

/-! # What has been put in the shared array

Who waits for a slot's phase finds what fills the slot there: a copy that signals the phase (`Ways.fill_there`), with each byte of its box (`Ways.fill_laid`), or a store of a lane before its warp's barrier (`Ways.lane_there`, `Ways.lane_stored`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {v : Threads S} {j : Nat} {y : Tag × Spot} {it : Item}

/-- **The issue of a copy into the array is there** for who has waited for the phase that the copy signals. -/
theorem fill_there (B : W.Begun) (hy : W.tag v j = some y) (hit : it ∈ y.1.log.items) {b : Buf} {o q : Nat} {a : Box} (hp : it.place = some (.fill b o q a)) :
    W.Reaches (fun _ => ∃ i0, X.H.ev i0 = .own v (v, W.base v j + it.o) 0 (.issue .bulkMb)) v (1024 + q) (W.arrs v (1024 + q) (W.base v j + it.o)) := by
  intro u' hκ hc i0 lt0 e' i' k' z' h' hi _
  have lt := lt0.trans_le (W.cnt_mono u' (1024 + q) hi).2
  have hm : W.Marks v (W.base v j + it.o) ⟨it.o, 1024 + q, .cp b.box⟩ := ⟨j, y, hy, fill_mark (W.tag_ok v hy) hit hp, rfl⟩
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h'
  obtain ⟨iq, h1, m', b', q', h2, h3, h4, h5, h6⟩ := W.hop_there u' (w := ⟨v.1, v.2.1.val, 1024 + q⟩) hκ hc (Nat.zero_lt_of_lt lt) le_rfl (List.getElem?_eq_some_iff.1 hr).1.le (Run.here h')
  have hf : (parts (1024 + q))[(W.cnt v (1024 + q) (W.base v j + it.o)).c]? = some b.box := W.form v hm rfl
  have hs : W.seatOf v (W.base v j + it.o) ⟨it.o, 1024 + q, .cp b.box⟩ = count (1024 + q) + (W.cnt v (1024 + q) (W.base v j + it.o)).c := rfl
  obtain ⟨s, ⟨u, ia, n, g1, g2, g3, g4, g5, g6, g7, g8⟩, -⟩ := B.heard h6 lt (p := W.seatOf v (W.base v j + it.o) ⟨it.o, 1024 + q, .cp b.box⟩) (by have := (List.getElem?_eq_some_iff.1 hf).1; rw [hs]; simp only; omega)
  have g3 : n.a = 1024 + q := g3
  obtain ⟨rfl, rfl, rfl⟩ := W.seat_step g1.symm g2.symm g3.symm hm g4 rfl g5 (by rw [g3]; exact g6) g7
  obtain ⟨is, v', g9, -⟩ := g8
  exact ⟨is, g9⟩

/-- **A copy lays each byte of its box**: the buffer's, or zero. -/
theorem fill_laid (hy : W.tag v j = some y) (hit : it ∈ y.1.log.items) {b : Buf} {o q : Nat} {a : Box} (hp : it.place = some (.fill b o q a)) {i0 : X.E} (hi0 : X.H.ev i0 = .own v (v, W.base v j + it.o) 0 (.issue .bulkMb)) {n : Nat} (hn : n < b.box) :
    ∃ e, W.Use e v j y it (.fill b o q a) true ∧ X.H.Writes e ∧ X.H.In e (sm ⟨S, v.1⟩ v.2.1 (put b o n)) := by
  have hwho := Who.at_of (W.fits v).w hy
  obtain ⟨r0, -, hr0, -⟩ := Run.own_pos hi0
  obtain ⟨r, hr, w, w', rfl⟩ := W.record_at hy hwho hit hp (List.getElem?_eq_some_iff.1 hr0).1 (Run.here hi0)
  have go : ∀ {j' : Nat} {ls : List Loc} {op : Op Nat .unit}, (((tileRec (((List.range b.box).filterMap (b.at (Job.rows ⟨S, v.1⟩) (a.coords v.2.1.val y.2.d))).map (gl ⟨S, v.1⟩ b)) (((List.range b.box).filter fun u => (b.at (Job.rows ⟨S, v.1⟩) (a.coords v.2.1.val y.2.d) u).isSome).map fun u => sm ⟨S, v.1⟩ v.2.1 (put b o u)) (mb ⟨S, v.1⟩ v.2.1 q)
      (((List.range b.box).filter fun u => (b.at (Job.rows ⟨S, v.1⟩) (a.coords v.2.1.val y.2.d) u).isNone).map fun u => sm ⟨S, v.1⟩ v.2.1 (put b o u)) b.box w w').unit[0]?).bind (·[j']?) = some ⟨ls, op⟩) → op.writes = true → sm ⟨S, v.1⟩ v.2.1 (put b o n) ∈ ls →
      ∃ e, W.Use e v j y it (.fill b o q a) true ∧ X.H.Writes e ∧ X.H.In e (sm ⟨S, v.1⟩ v.2.1 (put b o n)) := by
    intro j' ls op h1 h2 h3
    obtain ⟨e, i2, b2, k1, k2, nm, k3⟩ := X.units hi0 hr (u := 0) (j' := j') h1 (by unfold ownAt; rw [hr]; rfl)
    injection k3 with k3 k4
    have hwr : X.H.Writes e := by
      have k5 : (b2.op.mapR nm).writes = true := by rw [k4]; revert h2; cases op <;> exact id
      simp only [Exec.Writes, Exec.acc?, k1]
      obtain ⟨fp, op'⟩ := b2
      cases op' <;> first | (cases k5; done) | rfl
    exact ⟨e, ⟨hy, hwho, hit, hp, .inr ⟨_, _, _, k1, k2⟩, iff_of_true rfl hwr⟩, hwr, by rw [Exec.In, Exec.fp_unit k1, k3]; exact List.mem_map.2 ⟨_, h3, byte_sm (k := ⟨S, v.1⟩) ..⟩⟩
  cases hc : b.at (Job.rows ⟨S, v.1⟩) (a.coords v.2.1.val y.2.d) n with
  | some g => exact go (j' := 1) (by simp only [tileRec]; rfl) rfl (List.mem_map.2 ⟨n, List.mem_filter.2 ⟨List.mem_range.2 hn, Option.isSome_iff_exists.2 ⟨_, hc⟩⟩, rfl⟩)
  | none =>
    have hm : sm ⟨S, v.1⟩ v.2.1 (put b o n) ∈ ((List.range b.box).filter fun u => (b.at (Job.rows ⟨S, v.1⟩) (a.coords v.2.1.val y.2.d) u).isNone).map fun u => sm ⟨S, v.1⟩ v.2.1 (put b o u) := List.mem_map.2 ⟨n, List.mem_filter.2 ⟨List.mem_range.2 hn, Option.isNone_iff_eq_none.2 hc⟩, rfl⟩
    refine go (j' := 3) ?_ (op := .write .weak 0) rfl hm
    simp only [tileRec, List.getElem?_cons_zero, Option.bind_some]
    rw [ite_eq_right (by intro h; rw [List.isEmpty_iff.1 h] at hm; cases hm)]; rfl

/-- A box covers its bytes. -/
theorem put_onto {b : Buf} {o m : Nat} (ho : o % 128 = 0) (h1 : o ≤ m) (h2 : m < o + b.box) : ∃ n < b.box, put b o n = m := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hy := mix_lt (x := (o + w) / 128) b
  have h3 : b.box % 128 = 0 := by cases b <;> rfl
  have h4 := xor_low (x := w) hy
  have h5 : w % 128 ^^^ (o + w) / 128 % b.mix * 16 < 128 := Nat.xor_lt_two_pow (n := 7) (Nat.mod_lt w (by norm_num)) hy
  refine ⟨w ^^^ (o + w) / 128 % b.mix * 16, by omega, ?_⟩
  unfold put
  rw [show (o + (w ^^^ (o + w) / 128 % b.mix * 16)) / 128 = (o + w) / 128 by omega, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

set_option maxRecDepth 100000 in
private theorem fills_all : (Tag.all.all fun t => match t with
    | .res _ _ => (List.range 4).all fun k => (t.log.items.any fun it => match it.place with | some (.fill b o q (.big k' z)) => decide (b = .residual) && Nat.beq o (32768 * k) && Nat.beq q (226304 + 8 * k) && Nat.beq k' k && z | _ => false) &&
        t.log.items.any fun it => match it.place with | some (.fill b o q (.big k' z)) => decide (b = .x) && Nat.beq o (131072 + 8192 * k) && Nat.beq q (226304 + 8 * k) && Nat.beq k' k && !z | _ => false
    | .fn _ => (List.range 4).all fun k => (List.range 2).all fun h => t.log.items.any fun it => match it.place with | some (.fill b o q (.wt k' h')) => decide (b = .fn) && Nat.beq o (163840 + 24576 * (k % 2) + 12288 * h) && Nat.beq q (226400 + 8 * (k % 2)) && Nat.beq k' k && Nat.beq h' h | _ => false
    | .coef true false q => [Buf.pre, .post, .comb].all fun b => t.log.items.any fun it => match it.place with | some (.fill b' o q' .next) => decide (b' = b) && Nat.beq o (b.slots + b.box * ((q + 1) % 2)) && Nat.beq q' (226528 + 8 * ((q + 1) % 2)) | _ => false
    | .go 3 0 => [Buf.pre, .post, .comb].all fun b => t.log.items.any fun it => (match it.place with | some (.fill b' o q' .first) => decide (b' = b) && Nat.beq o b.slots && Nat.beq q' 226528 | _ => false) && Nat.beq (Cnt.run (1024 + 226528) ⟨0, 0, 0⟩ (upto t.marks it.o)).a 0
    | _ => true) = true := by decide +kernel

/-- **What fills a slot is there** for a use of the slot's next rank: the copy of that rank, `copyAt`, with the byte. -/
theorem copy_there (B : W.Begun) {κ : Fin S.launches.length} {c o r : Nat} (ho : o < 225280) (hr : r % (roundOf o).length = 0) {u' : Threads S} (h1 : u'.1 = κ) (h2 : u'.2.1.val = c) (hs : (copyAt o r).1 < (if o < 212992 then 7 else 6) + (W.who u').splits) {Q : X.E → Prop} {e : X.E} (R : W.Rank Q e u' (roundOf o) (r + 1)) :
    ∃ (x : X.E) (u : Threads S) (j : Nat) (y : Tag × Spot) (it : Item) (p : Place), W.Use x u j y it p true ∧ u.1 = κ ∧ u.2.1.val = c ∧ (W.who u).el = true ∧ (j + (W.who u).skip, (W.who u).w, p) = copyAt o r ∧ X.H.Writes x ∧ X.H.In x (sm ⟨S, κ⟩ c o) := by
  subst h1 h2
  -- the maker's leg has the copy, in the phase
  have go : ∀ {w i : Nat} {b : Buf} {s q : Nat} {a : Box}, w < 4 → copyAt o r = (i, w, .fill b s q a) → s % 128 = 0 → s ≤ o → o < s + b.box → (roundOf o).getD ((r + 1) % (roundOf o).length) 0 = 1024 + q →
      (∀ {v : Threads S}, v.1 = u'.1 → v.2.1.val = u'.2.1.val → (W.who v).w = w → (W.who v).el = true → ∃ j y it, W.tag v j = some y ∧ j + (W.who v).skip = i ∧ it ∈ y.1.log.items ∧ it.place = some (.fill b s q a) ∧ W.arrs v (1024 + q) (W.base v j + it.o) ≤ r / (roundOf o).length) →
      ∃ (x : X.E) (u : Threads S) (j : Nat) (y : Tag × Spot) (it : Item) (p : Place), W.Use x u j y it p true ∧ u.1 = u'.1 ∧ u.2.1.val = u'.2.1.val ∧ (W.who u).el = true ∧ (j + (W.who u).skip, (W.who u).w, p) = copyAt o r ∧ X.H.Writes x ∧ X.H.In x (sm ⟨S, u'.1⟩ u'.2.1 o) := by
    intro w i b s q a hw hc h128 h3 h4 hy H
    obtain ⟨v, v1, v2, v3, v4⟩ := W.maker_there (κ := u'.1) u'.2.1 (w := w) (by omega)
    obtain ⟨j, y, it, g1, g2, g3, g4, g5⟩ := H v1 v2 v3 v4
    obtain ⟨i0, hi0⟩ := R.gets (P := fun _ => ∃ i0, X.H.ev i0 = .own v (v, W.base v j + it.o) 0 (.issue .bulkMb)) (fun _ _ h _ => h) (Nat.succ_pos r) (by
      unfold Stage; rw [hy, Nat.add_sub_cancel]
      exact ((fill_there B g1 g3 g4).mono g5).into v1.symm v2.symm)
    obtain ⟨n, hn, rfl⟩ := put_onto h128 h3 h4
    obtain ⟨x, U, wx, lx⟩ := fill_laid g1 g3 g4 hi0 hn
    refine ⟨x, v, j, y, it, _, U, v1, v2, v4, by rw [hc, g2, v3], wx, ?_⟩
    rw [show sm ⟨S, u'.1⟩ u'.2.1 (put b s n) = sm ⟨S, v.1⟩ v.2.1 (put b s n) by rw [v2, v1]]; exact lx
  have sp : ∀ {v : Threads S}, v.1 = u'.1 → v.2.1.val = u'.2.1.val → (W.who v).splits = (W.who u').splits := fun a b => splits_eq a b
  have leg : ∀ {v : Threads S} {s : Nat}, s < (W.who v).turns → ∃ j, j + (W.who v).skip = 7 + s ∧ W.tag v j = some ((W.who v).turn s) := fun {v s} h => by
    have hsk := W.skip_le v
    refine ⟨7 + s - (W.who v).skip, by omega, ?_⟩
    change (W.who v).sched _ = _
    rw [show 7 + s - (W.who v).skip + (W.who v).skip = 7 + s by omega, Who.sched_turn h]
  by_cases c1 : o < 163840
  · have lr : ∃ k < 4, roundOf o = resC k ∧ (o < 131072 ∧ o / 32768 = k ∨ 131072 ≤ o ∧ (o - 131072) / 8192 = k) := by
      unfold roundOf
      by_cases c2 : o < 131072
      · exact ⟨_, by omega, by rw [ite_eq_left c2], .inl ⟨c2, rfl⟩⟩
      · exact ⟨_, by omega, by rw [ite_eq_right c2, ite_eq_left c1], .inr ⟨by omega, rfl⟩⟩
    obtain ⟨k, hk, er, hok⟩ := lr
    have l3 : (roundOf o).length = 3 := by rw [er]; rfl
    rw [l3] at hr
    rw [ite_eq_left (show o < 212992 by omega)] at hs
    have fin : ∀ {v : Threads S}, v.1 = u'.1 → v.2.1.val = u'.2.1.val → (W.who v).w = 0 → (W.who v).el = true → r / 3 < (W.who u').splits → ∃ j y, W.tag v j = some y ∧ j + (W.who v).skip = 7 + r / 3 ∧ (∃ q l, y.1 = .res q l) ∧ ∀ {it : Item} {b : Buf} {o' : Nat} {a : Box}, it ∈ y.1.log.items → it.place = some (.fill b o' (226304 + 8 * k) a) → W.arrs v (1024 + (226304 + 8 * k)) (W.base v j + it.o) ≤ r / 3 := by
      intro v v1 v2 v3 v4 hs
      have ht : r / 3 < (W.who v).turns := by unfold Who.turns; simp [v3, v4, sp v1 v2, hs]
      obtain ⟨j, hj, hy⟩ := leg ht
      have hty : ∃ q l, ((W.who v).turn (r / 3)).1 = .res q l := by unfold Who.turn; rw [ite_eq_left v3]; exact ⟨_, _, rfl⟩
      refine ⟨j, _, hy, hj, hty, fun {it b o' a} hit hp => ?_⟩
      have hn := within_at (W.tag_ok v hy) hit hp
      obtain ⟨q, l, hty⟩ := hty
      rw [hty] at hn
      simp only [within, Bool.and_eq_true, Nat.ble_eq, show (226304 + 8 * k - 226304) / 8 = k by omega] at hn
      have E := (W.epoch hy hj ht (by omega) (by rw [v3]; exact (ep_res hk).2)).2.2.2
      simp only [Bool.cond_false] at E
      rw [show resF k = 1024 + (226304 + 8 * k) by change 227328 + 8 * k = _; omega] at E
      have := (W.cnt_mono v (1024 + (226304 + 8 * k)) (show W.base v j + it.o ≤ W.base v j + (31 + 30 * k) by omega)).1
      omega
    have hy : (roundOf o).getD ((r + 1) % (roundOf o).length) 0 = 1024 + (226304 + 8 * k) := by rw [l3, er, show (r + 1) % 3 = 1 by omega]; change 227328 + 8 * k = _; omega
    have item : ∀ {t : Tag}, t.ok = true → (∃ q l, t = .res q l) → (∃ it ∈ t.log.items, it.place = some (.fill .residual (32768 * k) (226304 + 8 * k) (.big k true))) ∧ ∃ it ∈ t.log.items, it.place = some (.fill .x (131072 + 8192 * k) (226304 + 8 * k) (.big k false)) := by
      rintro t h ⟨q, l, rfl⟩
      have H := List.all_eq_true.1 (List.all_eq_true.1 fills_all _ (Tag.mem_all _ h)) k (List.mem_range.2 hk)
      rw [Bool.and_eq_true] at H
      constructor
      · obtain ⟨it, hit, h⟩ := List.any_eq_true.1 H.1
        refine ⟨it, hit, ?_⟩
        split at h <;> [skip; cases h]
        next hp => simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h; rw [hp]; obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl
      · obtain ⟨it, hit, h⟩ := List.any_eq_true.1 H.2
        refine ⟨it, hit, ?_⟩
        split at h <;> [skip; cases h]
        next hp => simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Bool.not_eq_true'] at h; rw [hp]; obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl
    rcases hok with ⟨c2, rfl⟩ | ⟨c2, hk'⟩
    · have ec : copyAt o r = (7 + r / 3, 0, .fill .residual (32768 * (o / 32768)) (226304 + 8 * (o / 32768)) (.big (o / 32768) true)) := by unfold copyAt; rw [ite_eq_left c2]
      rw [ec] at hs
      refine go (by omega) ec (by omega) (by omega) (by change _ < _ + 32768; omega) hy fun {v} v1 v2 v3 v4 => ?_
      obtain ⟨j, y, g1, g2, g3, g4⟩ := fin v1 v2 v3 v4 (by simpa using hs)
      obtain ⟨it, hit, hp⟩ := (item (W.tag_ok v g1) g3).1
      exact ⟨j, y, it, g1, g2, hit, hp, by rw [l3]; exact g4 hit hp⟩
    · have ec : copyAt o r = (7 + r / 3, 0, .fill .x (131072 + 8192 * k) (226304 + 8 * k) (.big k false)) := by unfold copyAt; rw [ite_eq_right (by omega), ite_eq_left c1]; dsimp only; rw [hk']
      rw [ec] at hs
      refine go (by omega) ec (by omega) (by omega) (by change _ < _ + 8192; omega) hy fun {v} v1 v2 v3 v4 => ?_
      obtain ⟨j, y, g1, g2, g3, g4⟩ := fin v1 v2 v3 v4 (by simpa using hs)
      obtain ⟨it, hit, hp⟩ := (item (W.tag_ok v g1) g3).2
      exact ⟨j, y, it, g1, g2, hit, hp, by rw [l3]; exact g4 hit hp⟩
  by_cases c2 : o < 212992
  · rw [ite_eq_left c2] at hs
    obtain ⟨b, hb, eb⟩ : ∃ b < 2, (o - 163840) / 24576 = b := ⟨_, by omega, rfl⟩
    obtain ⟨h, hh, eh⟩ : ∃ h < 2, (o - 163840) % 24576 / 12288 = h := ⟨_, by omega, rfl⟩
    have er : roundOf o = fnC b := by unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right c1, ite_eq_left c2, eb]
    have l2 : (roundOf o).length = 2 := by rw [er]; rfl
    rw [l2] at hr
    obtain ⟨k, ek⟩ : ∃ k, 2 * (r / 2 % 2) + b = k := ⟨_, rfl⟩
    have ec : copyAt o r = (7 + r / 4, 1, .fill .fn (163840 + 24576 * b + 12288 * h) (226400 + 8 * b) (.wt k h)) := by unfold copyAt; rw [ite_eq_right (by omega), ite_eq_right c1, ite_eq_left c2]; dsimp only; rw [eb, eh, ek]
    rw [ec] at hs
    have hs : r / 4 < (W.who u').splits := by simpa using hs
    refine go (by omega) ec (by omega) (by omega) (by change _ < _ + 12288; omega) (by rw [l2, er, show (r + 1) % 2 = 1 by omega]; change 227424 + 8 * b = _; omega) fun {v} v1 v2 v3 v4 => ?_
    have ht : r / 4 < (W.who v).turns := by unfold Who.turns; simp [v3, v4, sp v1 v2, hs]
    obtain ⟨j, hj, hy⟩ := leg ht
    obtain ⟨l, hty⟩ : ∃ l, ((W.who v).turn (r / 4)).1 = .fn l := by unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_left v3]; exact ⟨_, rfl⟩
    have hk : k < 4 := by omega
    have hkb : k % 2 = b := by omega
    have H := List.all_eq_true.1 fills_all _ (Tag.mem_all _ (W.tag_ok v hy))
    rw [hty] at H
    obtain ⟨it, hit, H⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 H k (List.mem_range.2 hk)) h (List.mem_range.2 hh))
    rw [← hty] at hit
    have hp : it.place = some (.fill .fn (163840 + 24576 * b + 12288 * h) (226400 + 8 * b) (.wt k h)) := by
      split at H <;> [skip; cases H]
      next hp => simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at H; rw [hp]; obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := H; rw [hkb]
    refine ⟨j, _, it, hy, hj, hit, hp, ?_⟩
    have hn := within_at (W.tag_ok v hy) hit hp
    rw [hty] at hn
    simp only [within, Bool.and_eq_true, Nat.ble_eq] at hn
    have E := (W.epoch hy hj ht (by omega) (by rw [v3]; exact (ep_fn hk).2.2)).2.2.2
    simp only [Bool.cond_false] at E
    rw [hkb, show fnF b = 1024 + (226400 + 8 * b) by change 227424 + 8 * b = _; omega] at E
    have := (W.cnt_mono v (1024 + (226400 + 8 * b)) (show W.base v j + it.o ≤ W.base v j + (30 + 29 * k) by omega)).1
    rw [l2]; omega
  -- the coefficients
  obtain ⟨b, z, hb, hz, s1, s2⟩ : ∃ (b : Buf) (z : Nat), (b = .pre ∨ b = .post ∨ b = .comb) ∧ z < 2 ∧ b.slots + b.box * z ≤ o ∧ o < b.slots + b.box * z + b.box := by
    by_cases c3 : o < 215040
    · exact ⟨.pre, (o - 212992) / 1024, .inl rfl, by omega, by change 212992 + 1024 * _ ≤ _; omega, by change _ < 212992 + 1024 * _ + 1024; omega⟩
    by_cases c4 : o < 217088
    · exact ⟨.post, (o - 215040) / 1024, .inr (.inl rfl), by omega, by change 215040 + 1024 * _ ≤ _; omega, by change _ < 215040 + 1024 * _ + 1024; omega⟩
    · exact ⟨.comb, (o - 217088) / 4096, .inr (.inr rfl), by omega, by change 217088 + 4096 * _ ≤ _; omega, by change _ < 217088 + 4096 * _ + 4096; omega⟩
  obtain ⟨-, -, er, ec⟩ := coef_round hb hz s1 s2
  have ec := ec r
  have l2 : (roundOf o).length = 2 := by rw [er]; rfl
  rw [l2] at hr
  rw [ec, ite_eq_right c2] at hs
  have hs : r + z < (W.who u').splits := by dsimp only at hs; omega
  have hbm : b ∈ [Buf.pre, .post, .comb] := by simpa using hb
  refine go (by omega) ec (by rcases hb with rfl | rfl | rfl <;> simp only [Buf.slots, Buf.box] <;> omega) s1 s2 (by rw [l2, er, show (r + 1) % 2 = 1 by omega]; change 227552 + 8 * z = _; omega) fun {v} v1 v2 v3 v4 => ?_
  have hspl := sp v1 v2
  by_cases h0 : r + z = 0
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ z = 0 := by omega
    have hsk := W.skip_le v
    have hy : W.tag v (6 - (W.who v).skip) = some ((W.who v).early 6, (W.who v).start) := by
      change (W.who v).sched _ = _
      rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega]; rfl
    have hg : (W.who v).early 6 = .go 3 0 := by change (W.who v).goes = _; unfold Who.goes; simp [v3, v4]; omega
    have H := List.all_eq_true.1 fills_all _ (Tag.mem_all _ (W.tag_ok v hy))
    dsimp only at H
    rw [hg] at H
    obtain ⟨it, hit, H⟩ := List.any_eq_true.1 (List.all_eq_true.1 H b hbm)
    rw [Bool.and_eq_true, Nat.beq_eq] at H
    obtain ⟨H, ha⟩ := H
    have hp : it.place = some (.fill b (b.slots + b.box * 0) (226528 + 8 * 0) (if 0 + 0 = 0 then .first else .next)) := by
      split at H <;> [skip; cases H]
      next hp => simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at H; rw [hp]; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := H; rfl
    have hit' : it ∈ ((W.who v).early 6, (W.who v).start).1.log.items := by dsimp only; rw [hg]; exact hit
    refine ⟨_, _, it, hy, by omega, hit', hp, ?_⟩
    unfold arrs
    rw [W.cnt_leg v _ hy (Tag.item_lt (W.tag_ok v hy) hit').le, show 6 - (W.who v).skip + (W.who v).skip = 6 by omega, Who.stands_six]
    dsimp only; rw [hg]
    exact (ha.trans (Nat.zero_div _).symm).le
  · obtain ⟨s, hrz⟩ : ∃ s, r + z = s + 1 := ⟨r + z - 1, by omega⟩
    have ht : s < (W.who v).turns := by unfold Who.turns; simp only [v3, show ¬(3 = 0 ∨ 3 = 1) by decide, show ¬(3 = 2) by decide, ite_true, ite_false]; omega
    obtain ⟨j, hj, hy⟩ := leg ht
    have hla : decide (s + 1 = (W.who v).turns) = false := by unfold Who.turns; simp only [v3, show ¬(3 = 0 ∨ 3 = 1) by decide, show ¬(3 = 2) by decide, ite_true, ite_false, decide_eq_false_iff_not]; omega
    have hty : ((W.who v).turn s).1 = .coef true false (s % 4) := by
      unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left v3, v4]
      rw [show (W.who v).last s = false by unfold Who.last; exact decide_eq_false (by omega)]
    have H := List.all_eq_true.1 fills_all _ (Tag.mem_all _ (W.tag_ok v hy))
    rw [hty] at H
    obtain ⟨it, hit, H⟩ := List.any_eq_true.1 (List.all_eq_true.1 H b hbm)
    rw [← hty] at hit
    have hz1 : (s % 4 + 1) % 2 = z := by omega
    have hp : it.place = some (.fill b (b.slots + b.box * z) (226528 + 8 * z) (if r + z = 0 then .first else .next)) := by
      rw [ite_eq_right h0]
      split at H <;> [skip; cases H]
      next hp => simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at H; rw [hp]; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := H; rw [hz1]
    refine ⟨j, _, it, hy, by omega, hit, hp, ?_⟩
    have hn := within_at (W.tag_ok v hy) hit hp
    rw [hty] at hn
    simp only [within, Bool.and_eq_true, Nat.ble_eq] at hn
    have E := (W.epoch hy hj ht (by omega) (by rw [v3, v4, hla]; exact ((ep_coef (el := true) (c := s % 24)).2.2.2 rfl).2)).2.2.2
    simp only [Bool.cond_false] at E
    rw [show (s % 24 + 1) % 2 = z by omega, show cF z = 1024 + (226528 + 8 * z) by change 227552 + 8 * z = _; omega] at E
    have := (W.cnt_mono v (1024 + (226528 + 8 * z)) (show W.base v j + it.o ≤ W.base v j + 271 by omega)).1
    rw [l2]; omega

set_option maxRecDepth 100000 in
private theorem still_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.sm true 4 o _) => Nat.beq o 226588 || t.stops.all fun it' => !Nat.beq it'.o it.o | _ => true) = true := by decide +kernel

/-- **A lane's store before its warp's barrier is past** for who has waited for a phase that the warp's elected lane arrives for after it. -/
theorem lane_there (B : W.Begun) (hx : W.tag v j = some y) {i : Nat} (hj : j + (W.who v).skip = 7 + i) (hi : i < (W.who v).turns) (h3 : 3 ≤ (W.who v).w) (h16 : (W.who v).w < 16) (hit : it ∈ y.1.log.items) {o : Nat} {ρ : Rel} (hp : it.place = some (.sm true 4 o ρ)) (h88 : o ≠ 226588)
    (hM : meeting y.1 false = true) (hlt : it.o ≤ y.1.barrier false) {y' v' R' : Nat} {oo : Bool → Nat} (r2 : ∀ h, (⟨y', oo h, false, v', R'⟩ : Epoch) ∈ epochs (W.who v).w true h (decide (i + 1 = (W.who v).turns)) (i % 24)) (hcom : commits.contains y' = false) (ho : ∀ h, (y.1.led h).barrier false < oo h) :
    W.Reaches (fun _ => ∃ i0, W.base v j + it.o < i0 ∧ i0 < (X.all v).length ∧ X.Here v i0) v y' (v' + R' * (i / 24)) := by
  obtain ⟨u, m, hel⟩ := W.elected v
  have hm := W.who_mate m
  obtain ⟨hk, ht⟩ := hm.same (by rw [← hm.w]; omega)
  have hw := hm.w
  have hj' : j + (W.who u).skip = 7 + i := by rw [hk]; exact hj
  have hi' : i < (W.who u).turns := by rw [ht]; exact hi
  have hx' : W.tag u j = some ((W.who u).turn i) := by change (W.who u).sched (j + (W.who u).skip) = _; rw [hj', Who.sched_turn hi']
  have e' := W.turn_of hx' hj' hi' (by rw [← hw]; exact h16)
  have e0 := W.turn_of hx hj hi h16
  rw [hel, ← hw, ht] at e'
  have e1 : ((W.who u).turn i).1 = y.1.led (W.who u).half := by rw [e', turnTag_led (el := (W.who v).el) (h := (W.who v).half) h3, ← e0]
  have r2 := r2 (W.who u).half
  rw [hw, ← ht, ← hel] at r2
  obtain ⟨g1, -, g3, g4⟩ := W.epoch hx' hj' hi' (by rw [← hw]; exact h16) r2
  simp only [Bool.cond_false] at g4 g1 g3
  obtain ⟨p1, p2⟩ := meeting_at hM (W.who u).half hlt
  have F : X.Flow (fun _ => ∃ i0, W.base v j + it.o < i0 ∧ i0 < (X.all v).length ∧ X.Here v i0) u (W.base u j + oo (W.who u).half) := fun s' i' k' z' hs' hle _ => by
    refine came_to m (by rw [← hw]; omega) hx' hx (op := (y.1.led (W.who u).half).barrier false) (by rw [e1]; exact p1) (Tag.item_lt (W.tag_ok v hx) hit) (fun it2 h2 h4 => ?_) (by rw [e1]; exact p2) hs' (by have := ho (W.who u).half; omega)
    have H := List.all_eq_true.1 (List.all_eq_true.1 still_all y.1 (Tag.mem_all _ (W.tag_ok v hx))) it hit
    rw [hp] at H
    simp only [Bool.or_eq_true, Nat.beq_eq, h88, false_or] at H
    have := List.all_eq_true.1 H it2 h2
    simp [h4] at this
  exact (g4 ▸ F.reaches B (fun _ _ h _ => h) g1 hcom (g3 trivial)).into m.launch m.cta
end Ways

/-- The record of a plain store of four bytes. -/
theorem stored_rec {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {w L d B : Nat} (n : Nums k t ρ w L d B) {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc} (A : At (env k t) s i (as.map (Term.eval ρ)) r s') (hi : plainly i = true) (hs : stores i = true) {st : Bool} {o : Nat} {r0 : Rel} (hp : place i as = some (.sm st 4 o r0)) (h4 : (o + r0.at w L) % 4 = 0) :
    ∃ y, r = ⟨[[.acc ⟨smw k t.1 (o + r0.at w L) 4, .write .weak y⟩]], []⟩ := by
  unfold plainly at hi
  split at hi
  · cases hs
  · next w' a x =>
    unfold place at hp
    rw [ite_eq_right (by simp [still])] at hp
    simp only [simple, List.length_singleton, Nat.mul_one] at hp
    obtain ⟨⟨o', r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
    dsimp only at h2
    split at h2 <;> cases h2
    next hs' =>
    obtain ⟨e, e'⟩ := shAt_eval h1 n.lane.1 n.warp.1 n.lane.2 n.warp.2 hs'.2
    have hl := vals_length A.args
    obtain ⟨a0, a1, rfl⟩ := List.length_eq_two.1 (by simpa [Instr.srcs] using hl : as.length = 2)
    simp only [List.map_cons, List.map_nil] at A
    rw [show a0.eval ρ = _ from e] at A
    exact ⟨_, At.st_shared h A (by simp only [List.length_singleton]; omega) (by simp) (by simpa using h4) (by norm_num)⟩
  · cases hi

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {v : Threads S} {j : Nat} {y : Tag × Spot} {it : Item}

set_option maxRecDepth 100000 in
private theorem lanes_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.sm true 4 o _) => Nat.beq o 226588 || plainly (lines it.pc).2 && stores (lines it.pc).2 | _ => true) = true := by decide +kernel

/-- **A lane's store that it is past is there**, with each of its bytes. -/
theorem lane_stored (hy : W.tag v j = some y) (hit : it ∈ y.1.log.items) {o : Nat} {r0 : Rel} (hp : it.place = some (.sm true 4 o r0)) (h88 : o ≠ 226588) (h4 : (o + r0.at (W.who v).w (W.who v).l) % 4 = 0) {i0 : Nat} (g1 : W.base v j + it.o < i0) (g2 : i0 < (X.all v).length) (g3 : X.Here v i0) {n : Nat} (hn : n < 4) :
    ∃ e, W.Use e v j y it (.sm true 4 o r0) true ∧ X.H.Writes e ∧ X.H.In e (sm ⟨S, v.1⟩ v.2.1 (o + r0.at (W.who v).w (W.who v).l + n)) := by
  have hwho := Who.at_of (W.fits v).w hy
  have hi : W.base v j + it.o < (X.all v).length := by omega
  have hr := List.getElem?_eq_getElem hi
  have ho : it.on = none := by unfold Item.place at hp; cases h : it.on with | none => rfl | some => simp [h] at hp
  have H := List.all_eq_true.1 (List.all_eq_true.1 lanes_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) it hit
  rw [hp] at H
  simp only [Bool.or_eq_true, Nat.beq_eq, h88, false_or, Bool.and_eq_true] at H
  have K := W.leg v hy (m := it.o) (by omega) (W.paid v _ hi.le (g3.mono (by omega)))
  have A := (K.item it hit le_rfl hi).at_ (W.coded v) ((W.tape v).next hr) ho
  rw [W.isW v, W.isL v] at h4 ⊢
  obtain ⟨V, e1⟩ := stored_rec (X.setup v.1) (W.nums hy hwho) A H.1 H.2 (by unfold Item.place at hp; simpa [ho] using hp) h4
  rw [e1] at hr
  obtain ⟨e, he⟩ := g3 _ g1 0 0 _ (by unfold ownAt; rw [hr]; rfl)
  have hw : X.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes]
  exact ⟨e, ⟨hy, hwho, hit, hp, .inl ⟨_, _, he⟩, iff_of_true rfl hw⟩, hw, by rw [Exec.In, Exec.fp_own he]; exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩, byte_sm (k := ⟨S, v.1⟩) ..⟩⟩
end Ways
end Lachesis.MegaMhc
