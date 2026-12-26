import Kernels.MegaMoe.TileV

/-! # The epilogue's stores of tiles, and the matrix unit's signals, have their step -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The three stores: the map of the numbers between the products, 40 rows of 64 bytes. -/
def storeOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk (.sp .global) (.sp .shared) dst src (.tile bs) mb cm gg) => g.isNone && mb.isNone && cm.isNone && !gg && Nat.ble 118 p && (match bs with
    | [[c0, c1]] => ((rd (bankAt p) dst).any fun t => sameT (strip t) (.lit 4398048870400)) && ((rd (bankAt p) src).any fun t => tryAt p t fun _ r _ _ v => side128 2560 r v) && ((rd (bankAt p) c0).any by16) &&
      [c0, c1].all fun c => (rd (bankAt p) c).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun (i : Iv) => i.le ⟨0, 0, 2 ^ 31 - 1, 1, 0⟩
    | _ => false)
  | _ => true
theorem stores_ok : ((List.range len).all storeOk) = true := by decide +kernel

theorem mid_map : ∃ m, (2 ^ 42 + 2359296, m) ∈ placed C.halves (Arr.addr k) ∧ m.axes.length = 2 ∧ m.room ≤ 2560 ∧ m = poolMap 64 (Arr.addr k .buffer + 246465792) 40 := by
  refine ⟨poolMap 64 (Arr.addr k .buffer + 246465792) 40, ?_, rfl, by change (poolMap 64 0 40).room ≤ 2560; decide +kernel, rfl⟩
  unfold placed
  refine List.mem_append_left _ (List.mem_map.2 ⟨(poolMap 64 (Arr.addr k .buffer + 246465792) 40, 8), ?_, rfl⟩)
  simp only [nine, List.zipIdx, List.cons_append]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

namespace World
theorem known_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (h118 : 118 ≤ W.pc t i) : Known (starts k t) (allAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) (W.ρ t i) := by
  obtain ⟨h1, h2⟩ := wide facts_ok ranges_ok owed_ok hi.le hp hg
  exact known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h118)).1.small fun x hx => (List.mem_append.1 hx).elim (h2 ((W.way t).pc_lt hi) x) (h1 x)

/-- **Every store of a tile has its step.** -/
theorem store_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hgv : Owed W t i) {g : Guard Nat} {dst src : Src Nat} {bs : List (List (Src Nat))} {mb' cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk (.sp .global) (.sp .shared) dst src (.tile bs) mb' cm gg)) :
    Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 stores_ok _ (List.mem_range.2 N.lt)
  change storeOk (W.pc t i) = true at h
  unfold storeOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h118⟩, h⟩ := h
  split at h
  swap
  · cases h
  rename_i c0 c1
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  have hK := known_at hi hp hgv h118
  have hs := starts_ok W t
  obtain ⟨td, a1, a2⟩ := (Option.any_eq_true _ _).1 h1
  obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨tc, c1', c2'⟩ := (Option.any_eq_true _ _).1 h3
  obtain ⟨_, b3, -⟩ := tried hi hp (by omega) b2
  obtain ⟨o, a4, a5, a6⟩ := side128_ok b3
  have num : ∀ {c : Src Nat}, (rd (bankAt (W.pc t i)) c).any (fun t' => (rngAt (allAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) [] t').any fun (i : Iv) => i.le ⟨0, 0, 2 ^ 31 - 1, 1, 0⟩) = true → (W.st t i).num (env k d t) c < 2 ^ 31 := fun {c} h => by
    obtain ⟨tm, e1, e2⟩ := (Option.any_eq_true _ _).1 h
    obtain ⟨r, e3, e4⟩ := (Option.any_eq_true _ _).1 e2
    have e5 := (inIv_zero hs (le_ok (hK.at_ hs (by simp) e3) e4) rfl).2.1
    rw [TState.num_of_val (rd_ok N.win N.lt32 N.on.2 e1)]
    have e5 : tm.eval (W.ρ t i) ≤ 2 ^ 31 - 1 := e5
    omega
  have n0 := num h4
  have n1 := num h5
  have vd := rd_ok N.win N.lt32 N.on.2 a1
  have vs := rd_ok N.win N.lt32 N.on.2 b1
  have vc := rd_ok N.win N.lt32 N.on.2 c1'
  have ns : (W.st t i).num (env k d t) src = adr t.1 o := by rw [TState.num_of_val vs, a4]
  have nd : (W.st t i).num (env k d t) dst = 2 ^ 42 + 2359296 := by rw [TState.num_of_val vd, ← strip_eval, sameT_eq a2]; rfl
  obtain ⟨m, hm, hlen, hroom, hmm⟩ := mid_map (k := k) (C := C)
  obtain ⟨hM, hstride⟩ := placed_ok W.set hm
  have hsm : smBytes = 205940 := rfl
  obtain ⟨q, sz, hB, hq1, hq2, hq3⟩ := hM.room
  have hal : m.align = 16 := by unfold Tmap.align; rw [hM.pad]; rfl
  have pos : ∀ {x : Nat}, x < 2 ^ 31 → toInt 32 x = x := fun h => toInt_small (by decide) h
  have hcs : (([c0, c1] : List (Src Nat)).map fun x => toInt 32 ((W.st t i).num (env k d t) x)) = [(W.st t i).num (env k d t) c0, (W.st t i).num (env k d t) c1].map (toInt 32) := by simp
  have h16 : 16 ∣ (W.st t i).num (env k d t) c0 := by rw [TState.num_of_val vc]; exact by16_ok _ c2'
  obtain ⟨ps, hps⟩ := tile_some (sh := adr t.1 o) hM (c := (W.st t i).num (env k d t) c0) (cs := [(W.st t i).num (env k d t) c1]) (by rw [hlen]; rfl)
    (fun a _ => Dvd.dvd.mul_right h16 _) (fun a ha => by rcases hstride a ha with h | h <;> rw [h] <;> decide)
  have hR0 : ∀ p ∈ ps, adr t.1 o ≤ p.2 ∧ p.2 < adr t.1 o + m.room := tile_room hps (by rw [adr_def]; omega)
  have hE := tile_ext hps
  obtain ⟨l0, g0, -⟩ := W.set.allocAt hB hq1 (al := 16) (by omega) (by decide) hM.base
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap fun p => p.1.map fun _ => p.2) (f := (env k d t).locate (.sp .shared) 1) fun a ha => by
    obtain ⟨p, hp, hpa⟩ := List.mem_filterMap.1 ha
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hpa
    obtain ⟨r1, r2⟩ := hR0 p hp
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le r1
    rw [hj, adr_add, W.set.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl)
  obtain ⟨ld', hld⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap (·.1)) (f := (env k d t).locate (.sp .global) 1) fun g hg => by
    obtain ⟨p, hp, hpg⟩ := List.mem_filterMap.1 hg
    obtain ⟨r1, r2⟩ := hE p hp g hpg
    obtain ⟨l, g1, -⟩ := W.set.allocAt hB (a := g) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
    rw [W.set.global, g1]; rfl)
  have isS : ∀ x ∈ dst :: src :: [c0, c1], ((W.st t i).val (env k d t) x).isSome := fun x hx => by
    obtain ⟨tm, -, hv⟩ := N.reads hl x (List.mem_append_right _ (by
      simp only [Instr.srcs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr (.inl h)))
      · exact .inl (.inl (.inr (.inr (by simp [h]))))
      · exact .inl (.inl (.inr (.inr (by simp [h]))))))
    rw [hv]; rfl
  have hst := step_cpTileStore_some (dst := dst) (src := src) (cs := [c0, c1]) (m := m) (ps := ps) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all
    (by rw [nd]; exact Setup.tmap (t := t) W.set hm) (by rw [hal, W.set.global, g0]; rfl) hM.im
    (by rw [ns, W.set.own t (by omega) a5 (by decide)]; rfl) hM.pad
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [rw [pos n0]; rw [pos n1]] <;> exact Int.natCast_nonneg _)
    (by
      rw [List.map_cons, List.headD_cons, pos n0, hmm]
      generalize (W.st t i).num (env k d t) c0 = z at h16
      obtain ⟨y, rfl⟩ := h16
      change (decide (min (2048 - ((((16 * y : Nat) : Int)) / ((1 : Nat) : Int)).toNat) 64 * 1 % 16 = 0)) = true
      rw [decide_eq_true_eq]; omega)
    (by rw [ns, hcs]; exact hps) hls hld isS
  exact N.takes (N.valid_of hl hst)
end World
end Lachesis.MegaMoe
