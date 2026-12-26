import Kernels.MegaMoeEightGpus.TileV
import Kernels.MegaMoeEightGpus.OwedT
import Kernels.MegaMoeEightGpus.GValid

/-! # The stores of the first product's tiles have their step -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The map by a number of its place's, as the text makes a pointer of it. -/
def rowMapT : Term := let v := Term.binary (.sub 64) (.var 144802) (.lit 0); .ternary .selp (.binary (.add 64) v (.lit 4398046511104)) (.lit 18446744073709551615) (.binary (.setp .lt 64 false) v (.lit 16777216))
/-- The three stores: a tile of 32 rows of 64 bytes, to the experts' or the shared one's. -/
def rowStoreOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk (.sp .global) (.sp .shared) dst src (.tile bs) mb cm gg) => g.isNone && mb.isNone && cm.isNone && !gg && Nat.ble 3489 p && Nat.blt p 5189 && (match bs with
    | [[c0, c1]] => ((rd (bankAt p) dst).any fun t => sameT (strip t) rowMapT) && ((rd (bankAt p) src).any fun t => tryAt p t fun _ r _ _ v => side128 2048 r v) &&
      [c0, c1].zipIdx.all fun c => (rd (bankAt p) c.1).any fun t => (rngAt (knownAt facts (ranges ++ owed) p) p [] t).any fun (i : Iv) => i.le ⟨0, 0, 2 ^ 31 - 1, bif Nat.beq c.2 0 then 16 else 1, 0⟩
    | _ => false)
  | _ => true
theorem rowStores_ok : ((List.range len).all rowStoreOk) = true := by decide +kernel

theorem row_map {x : Nat} (hx : x = 4718592 ∨ x = 2359296) : ∃ b n, (2 ^ 42 + x, lineMap b 3072 n 64 32) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g) := by
  have key : ∀ (i : Nat) (m : Tmap), (eighteen (C.buffer k.r k.r) (Arr.addr k.g))[i]? = some m → (place (i + 4), m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g) := fun i m h =>
    List.mem_append_left _ (List.mem_map.2 ⟨(m, i + 4), List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_zipIdx, h, Nat.add_comm 4]; rfl⟩, rfl⟩)
  rcases hx with rfl | rfl
  · exact ⟨_, _, key 13 _ rfl⟩
  · exact ⟨_, _, key 4 _ rfl⟩
theorem row_room (b n : Nat) : (lineMap b 3072 n 64 32).room = 2048 := by
  change (lineMap 0 3072 0 64 32).room = _; decide +kernel

namespace World
/-- **Every store of a tile has its step.** -/
theorem store_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hgv : W.Owed t i) {g : Guard Nat} {dst src : Src Nat} {bs : List (List (Src Nat))} {mb' cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk (.sp .global) (.sp .shared) dst src (.tile bs) mb' cm gg)) :
    Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) ∧ ((env k t).tmap ((W.st t i).num (env k t) dst)).isSome := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 rowStores_ok _ (List.mem_range.2 N.lt)
  change rowStoreOk (W.pc t i) = true at h
  unfold rowStoreOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, hlt⟩, h⟩ := h
  split at h
  swap
  · cases h
  rename_i c0 c1
  simp only [Bool.and_eq_true, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨h1', h2⟩, h4, h5⟩ := h
  have hK := known_at hi hp hgv (by omega)
  have hs := starts_ok W t
  obtain ⟨td, a1, a2⟩ := (Option.any_eq_true _ _).1 h1'
  obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨_, b3, -⟩ := tried hi hp (by omega) b2
  obtain ⟨o, a4, a5, a6⟩ := side128_ok b3
  have num : ∀ {c : Src Nat} {m : Nat}, (rd (bankAt (W.pc t i)) c).any (fun t' => (rngAt (knownAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) [] t').any fun (i : Iv) => i.le ⟨0, 0, 2 ^ 31 - 1, m, 0⟩) = true → (W.st t i).num (env k t) c < 2 ^ 31 ∧ m ∣ (W.st t i).num (env k t) c := fun {c m} h => by
    obtain ⟨tm, e1, e2⟩ := (Option.any_eq_true _ _).1 h
    obtain ⟨r, e3, e4⟩ := (Option.any_eq_true _ _).1 e2
    obtain ⟨-, e5, e6⟩ := inIv_zero hs (le_ok (hK.at_ hs (by simp) e3) e4) rfl
    rw [TState.num_of_val (rd_ok N.win N.lt32 N.on.2 e1)]
    have e5 : tm.eval (W.ρ t i) ≤ 2 ^ 31 - 1 := e5
    exact ⟨by omega, (Nat.modEq_zero_iff_dvd).1 e6⟩
  obtain ⟨n0, h16⟩ := num h4
  obtain ⟨n1, -⟩ := num h5
  have h16 : 16 ∣ (W.st t i).num (env k t) c0 := h16
  have vd := rd_ok N.win N.lt32 N.on.2 a1
  have vs := rd_ok N.win N.lt32 N.on.2 b1
  have ns : (W.st t i).num (env k t) src = adr t.1 o := by rw [TState.num_of_val vs, a4]
  have hmp : W.ρ t i 144802 = 4718592 ∨ W.ρ t i 144802 = 2359296 := by
    rcases tile_base hi.le hp ⟨h1, hlt⟩ with h | h <;> [exact .inl h.2.2; exact .inr h.2.2]
  obtain ⟨x, hx, nd⟩ : ∃ x, (x = 4718592 ∨ x = 2359296) ∧ (W.st t i).num (env k t) dst = 2 ^ 42 + x := by
    refine ⟨_, hmp, ?_⟩
    rw [TState.num_of_val vd, ← strip_eval, sameT_eq a2]
    simp only [rowMapT, Term.eval]
    rcases hmp with h | h <;> rw [h] <;> decide
  obtain ⟨b, n, hm⟩ := row_map (k := k) (C := C) hx
  have hroom := row_room b n
  have hends : ∀ z : Nat, z < 2 ^ 31 → 16 ∣ z → (lineMap b 3072 n 64 32).endsWhole (z : Int) = true := by
    rintro z - ⟨y, rfl⟩
    change (decide (min (3072 - ((((16 * y : Nat) : Int)) / ((1 : Nat) : Int)).toNat) 64 * 1 % 16 = 0)) = true
    rw [decide_eq_true_eq]; omega
  have hlen : (lineMap b 3072 n 64 32).axes.length = 2 := rfl
  have hpad : (lineMap b 3072 n 64 32).pad = 0 := rfl
  have hpk : (lineMap b 3072 n 64 32).pack = 1 := rfl
  have hmt := Setup.tmap (t := t) W.set hm
  refine ⟨?_, by rw [nd, hmt]; rfl⟩
  obtain ⟨hM, hstride⟩ := placed_ok W hm
  generalize lineMap b 3072 n 64 32 = m at *
  have hsm : smBytes = 229764 := rfl
  obtain ⟨q, sz, hB, hq1, hq2, hq3⟩ := hM.room
  have pos : ∀ {x : Nat}, x < 2 ^ 31 → toInt 32 x = x := fun h => toInt_small (by decide) h
  have hcs : (([c0, c1] : List (Src Nat)).map fun x => toInt 32 ((W.st t i).num (env k t) x)) = [(W.st t i).num (env k t) c0, (W.st t i).num (env k t) c1].map (toInt 32) := by simp
  obtain ⟨ps, hps⟩ := tile_some (sh := adr t.1 o) hM (c := (W.st t i).num (env k t) c0) (cs := [(W.st t i).num (env k t) c1]) (by rw [hlen]; rfl)
    ⟨fun a _ => Dvd.dvd.mul_right h16 _, fun h => by rw [hpk] at h; cases h⟩ hstride
  have hR0 : ∀ p ∈ ps, adr t.1 o ≤ p.2 ∧ p.2 < adr t.1 o + m.room := tile_room hps (by rw [adr_def]; omega)
  have hE := tile_ext hps
  obtain ⟨l0, g0⟩ := Option.isSome_iff_exists.1 hM.loc
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap fun p => p.1.map fun _ => p.2) (f := (env k t).locate (.sp .shared) 1) fun a ha => by
    obtain ⟨p, hp, hpa⟩ := List.mem_filterMap.1 ha
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hpa
    obtain ⟨r1, r2⟩ := hR0 p hp
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le r1
    rw [hj, adr_add, W.set.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl)
  obtain ⟨ld', hld⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap (·.1)) (f := (env k t).locate (.sp .global) 1) fun g hg => by
    obtain ⟨p, hp, hpg⟩ := List.mem_filterMap.1 hg
    obtain ⟨r1, r2⟩ := hE p hp g hpg
    obtain ⟨l, g1, -⟩ := W.set.allocAt hB (a := g) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
    rw [W.set.global, g1]; rfl)
  have isS : ∀ x ∈ dst :: src :: [c0, c1], ((W.st t i).val (env k t) x).isSome := fun x hx => by
    obtain ⟨tm, -, hv⟩ := N.reads hl x (List.mem_append_right _ (by
      simp only [Instr.srcs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr (.inl h)))
      · exact .inl (.inl (.inr (.inr (by simp [h]))))
      · exact .inl (.inl (.inr (.inr (by simp [h]))))))
    rw [hv]; rfl
  have hst := step_cpTileStore_some (dst := dst) (src := src) (cs := [c0, c1]) (m := m) (ps := ps) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all
    (by rw [nd]; exact hmt) (by rw [W.set.global, g0]; rfl) hM.im
    (by rw [ns, W.set.own t (by omega) a5 (by decide)]; rfl) hpad
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [rw [pos n0]; rw [pos n1]] <;> exact Int.natCast_nonneg _)
    (by rw [List.map_cons, List.headD_cons, pos n0]; exact hends _ n0 h16)
    (by rw [ns, hcs]; exact hps) hls hld isS
  exact N.takes (N.valid_of hl hst)
end World
end Lachesis.MegaMoeEightGpus
