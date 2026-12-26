import Kernels.FA4Causal.Feed

/-! # What a complete run leaves in global memory -/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The same byte by its piece: rows of 128 bytes, their sixteens swizzled. -/
theorem spot_eq {r e y : Nat} (he : e < 64) (hy : y < 2) : spot r e y = 128 * r + 16 * ((2 * e + y) / 16 ^^^ r % 8) + (2 * e + y) % 16 := by
  have key : ∀ m < 128, ∀ a < 8, m ^^^ (a * 16) = 16 * (m / 16 ^^^ a) + m % 16 := by decide +kernel
  have h1 := key (2 * e + y) (by omega) (r % 8) (by omega)
  have hx : (2 * e + y) / 16 ^^^ r % 8 < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold spot; dsimp only
  have h2 : (128 * r + 2 * e + y) ^^^ (r % 8 * 16) = 128 * r + ((2 * e + y) ^^^ (r % 8 * 16)) := by rw [Nat.add_assoc, xor_split (by omega) (by omega)]
  rw [h2, h1]; omega

theorem bytesAt_get {a n : Nat} (h : ∀ j < n, (k.allocLoc 1 (a + j)).isSome) : ∃ ls, bytesAt k a n = some ls ∧ ls.length = n ∧ ∀ j < n, ls[j]? = k.allocLoc 1 (a + j) := by
  refine ⟨(List.range n).map fun j => (k.allocLoc 1 (a + j)).getD (sm 0 0), mapM_all fun j hj => ?_, by simp, fun j hj => ?_⟩
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h j (List.mem_range.1 hj)); rw [hl]; rfl
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h j hj)
    rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, hl]; rfl

theorem lse_mem {c w l t0 us : Nat} {W : World} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (hu : us < 2) (hr : q.row0 (W.block k c t0) + rowOf w l + 128 * us < q.queries) :
    (⟨t0 + 1, W.n k q c t0, 100 + us, .stl (q.tileH (W.block k c t0)) (q.tileB (W.block k c t0)) (q.row0 (W.block k c t0) + rowOf w l + 128 * us)⟩ : Entry) ∈ prog k q c W w l := by
  refine in_tile ht fun m => ?_
  unfold step; rw [ite_eq_right (by omega), ite_eq_left hw.2]; unfold step8; dsimp only
  refine List.mem_append_left _ ?_
  interval_cases us
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_only.2 ⟨by omega, .head _⟩))
  · exact List.mem_append_right _ (mem_only.2 ⟨by omega, .head _⟩)

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q runs runs H P Q ts F' z) {t u : Thread k} {i i' j j' m n p p' c : Nat} {x x' : Item} {r : Rec} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

/-- A place that is written has a last write. -/
theorem last_write (hw : H.Writes e) (hi : ¬H.IsInit e) (hl : H.In e l) : ∃ a, H.Writes a ∧ ¬H.IsInit a ∧ H.In a l ∧ ∀ e', H.Writes e' → H.In e' l → ¬H.co a e' := by
  classical
  let S := {a : E // ¬H.IsInit a ∧ H.Writes a ∧ H.In a l}
  have hfin : Set.Finite {a | ¬H.IsInit a ∧ H.Writes a ∧ H.In a l} := W.he.finite_noninitial.subset fun a h => h.1
  have : Finite S := hfin.to_subtype
  let R : S → S → Prop := fun a b => H.co b.1 a.1
  have t1 : IsTrans S R := ⟨fun a b c h1 h2 => W.ha.wf.co_trans _ _ _ h2 h1 ⟨l, c.2.2.2, a.2.2.2⟩⟩
  have t2 : Std.Irrefl R := ⟨fun a h => W.ha.wf.co_irrefl _ h⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ ⟨⟨e, hi, hw, hl⟩, trivial⟩
  refine ⟨m.1, m.2.2.1, m.2.1, m.2.2.2, fun e' h1 h2 h3 => ?_⟩
  by_cases hi' : H.IsInit e'
  · have hne : e' ≠ m.1 := by rintro rfl; exact W.ha.wf.co_irrefl _ h3
    exact W.ha.co_cycle h3 (W.ha.wf.co_init _ _ hi' m.2.2.1 ⟨l, h2, m.2.2.2⟩ hne)
  · exact hm ⟨e', hi', h1, h2⟩ trivial h3

/-- **What bytes hold at the end**, where every write of each brings the same byte. -/
theorem ends_of {ls : List Loc} {v : Nat} (hv : v < 256 ^ ls.length) (hs : ∀ l ∈ ls, (H.space l).bits = 8) (h1 : ∀ l ∈ ls, ∃ e, H.Writes e ∧ ¬H.IsInit e ∧ H.In e l)
    (h2 : ∀ (i : Nat) l e, ls[i]? = some l → H.Writes e → ¬H.IsInit e → H.In e l → ∃ N, H.wv e = .num N ∧ ∀ j : Nat, (H.fp e)[j]? = some l → N / 256 ^ j % 256 = v / 256 ^ i % 256) (w : Nat) : Lachesis.Ends H ls w ↔ w = v := by
  have last_ni {e : E} {l : Loc} (hl : l ∈ ls) (hw : H.Writes e) (hin : H.In e l) (hm : ∀ e', H.Writes e' → H.In e' l → ¬H.co e e') : ¬H.IsInit e := fun hi => by
    obtain ⟨e1, g1, g2, g3⟩ := h1 l hl
    exact hm e1 g1 g3 (W.ha.wf.co_init _ _ hi g1 ⟨l, hin, g3⟩ (by rintro rfl; exact g2 hi))
  have hsum : ∀ (xs : List Loc), (∀ l ∈ xs, (H.space l).bits = 8) → (xs.map fun l => (H.space l).bits).sum = 8 * xs.length := fun xs hx => by
    rw [show (xs.map fun l => (H.space l).bits) = xs.map fun _ => 8 from List.map_congr_left hx]; simp [Nat.mul_comm]
  have hpow : 2 ^ (ls.map fun l => (H.space l).bits).sum = 256 ^ ls.length := by rw [hsum ls hs, Nat.pow_mul]
  constructor
  · rintro (⟨ho, -⟩ | ⟨⟨n, hn, hlt⟩, hp⟩)
    · cases ho
    cases hn
    rw [hpow] at hlt
    have := mod_of_bytes w v ls.length fun i hi => by
      have hl : ls[i]? = some ls[i] := List.getElem?_eq_getElem hi
      have hmem := List.getElem_mem hi
      obtain ⟨e1, g1, g2, g3⟩ := h1 _ hmem
      obtain ⟨a, a1, a2, a3, a4⟩ := W.last_write g1 g2 g3
      obtain ⟨N, hN, hb⟩ := h2 i _ a hl a1 a2 a3
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 a3
      have := (hp a _ ⟨hmem, a1, a3, a4⟩).2 i j (N / 256 ^ j % 256) hl hj (by rw [hs _ hmem, hN, part_eight])
      rw [hs _ hmem, part_eight] at this
      rw [Option.some.inj this, hb j hj]
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hv] at this
  · rintro rfl
    refine .inr ⟨⟨w, rfl, by rw [hpow]; exact hv⟩, fun e l ⟨hl, hw, hin, hm⟩ => ?_⟩
    have hi := last_ni hl hw hin hm
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hl
    obtain ⟨N, hN, -⟩ := h2 i l e hi' hw hi hin
    refine ⟨by rw [hN]; rfl, fun i j x h3 h4 h5 => ?_⟩
    obtain ⟨N', hN', hb⟩ := h2 i l e h3 hw hi hin
    rw [hs l hl, hN', part_eight] at h5
    rw [hs l hl, part_eight, ← hb j h4]; exact h5

/-! ## The output -/

/-- Who stores a byte of a tile, and from where. -/
theorem tiled_at {t0 us r e1 y1 L : Nat} (ht0 : t0 < (wld runs t).T) (hne : runs t ≠ []) (hL : L = (wld runs t).block k t.1 t0) (hu : us < 2) (hr : r < 128) (he : e1 < q.dimV) (hy : y1 < 2) (a1 : q.row0 L + 128 * us + r < q.queries)
    (hl : k.allocLoc 1 (outB q (q.tileH L) (q.tileB L) (q.row0 L + 128 * us + r) e1 y1) = some l) (h : Tiled k q runs P ts F' H l e) :
    ∃ (t' : Thread k) (x : Item) (i : Nat) (b' : Access Loc E .unit) (i0 : E) (g : Fp), t'.1 = t.1 ∧ wp t' = 13 ∧ x.place = (t0 + 1, 0, 4 * us + 1 + e1 / 64) ∧ x.act = .store (outAt_ us + 16384 * (e1 / 64)) (64 * (e1 / 64)) (q.row0 L + 128 * us) (q.tileH L) (q.tileB L) ∧
      Work k q runs P ts F' H t' x i 1 .bulkGroup ⟨g, .copy 0⟩ b' i0 e ∧ l ∈ g := by
  cases h with
  | @mk t' x' i' b2 i0' g' t1 u' v' L' r0' e0' y0' hw' ht' hu' hv' hp' hL' hx' K' hr' hl' =>
  have hbL : L < q.nblocks := by
    obtain ⟨r, hr⟩ : ∃ r, (runs t)[0]? = some r := by cases h : runs t with | nil => exact (hne h).elim | cons r rs => exact ⟨r, rfl⟩
    exact hL ▸ W.blk hr ht0
  have hbL' : L' < q.nblocks := hL' ▸ W.blk K'.issue.seen.choose_spec.rec_ ht'
  obtain ⟨hg, c1, c2, c3, c4⟩ := hl'
  have h1 := KLaunch.allocLoc_inj hl c4
  unfold outB at h1
  obtain ⟨h2, rfl⟩ : ((q.tileB L * q.queries + (q.row0 L + 128 * us + r)) * q.heads + q.tileH L) * q.dimV + e1 = ((q.tileB L' * q.queries + (q.row0 L' + 128 * u' + r0')) * q.heads + q.tileH L') * q.dimV + (64 * v' + e0') ∧ y1 = y0' := by omega
  obtain ⟨h3, h4⟩ := nest_inj he c2 h2
  obtain ⟨h5, h6⟩ := nest_inj (tileH_lt W.set) (tileH_lt W.set) h3
  obtain ⟨h7, h8⟩ := nest_inj a1 c1 h5
  obtain ⟨h9, rfl, rfl⟩ := W.row_inj hbL hbL' hu hu' hr hr'.1 h8
  obtain rfl : v' = e1 / 64 := by omega
  obtain rfl := tile_inj W.set hbL hbL' h9 h6 h7
  obtain ⟨hcc, rfl⟩ := block_one W.set W.V.sched hne (W.ran K'.issue) ht0 ht' (hL.symm.trans hL')
  exact ⟨t', x', i', b2, i0', g', hcc.symm, hw', hp', hx', K', hg⟩

/-- **The number that a complete run leaves in a tile's output**: half of a word that the row's lane laid out. -/
theorem final_out (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hD : Done k d runs F' z) {t0 us r e1 L : Nat} (ht0 : t0 < (wld runs t).T) (hne : runs t ≠ []) (hL : L = (wld runs t).block k t.1 t0) (hu : us < 2) (hr : r < 128) (he : e1 < q.dimV) (hq : q.row0 L + 128 * us + r < q.queries)
    {g : Thread k} (hg : g.1 = t.1) (hgw : wp g = 8 + r / 32) (hgl : ln g = r % 32) {D : Nat → Nat}
    (hput : ∀ i' < 16, ∀ j' < 4, ∀ (x : Item) (i : Nat) (e : E) (v : Nat), x.place = (t0 + 1, (wld runs t).n k q t.1 t0, 50 * us + 8 + 3 * (i' / 2) + i' % 2) → Do k q runs P ts F' H g x i 0 (.acc ⟨by_ t.1 (pieceAt us r i' + 4 * j') 4, .write .weak v⟩) e → v = D (4 * i' + j') % 2 ^ 32) :
    Final k H (outAt q (q.row0 L + 128 * us + r) e1 (q.tileH L) (q.tileB L)) 2 (bits (D (e1 / 2)) (16 * (e1 % 2)) 16) := by
  have hbL : L < q.nblocks := by
    obtain ⟨r, hr⟩ : ∃ r, (runs t)[0]? = some r := by cases h : runs t with | nil => exact (hne h).elim | cons r rs => exact ⟨r, rfl⟩
    exact hL ▸ W.blk hr ht0
  have hdim : q.dimV = 120 ∨ q.dimV = 128 := by have := W.set.host.sizes; omega
  have ha : ∀ y1, outAt q (q.row0 L + 128 * us + r) e1 (q.tileH L) (q.tileB L) + y1 = outB q (q.tileH L) (q.tileB L) (q.row0 L + 128 * us + r) e1 y1 := fun y1 => rfl
  have hB : ∀ y1 < 2, (k.allocLoc 1 (outAt q (q.row0 L + 128 * us + r) e1 (q.tileH L) (q.tileB L) + y1)).isSome := fun y1 hy => by
    have h8 := nest (nest (nest (tileB_lt W.set hbL) hq) (tileH_lt (L := L) W.set)) he
    rw [ha, outB, Nat.add_assoc]
    refine buffer_at W.set W.set.host.outputs.1 ?_
    rw [show q.outSize = 2 * (q.batches * q.queries * q.heads * q.dimV) by unfold Call.outSize; ring]; omega
  obtain ⟨ls, hls, hlen, hget⟩ := bytesAt_get hB
  have heap {l : Loc} (h : l ∈ ls) : ∃ n o, l = .heap n o := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    have hi2 : i < 2 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [hget i hi2] at hi
    obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte hi; exact ⟨_, _, h⟩
  refine ⟨ls, hls, W.ends_of (by rw [hlen]; exact Nat.mod_lt _ (by decide)) (fun l hl => by obtain ⟨n, o, rfl⟩ := heap hl; rw [(W.space_ _).1]; rfl) (fun l hl => ?_) fun y1 l e hi hw hni hin => ?_⟩
  · -- it is stored
    obtain ⟨y1, hi⟩ := List.mem_iff_getElem?.1 hl
    have hy : y1 < 2 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [hget y1 hy, ha] at hi
    obtain ⟨u, hcu, hwu, hlu⟩ := W.set.thread (c := t.1.val) (w := 13) (l := 0) t rfl (by omega) (by omega)
    have hcu : u.1 = t.1 := Fin.ext hcu
    obtain ⟨hF, -⟩ := hD.over u (hD.all t u hcu.symm hne)
    have hwl : wld runs u = wld runs t := wd_c (congrArg Fin.val hcu)
    obtain ⟨i1, m1, r1, hs⟩ := W.seen_all hF (store_mem (l := ln u) (v := e1 / 64) hwu (by rw [hwl]; exact ht0) hu (by omega))
    have hd := hs.is; unfold Is at hd
    rw [hwl, congrArg Fin.val hcu, ← hL] at hd
    dsimp only at hd
    cases hd with
    | @store _ _ _ _ _ v s g hm =>
    have hlg : l ∈ g := (hm.place l).2 ⟨r, e1 % 64, y1, hr, by omega, hy, by omega, by omega, hy, by rw [← hi]; congr 1; congr 1; omega⟩
    obtain ⟨i0, h0⟩ := hX.own_event (t := u) (i := i1) (k := 0) (j := 0) (x := .issue .bulkGroup) (by simp [ownAt, hs.rec_])
    obtain ⟨e, b, hev, hfp, -⟩ := W.V.units h0 hs.rec_ rfl (n := 0) (j := 1) (b0 := ⟨g, .copy 0⟩) rfl
    have hin : H.In e l := by simp only [Exec.In, Exec.fp, hev]; rw [hfp]; exact hlg
    have hni : ¬H.IsInit e := by rintro ⟨_, _, h⟩; rw [hev] at h; cases h
    obtain ⟨n, o, hh⟩ := heap hl
    refine ⟨e, ?_, hni, hin⟩
    rcases W.heap_at hni (W.touches hni hin (by rw [hh]; exact nofun)) hin hh with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exfalso
      refine in_out W.set h ⟨_, hi, .inl ?_⟩
      have h8 := nest (nest (nest (tileB_lt W.set hbL) hq) (tileH_lt (L := L) W.set)) he
      rw [show q.outSize = 2 * (q.batches * q.queries * q.heads * q.dimV) by unfold Call.outSize; ring]; unfold outB; omega
    · exact (W.touches hni hin (by rw [hh]; exact nofun)).resolve_left h
  · have hy : y1 < 2 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [hget y1 hy, ha] at hi
    have hl := List.mem_of_getElem? (show ls[y1]? = some l by rw [hget y1 hy, ha]; exact hi)
    obtain ⟨n, o, hh⟩ := heap hl
    have hT : Tiled k q runs P ts F' H l e := by
      rcases W.heap_at hni (.inr hw) hin hh with ⟨-, -, h⟩ | ⟨-, -, h | h⟩
      · exact (h hw).elim
      · exact h
      · exfalso
        obtain ⟨m, g1, g2⟩ := W.logged_rng h
        obtain rfl := KLaunch.allocLoc_inj hi g1
        have h8 := nest (nest (nest (tileB_lt W.set hbL) hq) (tileH_lt (L := L) W.set)) he
        have := W.set.host.outputs.2.2.2.1
        have e2 : q.outSize = 2 * (q.batches * q.queries * q.heads * q.dimV) := by unfold Call.outSize; ring
        unfold Apart at this; unfold outB at g2; omega
    obtain ⟨t', x, i, b', i0, g', htt, hw13, hp, hx, K, hlg⟩ := W.tiled_at ht0 hne hL hu hr he hy hq hi hT
    have hwl : wld runs t' = wld runs t := wd_c (congrArg Fin.val htt)
    obtain ⟨e2, s, hm, hev, hr2, hf2, hO⟩ := W.sent_from (c := t.1.val) (congrArg Fin.val htt) hw13 (by rw [hwl]; exact ht0) hu (by omega) hp hx K
    -- the byte's place in the staging
    obtain ⟨p0, h1, h2⟩ := hm.at_ r (e1 % 64) y1 hr (by omega) hy l ⟨by omega, by omega, hy, by rw [← hi]; congr 1; congr 1; omega⟩
    rw [spot_eq (by omega) hy, htt] at h2
    have hp1 : pieceAt us r (8 * (e1 / 64) + (2 * (e1 % 64) + y1) / 16) = outAt_ us + 16384 * (e1 / 64) + 128 * r + 16 * ((2 * (e1 % 64) + y1) / 16 ^^^ r % 8) := by
      unfold pieceAt; rw [show (8 * (e1 / 64) + (2 * (e1 % 64) + y1) / 16) / 8 = e1 / 64 by omega, show (8 * (e1 / 64) + (2 * (e1 % 64) + y1) / 16) % 8 = (2 * (e1 % 64) + y1) / 16 by omega]
    generalize hiq : 8 * (e1 / 64) + (2 * (e1 % 64) + y1) / 16 = i' at hp1
    generalize hjq : (2 * (e1 % 64) + y1) % 16 / 4 = j'
    generalize hpq : outAt_ us + 16384 * (e1 / 64) + (128 * r + 16 * ((2 * (e1 % 64) + y1) / 16 ^^^ r % 8) + (2 * (e1 % 64) + y1) % 16) = p at h2
    have hpp : pieceAt us r i' + 4 * j' ≤ p ∧ p < pieceAt us r i' + 4 * j' + 4 := by omega
    have hrng : outAt_ us ≤ p ∧ p < outAt_ us + 32768 := by have := outAt_rng hu hr (show i' < 16 by omega); omega
    have S := W.out_turns (c := t.1.val) hu hrng
    have hin2 : sm t.1.val p ∈ s := List.mem_of_getElem? h2
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e2 (sm t.1.val p) hr2 (by rw [Exec.In, hf2]; exact hin2)
    have hTw := S.reads W.ha (hO p hin2) (by omega) hrf
    generalize hk : 2 * t0 = κ at hTw
    cases hTw with
    | take => omega
    | @put tg xg ig t0' i'' j'' _ v hxg hcg hwg htg hi'' hj'' hpg hpin Dg =>
    obtain rfl : t0 = t0' := by omega
    have hlg2 := lane_lt tg
    obtain ⟨h3, rfl, rfl⟩ := piece_inj (by unfold rowOf; omega) hr hi'' (by omega) hj'' (by omega) hpin hpp
    obtain rfl := thr_eq hcg (congrArg Fin.val hg) (by unfold rowOf at h3; omega) (by unfold rowOf at h3; omega)
    rw [h3] at Dg hpin
    have hv := hput i'' hi'' j'' hj'' xg ig w v hpg Dg
    obtain ⟨n1, hn1, hn2⟩ : ∃ n1, H.rv e2 = .num n1 ∧ H.wv e = .num n1 := by
      obtain ⟨n1, hn1⟩ := (W.ha.wf.rv_wf e2 hr2).number fun w l hw => by
        obtain ⟨g1, -, -, g2⟩ := W.ha.wf.rf_wf _ _ _ hw
        rw [Exec.In, hf2] at g2
        obtain ⟨p, rfl, g3, g4⟩ := mem_by.1 (hm.source l g2)
        rw [htt] at g2 hw
        have S := W.out_turns (c := t.1.val) hu (p := p) (by omega)
        obtain ⟨n, hn⟩ := S.num (S.reads W.ha (hO p g2) (by omega) hw) g1
        rw [hn]; rfl
      exact ⟨n1, hn1, by rw [← hn1]; simp [Exec.wv, hev, acc?]⟩
    refine ⟨n1, hn2, fun j hj => ?_⟩
    have hfe : H.fp e = g' := by simp [Exec.fp, hev]
    rw [hfe] at hj
    obtain rfl : j = p0 := by
      have a1 := (List.getElem?_eq_some_iff.1 hj); have a2 := (List.getElem?_eq_some_iff.1 h1)
      obtain ⟨b1, b2⟩ := a1; obtain ⟨b3, b4⟩ := a2
      exact (List.Nodup.getElem_inj_iff hm.nodup).1 (b2.trans b4.symm)
    have hby := W.read_byte (j := p - (pieceAt us r i'' + 4 * j'')) hr2 hn1 (by rw [hf2]; exact h2) hrf (show H.wv w = .num v by simp [Exec.wv, Dg.ev, acc?]) (by simp only [Exec.fp, Dg.ev, Ev.fp]; exact by_at.2 ⟨by omega, by congr 1; omega⟩) (by rw [(W.home_sm _ _).1]; rfl)
    rw [hby, hv]
    have e3 : 4 * i'' + j'' = e1 / 2 := by omega
    have e4 : p - (pieceAt us r i'' + 4 * j'') = 2 * (e1 % 2) + y1 := by omega
    rw [e3, e4]
    unfold bits
    generalize D (e1 / 2) = X
    rcases (show e1 % 2 = 0 ∨ e1 % 2 = 1 by omega) with h5 | h5 <;> rcases (show y1 = 0 ∨ y1 = 1 by omega) with rfl | rfl <;> rw [h5] <;> norm_num <;> omega

/-- **The word that a complete run leaves in the log-sum-exp**: what the row's lane stored. -/
theorem final_lse (hX : (k.prog d).Executes runs H) (hD : Done k d runs F' z) {t0 us r L : Nat} (ht0 : t0 < (wld runs t).T) (hne : runs t ≠ []) (hL : L = (wld runs t).block k t.1 t0) (hu : us < 2) (hr : r < 128) (hq : q.row0 L + 128 * us + r < q.queries)
    {g : Thread k} (hg : g.1 = t.1) (hgw : wp g = 8 + r / 32) (hgl : ln g = r % 32) {V : Nat}
    (hput : ∀ (x : Item) (i : Nat) (e : E) (v : Nat) (g' : Fp), x.place = (t0 + 1, (wld runs t).n k q t.1 t0, 100 + us) → Do k q runs P ts F' H g x i 0 (.acc ⟨g', .write .weak v⟩) e → v = V % 2 ^ 32) :
    Final k H (lseAt q (q.row0 L + 128 * us + r) (q.tileH L) (q.tileB L)) 4 (V % 2 ^ 32) := by
  have hbL : L < q.nblocks := by
    obtain ⟨r, hr⟩ : ∃ r, (runs t)[0]? = some r := by cases h : runs t with | nil => exact (hne h).elim | cons r rs => exact ⟨r, rfl⟩
    exact hL ▸ W.blk hr ht0
  have hrow : rowOf (wp g) (ln g) = r := by unfold rowOf; omega
  have hwl : wld runs g = wld runs t := wd_c (congrArg Fin.val hg)
  have h8 := nest (nest (tileB_lt W.set hbL) (tileH_lt (L := L) W.set)) hq
  have hB : ∀ y1 < 4, (k.allocLoc 1 (lseAt q (q.row0 L + 128 * us + r) (q.tileH L) (q.tileB L) + y1)).isSome := fun y1 hy => by
    unfold lseAt; rw [Nat.add_assoc]
    refine buffer_at W.set W.set.host.outputs.2.1 ?_
    rw [show q.lseSize = 4 * (q.batches * q.heads * q.queries) by unfold Call.lseSize; ring]; omega
  obtain ⟨ls, hls, hlen, hget⟩ := bytesAt_get hB
  have heap {l : Loc} (h : l ∈ ls) : ∃ n o, l = .heap n o := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    have hi2 : i < 4 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [hget i hi2] at hi
    obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte hi; exact ⟨_, _, h⟩
  refine ⟨ls, hls, W.ends_of (by rw [hlen]; exact Nat.mod_lt _ (by decide)) (fun l hl => by obtain ⟨n, o, rfl⟩ := heap hl; rw [(W.space_ _).1]; rfl) (fun l hl => ?_) fun y1 l e hi hw hni hin => ?_⟩
  · obtain ⟨y1, hi⟩ := List.mem_iff_getElem?.1 hl
    have hy : y1 < 4 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [hget y1 hy] at hi
    obtain ⟨hF, -⟩ := hD.over g (hD.all t g hg.symm hne)
    obtain ⟨i1, m1, r1, hs⟩ := W.seen_all hF (lse_mem (k := k) (q := q) (c := g.1) (w := wp g) (l := ln g) (us := us) (by omega) (by rw [hwl]; exact ht0) hu (by rw [hwl, hg, ← hL, hrow]; omega))
    have hd := hs.is; unfold Is at hd
    rw [hwl, congrArg Fin.val hg, ← hL, hrow] at hd
    dsimp only at hd
    cases hd with
    | @stl _ _ _ v g' hgg =>
    obtain ⟨e, he⟩ := hX.own_event (t := g) (i := i1) (k := 0) (j := 0) (x := .acc ⟨g', .write .weak v⟩) (by simp [ownAt, hs.rec_])
    refine ⟨e, by simp [Exec.Writes, acc?, he, Op.writes], not_init_own he, ?_⟩
    have hj : y1 < g'.length := by rw [hgg.1]; exact hy
    have h1 := hgg.2 y1 _ (List.getElem?_eq_getElem hj)
    unfold lseAt at hi
    rw [show q.lse + 4 * ((q.tileB L * q.heads + q.tileH L) * q.queries + (q.row0 L + r + 128 * us)) + y1 = q.lse + 4 * ((q.tileB L * q.heads + q.tileH L) * q.queries + (q.row0 L + 128 * us + r)) + y1 by omega, hi] at h1
    obtain rfl := Option.some.inj h1
    simp only [Exec.In, Exec.fp, he, Ev.fp]; exact List.getElem_mem hj
  · have hy : y1 < 4 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    have hl := List.mem_of_getElem? hi
    rw [hget y1 hy] at hi
    obtain ⟨n, o, hh⟩ := heap hl
    have hT : Logged k q runs P ts F' H l e := by
      rcases W.heap_at hni (.inr hw) hin hh with ⟨-, -, h⟩ | ⟨-, -, h | h⟩
      · exact (h hw).elim
      · exfalso
        obtain ⟨m, g1, g2⟩ := W.tiled_rng h
        obtain rfl := KLaunch.allocLoc_inj hi g1
        have := W.set.host.outputs.2.2.2.1
        have e2 : q.lseSize = 4 * (q.batches * q.heads * q.queries) := by unfold Call.lseSize; ring
        unfold Apart at this; unfold lseAt at g2; omega
      · exact h
    cases hT with
    | @mk t' x' i' g' t1 u' L' j0' v' hw' ht' hu' hp' hL' hr' hx' D' hj' hl' =>
    have hbL' : L' < q.nblocks := hL' ▸ W.blk D'.seen.choose_spec.rec_ ht'
    have h1 := KLaunch.allocLoc_inj hi hl'.2
    unfold lseAt at h1
    have h2 : (q.tileB L * q.heads + q.tileH L) * q.queries + (q.row0 L + 128 * us + r) = (q.tileB L' * q.heads + q.tileH L') * q.queries + (q.row0 L' + rowOf (wp t') (ln t') + 128 * u') := by omega
    obtain ⟨h3, h4⟩ := nest_inj hq hr' h2
    obtain ⟨h5, h6⟩ := nest_inj (tileH_lt W.set) (tileH_lt W.set) h3
    have l2 := lane_lt t'
    obtain ⟨h7, rfl, h8⟩ := W.row_inj hbL hbL' hu hu' (r0 := r) (r0' := rowOf (wp t') (ln t')) hr (by unfold rowOf; omega) (by omega)
    obtain rfl := tile_inj W.set hbL hbL' h7 h6 h5
    obtain ⟨hcc, rfl⟩ := block_one W.set W.V.sched hne (W.ran D') ht0 ht' (hL.symm.trans hL')
    obtain rfl := thr_eq (congrArg Fin.val (hg.trans hcc)) rfl (by unfold rowOf at h8; omega) (by unfold rowOf at h8; omega)
    have hv := hput x' i' e v' g' (by rw [hp', hwl, hg]) D'
    refine ⟨v', by simp [Exec.wv, D'.ev, acc?], fun j hj => ?_⟩
    have hj2 : g'[j]? = some l := by simpa [Exec.fp, D'.ev, Ev.fp] using hj
    -- the byte's place in the word
    obtain ⟨⟨r1, hs⟩, hev⟩ := D'
    obtain ⟨_, r2, h9, h10, j1, h11⟩ := W.V.of_own hev
    cases h9; rw [hs.rec_] at h10; cases h10
    have hd := hs.is; unfold Is at hd; rw [hx'] at hd
    cases hd with
    | @stl _ _ _ v2 g2 hgg =>
    rcases j1 with _ | j1 <;> simp at h11
    obtain ⟨rfl, rfl⟩ := h11
    have h12 := KLaunch.allocLoc_inj hi (hgg.2 j l hj2)
    unfold lseAt at h12
    obtain rfl : j = y1 := by omega
    rw [hv]
end Play
end Lachesis.FA4Causal
