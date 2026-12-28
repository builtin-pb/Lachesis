import Kernels.MegaMhc.BufferSafe
import Kernels.MegaMhc.CellRanks

/-! # What is read past a poll was written

A poll that read zero has heard of every split of its tile (`Ways.Asks.told`), and the thread that told it has waited for each warp, whose lanes had all come: so each store of the tile is there (`Ways.Asks.laid`), and each byte of the scratch that is read past a poll has its one writer (`Ways.scratch_source`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem apart_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with
    | some (.gl ..) => t.stops.all fun it' => !Nat.beq it'.o it.o
    | some (.save ..) => t.stops.all fun it' => !Nat.beq it'.o it.o
    | _ => true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem heap_items : (Tag.all.all fun t => t.heap.all fun g => !g.1 || isCount g.2.2.term || t.log.items.any fun it => match it.place with
    | some (.gl st n a) => st == g.1 && Nat.beq n g.2.1 && decide (a = g.2.2.term)
    | _ => false) = true := by decide +kernel
theorem Tag.heap_item {t : Tag} (h : t.ok = true) {n : Nat} {g : Glo} (hg : (true, n, g) ∈ t.heap) (hc : isCount g.term = false) : ∃ it ∈ t.log.items, it.place = some (.gl true n g.term) := by
  have h0 := List.all_eq_true.1 (List.all_eq_true.1 heap_items t (Tag.mem_all t h)) _ hg
  dsimp only at h0
  rw [hc] at h0
  obtain ⟨it, h1, h2⟩ := List.any_eq_true.1 h0
  refine ⟨it, h1, ?_⟩
  split at h2
  · next st' n' a hp =>
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, decide_eq_true_eq] at h2
    rw [hp, h2.1.1, h2.1.2, h2.2]
  · cases h2

section
variable {S : Launches} {X : Run S} {W : Ways X} {e f : X.E} {u v : Threads S} {j j' : Nat} {x y : Tag × Spot} {it it' : Item} {p : Place} {wr : Bool} {κ : Fin S.launches.length} {b : Buf} {o : Nat}

theorem Ways.thread_at (W : Ways X) (κ : Fin S.launches.length) {b w l : Nat} (hb : b < 148) (hw : w < 24) (hl : l < 32) : ∃ v : Threads S, v.1 = κ ∧ (W.who v).b = b ∧ (W.who v).w = w ∧ (W.who v).l = l := by
  have hn : S.launches[κ].ℓ.nthreads = 768 := (X.setup κ).nthreads
  refine ⟨⟨κ, ⟨b, lt_of_lt_of_eq hb (X.setup κ).nctas.symm⟩, ⟨32 * w + l, by rw [hn]; omega⟩⟩, rfl, ?_, ?_, ?_⟩
  · rw [W.isB]
  · rw [W.isW]; dsimp only; omega
  · rw [W.isL]; dsimp only; omega

/-- **A lane has done its leg's part before its elected lane is past the warp's barrier.** -/
theorem Ways.came {s : Nat} (hx : W.tag v j = some x) (hj : j + (W.who v).skip = 7 + s) (hs : s < (W.who v).turns) (h2 : 3 ≤ (W.who v).w) (h16 : (W.who v).w < 16) (hm : meeting x.1 false = true) (hit : it ∈ x.1.log.items) (ho : it.o ≤ x.1.barrier false) (hq : ∀ it' ∈ x.1.stops, it'.o ≠ it.o)
    (ev : ∀ u, Mate u v → (W.who u).el = true → ∃ x' e' i' k' z', W.tag u j = some x' ∧ x'.1 = x.1.led (W.who u).half ∧ X.H.ev e' = .own u (u, i') k' z' ∧ W.base u j + (x.1.led (W.who u).half).barrier false < i') :
    ∃ i, W.base v j + it.o < i ∧ i < (X.all v).length ∧ X.Here v i := by
  obtain ⟨u, m, hel⟩ := W.elected v
  obtain ⟨x', e', i', k', z', h1, h3, h4, h5⟩ := ev u m hel
  have hw := (W.who_mate m).w
  obtain ⟨h6, h7⟩ := meeting_at hm (W.who u).half ho
  rw [← h3] at h5 h6 h7
  exact came_to m (by rw [← hw]; omega) h1 hx h6 (Tag.item_lt (W.tag_ok v hx) hit) hq h7 h4 h5

/-- The elected lane's leg is its mates'. -/
theorem Ways.lead {s : Nat} (hx : W.tag v j = some x) (hj : j + (W.who v).skip = 7 + s) (hs : s < (W.who v).turns) (h2 : 3 ≤ (W.who v).w) (h16 : (W.who v).w < 16) (m : Mate u v) (hel : (W.who u).el = true) :
    (W.who u).w = (W.who v).w ∧ (W.who u).b = (W.who v).b ∧ (W.who u).turns = (W.who v).turns ∧ j + (W.who u).skip = 7 + s ∧ ∃ x', W.tag u j = some x' ∧ x'.1 = x.1.led (W.who u).half := by
  have hm := W.who_mate m
  obtain ⟨hk, ht⟩ := hm.same (by rw [← hm.w]; omega)
  have hw := hm.w
  have hj' : j + (W.who u).skip = 7 + s := by rw [hk]; exact hj
  have hs' : s < (W.who u).turns := by rw [ht]; exact hs
  have hx' : W.tag u j = some ((W.who u).turn s) := by change (W.who u).sched (j + (W.who u).skip) = _; rw [hj', Who.sched_turn hs']
  refine ⟨hw.symm, hm.b.symm, ht, hj', _, hx', ?_⟩
  rw [W.turn_of hx' hj' hs' (by omega), hel, ← hw, ht, turnTag_led (el := (W.who v).el) (h := (W.who v).half) h2, ← W.turn_of hx hj hs h16]

/-- **Every store of a polled tile is there**: past its poll, a token of Mix has the draining warps' of its tile's splits, -/
theorem Ways.Asks.mixed_there (h : W.Asks u j x it .ofMix) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (Which.ofMix.word (W.who u) x.2) q)
    (hv : v.1 = u.1) (h0 : 12 ≤ (W.who v).w) (h1 : (W.who v).w < 16) {s : Nat} (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + s) (hs : s < (W.who v).splits)
    (hit : it' ∈ y.1.log.items) {n : Nat} {g : Glo} (hg : (true, n, g) ∈ y.1.heap) (hp : it'.place = some (.gl true n g.term)) (ha : isCount g.term = false)
    (hd : ((W.who v).b + 148 * s) / 20 = x.2.tok / 64) : ∃ i, W.base v j' + it'.o < i ∧ i < (X.all v).length ∧ X.Here v i := by
  obtain ⟨u0, e1, e2, e3, e4⟩ := W.maker_there (κ := v.1) v.2.1 (w := 12) (by omega)
  have hb : (W.who u0).b = (W.who v).b := by rw [W.isB, W.isB, e2]
  have hsp : (W.who u0).splits = (W.who v).splits := by unfold Who.splits Who.tiles; rw [W.rows_eq, W.rows_eq, hb, e1]
  obtain ⟨j2, a2, h2, hc, hw, -⟩ := W.counting_of (.toMix (u := W.who u0) (a := (W.who u0).split s) s (by omega) e3 e4 rfl)
  obtain ⟨i0, h3, -⟩ := h.told hq (e1.trans hv) hc rfl (by rw [hw]; simp only [Which.word, Who.split]; rw [hb, hd])
  have ht : (W.who v).turns = (W.who v).splits := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]
  have ht0 : (W.who u0).turns = (W.who u0).splits := by unfold Who.turns; simp [e3]
  obtain ⟨q1, last, hq1, hy1, -⟩ := W.gate_at h0 h1 hy hj (by omega) (Nat.zero_le _)
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 stores_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) it' hit
  rw [hp, hy1] at h4
  have h4 : it'.stop = false ∧ it'.o < y.1.barrier false := by rw [hy1]; simpa [ha] using h4
  have h4 := h4.2
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 apart_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) it' hit
  rw [hp] at h5
  have hm : meeting y.1 false = true := by
    have := lined_at (W.tag_ok v hy); rw [hy1] at this ⊢; simp only [lined, Bool.and_eq_true] at this; exact this.1.1.1.1.1
  refine W.came hy hj (by omega) (by omega) h1 hm hit h4.le (fun a ha => by have := List.all_eq_true.1 h5 a ha; intro e; simp [e] at this) fun ue m hel => ?_
  obtain ⟨w1, w2, w3, hju, x', hx', e'⟩ := Ways.lead hy hj (by omega) (by omega) h1 m hel
  have hlen := drain_len (W.tag_ok ue hx') (by rw [e', hy1]; cases (W.who ue).half <;> rfl)
  obtain ⟨_, _, _, _, g1, -⟩ := W.gate_at (u := ue) (by omega) (by omega) hx' hju (by omega) (o := if (W.who ue).half then 83 else 98) (by split <;> omega)
  obtain ⟨t', hx2, htl⟩ := hc.tag
  obtain ⟨_, _, _, _, _, g2⟩ := W.gate_at (u := u0) (by omega) (by omega) hx2 h2 (by omega) (o := if 15 < (W.who u0).l then 101 else 116) (Tag.tell_in (W.tag_ok u0 hx2) htl).le
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h3
  have hh : (W.who u0).half = decide (15 < (W.who u0).l) := by unfold Who.half; rw [e3]; rfl
  obtain ⟨ia, _, _, _, _, a, _, k1, -, -, -, -, -, -, D, -⟩ := W.begun.cross (u := ue) (u' := u0) (x := gateW) (i := W.base ue j' + if (W.who ue).half then 83 else 98) (i' := W.base u0 j2 + if 15 < (W.who u0).l then 101 else 116)
    (e1.trans m.launch) (e2.trans m.cta) (by decide) (by rw [w1, hel]; interval_cases (W.who v).w <;> rfl) (List.getElem?_eq_some_iff.1 hr).1.le (Run.here h3) (by
      rw [g1, g2]
      simp only [hel, e3, e4, hh, ite_true, true_and, decide_eq_true_eq]
      by_cases h15 : 15 < (W.who u0).l <;> simp [h15])
  obtain ⟨i1, k, z, k2, -⟩ := D.root
  refine ⟨x', i1, ia, k, z, hx', e', k2, lt_of_lt_of_le ?_ k1⟩
  rw [hy1]; dsimp only [Tag.led, Tag.barrier]; cases (W.who ue).half <;> simp

/-- and a ticket of Norm warp 3's. -/
theorem Ways.Asks.normed_there (h : W.Asks u j x it .ofNorm) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (Which.ofNorm.word (W.who u) x.2) q)
    (hv : v.1 = u.1) (h0 : (W.who v).w = 3) {s : Nat} (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + s) (hs : s < (W.who v).splits)
    (hit : it' ∈ y.1.log.items) {n : Nat} {g : Glo} (hp : it'.place = some (.gl true n g.term)) (ha : isCount g.term = false)
    (hd : ((W.who v).b + 148 * s) / 20 = pairOf (W.who u) x.2 / 32) : ∃ i, W.base v j' + it'.o < i ∧ i < (X.all v).length ∧ X.Here v i := by
  have ht : (W.who v).turns = (W.who v).splits := by unfold Who.turns; simp [h0]
  have hy1 : y.1 = .coef (W.who v).el (decide (s + 1 = (W.who v).splits)) (s % 24 % 4) := by rw [W.turn_of hy hj (by omega) (by omega), h0, ht]; rfl
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 stores_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) it' hit
  rw [hp, hy1] at h4
  have h4 : it'.stop = false ∧ it'.o < y.1.barrier false := by rw [hy1]; simpa [ha] using h4
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 apart_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) it' hit
  rw [hp] at h5
  have hm : meeting y.1 false = true := by
    have := lined_at (W.tag_ok v hy); rw [hy1] at this ⊢; simp only [lined, Bool.and_eq_true] at this; exact this.1
  refine W.came hy hj (by omega) (by omega) (by omega) hm hit h4.2.le (fun a ha => by have := List.all_eq_true.1 h5 a ha; intro e; simp [e] at this) fun ue m hel => ?_
  obtain ⟨w1, w2, w3, hju, x', hx', e'⟩ := Ways.lead hy hj (by omega) (by omega) (by omega) m hel
  have hsp : (W.who ue).splits = (W.who v).splits := by unfold Who.splits Who.tiles; rw [W.rows_eq, W.rows_eq, w2, m.launch]
  obtain ⟨r, i0, -, h7, -⟩ := h.split hq (m.launch.symm.trans hv) (w1.trans h0) hel hx' hju (by omega) (by rw [w2]; exact hd)
  refine ⟨x', i0, _, _, _, hx', e', h7, ?_⟩
  rw [hy1, hsp]; dsimp only [Tag.led, Tag.barrier]
  by_cases h : s + 1 = (W.who v).splits <;> simp [h]

/-- A store that its thread is past is in the execution, with each of its bytes. -/
theorem Ways.laid (hy : W.tag v j = some y) (hit : it ∈ y.1.log.items) {n : Nat} {g : Glo} (hg : (true, n, g) ∈ y.1.heap) (hpl : it.place = some (.gl true n g.term)) (hc : g.buf (W.who v) ≠ .counters)
    {i : Nat} (hi : W.base v j + it.o < i) (hl : i < (X.all v).length) (hh : X.Here v i) {a : Nat} (ha : a < n) :
    ∃ e, W.Use e v j y it (.gl true n g.term) true ∧ X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + a)) := by
  obtain ⟨w, r, hw, hr, ts, -, hn, rfl⟩ := W.global hy hit hpl (hi.trans hl) (hh.mono hi.le) hg hc
  have h1 : a / w < ts.length := (Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.mul_comm]; omega)
  obtain ⟨e, he⟩ := Guide.own_ev (hh.mono hi) (k := 0) (j := a / w) (z := .acc ⟨glw ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + a / w * w) w, .write .weak (ts[a / w].eval (W.val v j) % 2 ^ (8 * w))⟩) (by
    unfold ownAt; rw [hr]
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
    rw [List.getElem?_zipIdx]
    simp [List.getElem?_eq_getElem h1])
  have hwr : X.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes]
  refine ⟨e, ⟨hy, Who.at_of (W.fits v).w hy, hit, hpl, .inl ⟨_, _, he⟩, iff_of_true rfl hwr⟩, hwr, (by rintro ⟨_, _, h⟩; rw [he] at h; cases h), ?_⟩
  rw [Exec.In, Exec.fp_own he]
  refine List.mem_map.2 ⟨gl ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + a), List.mem_map.2 ⟨a % w, List.mem_range.2 (Nat.mod_lt _ hw), ?_⟩, byte_gl (k := ⟨S, v.1⟩) _ _ (X.setup v.1).mem⟩
  rw [Nat.add_assoc, Nat.div_add_mod']

/-- A split has stored byte `o` of the scratch of launch `κ`. -/
def Ways.Laid (W : Ways X) (κ : Fin S.launches.length) (o : Nat) : Prop := ∃ e v j' y it' n' g', v.1 = κ ∧ W.Use e v j' y it' (.gl true n' (Glo.term g')) true ∧ y.1.ticks = false ∧ (true, n', g') ∈ y.1.heap ∧ g'.buf (W.who v) = .scratch ∧ X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, κ⟩ .scratch o)

/-- **Each byte of the scratch that a leg reads past its poll has been written**, by a split of the tile. -/
theorem Ways.Use.source {n : Nat} {g : Glo} (U : W.Use f u j x it (.gl false n g.term) wr) (hg : (false, n, g) ∈ x.1.heap) (hgb : g.buf (W.who u) = .scratch) (P : Past (W.who u) x .scratch o) (hl : X.H.In f (hp ⟨S, u.1⟩ .scratch o)) :
    W.Laid u.1 o := by
  have hc : g.buf (W.who u) ≠ .counters := hgb ▸ nofun
  have ht : ∀ {v : Threads S}, v.1 = u.1 → (W.who v).tiles = (W.who u).tiles := fun h => by unfold Who.tiles; rw [W.rows_eq, W.rows_eq, h]
  have leg : ∀ (v : Threads S) (s : Nat), s < (W.who v).turns → ∃ j', j' + (W.who v).skip = 7 + s ∧ W.tag v j' = some ((W.who v).turn s) := by
    intro v s hs
    have := W.skip_le v
    refine ⟨7 + s - (W.who v).skip, by omega, ?_⟩
    change (W.who v).sched (7 + s - (W.who v).skip + (W.who v).skip) = _
    rw [Nat.sub_add_cancel (by omega), Who.sched_turn hs]
  have mix : ∀ {d w l a n' : Nat} {g' : Glo}, x.1.asks = some .ofMix → d / 20 = x.2.tok / 64 → x.2.tok / 64 < (W.who u).tiles → 12 ≤ w → w < 16 → l < 32 → (∀ (v : Who) (q : Nat) (last : Bool), v.w = w → v.l = l → (true, n', g') ∈ (Tag.drain (decide (v.w = 12)) v.el q v.half last).heap) → (∀ v, g'.buf v = .scratch) → a < n' →
      (∀ (v : Who) (z : Spot), v.w = w → v.l = l → v.tiles = (W.who u).tiles → z.d = d → g'.off v z + a = o) → W.Laid u.1 o := by
    intro d w l a n' g' ha h1 h2 h3 h4 h5 hm hb' h6 h7
    obtain ⟨v, e1, e2, e3, e4⟩ := W.thread_at u.1 (b := d % 148) (w := w) (l := l) (Nat.mod_lt _ (by omega)) (by omega) h5
    obtain ⟨it0, q, A, -, hq, -⟩ := U.polled hg hc hl ha
    have hs : d / 148 < (W.who v).splits := by unfold Who.splits; rw [ht e1, e2]; omega
    have htu : (W.who v).turns = (W.who v).splits := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨j', hj, hy⟩ := leg v (d / 148) (by omega)
    obtain ⟨q1, last, -, hy1, -⟩ := W.gate_at (by omega) (by omega) hy hj (by omega) (Nat.zero_le _)
    have hgm : (true, n', g') ∈ ((W.who v).turn (d / 148)).1.heap := hy1 ▸ hm _ q1 last e3 e4
    have hcc : isCount g'.term = false := Glo.count_of (u := W.who v) (by rw [hb']; exact nofun)
    obtain ⟨it', hit, hpl⟩ := Tag.heap_item (W.tag_ok v hy) hgm hcc
    obtain ⟨i, k1, k2, k3⟩ := A.mixed_there hq e1 (by omega) (by omega) hy hj hs hit hgm hpl hcc (by rw [e2]; omega)
    obtain ⟨e, U', we, ie, le⟩ := W.laid hy hit hgm hpl (by rw [hb']; exact nofun) k1 k2 k3 h6
    have hz : ((W.who v).turn (d / 148)).2.d = d := by
      have : ((W.who v).turn (d / 148)).2 = (W.who v).split (d / 148) := by unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [this]; simp only [Who.split]; omega
    rw [hb', h7 _ _ e3 e4 (ht e1) hz, e1] at le
    exact ⟨e, v, j', _, it', n', g', e1, U', by rw [hy1]; rfl, hgm, hb' _, we, ie, le⟩
  have hL := (W.fits u).l
  cases P with
  | squares v ha hb hl' ht' hv ho =>
    refine mix (d := 20 * (x.2.tok / 64) + (W.who u).l) (w := 12 + x.2.tok % 64 / 16) (l := x.2.tok % 16) (a := v) (n' := 4) (g' := .square) ha (by omega) ht' (by omega) (by omega) (by omega) (fun v q last h1 h2 => ?_) (fun _ => rfl) hv fun v z h1 h2 h3 h4 => ?_
    · have : v.half = false := by unfold Who.half; rw [ite_eq_right (by omega), h2]; exact decide_eq_false (by omega)
      rw [this]; simp [Tag.heap]
    · simp only [Glo.off, h1, h2, h3, h4]; omega
  | products i v ha hb hi ht' hv ho =>
    refine mix (d := 20 * (x.2.tok / 64) + i) (w := 12 + x.2.tok % 64 / 16) (l := 4 * (x.2.tok % 8) + min (W.who u).l 23 / 2 % 4) (a := 4 * (min (W.who u).l 23 % 2) + v) (n' := 8) (g' := .product (x.2.tok % 16 / 8) (min (W.who u).l 23 / 8)) ha (by omega) ht' (by omega) (by omega) (by omega)
      (fun v q last h1 h2 => ?_) (fun _ => rfl) (by omega) fun v z h1 h2 h3 h4 => ?_
    · simp only [Tag.heap, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact .inr ⟨_, by omega, _, by omega, rfl⟩
    · simp only [Glo.off, laneRow, h1, h2, h4]; omega
  | preSquares i v ha hb hl' hi ht' hv ho =>
    obtain ⟨v1, e1, e2, e3, e4⟩ := W.thread_at u.1 (b := (20 * (pairOf (W.who u) x.2 / 32) + i) % 148) (w := 3) (l := (2 * (pairOf (W.who u) x.2 % 32) + (W.who u).l) % 32) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
    obtain ⟨it0, q, A, -, hq, -⟩ := U.polled hg hc hl ha
    have hs : (20 * (pairOf (W.who u) x.2 / 32) + i) / 148 < (W.who v1).splits := by unfold Who.splits; rw [ht e1, e2]; omega
    have htu : (W.who v1).turns = (W.who v1).splits := by unfold Who.turns; simp [e3]
    obtain ⟨j', hj, hy⟩ := leg v1 ((20 * (pairOf (W.who u) x.2 / 32) + i) / 148) (by omega)
    have hy1 := W.turn_of hy hj (by omega) (by omega)
    rw [e3] at hy1
    have hgm : (true, 4, Glo.preSquare ((2 * (pairOf (W.who u) x.2 % 32) + (W.who u).l) / 32)) ∈ ((W.who v1).turn ((20 * (pairOf (W.who u) x.2 / 32) + i) / 148)).1.heap := by
      rw [hy1]
      rcases (by omega : (2 * (pairOf (W.who u) x.2 % 32) + (W.who u).l) / 32 = 0 ∨ (2 * (pairOf (W.who u) x.2 % 32) + (W.who u).l) / 32 = 1) with h | h <;> rw [h] <;> simp [turnTag, Tag.heap]
    have hcc : isCount (Glo.preSquare ((2 * (pairOf (W.who u) x.2 % 32) + (W.who u).l) / 32)).term = false := Glo.count_of (u := W.who v1) nofun
    obtain ⟨it', hit, hpl⟩ := Tag.heap_item (W.tag_ok v1 hy) hgm hcc
    obtain ⟨i', k1, k2, k3⟩ := A.normed_there hq e1 e3 hy hj hs hit hpl hcc (by rw [e2]; omega)
    obtain ⟨e, U', we, ie, le⟩ := W.laid hy hit hgm hpl nofun k1 k2 k3 hv
    have hz : ((W.who v1).turn ((20 * (pairOf (W.who u) x.2 / 32) + i) / 148)).2.d = 20 * (pairOf (W.who u) x.2 / 32) + i := by
      have : ∀ s, ((W.who v1).turn s).2 = (W.who v1).split s := by intro s; unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e3]
      rw [this]; simp only [Who.split]; omega
    rw [show Glo.off (W.who v1) ((W.who v1).turn ((20 * (pairOf (W.who u) x.2 / 32) + i) / 148)).2 (Glo.preSquare ((2 * (pairOf (W.who u) x.2 % 32) + (W.who u).l) / 32)) + v = o by simp only [Glo.off, hz, e4, ht e1]; omega, e1] at le
    exact ⟨e, v1, j', _, it', 4, _, e1, U', by rw [hy1]; rfl, hgm, rfl, we, ie, le⟩
  | y _ _ _ _ _ _ hb => cases hb

/-- **A byte of the scratch is written once.** -/
theorem Ways.scratch_once (W : Ways X) (we : X.H.Writes e) (wf : X.H.Writes f) (ie : ¬X.H.IsInit e) (jf : ¬X.H.IsInit f) (le : X.H.In e (hp ⟨S, κ⟩ .scratch o)) (lf : X.H.In f (hp ⟨S, κ⟩ .scratch o)) : e = f := by
  rcases W.writers ie jf (.inr we) (.inr wf) we wf (b := .scratch) nofun le lf with ⟨v, n, -, F, F'⟩ | ⟨h, -⟩
  · obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap ie (.inr we) le
    obtain ⟨rfl, rfl⟩ := U.step.same F
    obtain rfl := U.writes.2 we
    have hW := H.what (W.fits u) U.who nofun
    obtain ⟨n, a, rfl⟩ : ∃ n a, p = .gl true n a := by
      cases hW with
      | square _ _ _ _ _ _ _ _ _ _ h | product _ _ _ _ _ _ _ _ _ _ _ _ _ h | preSquare _ _ _ _ _ _ _ _ _ _ _ h => exact ⟨_, _, h⟩
      | new _ _ _ _ _ _ hb => split_ifs at hb
      | copy _ _ _ z _ _ _ _ _ hb => cases z <;> cases hb
      | out _ _ _ _ _ hb => cases hb
    obtain ⟨g, hg, rfl, hgb, -⟩ := H.line_of
    exact U.once hg (hgb ▸ nofun) F' le lf
  · cases h

/-- What a thread reads of the scratch, it reads past a poll that has heard of who wrote it. -/
theorem Ways.scratch_read (W : Ways X) (rf : X.H.Reads f) (jf : ¬X.H.IsInit f) (lf : X.H.In f (hp ⟨S, κ⟩ .scratch o)) : ¬X.H.Writes f ∧ ∃ e, X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, κ⟩ .scratch o) ∧ (∃ V, X.H.wv e = .num V) ∧ X.H.Cause e f := by
  obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap jf (.inl rf) lf
  obtain rfl := h1.resolve_left nofun
  have hwr : wr = false := by
    by_contra h
    obtain rfl : wr = true := by simpa using h
    obtain ⟨n, a, rfl⟩ : ∃ n a, p = .gl true n a := by
      cases H.what (W.fits u) U.who nofun with
      | square _ _ _ _ _ _ _ _ _ _ h | product _ _ _ _ _ _ _ _ _ _ _ _ _ h | preSquare _ _ _ _ _ _ _ _ _ _ _ h => exact ⟨_, _, h⟩
      | new _ _ _ _ _ _ hb => split_ifs at hb
      | copy _ _ _ z _ _ _ _ _ hb => cases z <;> cases hb
      | out _ _ _ _ _ hb => cases hb
    obtain ⟨g, hg, rfl, hgb, -⟩ := H.line_of
    obtain ⟨_, _, _, _, -, h2⟩ := U.word hg (hgb ▸ nofun)
    simp [Exec.Reads, Exec.acc?, h2, Op.reads] at rf
  subst hwr
  obtain ⟨P, n, g, rfl, hg, hgb⟩ := H.past (W.fits u) U.who (.inl rfl) (.inl rfl)
  obtain ⟨e, v, j', y, it', n', g', hv, U', ty, hg', hgb', we, ie, le⟩ := U.source hg hgb P lf
  obtain ⟨u', j2, x', it2, p', wr', h3, U2, H'⟩ := W.heap ie (.inr we) le
  obtain ⟨rfl, h5⟩ := U2.step.same U'.step
  obtain ⟨rfl, -⟩ := W.leg_one _ U2.tag U'.tag U2.lt U'.lt h5
  obtain rfl := Option.some.inj (U2.tag.symm.trans U'.tag)
  obtain rfl := U2.writes.2 we
  obtain ⟨_, _, _, _, -, h6⟩ := U'.word hg' (hgb' ▸ nofun)
  exact ⟨(fun h => nomatch U.writes.2 h), e, we, ie, le, ⟨_, by simp [Exec.wv, Exec.acc?, h6]; rfl⟩, U2.fed U hv.symm H' H nofun ty (.inl rfl) (.inr we) le lf⟩

/-- **The source of what is read of the scratch** is the one store of the byte, before the read. -/
theorem Ways.scratch_source (W : Ways X) (h : X.H.rf e (hp ⟨S, κ⟩ .scratch o) f) : ¬X.H.IsInit e ∧ (∃ V, X.H.wv e = .num V) ∧ X.H.Cause e f := by
  obtain ⟨we, rf, le, lf⟩ := X.ha.wf.rf_wf _ _ _ h
  obtain ⟨nw, e', we', ie', le', hV, hc⟩ := W.scratch_read rf rf.not_init lf
  have ie : ¬X.H.IsInit e := fun i => by
    have hne : e ≠ e' := fun h => ie' (h ▸ i)
    refine X.ha.co_cycle (X.ha.co_of_cause_rf h we' le' hne.symm (fun h => nw (h ▸ we')) hc) (X.ha.wf.co_init _ _ i we' ⟨_, le, le'⟩ hne)
  obtain rfl := W.scratch_once we we' ie ie' le le'
  exact ⟨ie, hV, hc⟩
end
end Lachesis.MegaMhc
