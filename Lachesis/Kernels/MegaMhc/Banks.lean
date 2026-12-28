import Kernels.MegaMhc.Globals

/-! # What was done before a poll read zero

Warps 12 to 15 store a split's sums and products in the scratch buffer, meet, and the elected lane of each arrives at the gate; warp 12 waits there before it tells the tile's counter for Mix. So all these stores are before what a token of Mix does past its poll (`Ways.mixed`). Warp 3 stores its own sums and waits for its copies before each of its lanes tells the counter for Norm: these are before what a ticket does past its poll (`Ways.normed`, `Ways.copied`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The gate of the splits. -/
abbrev gateW := 227600

set_option maxRecDepth 100000 in
theorem stores_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with
    | some (.gl st _ a) => !it.stop && (isCount a || !st || match t with
      | .drain .. => Nat.blt it.o (t.barrier false)
      | .coef .. => Nat.blt it.o (t.barrier false)
      | _ => true)
    | some (.save ..) => match t with | .coef _ last _ => (List.range 4).any fun k => Nat.blt it.o (saveA last k) && Nat.blt (saveA last k) (saveB last k) && Nat.blt (saveB last k) (if last then 301 else 333) | _ => false
    | _ => true) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem drains_long : (Tag.all.all fun t => match t with | .drain _ true .. => Nat.blt 98 t.log.len | _ => true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem tells_in : (Tag.all.all fun t => t.tells.all fun w => Nat.blt w.1 t.log.len) = true := by decide +kernel
theorem Tag.tell_in {t : Tag} (h : t.ok = true) {w : Nat × Which} (hw : w ∈ t.tells) : w.1 < t.log.len := Nat.blt_eq.mp (List.all_eq_true.1 (List.all_eq_true.1 tells_in t (Tag.mem_all t h)) w hw)
def Tag.drains : Tag → Bool | .drain _ true .. => true | _ => false
theorem drain_len {t : Tag} (h : t.ok = true) (hd : t.drains = true) : 98 < t.log.len := by
  have := List.all_eq_true.1 drains_long t (Tag.mem_all t h)
  cases t <;> first | (cases hd; done) | skip
  rename_i a el q h' last
  cases el <;> [cases hd; exact Nat.blt_eq.mp this]

theorem run_only (x o : Nat) : ∀ (l : List Mark) (s : Cnt), Cnt.run x s (upto l o) = Cnt.run x s (upto (l.filter fun m => Nat.beq m.a x) o)
  | [], _ => rfl
  | m :: l, s => by
    have ih := run_only x o l
    unfold upto Cnt.run at ih ⊢
    cases h1 : Nat.blt m.o o <;> cases h2 : Nat.beq m.a x <;> simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.foldl_cons]
    · exact ih s
    · exact ih s
    · rw [show s.step x m = s by unfold Cnt.step; rw [h2]; rfl]; exact ih s
    · exact ih _
/-- The leg's marks at the gate. -/
def gates (w12 el h : Bool) (q : Nat) : List Mark :=
  (if el then [⟨if h then 83 else 98, gateW, .arr 1 0⟩] else []) ++ if w12 then [⟨if h then (if el then 89 else 84) else if el then 104 else 99, gateW, .hop (q % 2 == 1)⟩] else []
private theorem gates_all : ((List.range 4).all fun q => [true, false].all fun a => [true, false].all fun b => [true, false].all fun c => [true, false].all fun d => decide ((Tag.drain a b q c d).marks.filter (fun m => Nat.beq m.a gateW) = gates a b c q) && (Tag.drain a b q c d).marks.all fun m => Nat.blt m.o 1000) = true := by decide +kernel
/-- What a turn does at the gate, up to an offset: past `83`, or `98` for the lower lanes, the elected has arrived, and past `89` or `104` warp 12 has waited. -/
theorem gate_run {q A H o : Nat} (hq : q < 4) (w12 el h last : Bool) (hH : w12 = true → H % 2 = q % 2) :
    Cnt.run gateW ⟨A, 0, H⟩ (upto (Tag.drain w12 el q h last).marks o) = ⟨A + if el ∧ (if h then 83 else 98) < o then 1 else 0, 0, H + if w12 ∧ (if h then (if el then 89 else 84) else if el then 104 else 99) < o then 1 else 0⟩ := by
  have hb : ∀ b : Bool, b ∈ [true, false] := by decide
  rw [run_only, of_decide_eq_true (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 gates_all q (List.mem_range.2 hq)) _ (hb w12)) _ (hb el)) _ (hb h)) _ (hb last))).1]
  have e : w12 = true → (Nat.beq (H % 2) 0 == (q % 2 == 1)) = false := fun h12 => by rw [hH h12]; rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> rfl
  have st1 : ∀ {A H n : Nat}, Cnt.step gateW ⟨A, 0, H⟩ ⟨n, gateW, .arr 1 0⟩ = ⟨A + 1, 0, H⟩ := rfl
  have st2 : w12 = true → ∀ {A n : Nat}, Cnt.step gateW ⟨A, 0, H⟩ ⟨n, gateW, .hop (q % 2 == 1)⟩ = ⟨A, 0, H + 1⟩ := fun h12 {A n} => by unfold Cnt.step; dsimp only; rw [e h12]; rfl
  cases el <;> cases w12 <;> simp only [gates, upto, Cnt.run, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, List.filter_cons, List.filter_nil, List.foldl_nil, Nat.blt_eq, false_and, true_and, Nat.add_zero]
  · generalize (if h = true then 84 else 99) = a
    by_cases h1 : a < o <;> simp only [h1, ite_true, ite_false, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    exact st2 rfl
  · generalize (if h = true then 83 else 98) = a
    by_cases h1 : a < o <;> simp only [h1, ite_true, ite_false, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    exact st1
  · generalize (if h = true then 83 else 98) = a
    generalize (if h = true then 89 else 104) = b
    by_cases h1 : a < o <;> by_cases h2 : b < o <;> simp only [h1, h2, ite_true, ite_false, List.foldl_cons, List.foldl_nil, Nat.add_zero, st1] <;> exact st2 rfl

theorem gate_stand {w : Nat} (h0 : 12 ≤ w) (h1 : w < 16) (el h : Bool) : ∀ i, stand w el h gateW i = ⟨if el then i else 0, 0, if w = 12 then i else 0⟩
  | 0 => by have : ¬w = 3 := by omega
            simp [stand, begins, this]
  | i + 1 => by
    rw [stand, gate_stand h0 h1 el h i]
    have ht : turnTag w el h false (i % 24) = .drain (decide (w = 12)) el (i % 24 % 4) h false := by unfold turnTag; simp only [show ¬w = 0 by omega, show ¬w = 1 by omega, show ¬w = 2 by omega, show ¬w = 3 by omega, show ¬w < 12 by omega, ite_false]
    have hb : ∀ b : Bool, b ∈ [true, false] := by decide
    have hu : upto (Tag.drain (decide (w = 12)) el (i % 24 % 4) h false).marks 1000 = (Tag.drain (decide (w = 12)) el (i % 24 % 4) h false).marks := upto_all fun m hm => by
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 gates_all _ (List.mem_range.2 (Nat.mod_lt _ (by omega)))) _ (hb _)) _ (hb el)) _ (hb h)) _ (hb false))).2 m hm
      rwa [Nat.blt_eq] at this
    rw [ht, ← hu, gate_run (Nat.mod_lt _ (by omega)) _ _ _ _ (fun h => by rw [ite_eq_left (of_decide_eq_true h)]; omega)]
    cases el <;> cases h <;> by_cases h12 : w = 12 <;> simp [h12]

section
variable {S : Launches} {X : Run S} (W : Ways X)

/-- Where a thread of the draining warps stands at the gate, in its turn `s`. -/
theorem Ways.gate_at {u : Threads S} (h0 : 12 ≤ (W.who u).w) (h1 : (W.who u).w < 16) {j s o : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (hj : j + (W.who u).skip = 7 + s) (hs : s < (W.who u).turns) (ho : o ≤ x.1.log.len) :
    ∃ q last, q < 4 ∧ x.1 = .drain (decide ((W.who u).w = 12)) (W.who u).el q (W.who u).half last ∧
    W.arrs u gateW (W.base u j + o) = (if (W.who u).el then s else 0) + (if (W.who u).el ∧ (if (W.who u).half then 83 else 98) < o then 1 else 0) ∧
    W.hops u gateW (W.base u j + o) = (if (W.who u).w = 12 then s else 0) + if (W.who u).w = 12 ∧ (if (W.who u).half then (if (W.who u).el then 89 else 84) else if (W.who u).el then 104 else 99) < o then 1 else 0 := by
  have ht := W.turn_of hx hj hs h1
  have hd : ∀ last, turnTag (W.who u).w (W.who u).el (W.who u).half last (s % 24) = .drain (decide ((W.who u).w = 12)) (W.who u).el (s % 24 % 4) (W.who u).half last := fun last => by
    unfold turnTag; simp only [show ¬(W.who u).w = 0 by omega, show ¬(W.who u).w = 1 by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, show ¬(W.who u).w < 12 by omega, ite_false]
  rw [hd] at ht
  refine ⟨_, _, Nat.mod_lt _ (by omega), ht, ?_⟩
  have hc := W.cnt_leg u gateW hx ho
  rw [hj, Who.sched_loop hs h1, gate_stand h0 h1, ht, gate_run (Nat.mod_lt _ (by omega)) _ _ _ _ (fun h => by rw [ite_eq_left (of_decide_eq_true h)]; omega)] at hc
  unfold Ways.arrs Ways.hops
  rw [hc]
  simp

/-- **What the draining warps store of a split is before the split is told to Mix.** -/
theorem Ways.drained {v u : Threads S} (hκ : u.1 = v.1) (hb : u.2.1.val = v.2.1.val) (h0 : 12 ≤ (W.who v).w) (h1 : (W.who v).w < 16) {j j' s : Nat} {x : Tag × Spot} (hx : W.tag v j = some x) (hj : j + (W.who v).skip = 7 + s) (hs : s < (W.who v).turns)
    {it : Item} (hit : it ∈ x.1.log.items) {n : Nat} {a : Term} (hp : it.place = some (.gl true n a)) (ha : isCount a = false) {e : X.E} {k : Nat} {z : Ev Loc} (he : X.H.ev e = .own v (v, W.base v j + it.o) k z) (ce : X.H.tcgen05 e = false)
    {b : Spot} {o : Nat} (hc : W.Counting u j' b o .toMix) (hj' : j' + (W.who u).skip = 7 + s) {i : X.E} {k' : Nat} {z' : Ev Loc} (hi : X.H.ev i = .own u (u, W.base u j' + o) k' z') (ci : X.H.tcgen05 i = false) : X.H.BasePath e i := by
  have h2 : 2 ≤ (W.who v).w := by omega
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 stores_all x.1 (Tag.mem_all _ (W.tag_ok v hx))) it hit
  rw [hp] at h3
  have ho : it.on = none := by unfold Item.place at hp; cases h : it.on with | none => rfl | some => simp [h] at hp
  have hlt := Tag.item_lt (W.tag_ok v hx) hit
  obtain ⟨q, last, hq, ht, -⟩ := W.gate_at h0 h1 hx hj hs (Nat.zero_le _)
  have hm : meeting x.1 false = true := by
    have := lined_at (W.tag_ok v hx); rw [ht] at this ⊢; simp only [lined, Bool.and_eq_true] at this; exact this.1.1.1.1.1
  have h3 : it.stop = false ∧ it.o < x.1.barrier false := by rw [ht] at h3 ⊢; simpa [ha] using h3
  obtain ⟨ue, m, hel, hw, htu, hju, x', hx', e', F⟩ := W.hands hx hj hs h2 h1 hit ho h3.1 he (.inl ce) (op := fun h => (x.1.led h).barrier false) (fun h => by
    dsimp only
    rw [turnTag_led (el := (W.who v).el) (h := (W.who v).half) (by omega), ← W.turn_of hx hj hs h1]; exact meeting_at hm h h3.2.le)
  have hws : (W.who ue).w = (W.who v).w := hw
  obtain ⟨q1, last1, -, ht1, g1, -⟩ := W.gate_at (u := ue) (by omega) (by omega) hx' hju (by omega) (o := if (W.who ue).half then 83 else 98) (by have := drain_len (W.tag_ok ue hx'); rw [e', turnTag_led (el := (W.who v).el) (h := (W.who v).half) (by omega), ← W.turn_of hx hj hs h1, ht] at this ⊢; have := this rfl; split <;> omega)
  have hF : W.Reaches (X.H.BasePath e) ue gateW s := by
    have := (F.mono (show W.base ue j + (x.1.led (W.who ue).half).barrier false + 1 ≤ W.base ue j + (if (W.who ue).half then 83 else 98) by
      rw [ht]; dsimp only [Tag.led, Tag.barrier]; cases (W.who ue).half <;> simp <;> omega)).reaches W.begun (fun _ _ h h' => h.trans h') (x := gateW) (by decide) (by decide) (by rw [hws, hel]; interval_cases (W.who v).w <;> rfl)
    rw [g1] at this
    simpa [hel] using this
  obtain ⟨t', hx2, htl⟩ := hc.tag
  have hT := hc.told
  rw [hj'] at hT
  generalize e7 : 7 + s = j7 at hT
  cases hT with | toMix s' hs' hw' he' hd =>
  have hts : (W.who u).turns = (W.who u).splits := by unfold Who.turns; simp [hw']
  obtain ⟨q2, last2, -, ht2, -, g2⟩ := W.gate_at (u := u) (by omega) (by omega) hx2 hj' (by omega) (o := if 15 < (W.who u).l then 101 else 116) (Tag.tell_in (W.tag_ok u hx2) htl).le
  refine hF u (hκ.trans m.launch) (hb.trans m.cta) _ ?_ hi le_rfl (.inl ci)
  rw [g2]
  have : (W.who u).half = decide (15 < (W.who u).l) := by unfold Who.half; rw [hw']; rfl
  simp only [hw', he', this, ite_true, true_and, decide_eq_true_eq]
  split <;> simp

variable {W}
/-- The step that told is before the poll. -/
theorem Ways.Asks.told {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {c : Which} (h : W.Asks u j x it c) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (c.word (W.who u) x.2) q)
    {v : Threads S} {j' : Nat} {a : Spot} {o : Nat} {c' : Which} (hv : v.1 = u.1) (hc : W.Counting v j' a o c') (hr : c'.red = true) (hw : c'.word (W.who v) a = c.word (W.who u) x.2) :
    ∃ i, X.H.ev i = .own v (v, W.base v j' + o) 0 (.issue .elem) ∧ X.H.BasePath i q := by
  have hq' := hq
  unfold Ways.Asked at hq'
  obtain ⟨r0, -, hr0, -⟩ := Run.own_pos hq'
  have ht := h.small (List.getElem?_eq_some_iff.1 hr0).1.le (Run.here hq')
  have hκ : v.1.val = u.1.val := congrArg Fin.val hv
  obtain ⟨e, F, -, -, h3⟩ := h.arrived ht hq (p := (W.who v).seat a c') (by rw [← hw, ← hκ, rowsAt_eq, ← W.rows_eq]; exact (hc.told.tile (W.fits v)).2.1)
  rw [← hw, ← hκ] at F
  obtain ⟨h1, hm⟩ := hc.only F
  obtain ⟨i0, k, z, h5⟩ := h1.step
  obtain ⟨r, -, hr', -⟩ := Run.own_pos h5
  have hR := (hc.record hr' (Run.here h5)).add hr' h1 hm
  have h3 := h3 (hR.adds.2.2.2.2.2 hr)
  rw [hr] at hR
  cases hR with
  | unit h6 h7 => exact ⟨_, h6, (IssueEdge.base ⟨(obj_unit h7).trans rfl, by simp [Exec.issueOf, h7]⟩).trans (h3.base (by simp [Exec.IsRestrictedFence, h7]) (by simp [Exec.IsRestrictedFence, hq']))⟩

/-- **What the draining warps stored of a tile is before what a token of it does past its poll.** -/
theorem Ways.Asks.mixed {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} (h : W.Asks u j x it .ofMix) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (Which.ofMix.word (W.who u) x.2) q)
    {v : Threads S} (hv : v.1 = u.1) (h0 : 12 ≤ (W.who v).w) (h1 : (W.who v).w < 16) {j' s : Nat} {y : Tag × Spot} (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + s) (hs : s < (W.who v).splits)
    {i : Item} (hit : i ∈ y.1.log.items) {n : Nat} {a : Term} (hp : i.place = some (.gl true n a)) (ha : isCount a = false) {e : X.E} {k : Nat} {z : Ev Loc} (he : X.H.ev e = .own v (v, W.base v j' + i.o) k z) (ce : X.H.tcgen05 e = false)
    (hd : ((W.who v).b + 148 * s) / 20 = x.2.tok / 64) : X.H.BasePath e q := by
  obtain ⟨u0, e1, e2, e3, e4⟩ := W.maker_there (κ := v.1) v.2.1 (w := 12) (by omega)
  have hb : (W.who u0).b = (W.who v).b := by rw [W.isB, W.isB, e2]
  have hsp : (W.who u0).splits = (W.who v).splits := by unfold Who.splits Who.tiles; rw [W.rows_eq, W.rows_eq, hb, e1]
  obtain ⟨j2, a2, h2, hc, hw, -⟩ := W.counting_of (.toMix (u := W.who u0) (a := (W.who u0).split s) s (by omega) e3 e4 rfl)
  obtain ⟨i0, h3, h4⟩ := h.told hq (e1.trans hv) hc rfl (by rw [hw]; simp only [Which.word, Who.split]; rw [hb, hd])
  refine (W.drained e1 e2 h0 h1 hy hj ?_ hit hp ha he ce hc h2 h3 (by simp [Exec.tcgen05, h3]; rfl)).trans h4
  unfold Who.turns; rwa [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]

/-- What warp 3's elected lane tells Norm of its split. -/
theorem Ways.Asks.split {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} (h : W.Asks u j x it .ofNorm) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (Which.ofNorm.word (W.who u) x.2) q)
    {v : Threads S} (hv : v.1 = u.1) (h0 : (W.who v).w = 3) (he : (W.who v).el = true) {j' s : Nat} {y : Tag × Spot} (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + s) (hs : s < (W.who v).splits)
    (hd : ((W.who v).b + 148 * s) / 20 = pairOf (W.who u) x.2 / 32) : ∃ r i, y.1 = .coef true (decide (s + 1 = (W.who v).splits)) r ∧ X.H.ev i = .own v (v, W.base v j' + if s + 1 = (W.who v).splits then 301 else 333) 0 (.issue .elem) ∧ X.H.BasePath i q := by
  obtain ⟨j2, a2, h2, hc, hw, -⟩ := W.counting_of (.toNorm (u := W.who v) (a := (W.who v).split s) s hs h0 he rfl)
  obtain rfl : j2 = j' := by omega
  obtain ⟨i0, h3, h4⟩ := h.told hq hv hc rfl (by rw [hw]; simp only [Which.word, Who.split]; rw [hd])
  have ht : (W.who v).turns = (W.who v).splits := by unfold Who.turns; simp [h0]
  refine ⟨s % 24 % 4, i0, ?_, ?_, h4⟩
  · rw [W.turn_of hy hj (by omega) (by omega), h0, he, ht]; rfl
  · rw [h3]; unfold Who.last; simp

/-- **What warp 3 stored of a tile is before what a ticket does past its poll**: the sums, -/
theorem Ways.Asks.normed {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} (h : W.Asks u j x it .ofNorm) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (Which.ofNorm.word (W.who u) x.2) q)
    {v : Threads S} (hv : v.1 = u.1) (h0 : (W.who v).w = 3) {j' s : Nat} {y : Tag × Spot} (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + s) (hs : s < (W.who v).splits)
    {i : Item} (hit : i ∈ y.1.log.items) {n : Nat} {a : Term} (hp : i.place = some (.gl true n a)) (ha : isCount a = false) {e : X.E} {k : Nat} {z : Ev Loc} (he : X.H.ev e = .own v (v, W.base v j' + i.o) k z) (ce : X.H.tcgen05 e = false)
    (hd : ((W.who v).b + 148 * s) / 20 = pairOf (W.who u) x.2 / 32) : X.H.BasePath e q := by
  have ht : (W.who v).turns = (W.who v).splits := by unfold Who.turns; simp [h0]
  have hT := W.turn_of hy hj (by omega) (by omega)
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 stores_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) i hit
  rw [hp] at h3
  have hy1 : y.1 = .coef (W.who v).el (decide (s + 1 = (W.who v).splits)) (s % 24 % 4) := by rw [hT, h0, ht]; rfl
  have hm : meeting y.1 false = true := by
    have := lined_at (W.tag_ok v hy); rw [hy1] at this ⊢; simp only [lined, Bool.and_eq_true] at this; exact this.1
  have h3 : i.stop = false ∧ i.o < y.1.barrier false := by rw [hy1] at h3 ⊢; simpa [ha] using h3
  have ho : i.on = none := by unfold Item.place at hp; cases h : i.on with | none => rfl | some => simp [h] at hp
  obtain ⟨ue, m, hel, hw, htu, hju, x', hx', e', F⟩ := W.hands hy hj (by omega) (by omega) (by omega) hit ho h3.1 he (.inl ce) (op := fun h => (y.1.led h).barrier false) (fun h => by
    dsimp only
    rw [turnTag_led (el := (W.who v).el) (h := (W.who v).half) (by omega), ← hT]; exact meeting_at hm h h3.2.le)
  have hb : (W.who ue).b = (W.who v).b := by rw [W.isB, W.isB, m.cta]
  have hsp : (W.who ue).splits = (W.who v).splits := by unfold Who.splits Who.tiles; rw [W.rows_eq, W.rows_eq, hb, m.launch]
  obtain ⟨r, i0, h4, h5, h6⟩ := h.split hq (m.launch.symm.trans hv) (hw.trans h0) hel hx' hju (by omega) (by rw [hb]; exact hd)
  refine (F h5 ?_ (.inl (by simp [Exec.tcgen05, h5]; rfl))).trans h6
  rw [hy1, hsp]; dsimp only [Tag.led, Tag.barrier]
  by_cases h : s + 1 = (W.who v).splits <;> simp [h] <;> omega

/-- and the copies, whose completion its elected lane has waited for. -/
theorem Ways.Asks.copied {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} (h : W.Asks u j x it .ofNorm) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (Which.ofNorm.word (W.who u) x.2) q)
    {v : Threads S} (hv : v.1 = u.1) (h0 : (W.who v).w = 3) (hel : (W.who v).el = true) {j' s : Nat} {y : Tag × Spot} (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + s) (hs : s < (W.who v).splits)
    {i : Item} (hit : i ∈ y.1.log.items) {b : Buf} {o : Nat} {a : Box} (hp : i.place = some (.save b o a)) {e i0 : X.E} {k : Nat} (h1 : X.H.issueOf e = some i0) (h2 : X.H.ev i0 = .own v (v, W.base v j' + i.o) k (.issue .bulkGroup)) (hob : X.H.obj e = false)
    (hd : ((W.who v).b + 148 * s) / 20 = pairOf (W.who u) x.2 / 32) : X.H.IsBulk e ∧ ∃ f, X.Ends e f ∧ X.H.BasePath f q := by
  obtain ⟨r, t, hy1, h5, h6⟩ := h.split hq hv h0 hel hy hj hs hd
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 stores_all y.1 (Tag.mem_all _ (W.tag_ok v hy))) i hit
  rw [hp, hy1] at h3
  have hL := lined_at (W.tag_ok v hy)
  rw [hy1] at hL
  simp only [lined, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hL
  obtain ⟨n, hn, h3⟩ := List.any_eq_true.1 h3
  simp only [Bool.and_eq_true, Nat.blt_eq] at h3
  obtain ⟨⟨g1, g2⟩, g3⟩ := h3
  have hL := List.all_eq_true.1 hL.2 n hn
  rw [Bool.and_eq_true] at hL
  refine ⟨⟨i0, h1, by simp [Exec.asyncOp, h2]; rfl⟩, ?_⟩
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h5
  have hr := (List.getElem?_eq_some_iff.1 hr).1
  have g3 : saveB (decide (s + 1 = (W.who v).splits)) n < if s + 1 = (W.who v).splits then 301 else 333 := by simpa using g3
  obtain ⟨g, hg⟩ := W.lit hy (by rw [hy1]; exact hL.1) rfl (by omega) ((Run.here h5).mono (by omega))
  obtain ⟨d, hd⟩ := W.lit hy (by rw [hy1]; exact hL.2) rfl (by omega) ((Run.here h5).mono (by omega))
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  refine ⟨d, ⟨⟨hob, .inr ⟨i0, .bulkGroup, ⟨h1, by simp [Exec.asyncOp, h2]⟩, ?_⟩⟩, fun t r k n h => by rw [hd] at h; cases h⟩, (Run.path hd h5 (.inl (by omega)) (.inl (by simp [Exec.tcgen05, hd])) (.inl (by simp [Exec.tcgen05, h5]; rfl))).trans h6⟩
  simp only [Exec.TrackedByArm, hd, ite_true]
  exact ⟨.inl trivial, g, Prog.po_own hro h2 hg (.inl (by omega)), ⟨_, _, _, hg⟩, Prog.po_own hro hg hd (.inl (by omega))⟩
end
end Lachesis.MegaMhc
