import Kernels.MegaMhc.SharedSafe
import Proofs.Kit.Matrix.Handoff

/-! # The ranks of the uses of the Tensor Memory

A's four slots go round between Post's stores and the products; D's two between the products and the draining warps' loads. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

abbrev aC (h : Nat) : List Nat := [aE h, aF h]
abbrev dC (q : Nat) : List Nat := [dE q, dF q]

theorem Tag.met_lt (t : Tag) {it : Item} (h : it ∈ t.stops) {n : Nat} (hn : it.o < n) : t.met it.o < t.met n := by
  have hs : (t.stops.filter fun a => Nat.blt a.o it.o).Sublist (t.stops.filter fun a => Nat.blt a.o n) := List.monotone_filter_right _ fun a h' => by rw [Nat.blt_eq] at h' ⊢; omega
  refine lt_of_le_of_ne hs.length_le fun e => ?_
  have h1 : it ∈ t.stops.filter fun a => Nat.blt a.o n := List.mem_filter.2 ⟨h, by rw [Nat.blt_eq]; exact hn⟩
  rw [← hs.eq_of_length e] at h1
  have := (List.mem_filter.1 h1).2
  rw [Nat.blt_eq] at this; omega

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}

/-- **Past its warp's barrier a thread knows that a mate has come to it**: at least as far as past step `o` of the leg. -/
theorem came_to {u v : Threads S} (m : Mate u v) (h2 : 2 ≤ (W.who u).w) {j : Nat} {x x' : Tag × Spot} (hx : W.tag u j = some x) (hx' : W.tag v j = some x') {op o : Nat} (h0 : x.1.has .pull op = true) (ho : o < x'.1.log.len) (hq : ∀ it ∈ x'.1.stops, it.o ≠ o) (hlt : x'.1.met o ≤ x.1.met op)
    {e' : X.E} {i' k' : Nat} {z' : Ev Loc} (h' : X.H.ev e' = .own u (u, i') k' z') (hi : W.base u j + op < i') : ∃ i, W.base v j + o < i ∧ i < (X.all v).length ∧ X.Here v i := by
  obtain ⟨it, hit, rfl, his⟩ := Tag.has_item h0
  unfold Item.is at his
  rw [Bool.and_eq_true] at his
  replace his := his.2
  split at his <;> first | (cases his; done) | skip
  all_goals first | (rename_i hb _; cases hb; done) | skip
  rename_i n hl
  obtain ⟨r', -, hr', -⟩ := Run.own_pos h'
  have hq' := Nat.lt_trans hi (List.getElem?_eq_some_iff.1 hr').1
  have hu := Run.here h'
  have hP := W.paid u _ hq'.le (hu.mono hi.le)
  have K := W.leg u hx (m := it.o) (by omega) hP
  have I := K.item it hit le_rfl hq'
  have hs : it ∈ x.1.stops := List.mem_filter.2 ⟨hit, by rw [Item.stop, hl]; rfl⟩
  have hc := W.count u hx (Tag.item_lt (W.tag_ok u hx) hit).le hq'.le hP
  obtain ⟨ins, a0, b0, rest, hrec, rfl⟩ := Guide.goes_well (W := W.toGuide) hq' (hu.mono hi) hP (fun v _ i' hi' hh _ => W.paid v i' hi'.le hh) (W.pull_rec hq' ((x.1.stops_eq (W.tag_ok u hx)).2.2 it hs) I hl) nofun
  obtain ⟨q, hqe⟩ := Guide.own_ev (hu.mono hi) (k := 1) (j := 0) (z := .acc ⟨[meetOf u (W.st u (W.base u j + it.o)).meets], .read (.strong .acquire .cta) (.wait (.reached 32)) b0⟩) (by rw [Guide.own_rec (X := X) hq', hrec]; rfl)
  obtain ⟨-, y, -, -, a, ia, ka, sa, ua, ha, ⟨ja, o', ins', hma⟩, -⟩ := X.joined m hqe
  have hva := Run.here ha
  obtain ⟨ra, na, hra, hna⟩ := Run.own_pos ha
  have hia := (List.getElem?_eq_some_iff.1 hra).1
  rw [Guide.own_rec hia] at hma
  have hma : Warp.MeetR (X.all v)[ia] (meetOf u (W.st u (W.base u j + it.o)).meets) o' ins' := ⟨_, _, hma⟩
  have hn := (W.mate_of hia hma).2
  refine ⟨ia, ?_, hia, hva⟩
  obtain ⟨j', x2, hx2, it', hs', rfl, -, -, -, h7, h8⟩ := W.meets_in v hia (W.paid v ia hia.le hva) hma
  have hm := W.who_mate m
  have hsk := (hm.same h2).1
  rw [h8, hc, Who.past_alike hm h2, hsk] at hn
  have h9 := (List.getElem?_eq_some_iff.1 h7).1
  rcases Nat.lt_trichotomy j' j with h | rfl | h
  · exfalso
    have h3 := (W.who v).past_mono (show j' + (W.who v).skip + 1 ≤ j + (W.who v).skip by omega)
    have h4 : (W.who v).past (j' + (W.who v).skip + 1) = (W.who v).past (j' + (W.who v).skip) + x2.1.sites.length := by
      have : (W.who v).sched (j' + (W.who v).skip) = some x2 := hx2
      simp [Who.past, this]
    omega
  · obtain rfl := Option.some.inj (hx'.symm.trans hx2)
    by_contra h3
    have := x'.1.met_lt hs' (n := o) (by have := hq it' hs'; omega)
    omega
  · have := W.base_lt v hx' (j' := j') h
    omega

theorem np_cl (X : Run S) {κ : Fin S.launches.length} {c r j : Nat} {u : Threads S} (hu : u.1 = κ) : ∀ l', (sid S).byte l' = cl ⟨S, κ⟩ c r j → ¬Plain ⟨S, u.1⟩ l' := by
  intro l' h hp
  subst hu
  obtain ⟨-, -, e⟩ := cl_of (ρ := fun _ => 0) (c' := c) (w := 0) (L := 0) (d := 0) (B := 0) (wr := true) (p := .quiet) X (.inl hp) h
  obtain ⟨_, e', _, h4, _⟩ := hp.apart
  exact h4 _ _ _ (Prod.mk.inj (e'.symm.trans e)).2

section
variable {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}

/-- Past the thread's wait for its loads or stores and the before-fence behind it, they are done. -/
theorem waited {st : Bool} {i0 : X.E} {b : Access Loc X.E .unit} (hx : W.tag u j = some x) {o ow oe : Nat} (h1 : X.H.ev e = .unit i0 b) (h2 : X.H.ev i0 = .own u (u, W.base u j + o) 0 (.issue (if st then .tcSt else .tcLd))) (hb : b.op.obj = false)
    (hw : x.1.has (.tc st) ow = true) (he : x.1.has .before oe = true) (g1 : o < ow) (g2 : ow < oe) {i : Nat} (hi : W.base u j + oe < i) (hl : i < (X.all u).length) (hh : X.Here u i) :
    ∃ f, X.H.ev f = .own u (u, W.base u j + oe) 0 (.fence .tcBefore) ∧ X.Since (X.H.CompletedBy e) f := by
  obtain ⟨d, hd⟩ := W.lit hx hw rfl (by omega) (hh.mono (by omega))
  obtain ⟨f, hf⟩ := W.lit hx he rfl (by omega) (hh.mono (by omega))
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  obtain ⟨s, h3, h4⟩ := Issued.wait_before (w := st) ⟨by simp [issueOf, h1], by simp [asyncOp, h2]⟩ ((obj_unit h1).trans hb) hd hf (Prog.po_own hro h2 hd (.inl (by omega))) (Prog.po_own hro hd hf (.inl (by omega)))
  exact ⟨f, hf, s, h3, .inr h4⟩

/-- **Post's stores.** -/
theorem Use.store_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {g q k m : Nat} {el : Bool} (ht : x.1 = .postK g el q k) (hp : p = .tcSt m) {r0 j0 : Nat} (hl : X.H.In e (cl ⟨S, u.1⟩ u.2.1 r0 j0)) :
    ∃ i0 b, X.H.ev e = .unit i0 b ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .tcSt) ∧ (∃ V, b.op = .write .weak V) ∧ ∃ s r, j + (W.who u).skip = 7 + (6 * s + 1 + k) ∧ r < 4 ∧ m = 2 * (r % 2) + g ∧ (aIn g r < it.o ∧ it.o < aWait g r) ∧ X.Flow (X.Since (X.H.CompletedBy e)) u (W.base u j + aOut g r) ∧ W.Rank (X.H.CompletedBy e) e u (aC m) (2 * (8 * s + 2 * k + r / 2)) := by
  subst hp
  obtain ⟨i0, b, h1, h2, V, hV⟩ := U.unit rfl hm hl (np_cl X rfl)
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨w1, w2, hg, hel, hk, s, hs, hj, hq, -⟩ := hw
  have hi : 6 * s + 1 + k < (W.who u).turns := by unfold Who.turns; simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, w2, ite_true, ite_false]; omega
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht] at hn hL
  simp only [within, lined, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hn hL
  obtain ⟨r, hr, ⟨rfl, h3⟩, h4⟩ := hn
  have hL := List.all_eq_true.1 hL.2 r (List.mem_range.2 hr)
  simp only [Bool.and_eq_true] at hL
  obtain ⟨⟨l1, l2⟩, l3⟩ := hL
  have hg2 : g < 2 := by omega
  have h5 : aWait g r < aDone g r ∧ aDone g r < aOut g r := by clear * - hg2 hr; revert g; revert r; decide
  have E := fun (el h l : Bool) => ep_postK (el := el) (h := h) (l := l) w1 w2 (c := (6 * s + 1 + k) % 24) (by omega) (by omega)
  dsimp only at E
  rw [show (6 * s + 1 + k) % 24 % 6 - 1 = k by omega, show (6 * s + 1 + k) % 24 / 6 = s % 4 by omega, ← hg] at E
  obtain ⟨-, -, e1⟩ := U.counts (by omega) hi (by omega) (fun l _ => ((E _ _ l).2.2 r hr).1)
  obtain ⟨g1, g2, e2⟩ := U.counts (by omega) hi (by omega) (fun l _ => ((E _ _ l).2.2 r hr).2)
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2 g1 g2
  have hc : commits.contains (aF (g + 2 * (r % 2))) = false := by have : g + 2 * (r % 2) < 4 := by omega
                                                                  generalize g + 2 * (r % 2) = z at this ⊢; revert z; decide
  have hi0 : X.H.issueOf e = some i0 := by simp [issueOf, h1]
  have hob : X.H.obj e = false := (obj_unit h1).trans (by rw [hV]; rfl)
  have F : X.Flow (X.Since (X.H.CompletedBy e)) u (W.base u j + aOut g r) := by
    intro s' i' k' z hs' hle ent
    obtain ⟨r', -, hr', -⟩ := Run.own_pos hs'
    obtain ⟨f, hf, S'⟩ := waited (st := true) U.tag h1 h2 (by rw [hV]; rfl) (by rw [ht]; exact l2) (by rw [ht]; exact l3) h4 h5.1 (i := i') (by omega) (List.getElem?_eq_some_iff.1 hr').1 (Run.here hs')
    exact Run.since_lasts _ S' (Run.path hf hs' (.inl (by omega)) (.inr (by simp [tcBeforeFence, hf])) ent)
  have T : W.Turn (X.H.CompletedBy e) e u _ _ _ _ := ⟨gets_tc U.tag (by rw [ht]; exact l1) h2 rfl hi0 hob (by omega) e1.ge, e2 ▸ F.reaches B (Run.since_lasts _) g1 hc (g2 trivial)⟩
  rw [show g + 2 * (r % 2) = 2 * (r % 2) + g by omega] at T
  refine ⟨i0, b, h1, h2, ⟨V, hV⟩, s, r, by omega, hr, rfl, ⟨h3, h4⟩, F, T.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [aC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show 2 * (8 * s + 2 * k + r / 2) % 2 = 0 by omega]; rfl
  · omega
  · rw [show (2 * (8 * s + 2 * k + r / 2) + 1) % 2 = 1 by omega]; rfl
  · omega

/-- **The products**: what they read of A, and at D. -/
theorem Use.mul_ranks (B : W.Begun) (U : W.Use e u j x it p wr) {q k n o xo : Nat} {acc : Bool} (ht : x.1 = .mulK true q k) (hp : p = .mma q n o xo acc) {i0 : X.E} {b : Access Loc X.E .unit} (h1 : X.H.ev e = .unit i0 b)
    (h2 : X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue (.mma ((W.who u).base + 128 + 24 * q) (64, 24) false))) (hb : b.op.obj = false) :
    (W.who u).w = 2 ∧ (W.who u).el = true ∧ ∃ s r, j + (W.who u).skip = 7 + (6 * s + 1 + k) ∧ s < (W.who u).splits ∧ k < 4 ∧ (r < 8 ∧ mIn r < it.o ∧ it.o < mOut r) ∧ r % 4 = n / 4 ∧ q = s % 2 ∧ W.Rank (X.H.CompletedBy e) e u (aC (n / 4)) (2 * (8 * s + 2 * k + r / 4) + 1) ∧ W.Rank (X.H.CompletedBy e) e u (dC q) (2 * (s / 2)) := by
  obtain ⟨s, hj, hs, hk, hq, hw, hel, T⟩ := U.product B ht hp h1 h2 hb
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hn hL
  obtain ⟨r, hr, ⟨hr4, h3⟩, h4⟩ := hn
  have hL2 := List.all_eq_true.1 hL.2 r (List.mem_range.2 hr)
  have h5 : 13 ≤ mIn r ∧ mOut r ≤ 746 := by clear * - hr; revert r; decide
  have E := fun (h l : Bool) => ep_mul (h := h) (l := l) (c := (6 * s + 1 + k) % 24) (by omega) (by omega)
  dsimp only at E
  rw [show (6 * s + 1 + k) % 24 % 6 - 1 = k by omega, show (6 * s + 1 + k) % 24 / 6 = s % 4 by omega] at E
  have T1 := T (by rw [ht]; exact hL2) h3 h4 (by have := Nat.mod_lt r (show 0 < 4 by decide); generalize r % 4 = z at this ⊢; revert z; decide) (fun h l => ((E h l).2.2.2.2 r hr).1) (fun h l => ((E h l).2.2.2.2 r hr).2)
  have T2 := T (by rw [ht]; exact hL.1) (show 8 < it.o by omega) (show it.o < 756 by omega) (by have := Nat.mod_lt (s % 4) (show 0 < 2 by decide); generalize s % 4 % 2 = z at this ⊢; revert z; decide) (fun h l => (E h l).2.2.1) (fun h l => (E h l).2.2.2.1)
  rw [hr4] at T1
  rw [show s % 4 % 2 = q by omega] at T2
  refine ⟨hw, hel, s, r, hj, hs, hk, ⟨hr, h3, h4⟩, hr4, hq, T1.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_, T2.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [aC, dC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (2 * (8 * s + 2 * k + r / 4) + 1) % 2 = 1 by omega]; rfl
  · omega
  · rw [show (2 * (8 * s + 2 * k + r / 4) + 1 + 1) % 2 = 0 by omega]; rfl
  · omega
  · rw [show 2 * (s / 2) % 2 = 0 by omega]; rfl
  · omega
  · rw [show (2 * (s / 2) + 1) % 2 = 1 by omega]; rfl
  · omega

/-- **The draining warps' loads.** -/
theorem Use.load_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {q q' : Nat} {w12 el h last more : Bool} (ht : x.1 = .drain w12 el q h last) (hp : p = .tcLd q' more) {r0 j0 : Nat} (hl : X.H.In e (cl ⟨S, u.1⟩ u.2.1 r0 j0)) :
    ∃ i0 b, X.H.ev e = .unit i0 b ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .tcLd) ∧ (∃ v, b.op = .read .weak (.feed .tmem) v) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ q = s % 4 ∧ (∃ v x', Mate v u ∧ W.tag v j = some x' ∧ j + (W.who v).skip = 7 + s ∧ s < (W.who v).turns ∧ X.Flow (X.Since (X.H.CompletedBy e)) v (W.base v j + 65)) ∧ W.Rank (X.H.CompletedBy e) e u (dC (q % 2)) (2 * (s / 2) + 1) := by
  subst hp
  obtain ⟨i0, b, h1, h2, V, hV⟩ := U.unit rfl hm hl (np_cl X rfl)
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨w1, w2, -, hel, hh, s, hs, hj, hq, hla, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, show ¬(W.who u).w < 12 by omega, w2, ite_true, ite_false, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht] at hn hL
  simp only [within, lined, Bool.and_eq_true, Nat.blt_eq] at hn hL
  obtain ⟨⟨⟨⟨⟨-, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩ := hL
  have E := fun (el h l : Bool) => ep_drain (el := el) (h := h) (l := l) (c := s % 24) w1
  obtain ⟨-, -, e1⟩ := U.counts hj hi (by omega) (fun l _ => (E _ _ l).1)
  simp only [Bool.cond_true] at e1
  have hi0 : X.H.issueOf e = some i0 := by simp [issueOf, h1]
  have hob : X.H.obj e = false := (obj_unit h1).trans (by rw [hV]; rfl)
  have hx := W.turn_of U.tag hj hi (by omega)
  obtain ⟨it0, hit0, ho0, his0⟩ := Tag.has_item (show x.1.has .before 54 = true by rw [ht]; exact l4)
  have hlen := Tag.item_lt (W.tag_ok u U.tag) hit0
  rw [ho0] at hlen
  have h54 : ∀ it ∈ x.1.stops, it.o ≠ 54 := fun it h => by rw [ht] at h; have h9 := List.all_eq_true.1 l5 it h; intro h8; rw [h8] at h9; exact absurd h9 (by decide)
  have hbar : x.1.barrier true = 55 := by rw [ht]; rfl
  have hbar' : ∀ h, (x.1.led h).barrier true = 55 := fun h => by rw [ht]; rfl
  have hM := fun h => meeting_at (t := x.1) (tc := true) (by rw [ht]; exact l1) h (o := 54) (by rw [hbar]; omega)
  simp only [hbar'] at hM
  obtain ⟨v, m, hel'⟩ := W.elected u
  have hm := W.who_mate m
  obtain ⟨hk, htu⟩ := hm.same (by rw [← hm.w]; omega)
  have hvw : (W.who v).w = (W.who u).w := hm.w.symm
  have hj' : j + (W.who v).skip = 7 + s := by rw [hk]; exact hj
  have hi' : s < (W.who v).turns := by rw [htu]; exact hi
  have hx' : W.tag v j = some ((W.who v).turn s) := by change (W.who v).sched (j + (W.who v).skip) = _; rw [hj', Who.sched_turn hi']
  have e' := W.turn_of hx' hj' hi' (by omega)
  rw [hel', hvw, htu, turnTag_led (el := (W.who u).el) (h := (W.who u).half) (by omega), ← hx] at e'
  have F : X.Flow (X.Since (X.H.CompletedBy e)) v (W.base v j + 65) := by
    intro s' i' k' z hs' hle ent
    obtain ⟨i, g1, g2, g3⟩ := came_to m (by omega) hx' U.tag (op := 55) (o := 54) (by rw [e']; exact (hM _).1) hlen h54 (by rw [e']; exact (hM _).2) hs' (by omega)
    obtain ⟨f, hf, S'⟩ := waited (st := false) U.tag h1 h2 (by rw [hV]; rfl) (by rw [ht]; exact l3) (by rw [ht]; exact l4) hn.2 (by omega) g1 g2 g3
    have hon : it0.on = none := by unfold Item.is at his0; rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at his0; exact his0.1
    obtain ⟨v2, m2, hel2, hw2, -, -, -, -, -, F2⟩ := W.hands U.tag hj hi (by omega) (by omega) hit0 hon (by
      by_contra h; exact h54 it0 (List.mem_filter.2 ⟨hit0, by simpa using h⟩) ho0) (by rw [ho0]; exact hf) (.inr (by simp [tcBeforeFence, hf])) (op := fun _ => 55) (fun h => by
      dsimp only; rw [turnTag_led (el := (W.who u).el) (h := (W.who u).half) (by omega), ← hx, ho0]; exact hM h)
    obtain rfl : v2 = v := W.maker_one (m2.launch.symm.trans m.launch) (m2.cta.symm.trans m.cta) (hw2.trans hvw.symm) hel2 hel'
    exact Run.since_lasts _ S' (F2 hs' (by omega) ent)
  obtain ⟨g1, g2, -, e2⟩ := W.epoch hx' hj' hi' (by omega) (r := ⟨dE (s % 24 % 2), 65, false, s % 24 / 2, 12⟩) (by rw [hvw, hel']; exact (E true _ _).2.2.1)
  have g3 : holds (dE (s % 24 % 2)) (W.who v).w (W.who v).el = true := (W.epoch hx' hj' hi' (by omega) (r := ⟨dE (s % 24 % 2), 65, false, s % 24 / 2, 12⟩) (by rw [hvw, hel']; exact (E true _ _).2.2.1)).2.2.1 rfl
  simp only [Bool.cond_false] at e2 g1 g2
  have hc : commits.contains (dE (s % 24 % 2)) = false := by have := Nat.mod_lt (s % 24) (show 0 < 2 by decide); generalize s % 24 % 2 = z at this ⊢; revert z; decide
  have T : W.Turn (X.H.CompletedBy e) e u _ _ _ _ := ⟨gets_tc U.tag (by rw [ht]; exact l2) h2 rfl hi0 hob (by omega) e1.ge, (e2 ▸ F.reaches B (Run.since_lasts _) g1 hc g3 : W.Reaches _ v _ _).into m.launch m.cta⟩
  rw [show s % 24 % 2 = q % 2 by omega] at T
  refine ⟨i0, b, h1, h2, ⟨V, hV⟩, s, hj, hq, ⟨v, _, m, hx', hj', hi', F⟩, T.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [dC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (2 * (s / 2) + 1) % 2 = 1 by omega]; rfl
  · omega
  · rw [show (2 * (s / 2) + 1 + 1) % 2 = 0 by omega]; rfl
  · omega
end
end Ways
end Lachesis.MegaMhc
