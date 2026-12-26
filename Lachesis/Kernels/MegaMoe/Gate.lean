import Kernels.MegaMoe.GateA
import Kernels.MegaMoe.Places5
import Kernels.MegaMoe.HaltP
import Proofs.Kit.Counter

/-!
# The schedulers never all stand at closed gates

If each scheduler's lane rests at a gate or behind its last draw, and nobody has cleared the counters yet, then a gate of the lowest block that is waited for has been opened: the last write of each first counter is no less than what it asks for (`GateN.lean`, for the tickets that the lanes have heard). -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Gate Finset

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem late_lines : ((List.range len).all fun p => Nat.blt p 2700 || (Nat.ble 2700 (headOf p) && (cutOf (headOf p)).isSome)) = true := by decide +kernel
theorem gate_lines' : (headOf 2674 = 2671 ∧ headOf 2677 = 2671) ∧ (cutOf 2671).isSome ∧ told_.all (Nat.blt · 2700) = true := by decide +kernel

namespace World
/-- At a gate, or behind the last draw. -/
def PastDraws (p : Nat) : Prop := p = 2674 ∨ p = 2677 ∨ 2700 ≤ p
/-- **What a resting scheduler has drawn**: at a gate it holds a second ticket of the block that it waits for; behind its last draw it found none. -/
theorem AtRest.drawn (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {t : Thread k} (h7 : wp t = 7) (h0 : rk t = 0) {F : Nat} (H : W.AtRest t F) (hat : PastDraws (W.pc t F)) :
    ∃ g, Gate.Rest (sumTo (rowsOf C (rows k)) 32) (home t) (tickets W t F) g ∧ (W.pc t F < 2700 → ∃ c, g = some c ∧ W.ρ t F 137890 = c / 4) ∧ (2700 ≤ W.pc t F → g = none) := by
  have T := W.way t
  have TN := (R W).toLanes
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := gate_lines'
  -- within a block that hears nothing
  have here : ∀ {i p q}, i ≤ (W.runs t).length → W.pc t i = p → p < len → headOf p = q → q ≤ p → (∀ m, q ≤ m → m < p → quiet m = true) → W.pc t (i - (p - q)) = q ∧ tickets W t i = tickets W t (i - (p - q)) := fun {i p q} hi hpc hl hh hqp hq => by
    obtain ⟨g1, g2⟩ := T.stretch hi hpc hl
    rw [hh] at g1 g2
    refine ⟨(g2 _ le_rfl).trans (by omega), ?_⟩
    have := tickets_quiet (W := W) (t := t) (i := i - (p - q)) (p - q) fun m hm => by
      have := g2 (p - q - m) (by omega)
      rw [show i - (p - q - m) = i - (p - q) + m by omega] at this
      rw [show W.pc t _ = p - (p - q - m) from this]; exact hq _ (by omega) (by omega)
    rwa [show i - (p - q) + (p - q) = i by omega] at this
  have late : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → W.pc t i < len → 2700 ≤ W.pc t i → Gate.Rest (sumTo (rowsOf C (rows k)) 32) (home t) (tickets W t i) none := fun {i} hi hp hl h => by
    have h1 := List.all_eq_true.1 late_lines _ (List.mem_range.2 hl)
    rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1.resolve_left (by omega)
    obtain ⟨g1, g2⟩ := here hi rfl hl rfl (headOf_le _) fun m h3 _ => by
      simp only [quiet, Bool.not_eq_true', Bool.or_eq_false_iff, beq_dec, decide_eq_false_iff_not]; omega
    have D := World.drawn_at TN h7 h0 (i := i - (W.pc t i - headOf (W.pc t i))) (by omega) (hp.mono (by omega)) (by rw [g1]; exact h2)
    rw [g2]
    refine (D.other fun h => ?_).1 (by rw [g1]; exact h1)
    have := List.all_eq_true.1 a4 _ h
    rw [blt_dec, decide_eq_true_eq, g1] at this; omega
  have gate : ∀ {p}, p = 2674 ∨ p = 2677 → W.pc t F = p → ∃ g, Gate.Rest (sumTo (rowsOf C (rows k)) 32) (home t) (tickets W t F) g ∧ (W.pc t F < 2700 → ∃ c, g = some c ∧ W.ρ t F 137890 = c / 4) ∧ (2700 ≤ W.pc t F → g = none) := fun {p} hp h => by
    have hh : headOf p = 2671 := by rcases hp with rfl | rfl <;> assumption
    have hl : p < len := by rcases hp with rfl | rfl <;> decide
    obtain ⟨g1, g2⟩ := here H.le h hl hh (by omega) fun m h1 h2 => by
      simp only [quiet, Bool.not_eq_true', Bool.or_eq_false_iff, beq_dec, decide_eq_false_iff_not]; omega
    have D := World.drawn_at TN h7 h0 (i := F - (p - 2671)) ((Nat.sub_le ..).trans H.le) (H.past.mono (Nat.sub_le ..)) (by rw [g1]; exact a3)
    obtain ⟨φ, c, -, d2, d3, -⟩ := D.s2671 g1
    refine ⟨some c, by rw [g2]; exact d2, fun _ => ⟨c, rfl, ?_⟩, fun h' => by omega⟩
    rw [(at_head W H.le h hl hh (by omega)).2 _ (.inl (by decide))]; exact d3
  rcases hat with h | h | h
  · exact gate (.inl rfl) h
  · exact gate (.inr rfl) h
  refine ⟨none, ?_, fun h' => by omega, fun _ => rfl⟩
  by_cases hl : W.pc t F < len
  · exact late H.le H.past hl h
  · -- it has left
    obtain rfl : F = (W.runs t).length := by
      by_contra hne; exact hl (T.pc_lt (lt_of_le_of_ne H.le hne))
    have hend : W.pc t (W.runs t).length = len := by
      exact ((T.inv le_rfl).1).resolve_right fun h => hl h.1.fine.lt
    obtain ⟨j, h1, h2, -⟩ := T.nth (left_by R H.past hend)
    have h2 : W.pc t j = 5923 := h2
    have h3 : W.pc t (j + 1) = len := (W.nx (List.getElem?_eq_getElem h1)).ended (.inl ((congrArg line h2).trans outs.2.2.2.2))
    obtain h4 : (W.runs t).length = j + 1 := by
      by_contra hne; have := T.pc_lt (i := j + 1) (by omega); rw [show (W.st t (j + 1)).pc = len from h3] at this; omega
    rw [h4, tickets, heardT, quiet_none (by rw [h2]; decide), List.append_nil]
    exact late h1.le (H.past.mono h1.le) (by rw [h2]; decide) (by rw [h2]; decide)

/-! ## The counters -/

/-- Nobody is past the blocks' farewell to the tasks: so nobody has cleared a word. -/
def Calm (W : World k d C) : Prop := ∀ {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own t (t, i) j y → W.H.tcgen05 e = false → ¬Aft W t i

/-- The counter of a matrix and a queue. -/
def ctrAt (two : Bool) (q : Nat) : Nat := (if two then 36 else 28) + 4 * q
theorem ctr_asks {c p : Nat} (hp : p ∈ drawL) : ctr c p = ctrAt (asks c p).1 (asks c p).2 ∧ (asks c p).2 < 2 := by
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [ctr, ctrAt, asks]
theorem loc_inj {x y : Nat} {l : Loc} (h1 : k.allocLoc 1 x = some l) (h2 : k.allocLoc 1 y = some l) : x = y := by
  obtain ⟨a, A, hA, h3, h4, rfl⟩ := allocLoc_byte h1
  obtain ⟨b, B, hB, h5, h6, h7⟩ := allocLoc_byte h2
  injection h7 with h7 h8
  subst h7
  rw [hA] at hB; cases hB; omega

/-- The additions to one counter. -/
noncomputable def addsTo (W : World k d C) (two : Bool) (q : Nat) : Finset W.E := (drawAdds W).filter fun e => (ticketOf W e).1 = two ∧ (ticketOf W e).2.1 = q
theorem mem_to {two : Bool} {q : Nat} {e : W.E} (h : e ∈ addsTo W two q) : ∃ v i p x, W.Tix v i p e x ∧ W.H.ev e = .own v (v, i) 0 (addOne k (bufA k + ctrAt two q) x) ∧ ticketOf W e = (two, q, x % 2 ^ 32) := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  obtain ⟨v, i, p, x, T⟩ := mem_drawAdds.1 h1
  have h4 := T.is
  rw [h4] at h2 h3
  simp only at h2 h3
  refine ⟨v, i, p, x, T, ?_, by rw [h4, h2, h3]⟩
  rw [T.ev, (ctr_asks T.low).1, h2, h3]

theorem draw_vals {e : W.E} {v : Thread k} {i a x : Nat} (h : W.H.ev e = .own v (v, i) 0 (addOne k a x)) : W.H.rv e = .num x ∧ W.H.wv e = .num ((x % 2 ^ 32 + 1) % 2 ^ 32) := by
  refine ⟨by simp [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR], ?_⟩
  simp only [Exec.wv, Exec.acc?, h]
  change Val.num (((x % 2 ^ 32 + 1) % 2 ^ 32) % 2 ^ 32) = _
  rw [Nat.mod_mod]
theorem ctr_low' (two : Bool) {q : Nat} (hq : q < 2) : ctrAt two q % 4 = 0 ∧ 28 ≤ ctrAt two q ∧ ctrAt two q ≤ 40 := by unfold ctrAt; split <;> omega
/-- **Only the schedulers' additions touch a counter.** -/
theorem touches (calm : Calm W) (two : Bool) {q : Nat} (hq : q < 2) {w : W.E} {l : Loc} (hw : W.H.Writes w) (hl : l ∈ gl k (bufA k + ctrAt two q) 4) (hwl : W.H.In w l) : W.H.IsInit w ∨ w ∈ addsTo W two q := by
  have hc := ctr_low' two hq
  by_cases hi : W.H.IsInit w
  · exact .inl hi
  right
  obtain ⟨j, hj, ho⟩ := mem_gl hl
  rw [Nat.add_assoc] at ho
  obtain ⟨t, i, j', b, rc, hev, hr, hv, -, ⟨st, hst, hb⟩, h⟩ := writer hwl hi hw ho (by omega)
  have hpl : W.pc t i ∈ drawL := by
    rcases h with ⟨hz, h⟩ | ⟨x, h1, h2, h3, h4⟩ | ⟨-, h, -⟩
    · obtain ⟨sm, hop⟩ := zero_write W hr hv hz hst hb
      refine absurd h (calm hev ?_)
      obtain ⟨fp, op⟩ := b
      obtain rfl : op = _ := hop
      simp only [Exec.tcgen05, hev]
    · have key : ∀ x ∈ putL, x.2.1 ≤ 43 → 28 < x.2.2 → x.1 ∈ drawL := by decide
      exact h2 ▸ key x h1 (by omega) (by omega)
    · omega
  obtain ⟨x, T⟩ := tix_ev hev rfl hpl
  obtain ⟨e1, e2⟩ := ctr_asks (c := t.1) hpl
  have hin := hwl
  simp only [Exec.In, Exec.fp, T.ev, Ev.fp] at hin
  obtain ⟨j2, hj2, ho2⟩ := mem_gl hin
  have e3 := loc_inj ho ho2
  rw [e1] at e3
  refine mem_filter.2 ⟨mem_drawAdds.2 ⟨_, _, _, _, T⟩, ?_⟩
  rw [T.is]
  simp only
  unfold ctrAt at e3
  cases h5 : (asks t.1 (W.pc t i)).1 <;> cases two <;> simp only [h5, Bool.false_eq_true, ite_true, ite_false, true_and, false_and, reduceCtorEq] at e3 ⊢ <;> omega
/-- **A counter is counted.** -/
theorem ctr_counted (calm : Calm W) (two : Bool) {q : Nat} (hq : q < 2) : W.H.CountedFp (gl k (bufA k + ctrAt two q) 4) (addsTo W two q) := by
  have hc := ctr_low' two hq
  obtain ⟨hB, h64, -⟩ := buf_room W
  obtain ⟨g1, g2⟩ := gl_at W (v := bufA k + ctrAt two q) (w := 4) (by omega) (by omega)
  have h8 : ∀ l ∈ gl k (bufA k + ctrAt two q) 4, (W.H.space l).bits = 8 := fun l hl => by
    obtain ⟨j, -, h⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte h
    rw [hsp]; rfl
  have fpe : ∀ {e : W.E} {v i x}, W.H.ev e = .own v (v, i) 0 (addOne k (bufA k + ctrAt two q) x) → W.H.fp e = gl k (bufA k + ctrAt two q) 4 ∧ W.H.wv e = .num ((x % 2 ^ 32 + 1) % 2 ^ 32) := fun {e v i x} h => by
    exact ⟨by simp only [Exec.fp, h, Ev.fp], (draw_vals h).2⟩
  refine ⟨fun h => ?_, fun w l hw hl hwl => ?_, fun a ha => ?_, fun a ha b hb => ?_, ⟨8, h8⟩, fun a ha m hm => ?_⟩
  · rw [h] at g1; cases g1
  · exact (touches calm two hq hw hl hwl).imp_right .inl
  · obtain ⟨v, i, p, x, T, h1, -⟩ := mem_to ha
    refine ⟨by simp [Exec.Reads, Exec.acc?, h1, Op.reads], by simp [Exec.Writes, Exec.acc?, h1, Op.writes], (fpe h1).1, not_init_own h1, by rw [(fpe h1).2]; exact fun h => by cases h⟩
  · obtain ⟨v, i, p, x, T, h1, -⟩ := mem_to ha
    obtain ⟨v', i', p', x', T', h1', -⟩ := mem_to hb
    refine .inl (.of_acc h1 h1' (.inr ⟨?_, ?_⟩))
    · simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, h1]; exact trivial
    · simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, h1']; exact trivial
  · obtain ⟨v, i, p, x, T, h1, -⟩ := mem_to ha
    rw [(fpe h1).2] at hm; cases hm
    have : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
      induction fp with
      | nil => intro _; rfl
      | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
    rw [this _ h8, g1]
    exact Nat.mod_lt _ (by decide)

open Classical in
/-- **An addition reads how many came before it**, as 32 bits have it. -/
theorem rank_read (calm : Calm W) (two : Bool) {q : Nat} (hq : q < 2) {e : W.E} (he : e ∈ addsTo W two q) : ∃ x, W.H.rv e = .num x ∧ x % 2 ^ 32 = ((addsTo W two q).filter (W.H.co · e)).card % 2 ^ 32 := by
  have hC := ctr_counted calm two hq
  have hc := ctr_low' two hq
  obtain ⟨hB, h64, -⟩ := buf_room W
  have rd : ∀ {a}, a ∈ addsTo W two q → ∃ x, W.H.rv a = .num x ∧ W.H.wv a = .num ((x % 2 ^ 32 + 1) % 2 ^ 32) := fun {a} ha => by
    obtain ⟨v, i, p, x, T, h1, -⟩ := mem_to ha
    exact ⟨x, draw_vals h1⟩
  refine hC.count W.ha (P := fun S v => ∃ x, v = .num x ∧ x % 2 ^ 32 = S.card % 2 ^ 32) (fun a ha hinit => ?_) (fun a ha h => ?_) e he
  · obtain ⟨x, h1, -⟩ := rd ha
    refine ⟨x, h1, ?_⟩
    have byte : ∀ i < 4, x / 256 ^ i % 256 = 0 := fun i hi => by
      obtain ⟨r1, -, r3, -⟩ := hC.rmw a ha
      obtain ⟨w, l, g1, g2, g3⟩ := byte_from W r3 r1 h1 (by omega) (by omega) hi
      have hw := hinit l w g1
      rcases g3 with ⟨-, g3⟩ | ⟨t, j, j', b, rc, g3, -⟩
      · rw [g3 (0 / 256 ^ 0 % 256) (KLaunch.Holds.init W.set.admits (W.set.host.words.2 (ctrAt two q + i) (by omega) (by omega)) Nat.one_pos (by change k.allocLoc 1 (bufA k + (ctrAt two q + i) + 0) = _; rw [Nat.add_zero, ← Nat.add_assoc]; exact g2))]; rfl
      · exact absurd hw (not_init_own g3)
    have b0 := byte 0 (by decide); have b1 := byte 1 (by decide); have b2 := byte 2 (by decide); have b3 := byte 3 (by decide)
    simp only [card_empty]; omega
  · obtain ⟨x, h1, h2⟩ := h
    obtain ⟨y, h3, h4⟩ := rd ha
    obtain rfl : x = y := Val.num.inj (h1.symm.trans h3)
    have h5 : a ∉ (addsTo W two q).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (mem_filter.1 h).2
    refine ⟨_, h4, ?_⟩
    rw [card_insert_of_notMem h5]; omega

open Classical in
/-- **The tickets of a counter are handed out in order**, each once. -/
theorem in_order (calm : Calm W) {f : Fin 74 → Thread k} (H : Speak f) {F : Thread k → Nat} (R : ∀ t : Thread k, wp t = 7 → rk t = 0 → W.AtRest t (F t)) (two : Bool) {q : Nat} (hq : q < 2) (c : Nat) :
    ∑ s, (tickets W (f s) (F (f s))).count (two, q, c) = ((range (addsTo W two q).card).filter fun n => n % 2 ^ 32 = c).card := by
  have hC := ctr_counted calm two hq
  have h1 := heard_adds H R fun x => x = (two, q, c)
  simp only [List.count, List.countP_eq_length_filter] at h1 ⊢
  refine Eq.trans ?_ (h1.trans ?_)
  · refine sum_congr rfl fun s _ => congrArg _ (List.filter_congr fun x _ => ?_)
    exact Bool.eq_iff_iff.2 (by rw [beq_iff_eq, decide_eq_true_iff])
  have key : ∀ {e}, e ∈ (drawAdds W).filter (fun e => ticketOf W e = (two, q, c)) ↔ e ∈ addsTo W two q ∧ ((addsTo W two q).filter (W.H.co · e)).card % 2 ^ 32 = c := fun {e} => by
    have val : e ∈ addsTo W two q → (ticketOf W e = (two, q, c) ↔ ((addsTo W two q).filter (W.H.co · e)).card % 2 ^ 32 = c) := fun h => by
      obtain ⟨v, i, p, x, T, h1, h2⟩ := mem_to h
      obtain ⟨y, h3, h4⟩ := rank_read calm two hq h
      have h5 := (draw_vals h1).1
      obtain rfl : y = x := Val.num.inj (h3.symm.trans h5)
      rw [h2, ← h4]; exact ⟨fun h => (Prod.mk.inj (Prod.mk.inj h).2).2, fun h => by rw [h]⟩
    constructor
    · intro h
      obtain ⟨h2, h3⟩ := mem_filter.1 h
      have h4 : e ∈ addsTo W two q := mem_filter.2 ⟨h2, by rw [h3]; exact ⟨rfl, rfl⟩⟩
      exact ⟨h4, (val h4).1 h3⟩
    · intro ⟨h2, h3⟩
      exact mem_filter.2 ⟨(mem_filter.1 h2).1, (val h2).2 h3⟩
  refine card_bij (fun e _ => ((addsTo W two q).filter (W.H.co · e)).card) (fun e he => ?_) (fun e he e' he' h => hC.card_inj W.ha (key.1 he).1 (key.1 he').1 h) fun n hn => ?_
  · obtain ⟨h2, h3⟩ := key.1 he
    exact mem_filter.2 ⟨mem_range.2 (Exec.CountedFp.card_lt W.ha h2), h3⟩
  · obtain ⟨h2, h3⟩ := mem_filter.1 hn
    obtain ⟨a, h4, h5⟩ := hC.card_surj W.ha (mem_range.1 h2)
    exact ⟨a, key.2 ⟨h4, h5 ▸ h3⟩, h5⟩

/-- What a counter's last write is. -/
theorem last_add (calm : Calm W) (two : Bool) {q : Nat} (hq : q < 2) (h0 : 0 < (addsTo W two q).card) (hs : (addsTo W two q).card < 2 ^ 32) :
    ∃ w, W.H.fp w = gl k (bufA k + ctrAt two q) 4 ∧ W.H.wv w = .num (addsTo W two q).card ∧ ∀ w' l, l ∈ gl k (bufA k + ctrAt two q) 4 → W.LastW w' l → w' = w := by
  classical
  have hC := ctr_counted calm two hq
  obtain ⟨a, h1, h2⟩ := hC.card_surj W.ha (k := (addsTo W two q).card - 1) (by omega)
  obtain ⟨x, h3, h4⟩ := rank_read calm two hq h1
  obtain ⟨v, i, p, y, T, h5, -⟩ := mem_to h1
  obtain ⟨h6, h7⟩ := draw_vals h5
  obtain rfl : x = y := Val.num.inj (h3.symm.trans h6)
  have hfp : W.H.fp a = gl k (bufA k + ctrAt two q) 4 := (hC.rmw a h1).2.2.1
  refine ⟨a, hfp, ?_, fun w l hl hw => ?_⟩
  · rw [h7, h4, h2]; congr 1; omega
  have hal : W.H.In a l := by unfold Exec.In; rw [hfp]; exact hl
  by_contra hne
  have hco : ¬W.H.co w a := hw.2.2 a (hC.rmw a h1).2.1 hal
  rcases touches calm two hq hw.1 hl hw.2.1 with h | h
  · exact hco (W.ha.wf.co_init w a h (hC.rmw a h1).2.1 ⟨l, hw.2.1, hal⟩ hne)
  · have := (Exec.CountedFp.lt_iff W.ha hC h1 h).1 ((W.ha.wf.co_total w a hw.1 (hC.rmw a h1).2.1 ⟨l, hw.2.1, hal⟩ hne).resolve_left hco)
    have := Exec.CountedFp.card_lt W.ha h
    omega

/-- **Among schedulers at rest, a gate of the lowest block waited for has been opened**: the last write of each first counter is no less than it asks for. -/
theorem gate_passed (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (calm : Calm W) {F : Thread k → Nat} (H : ∀ t : Thread k, wp t = 7 → rk t = 0 → W.AtRest t (F t))
    (some_ : ∀ t : Thread k, wp t = 7 → rk t = 0 → ∃ u, u.1 = t.1 ∧ wp u = 7 ∧ PastDraws (W.pc u (F u)))
    {t : Thread k} (h7 : wp t = 7) (h0 : rk t = 0) (hg : W.pc t (F t) = 2674 ∨ W.pc t (F t) = 2677) (least : ∀ u : Thread k, wp u = 7 → rk u = 0 → W.pc u (F u) = 2674 ∨ W.pc u (F u) = 2677 → W.ρ t (F t) 137890 ≤ W.ρ u (F u) 137890) {q : Nat} (hq : q < 2) :
    ∃ w n, W.H.fp w = gl k (bufA k + (28 + 4 * q)) 4 ∧ W.H.wv w = .num n ∧ 8 * W.ρ t (F t) 137890 + 8 ≤ n ∧ n < 2 ^ 32 ∧ ∀ w' l, l ∈ gl k (bufA k + (28 + 4 * q)) 4 → W.LastW w' l → w' = w := by
  obtain ⟨f1, hf1⟩ := speakers W
  choose f0 b1 b2 b3 using fun s => some_ (f1 s) (hf1 s).2 (hf1.is s).1
  have hf0 : Speak f0 := fun s => ⟨by rw [b1]; exact (hf1 s).1, b2 s⟩
  -- `t` speaks for its pair
  have hp : t.1.val / 2 < 74 := by have := W.set.cta t; omega
  let f : Fin 74 → Thread k := fun s => if s = ⟨t.1.val / 2, hp⟩ then t else f0 s
  have hf : Speak f := fun s => by
    by_cases h : s = ⟨t.1.val / 2, hp⟩
    · simp only [f, h, ite_true]; exact ⟨by unfold rk at h0; omega, h7⟩
    · simp only [f, h, ite_false]; exact hf0 s
  have hat : ∀ s, PastDraws (W.pc (f s) (F (f s))) := fun s => by
    by_cases h : s = ⟨t.1.val / 2, hp⟩
    · simp only [f, h, ite_true]; exact hg.elim .inl fun h => .inr (.inl h)
    · simp only [f, h, ite_false]; exact b3 s
  have hB := sum_blk (R W).toLanes.small
  have rest : ∀ s, ∃ g, Gate.Rest (sumTo (rowsOf C (rows k)) 32) (s.val % 2) (tickets W (f s) (F (f s))) g ∧ (W.pc (f s) (F (f s)) < 2700 → ∃ c, g = some c ∧ W.ρ (f s) (F (f s)) 137890 = c / 4) ∧ (2700 ≤ W.pc (f s) (F (f s)) → g = none) := fun s => by
    have := (H (f s) (hf s).2 (hf.is s).1).drawn R (hf s).2 (hf.is s).1 (hat s)
    rw [(hf.is s).2] at this; exact this
  choose G g1 g2 g3 using rest
  have low := Gate.small hB g1 (N := fun two q => (addsTo W two q).card) (fun two q hq c => in_order calm hf H two hq c) fun two q hq => by
    exact (heard_adds hf H fun x => x.1 = two ∧ x.2.1 = q).symm
  have once : ∀ two, ∀ q < 2, ∀ c, ∑ s, (tickets W (f s) (F (f s))).count (two, q, c) = if c < (addsTo W two q).card then 1 else 0 := fun two q hq c => by
    rw [in_order calm hf H two hq c]
    have hl : (addsTo W two q).card < 2 ^ 32 := low two q hq
    split
    · rw [card_eq_one]; refine ⟨c, ?_⟩
      ext n; simp only [mem_filter, mem_range, mem_singleton]; omega
    · rw [card_eq_zero, filter_eq_empty_iff]; intro n hn; rw [mem_range] at hn; omega
  have ht : f ⟨t.1.val / 2, hp⟩ = t := by simp [f]
  obtain ⟨c, e1, e2⟩ := g2 ⟨t.1.val / 2, hp⟩ (by rw [ht]; omega)
  rw [ht] at e2
  have h1 := Gate.open_ g1 (N := fun two q => (addsTo W two q).card) once e1 (fun s c' hc => ?_) q hq
  · rw [← e2] at h1
    obtain ⟨w, w1, w2, w3⟩ := last_add calm false hq (by have h1 : _ ≤ (addsTo W false q).card := h1; omega) (low false q hq)
    exact ⟨w, _, w1, w2, h1, low false q hq, w3⟩
  · have hl : W.pc (f s) (F (f s)) < 2700 := by
      by_contra h; rw [g3 s (by omega)] at hc; cases hc
    obtain ⟨c'', e3, e4⟩ := g2 s hl
    obtain rfl : c' = c'' := by rw [e3] at hc; exact (Option.some.inj hc).symm
    rw [← e2, ← e4]; exact least _ (hf s).2 (hf.is s).1 (by rcases hat s with h | h | h <;> omega)

/-! ## A run that has stopped -/

theorem loop74 : line 2674 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2061 (.disp 930 64 0) [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])] 2062 true) ∧ rd (bankAt 2674) (.disp 930 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit 28)) 64 0) ∧
    rd (bankAt 2674) (.reg 2060) = some (.binary (.add 32) (.binary (.shl 32) (.var 137890) (.lit 3)) (.lit 8)) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def body77 : LoopBody Nat := [(.setp .lt 32 false, 2065, [.reg 2064, .reg 2060]), (.mov, 1040, [.imm 2048]), (.mov, 1041, [.imm 2]), (.mov, 1042, [.imm 0]), (.mov, 960, [.reg 1999]), (.mov, 961, [.reg 2000]), (.mov, 1039, [.reg 1040])]
theorem loop77 : line 2677 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2064 (.disp 947 64 0) body77 2065 true) ∧ rd (bankAt 2677) (.disp 947 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit 32)) 64 0) ∧
    rd (bankAt 2677) (.reg 2060) = some (.binary (.add 32) (.binary (.shl 32) (.var 137890) (.lit 3)) (.lit 8)) ∧ rd (bankAt 2677) (.reg 1999) = some (.var 137889) ∧ rd (bankAt 2677) (.reg 2000) = some (.var 137890) := ⟨by rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- A gate asks no more than eight times the next block, which is no word's overflow. -/
theorem ask_num {m n : Nat} (hn : n < 2 ^ 32) (h : 8 * m + 8 ≤ n) : ¬n % 2 ^ 32 < (m * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 % 2 ^ 32 := by omega

/-- **What a poll at a gate records**: it waits on a first counter, and is answered by any number from eight times the next block on. -/
theorem poll_asks {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {p q : Nat} (hpq : p = 2674 ∧ q = 0 ∨ p = 2677 ∧ q = 1) (hpc : W.pc t i = p) :
    ∃ sm c u v, (W.runs t)[i].own = [[.acc ⟨gl k (bufA k + (28 + 4 * q)) 4, .read sm (.test c) u⟩], [.acc ⟨gl k (bufA k + (28 + 4 * q)) 4, .read sm (.wait c) v⟩]] ∧ ∀ n, n < 2 ^ 32 → 8 * W.ρ t i 137890 + 8 ≤ n → c.eval (.num n) = some true := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb := buf hi.le hp (by omega) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hby := W.set.glBytes t hB (a := bufA k + (28 + 4 * q)) (w := 4) (by omega) (by omega) (by decide) (by omega)
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨l1, l2, l3⟩ := loop74
    have hv := poll2674 hi hp hpc
    have e1 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = _ by rw [show (W.st t i).pc = 2674 from hpc]; exact l2)
    have e2 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = _ by rw [show (W.st t i).pc = 2674 from hpc]; exact l3)
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
    simp only [Term.eval, ofInt_add, op_add, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb] at e1 e2
    rw [show ((bufA k + 28) % 2 ^ 64 + 0) % 2 ^ 64 = bufA k + (28 + 4 * 0) by omega] at e1
    obtain ⟨told, pick, h⟩ := N.step_of ((congrArg line hpc).trans l1) hv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨v, f1, h⟩ := h
    rw [show (W.st t i).val (env k d t) (.disp 930 64 0) = some (bufA k + (28 + 4 * 0)) from e1] at f1; cases f1
    replace h := bind_iff.1 h; obtain ⟨l, f2, h⟩ := h
    rw [hby] at f2; cases f2
    replace h := bind_iff.1 h; obtain ⟨c, f3, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    refine ⟨_, c, _, _, (congrArg StepOut.own (Prod.mk.inj (Option.some.inj h)).1).symm, fun n hn hm => ?_⟩
    have r3 : (W.st t i).regs 2060 = some _ := e2
    generalize hn0 : (W.ρ t i 137890 * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 = n0 at r3
    have h0 := ask_num hn hm
    rw [hn0] at h0
    have u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
    have hit : ∃ s1, iter (env k d t) (W.st t i) 2061 [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])] n = some s1 ∧ s1.regs 2062 = some 0 := by
      refine ⟨_, by simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r3, u1, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      simp; rw [op_lt, ite_eq_right h0]
    obtain ⟨s1, h1, h2⟩ := hit
    rw [Cond.loop_iter f3 (by simp) n, h1, Option.bind_some, h2]; rfl
  · obtain ⟨l1, l2, l3, l4, l5⟩ := loop77
    have hv := poll2677 hi hp (W.clean hp) hpc
    have e1 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = _ by rw [show (W.st t i).pc = 2677 from hpc]; exact l2)
    have e2 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = _ by rw [show (W.st t i).pc = 2677 from hpc]; exact l3)
    have r1 : (W.st t i).regs 1999 = some _ := rd_ok N.win N.lt32 N.on.2 (a := .reg 1999) (t := .var 137889) (by rw [show (W.st t i).pc = 2677 from hpc]; exact l4)
    have r2 : (W.st t i).regs 2000 = some _ := rd_ok N.win N.lt32 N.on.2 (a := .reg 2000) (t := .var 137890) (by rw [show (W.st t i).pc = 2677 from hpc]; exact l5)
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
    simp only [Term.eval, ofInt_add, op_add, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb] at e1 e2
    rw [show ((bufA k + 32) % 2 ^ 64 + 0) % 2 ^ 64 = bufA k + (28 + 4 * 1) by omega] at e1
    obtain ⟨told, pick, h⟩ := N.step_of ((congrArg line hpc).trans l1) hv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨v, f1, h⟩ := h
    rw [show (W.st t i).val (env k d t) (.disp 947 64 0) = some (bufA k + (28 + 4 * 1)) from e1] at f1; cases f1
    replace h := bind_iff.1 h; obtain ⟨l, f2, h⟩ := h
    rw [hby] at f2; cases f2
    replace h := bind_iff.1 h; obtain ⟨c, f3, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    refine ⟨_, c, _, _, (congrArg StepOut.own (Prod.mk.inj (Option.some.inj h)).1).symm, fun n hn hm => ?_⟩
    have r3 : (W.st t i).regs 2060 = some _ := e2
    generalize hn0 : (W.ρ t i 137890 * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 = n0 at r3
    have h0 := ask_num hn hm
    rw [hn0] at h0
    have u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
    have u2 : ∀ xs, AluOp.mov.unspec xs = none := fun _ => rfl
    have hit : ∃ s1, iter (env k d t) (W.st t i) 2064 body77 n = some s1 ∧ s1.regs 2065 = some 0 := by
      refine ⟨_, by simp only [iter, body77, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, r2, r3, u1, u2, op_mov, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      simp; rw [op_lt, ite_eq_right h0]
    obtain ⟨s1, h1, h2⟩ := hit
    rw [Cond.loop_iter f3 (by simp [body77]) n, h1, Option.bind_some, h2]; rfl

theorem waits_near : ((List.range 26).all fun j => (Nat.beq j 0 || Nat.beq j 3 || !waitK (line (2674 + j)).2) && (Nat.beq j 18 || (line (2674 + j)).2.mask.isNone)) = true ∧ ((List.range len).all fun p => Nat.blt p 2700 || !waitK (line p).2 || !(roleAt p).testBit 14 || Nat.beq p 2725 || Nat.beq p 2729) = true ∧
    line 2692 = (none, .barWarp (.imm 4294967295)) ∧ together 2714 = true ∧ headOf 2725 = 2714 ∧ headOf 2726 = 2714 ∧ headOf 2729 = 2727 ∧ predR 14 2727 = [2726] := by decide +kernel
/-- A scheduler that waits behind its last draw has been at line 2714, and one before it has not. -/
theorem met2714 {t : Thread k} (h : wp t = 7 ∧ rk t = 0) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : (W.pc t i < 2700 → cnt (W.st t) 2714 i = 0) ∧ (2700 ≤ W.pc t i → waitK (line (W.pc t i)).2 = true → 0 < cnt (W.st t) 2714 i) := by
  have T := W.way t
  obtain ⟨-, w2, -, -, w5, w6, w7, w8⟩ := waits_near
  have been : ∀ {m}, m < i → W.pc t m = 2714 → 0 < cnt (W.st t) 2714 i := fun {m} h1 h2 => by
    have h3 := T.cnt_mono (K := 2714) (show m + 1 ≤ i from h1)
    simp only [cnt] at h3; rw [ite_eq_left h2] at h3; omega
  constructor
  · intro hl
    by_contra hc
    obtain ⟨m, h1, h2, -⟩ := T.nth (Nat.pos_of_ne_zero hc)
    have h2 : W.pc t m = 2714 := h2
    have := stays_behind h (F := m) (by rw [h2]; decide) (i - m) (by omega) (by rw [show m + (i - m) = i by omega]; exact hp)
    rw [show m + (i - m) = i by omega] at this; omega
  · intro hl hw
    have h1 := List.all_eq_true.1 w2 _ (List.mem_range.2 (T.pc_lt hi))
    have h2 := role hi hp (by omega)
    rw [h.1, h.2] at h2
    simp only [show (W.st t i).pc = W.pc t i from rfl, hw, show (roleAt (W.pc t i)).testBit 14 = true from h2, Bool.not_true, Bool.or_false, Bool.or_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h1
    rcases h1 with (h1 | h1) | h1
    · omega
    · obtain ⟨m0, m2, m3, -⟩ := T.at_ (q := 2714) hi.le h1 (by decide) (by rw [w5]) (by decide)
      exact been (by omega) m2
    · obtain ⟨m1, -⟩ := at_head W hi.le h1 (by decide) w7 (by decide)
      obtain ⟨m, hm⟩ : ∃ m, i - (2729 - 2727) = m + 1 := by
        cases h : i - (2729 - 2727) with
        | zero => rw [h] at m1; exact absurd (T.pc0.symm.trans m1) (by decide)
        | succ m => exact ⟨m, rfl⟩
      rw [hm] at m1
      have h3 := came_role (t := t) (i := m) (by omega) (hp.mono (by omega)) (by rw [m1]; decide)
      rw [h.1, h.2, m1, w8, List.mem_singleton] at h3
      obtain ⟨m0, m2, m3, -⟩ := T.at_ (q := 2714) (i := m) (by omega) h3 (by decide) (by rw [w6]) (by decide)
      exact been (by omega) m2

/-- Whoever halts at the meeting after the gates has not done it. -/
theorem not_done92 {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hpc : W.pc t i = 2692) : ¬W.Done t i := by
  intro hd
  have hlt := h.lt
  have hr := List.getElem?_eq_getElem hlt
  have N := W.nx hr
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans waits_near.2.2.1
  obtain ⟨m, hm⟩ := h.at_
  have hm := (own_of hr).1 hm
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · exfalso
      rw [(N.fails rfl h1).1] at hm
      rcases j with _ | j
      · rcases m with _ | m <;> simp at hm
      · simp at hm
  obtain ⟨told, pick, hs⟩ := N.step_of hl hv
  obtain ⟨_, -, h7, -⟩ := meet_any (barWarp_step hs)
  have hb := h.blocks
  have : (W.runs t)[i].own[j]? = some [.acc a] := by
    split at h7 <;> split at h7 <;> rw [← h7] at hm ⊢ <;> simp only [syncEvs, meetEv, StepOut.fail, List.append_nil, List.cons_append, List.nil_append] at hm ⊢ <;>
      rcases j with _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp at hm ⊢ <;> first | exact hm | (subst hm; cases hb)
  obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [this]; rfl) : ownAt W.runs t i j 0 = some _)
  exact h.absent hr this he

/-- **Where a scheduler's lane has not come behind its last draw, nobody is past the farewell**: its warp has not come to barrier 9. -/
theorem calm_of {u : Thread k} (h : wp u = 7 ∧ rk u = 0) {F : Nat} (hF : F < (W.runs u).length) (hp : W.Past u F) (hd : ¬W.Done u F) (hl : W.pc u F < 2700) : Calm W := by
  intro e t i j y he c haft
  obtain ⟨z', j', hj, hp', hpc, -⟩ := aft_poll he haft c
  have hg : (4, 5411) ∈ gates := by decide
  obtain ⟨r, _, m, hr, h5⟩ := gate_heard hg hj hp' hpc
  obtain ⟨z, iz, n, a, g1, g2, g3, g4, g5, g6⟩ := h5 _ (W.set.cta u)
  have z8 := (gate_who hg g2 g3 g4).1
  have b9 := (ep_bars g2 (by rw [g4]; decide)).2
  rw [g4] at b9
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 9) (n := 0) g5 (by rw [z8]; decide) b9
  obtain ⟨iu, _, _, k1, k2, k3, -⟩ := bar_heard hq (j := 0) (by decide) g1.symm (u := u) (by rw [h.1]; decide)
  have k4 : W.pc u iu = 2729 := by
    have key : ∀ p ∈ barLs 9, 24 ≤ p ∧ ((roleAt p).testBit 14 = true → p = 2729) := by decide +kernel
    obtain ⟨k5, k6⟩ := key _ k3
    exact k6 (by have := role k1 k2 k5; rw [h.1, h.2] at this; exact this)
  rcases Nat.lt_trichotomy iu F with h1 | h1 | h1
  · have := stays_behind h (F := iu) (by rw [k4]; decide) (F - iu) (by omega) (by rw [show iu + (F - iu) = F by omega]; exact hp)
    rw [show iu + (F - iu) = F by omega] at this; omega
  · subst h1; omega
  · have : W.Done u F := k2 F h1
    exact hd this

/-- **Schedulers do not stop for good at gates**: where a run has stopped and no scheduler's lane halts before the gates, none halts at a gate, nor at the meeting after it. -/
theorem no_gate (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k)))
    (all : ∀ {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread}, wp t = 7 → rk t = 0 → W.Halts t i j a → 2674 ≤ W.pc t i)
    {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h7 : wp t = 7) (h0 : rk t = 0) (h : W.Halts t i j a) : 2700 ≤ W.pc t i := by
  classical
  have gate : ∀ {u : Thread k} {i j : Nat} {a : Access Loc Empty .thread} {p q : Nat}, W.Halts u i j a → p = 2674 ∧ q = 0 ∨ p = 2677 ∧ q = 1 → W.pc u i = p →
      ¬W.Done u i ∧ ∃ sm c v, a = ⟨gl k (bufA k + (28 + 4 * q)) 4, .read sm (.wait c) v⟩ ∧ ∀ n, n < 2 ^ 32 → 8 * W.ρ u i 137890 + 8 ≤ n → c.eval (.num n) = some true := fun {u i j a p q} h hpq hpc => by
    obtain ⟨sm, c, x, v, g1, g2⟩ := poll_asks h.lt h.past hpq hpc
    have hr := List.getElem?_eq_getElem h.lt
    obtain ⟨m, hm⟩ := h.at_
    have hm := (own_of hr).1 hm
    rw [g1] at hm
    have : j = 1 ∧ a = ⟨gl k (bufA k + (28 + 4 * q)) 4, .read sm (.wait c) v⟩ := by
      have hb := h.blocks
      rcases j with _ | _ | j
      · rcases m with _ | m
        · simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hm
          rw [← hm] at hb; cases hb
        · simp at hm
      · rcases m with _ | m
        · simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hm
          exact ⟨rfl, hm.symm⟩
        · simp at hm
      · simp at hm
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨fun hd => ?_, sm, c, v, rfl, g2⟩
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [g1]; rfl) : ownAt W.runs u i 1 0 = some _)
    exact h.absent hr (by rw [g1]; rfl) he
  -- whoever halts at a gate or at the meeting after it has a lane of its scheduler at a gate
  have near : ∀ {u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}, wp u = 7 → rk u = 0 → W.Halts u i j a → W.pc u i < 2700 → (W.pc u i = 2674 ∨ W.pc u i = 2677 ∨ W.pc u i = 2692) ∧
      ∃ (v : Thread k) (i' j' : Nat) (a' : Access Loc Empty .thread), v.1 = u.1 ∧ wp v = 7 ∧ W.Halts v i' j' a' ∧ (W.pc v i' = 2674 ∨ W.pc v i' = 2677) := fun {u i j a} u7 u0 hu hl => by
    have h1 := all u7 u0 hu
    have own : ∀ {v : Thread k} {i j : Nat} {a : Access Loc Empty .thread}, W.Halts v i j a → 2674 ≤ W.pc v i → W.pc v i < 2700 → (waitK (line (W.pc v i)).2 = true → W.pc v i = 2674 ∨ W.pc v i = 2677) ∧ ((line (W.pc v i)).2.mask.isSome → W.pc v i = 2692) := fun {v i j a} _ h2 h3 => by
      have h4 := List.all_eq_true.1 waits_near.1 (W.pc v i - 2674) (List.mem_range.2 (by omega))
      rw [show 2674 + (W.pc v i - 2674) = W.pc v i by omega, Bool.and_eq_true] at h4
      constructor
      · intro h5
        rw [h5] at h4
        have := h4.1
        simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at this; omega
      · intro h5
        have := h4.2
        rw [Option.isNone_eq_false_iff.2 h5, Bool.or_false, Nat.beq_eq] at this; omega
    by_cases hat : W.AtMeet u i a
    · have h2 := (own hu h1 hl).2 (hu.met hat).1
      refine ⟨.inr (.inr h2), ?_⟩
      obtain ⟨v, i', j', a', ⟨m1, m2⟩, g2, g3, g4⟩ := mate_halts S R _ hu hat rfl
      have v7 : wp v = 7 := m2.symm.trans u7
      have v0 : rk v = 0 := by unfold rk at u0 ⊢; rw [← m1]; exact u0
      have h3 := (g2.wait g3).1
      refine ⟨v, i', j', a', m1.symm, v7, g2, (own g2 (all v7 v0 g2) ?_).1 h3⟩
      by_contra hc
      have h4 := (met2714 ⟨v7, v0⟩ g2.lt g2.past).2 (Nat.le_of_not_lt hc) h3
      have h5 := (met2714 ⟨u7, u0⟩ hu.lt hu.past).1 hl
      have h6 := g4 2714 waits_near.2.2.2.1
      omega
    · have h2 := (own hu h1 hl).1 (hu.wait hat).1
      exact ⟨h2.elim .inl fun h => .inr (.inl h), u, i, j, a, rfl, u7, hu, h2⟩
  have undone : ∀ {u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}, wp u = 7 → rk u = 0 → W.Halts u i j a → W.pc u i < 2700 → ¬W.Done u i := fun u7 u0 hu hl => by
    rcases (near u7 u0 hu hl).1 with h1 | h1 | h1
    · exact (gate hu (.inl ⟨rfl, rfl⟩) h1).1
    · exact (gate hu (.inr ⟨rfl, rfl⟩) h1).1
    · exact not_done92 hu h1
  -- where each lane rests; at a gate, if it halts at one
  have ex : ∀ u : Thread k, ∃ F, (wp u = 7 → rk u = 0 → W.AtRest u F) ∧ (W.pc u F < 2700 → ∃ j a, W.Halts u F j a) ∧ ((∃ i j a, W.Halts u i j a ∧ (W.pc u i = 2674 ∨ W.pc u i = 2677)) → W.pc u F = 2674 ∨ W.pc u F = 2677) := fun u => by
    have at_ : ∀ {i j a}, W.Halts u i j a → wp u = 7 → rk u = 0 → W.AtRest u i := fun {i j a} h a1 a2 =>
      ⟨⟨a1, a2⟩, h.lt.le, h.past, fun hl _ => undone a1 a2 h hl, all a1 a2 h⟩
    by_cases hg : ∃ i j a, W.Halts u i j a ∧ (W.pc u i = 2674 ∨ W.pc u i = 2677)
    · obtain ⟨i, j, a, h, hl⟩ := hg
      exact ⟨i, at_ h, fun _ => ⟨j, a, h⟩, fun _ => hl⟩
    · rcases S.stands u with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
      · exact ⟨_, fun a1 a2 => ⟨⟨a1, a2⟩, le_rfl, h1, fun _ h => absurd h (lt_irrefl _), by rw [h2]; decide⟩, fun h => by rw [h2] at h; exact absurd h (by decide), fun h => absurd h hg⟩
      · exact ⟨i, at_ h, fun _ => ⟨j, a, h⟩, fun h => absurd h hg⟩
  choose F hF hH hU using ex
  have some_ : ∀ v : Thread k, wp v = 7 → rk v = 0 → ∃ u, u.1 = v.1 ∧ wp u = 7 ∧ PastDraws (W.pc u (F u)) := fun v v7 v0 => by
    by_cases hl : W.pc v (F v) < 2700
    · obtain ⟨j, a, h⟩ := hH v hl
      obtain ⟨-, u, i', j', a', h1, h2, h3, h4⟩ := near v7 v0 h hl
      exact ⟨u, h1, h2, (hU u ⟨i', j', a', h3, h4⟩).elim .inl fun h => .inr (.inl h)⟩
    · exact ⟨v, rfl, v7, .inr (.inr (Nat.le_of_not_lt hl))⟩
  by_contra hlt
  have calm : Calm W := calm_of ⟨h7, h0⟩ h.lt h.past (undone h7 h0 h (Nat.lt_of_not_le hlt)) (Nat.lt_of_not_le hlt)
  obtain ⟨-, v, i', j', a1, v1, v7, hv, hv'⟩ := near h7 h0 h (Nat.lt_of_not_le hlt)
  have v0 : rk v = 0 := by unfold rk at h0 ⊢; rw [v1]; exact h0
  obtain ⟨u, hu, least⟩ := exists_min_image (univ.filter fun u : Thread k => wp u = 7 ∧ rk u = 0 ∧ (W.pc u (F u) = 2674 ∨ W.pc u (F u) = 2677)) (fun u => W.ρ u (F u) 137890) ⟨v, mem_filter.2 ⟨mem_univ _, v7, v0, hU v ⟨i', j', a1, hv, hv'⟩⟩⟩
  obtain ⟨-, u7, u0, ul⟩ := mem_filter.1 hu
  obtain ⟨j', a', h'⟩ := hH u (by omega)
  obtain ⟨p, q, hq, hp, hpc⟩ : ∃ p q, q < 2 ∧ (p = 2674 ∧ q = 0 ∨ p = 2677 ∧ q = 1) ∧ W.pc u (F u) = p := by
    rcases ul with h1 | h1
    · exact ⟨_, 0, by decide, .inl ⟨rfl, rfl⟩, h1⟩
    · exact ⟨_, 1, by decide, .inr ⟨rfl, rfl⟩, h1⟩
  obtain ⟨w, n, w1, w2, w3, w4, w5⟩ := gate_passed R calm hF some_ u7 u0 ul (fun v a1 a2 a3 => least v (mem_filter.2 ⟨mem_univ _, a1, a2, a3⟩)) hq
  obtain ⟨-, sm, c, v, rfl, hc⟩ := gate h' hp hpc
  obtain ⟨hB, h64, -⟩ := buf_room W
  obtain ⟨g1, -⟩ := gl_at W (v := bufA k + (28 + 4 * q)) (w := 4) (by omega) (by omega)
  refine h'.number S (fun l hl => ?_) (fun h => by rw [h] at g1; cases g1) w1 w2 (by rw [g1]; exact w4) w5 (hc n w4 w3)
  obtain ⟨j, -, h⟩ := mem_gl hl
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte h
  rw [hsp]; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.gate_passed
#print axioms Lachesis.MegaMoe.World.no_gate
