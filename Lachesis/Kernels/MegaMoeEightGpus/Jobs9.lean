import Kernels.MegaMoeEightGpus.Jobs8

/-! # No ticket is given twice -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Between two beginnings of its loop's turns a lane comes to each shuffle once. -/
theorem once_turns : ∀ d ∈ pulls, onceOk (loopHead d.m) [d.p + 1] [(loopHead d.m, loopHead d.m + 1), (d.p + 2, 1211), (max (d.p + 2) 2626, 3249), (6486, 6487)] = true := by decide +kernel
theorem pull_ahead : ∀ d ∈ pulls, plain (line d.p).2 = true ∧ (line d.p).2.holds = false ∧ (∀ d' ∈ pulls, d'.p ≠ d.p + 1) := by decide +kernel

namespace World
/-- Behind a draw its lane comes to the shuffle. -/
theorem pull_next {d : Pull_} (hd : d ∈ pulls) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = d.p) : W.pc t (i + 1) = d.p + 1 := by
  obtain ⟨h1, h2, -⟩ := pull_ahead d hd
  have := (W.nx (List.getElem?_eq_getElem hi)).straight (g := (line d.p).1) (i := (line d.p).2) (congrArg line hpc) h1 (.inl h2)
  rw [show W.pc t (i + 1) = (W.st t i).pc + 1 from this, show (W.st t i).pc = d.p from hpc]
/-- One meeting of a lane is one record. -/
theorem meet_once {t : Thread k} {i j : Nat} (hi : i < W.upTo t) (hj : j < W.upTo t) (h1 : (line (W.pc t i)).2.mask.isSome) (h2 : (line (W.pc t j)).2.mask.isSome) (h : (W.st t i).meets = (W.st t j).meets) : i = j :=
  meet_inj (hi.trans_le (upTo_le t)) (hj.trans_le (upTo_le t)) ((upTo_past t).mono hi) ((upTo_past t).mono hj) h1 h2 h

variable {m : Nat} {two : Bool} {q : Nat} {z : Fin 74 → Thread k}
/-- One lane of each pair, and how far it is looked at. -/
def Upto (W : World k C) (z : Fin 74 → Thread k) (F : Fin 74 → Nat) : Prop := ∀ s, (z s).1.val = 2 * s.val ∧ F s ≤ (W.runs (z s)).length ∧ W.Past (z s) (F s)
theorem Speak.upto (Z : W.Speak z) : W.Upto z fun s => W.upTo (z s) := fun s => ⟨(Z s).1, upTo_le _, upTo_past _⟩
theorem Upto.eq {F : Fin 74 → Nat} (Z : W.Upto z F) {s s' : Fin 74} (h : (z s).1 = (z s').1) : s = s' := Fin.ext (by have := congrArg Fin.val h; rw [(Z s).1, (Z s').1] at this; omega)

/-- **Each ticket heard is another draw**: no more are heard of a number than there are draws with it. -/
theorem heard_le (U : W.X.Each Uses) (O : Opened W) {F : Fin 74 → Nat} (Z : W.Upto z F) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) (c : Nat) :
    ∑ s, (W.tickets (z s) m (F s)).count (two, q, c) ≤ ((range (W.drawsOf m two q).card).filter fun n => n % 2 ^ 32 = c).card := by
  classical
  have e0 : ∀ s, (W.tickets (z s) m (F s)).count (two, q, c) = ((range (F s)).filter fun i => (two, q, c) ∈ W.heardT (z s) m i).card := fun s => by
    have := count_tickets (W := W) (fun x => x = (two, q, c)) (z s) m (F s)
    simp only [exists_eq_right] at this
    rw [← this]
    simp only [List.count, List.countP_eq_length_filter]
    exact congrArg _ (List.filter_congr fun x _ => Bool.eq_iff_iff.2 (by rw [beq_iff_eq, decide_eq_true_iff]))
  rw [sum_congr rfl fun s _ => e0 s, ← card_sigma]
  -- each heard has its draw
  have ex : ∀ x ∈ univ.sigma (fun s => (range (F s)).filter fun i => (two, q, c) ∈ W.heardT (z s) m i), ∃ (w : Thread k) (j : Nat) (e : W.E) (v : Val), x.2 < F x.1 ∧ (line (W.pc (z x.1) x.2)).2.mask.isSome ∧ Mate w (z x.1) ∧ (W.st w (j + 1)).meets = (W.st (z x.1) x.2).meets ∧
      e ∈ W.drawsOf m two q ∧ W.H.ev e = .own w (w, j) 0 (addOne k (ctrOf m two q) v) ∧ W.rank_ m two q e % 2 ^ 32 = c := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_sigma.1 hx).2
    have h1 := mem_range.1 h1
    have hi := h1.trans_le (Z x.1).2.1
    have hp := (Z x.1).2.2.mono h1
    obtain ⟨d, hd, hpc, rfl, hy⟩ := heard_is hi (hp.mono (Nat.le_succ _)) h2
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl, hy⟩ := hy
    obtain ⟨w, j, e, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := heard_draw U O hd hi hp hpc
    have hh : home w = home (z x.1) := by unfold home; rw [g1.1]
    rw [hh] at g8 g9
    have hs := (shuffles_ok _ (hears_in (pulls_hear d hd 0))).2.2.1
    have he := draw_ev hd g8 g6
    rw [hh] at he
    exact ⟨w, j, e, _, h1, by rw [hpc]; exact hs, g1, g5, he, g8, by rw [hy, g9, Nat.mod_mod]⟩
  haveI : Nonempty (Thread k) := ⟨z 0⟩
  haveI : Nonempty W.E := ⟨(W.X.inits (buf k 0)).choose⟩
  choose! w j e v p1 p2 p3 p4 p5 p6 p7 using ex
  refine card_le_card_of_injOn (fun x => W.rank_ m two q (e x)) (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_range.2 (rank_lt (p5 x hx)), p7 x hx⟩)) fun x hx' y hy' h => ?_
  have hx1 := mem_coe.1 hx'
  have hy := mem_coe.1 hy'
  have h1 := rank_inj U O hm hq hx (p5 x hx1) (p5 y hy) h
  have h2 := p6 x hx1
  rw [h1, p6 y hy] at h2
  injection h2 with a1 a2
  have a1 : w y = w x := by simpa using a1
  have a2 : j y = j x := by simpa using (Prod.mk.inj a2).2
  have h3 : x.1 = y.1 := Z.eq ((p3 x hx1).1.symm.trans (by rw [← a1]; exact (p3 y hy).1))
  obtain ⟨s, i⟩ := x
  obtain ⟨s', i'⟩ := y
  simp only at h3
  subst h3
  have h4 := p4 _ hx1
  have h5 := p4 _ hy
  rw [← a1, ← a2, h5] at h4
  have h6 := meet_once (t := z s) ((p1 ⟨s, i⟩ hx1).trans_le (le_upTo (Z s).2.1 (Z s).2.2)) ((p1 ⟨s, i'⟩ hy).trans_le (le_upTo (Z s).2.1 (Z s).2.2)) (p2 ⟨s, i⟩ hx1) (p2 ⟨s, i'⟩ hy) h4.symm
  simp only at h6
  rw [h6]

/-- **Nearly all draws are heard**: of each pair all but one at most. -/
theorem draws_le (Z : W.Speak z) (hq : q < 2) : (W.drawsOf m two q).card ≤ ∑ s, (from_ two q (W.tickets (z s) m (W.upTo (z s))) + 1) := by
  classical
  -- the draws, by their pairs
  have hs : ∀ e ∈ W.drawsOf m two q, ∃ s : Fin 74, ∃ d ∈ pulls, ∃ (t : Thread k) (i : Nat) (v : Val), Mate t (z s) ∧ W.H.ev e = .own t (t, i) 0 (addOne k (ctrOf m two q) v) ∧ d.m = m ∧ d.two = two ∧ d.side (home t) = q ∧ W.pc t i = d.p ∧ i < W.upTo t ∧ First t := fun e he => by
    obtain ⟨d, hd, t, i, v, h1, h2, h3, h4, h5, h6, h7⟩ := mem_draws.1 he
    obtain ⟨w7, r0⟩ := draw_who h6 h7 (by have := (pulls_low d hd).2; omega)
    have hc := W.set.cta t
    have r0 : t.1.val % 2 = 0 := r0
    refine ⟨⟨t.1.val / 2, by omega⟩, d, hd, t, i, v, ⟨Fin.ext (by rw [(Z _).1]; simp only; omega), w7.trans (Z _).2.1.symm⟩, h1, h2, h3, h4, h5, ?_, pull_first hd h6 h7 h5⟩
    -- its record is done
    have : W.Past t (i + 1) := fun n hn => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
      · exact h7 n h
      · intro k' j x hx
        obtain ⟨u, pk, r1, -⟩ := pull_rec hd h6 h7 h5
        have h8 := (own_of (runs := W.X.all) (List.getElem?_eq_getElem h6)).1 hx
        rw [r1] at h8
        have h9 := h1
        obtain ⟨-, h10⟩ := rec_one h9 (List.getElem?_eq_getElem h6) (by rw [r1])
        cases k' with
        | succ k' => simp at h8
        | zero =>
          cases j with
          | succ j => simp at h8
          | zero => simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at h8; exact ⟨e, by rw [h9, h10, h8]⟩
    exact Nat.lt_of_succ_le (le_upTo h6 this)
  choose! s hs using hs
  have h1 : (W.drawsOf m two q).card = ∑ a, ((W.drawsOf m two q).filter fun e => s e = a).card := card_eq_sum_card_fiberwise fun e _ => mem_coe.2 (mem_univ (s e))
  rw [h1]
  refine sum_le_sum fun a _ => ?_
  -- the elected lane's records
  rcases ((W.drawsOf m two q).filter fun e => s e = a).eq_empty_or_nonempty with h0 | ⟨e0, h0⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  obtain ⟨h0a, h0b⟩ := mem_filter.1 h0
  obtain ⟨d0, -, w, i0, -, k1, -, -, -, -, -, -, k2⟩ := hs e0 h0a
  rw [h0b] at k1
  let R : Finset Nat := (range (W.upTo w)).filter fun i => ∃ d ∈ pulls, d.m = m ∧ d.two = two ∧ d.side (home w) = q ∧ W.pc w i = d.p
  have h2 : ((W.drawsOf m two q).filter fun e => s e = a).card ≤ R.card := by
    have ex : ∀ e ∈ (W.drawsOf m two q).filter fun e => s e = a, ∃ i ∈ R, ∃ v, W.H.ev e = .own w (w, i) 0 (addOne k (ctrOf m two q) v) := fun e he => by
      obtain ⟨g1, g2⟩ := mem_filter.1 he
      obtain ⟨d, hd, t, i, v, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hs e g1
      rw [g2] at f1
      obtain rfl : t = w := first_one W ⟨f1.1.trans k1.1.symm, f1.2.trans k1.2.symm⟩ f8 k2
      exact ⟨i, mem_filter.2 ⟨mem_range.2 f7, d, hd, f3, f4, f5, f6⟩, v, f2⟩
    choose! i hi v hv using ex
    refine card_le_card_of_injOn i hi fun e he f hf h => ?_
    have he := mem_coe.1 he
    have hf := mem_coe.1 hf
    have g1 := hv e he
    have g2 := hv f hf
    rw [← h] at g2
    have hi' := hi e he
    obtain ⟨g3, d, hd, -, -, -, g4⟩ := mem_filter.1 hi'
    have g5 : i e < (W.runs w).length := (mem_range.1 g3).trans_le (upTo_le w)
    obtain ⟨u, pk, r1, -⟩ := pull_rec hd g5 ((upTo_past w).mono (mem_range.1 g3).le) g4
    exact own_one (List.getElem?_eq_getElem g5) (by rw [r1]; rfl) g1 g2
  refine h2.trans ?_
  -- all but the last are heard
  rcases R.eq_empty_or_nonempty with h3 | h3
  · rw [h3, card_empty]; exact Nat.zero_le _
  obtain ⟨J, hJ, hmax⟩ : ∃ J ∈ R, ∀ i ∈ R, i ≤ J := ⟨_, R.max'_mem h3, fun i hi => R.le_max' i hi⟩
  have h4 : (R.erase J).card ≤ from_ two q (W.tickets w m J) := by
    unfold from_
    rw [count_tickets (W := W) (fun x => x.1 = two ∧ x.2.1 = q) w m J]
    refine card_le_card_of_injOn (· + 1) (fun i hi => ?_) fun i _ j _ h => by simpa using h
    obtain ⟨g1, g2⟩ := mem_erase.1 (mem_coe.1 hi)
    have g3 := hmax i g2
    obtain ⟨g4, d, hd, rfl, rfl, rfl, g5⟩ := mem_filter.1 g2
    have g6 := pull_next hd ((mem_range.1 g4).trans_le (upTo_le w)) g5
    obtain ⟨-, d', hd', -, -, -, g7⟩ := mem_filter.1 hJ
    have g8 : i + 1 ≠ J := fun h => (pull_ahead d hd).2.2 d' hd' (by rw [← g7, ← h, g6])
    have g9 : i + 1 < J := by omega
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 g9, _, by rw [heard_at hd g6]; exact List.mem_singleton.2 rfl, rfl, rfl⟩)
  have h5 : from_ two q (W.tickets w m J) ≤ from_ two q (W.tickets (z a) m (W.upTo (z a))) := by
    have g1 := mem_range.1 (mem_filter.1 hJ).1
    refine ((tickets_pre g1.le).trans (tickets_order k1 (upTo_le w) (upTo_le _) (upTo_past w) (upTo_past _) ((Z a).2.2 w k1))).sublist.countP_le
  rw [card_erase_of_mem hJ] at h4
  omega
end World
end Lachesis.MegaMoeEightGpus
