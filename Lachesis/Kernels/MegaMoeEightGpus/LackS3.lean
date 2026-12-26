import Kernels.MegaMoeEightGpus.LackS2
import Kernels.MegaMoeEightGpus.FarewellTime

/-! # After a second product of a tile a pair is told first products of later tiles only

Its gate was open: it had read a count past the tile's first tickets. Who draws later, behind a meeting of the warp that comes after that, draws a higher number. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v w z : Thread k} {i j n iv iw iu : Nat}

namespace World
/-- **A mate's arrival at a meeting comes before the wait of whoever is past it**, and so before all that this lane then updates. -/
theorem met_before (hm : Mate z u) {b : Nat} (hb : b < (W.runs z).length) (hp : W.Past z (b + 1)) (hk : (line (W.pc z b)).2.mask.isSome) :
    ∃ (i j jq : Nat) (e q : W.E) (y : Ev Loc) (l' : List Loc) (x' : Val) (s' : Strength Rd) (c : Cond), W.H.ev e = .own u (u, i) j y ∧ (∃ fp s u w v', y = .acc ⟨fp, .rmw s u w v'⟩) ∧ W.H.ev q = .own z (z, b) jq (.acc ⟨l', .read s' (.wait c) x'⟩) ∧ W.H.Before e q ∧
      W.pc u i = W.pc z b ∧ (W.st u i).meets = (W.st z b).meets := by
  have hr := List.getElem?_eq_getElem hb
  have hd : W.Done z b := hp b (Nat.lt_succ_self b)
  have hpb := hp.mono (Nat.le_succ b)
  have hf := W.all_good hr hk hd hpb
  have N := W.nx hr
  have hv : Valid (env k z) (W.st z b) (W.runs z)[b] (W.st z (b + 1)) := N.next.resolve_right fun h => by rw [h.fail] at hf; cases hf
  have h3 := hk
  have h4 := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st z b).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [show line (W.pc z b) = _ from hl] at h3
  rw [hl] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
  obtain ⟨h5, h6⟩ := h4.resolve_left (by intro h; rw [h] at h3; cases h3)
  subst h6
  obtain ⟨pre, x, ord, told, rest, h7, -⟩ := N.shape hl h3 h5 hv hf
  obtain ⟨q, hq⟩ := hd (k' := pre.length + 1) (j := 0) (z := .acc ⟨[(env k z).meet full (W.st z b).meets], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached ((env k z).peers full))) (told.own 1)⟩) ((own_of hr).2 (by
    rw [h7, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl))
  rw [W.set.peers, meet_word] at hq
  obtain ⟨y, hy, hrf, e, ⟨i', k', s1, u1, he, j1, o, ins, hme⟩, hco⟩ := Crew.joined W.set W.later W.he covered W.ha hq (congrArg Fin.val hm.1.symm) hm.2.symm
  have hp' := past_of he
  have hlt : i' < (W.runs u).length := ev_lt he
  have hr' := List.getElem?_eq_getElem hlt
  obtain ⟨m1, m2, -⟩ := meets_at hr' ⟨k', j1, (own_of hr').1 hme⟩
  injection (Prod.mk.inj m2).2 with _ _ _ m2
  have hT := ((prem W).meet hm hb hlt hpb hp' (W.clean hpb) (W.clean hp') hk m1 trivial m2).1
  have hC := Crew.meet_counted W.later W.he z.1 (wp z) full (W.st z b).meets
  let A := (Exec.Counted.finite W.he (k.own (.meet z.1 (wp z) full (W.st z b).meets))).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (k.own (.meet z.1 (wp z) full (W.st z b).meets)) a := by simp [A]
  obtain ⟨hbf, -⟩ := Counted.hear W.ha hC hA hq ⟨_, _, _, _, _, he⟩ hy hrf hco
  exact ⟨i', k', _, e, q, _, _, _, _, _, he, ⟨_, _, _, _, _, rfl⟩, hq, hbf, hT.2.symm, m2.symm⟩

/-- A ticket among those heard was heard at some record. -/
theorem heard_where {m : Nat} {x : Draw} : ∀ {F}, x ∈ W.tickets t m F → ∃ r < F, x ∈ W.heardT t m r
  | 0, h => by cases h
  | F + 1, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, h1, h2⟩ := heard_where h; exact ⟨r, by omega, h2⟩
    · exact ⟨F, Nat.lt_succ_self F, h⟩

/-- **What a gate's poll has read is what a draw has left**, whose number is past the tile's first tickets. -/
theorem poll_draw (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {q : Nat} (h : AskAt (W.pc t i) q) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hb : W.ρ t i 139938 < 559) :
    ∃ a ∈ W.drawsOf 1 false q, ∃ (e : W.E) (c : Cond) (x : Val), W.H.ev e = .own t (t, i) 1 (askE k q (.wait c) x) ∧ W.H.Before a e ∧ 12 * W.ρ t i 139938 + 12 ≤ W.rank_ 1 false q a + 1 := by
  obtain ⟨c, u0, u1, h1, ⟨cb, cq, rfl⟩, h2⟩ := ask_rec hi (hp.mono (Nat.le_succ i)) h
  obtain ⟨r, hr⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.X.all t i 1 0 = some (askE k q (.wait (.exits cb cq true)) u1))
  have ans : (Cond.exits cb cq true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers hr rfl
  obtain ⟨m, rfl⟩ : ∃ m, u1 = .num m := by cases u1 <;> first | exact ⟨_, rfl⟩ | cases ans
  rw [h2] at ans
  have h3 := of_decide_eq_true (Option.some.inj ans)
  generalize W.ρ t i 139938 = b at h3 hb ⊢
  have h4 : 12 * b + 12 ≤ m := by have := Nat.mod_le m (2 ^ 32); omega
  obtain ⟨a, ha, -, h6, h5⟩ := poll_from U S O h hr (by omega)
  exact ⟨a, ha, r, _, _, hr, h6, by omega⟩

/-- Of two draws at a counter the later in the word's order has the higher number, and the earlier comes before it. -/
theorem draw_order (U : W.X.Each Uses) (B : Begins W) {q : Nat} (hq : q < 2) {a e : W.E} (ha : a ∈ W.drawsOf 1 false q) (he : e ∈ W.drawsOf 1 false q) (hr : W.rank_ 1 false q e ≤ W.rank_ 1 false q a) : e = a ∨ W.H.Before e a := by
  classical
  have hx : ∃ d ∈ pulls, d.m = 1 ∧ d.two = false := MegaMoeEightGpus.kinds_all.2.1
  have hc := ctr_counted U B (m := 1) (two := false) (by decide) hq hx
  by_cases hne : e = a
  · exact .inl hne
  right
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hc.ne
  have over : ∀ {x}, x ∈ W.drawsOf 1 false q → W.H.In x l0 := fun h => (hc.mem_fp h).2 hl0
  rcases W.ha.wf.co_total e a (hc.rmw e he).2.1 (hc.rmw a ha).2.1 ⟨l0, over he, over ha⟩ hne with h | h
  · refine Relation.TransGen.mono (fun _ _ h => .inr (.inr h.1.1)) _ _ (hc.chain W.ha e he a ha h)
  · exfalso
    refine absurd hr (Nat.not_le.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h' => ?_⟩)))
    · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨x1, W.ha.wf.co_trans _ _ _ x2 h ⟨l0, over x1, over he⟩⟩
    · have h1 : a ∈ (W.drawsOf 1 false q).filter (W.H.co · e) := Finset.mem_filter.2 ⟨ha, h⟩
      have h2 : a ∈ (W.drawsOf 1 false q).filter (W.H.co · a) := by rw [show (W.drawsOf 1 false q).filter (W.H.co · a) = _ from h']; exact h1
      exact W.ha.wf.co_irrefl a (Finset.mem_filter.1 h2).2

theorem tell_goes : Warp.succs 3107 (line 3107).1 (line 3107).2 = [3108] ∧ Warp.succs 3108 (line 3108).1 (line 3108).2 = [3109] ∧ Warp.succs 3109 (line 3109).1 (line 3109).2 = [3110] ∧ (line 3110).2.mask.isSome ∧ (line 3107).2.mask.isNone ∧
    ∀ d ∈ pulls, d.p + 1 ≠ 3107 ∧ d.p + 1 ≠ 3108 ∧ d.p + 1 ≠ 3109 ∧ d.p + 1 ≠ 3110 := by decide +kernel

/-- **After a second product of tile `b'` a pair is told first products of later tiles only.** -/
theorem first_low (S : W.Stuck) {c c' m n b b' s s' : Nat} (h : W.Tasked c m 2 b' s) (h' : W.Tasked c' n 1 b s') (hc : ld c = ld c') (hmn : m ≤ n) : b' < b := by
  have T : Sums W := S.tot.toSums
  have U := S.uses
  have O := S.opened
  obtain ⟨u, iu, T0, a1, a2⟩ := task_at T h (by decide)
  obtain ⟨w, iw, T1, b1, b2⟩ := task_at T h' (by decide)
  have huw : Mate u w := pair_lane a1 b1 hc
  obtain ⟨j, j1, j2, j3, j4, l, s2, j5, -⟩ := told_gate T a1
  have hb' : b' = W.ρ u j 139938 := by
    obtain ⟨l', j6, -⟩ := a2.got
    obtain ⟨-, e⟩ := List.append_inj' (j6.symm.trans j5) rfl
    simp at e; exact e.1
  have u3107 : W.pc u iu = 3107 := by have := a2.at_; omega
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := tell_goes
  -- the ticket, and the record at which it was heard
  obtain ⟨l1, x, a, c1, c2, c3, c4, -⟩ := b2.ticket
  have c1 : goods (expertBlks k C) (W.tickets w 1 iw) = l1 ++ [(false, x, a)] := c1
  have c3 : b = a / 12 := c3
  have c4 : s' = sliceOf false x a := c4
  have hgood : (false, x, a) ∈ goods (expertBlks k C) (W.tickets w 1 iw) := by rw [c1]; simp
  obtain ⟨hin, hal⟩ := List.mem_filter.1 hgood
  obtain ⟨r, r1, r2⟩ := heard_where hin
  have hr : r < (W.runs w).length := r1.trans b1.1
  have hpr : W.Past w (r + 1) := b1.2.1.mono r1
  obtain ⟨d, hd, d1, d2, d3⟩ := heard_is hr (hpr.mono (Nat.le_succ r)) r2
  obtain ⟨z, jz, e1, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := heard_draw U O hd hr hpr d1
  have hsh := (shuffles_ok _ (hears_in (pulls_hear d hd 0))).2.2.1
  -- the second product was told before the shuffle's meeting
  have first : (W.st u iu).meets < (W.st w r).meets := by
    by_contra hge
    have mr := meets_next hr hpr (by rw [d1]; exact hsh)
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 hge) with h1 | h1
    · -- else it has the ticket too, and the task was told before
      have h2 : (false, x, a) ∈ W.tickets u 1 iu := (tickets_order huw.symm (show r + 1 ≤ _ from hr) a1.1.le hpr a1.2.1 (by omega)).subset (List.mem_append_right _ r2)
      obtain ⟨l2, x2, a3, e1, -, -, -, e5⟩ := a2.ticket
      have e1 : goods (expertBlks k C) (W.tickets u 1 iu) = l2 ++ [(true, x2, a3)] := e1
      have h3 : (false, x, a) ∈ goods (expertBlks k C) (W.tickets u 1 iu) := List.mem_filter.2 ⟨h2, hal⟩
      obtain ⟨p, p1, p2⟩ := List.mem_iff_getElem.1 h3
      have p3 : p < cnt (W.st u) (turnEnd 1) iu := by
        change l2.length = cnt (W.st u) (turnEnd 1) iu at e5
        have p4 : (l2 ++ [(true, x2, a3)])[p]? = some (false, x, a) := by rw [← e1, List.getElem?_eq_getElem p1, p2]
        rw [e1, List.length_append, List.length_singleton] at p1
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 p1) with h5 | h5
        · omega
        · rw [h5, List.getElem?_append_right le_rfl, Nat.sub_self] at p4; simp at p4
      obtain ⟨hu7, hu0⟩ : wp u = 7 ∧ rk u = 0 := ⟨a1.2.2.2.2.1, told_sched a1⟩
      obtain ⟨n', n1, h6⟩ := good_told T hu7 hu0 a1.1.le a1.2.1 (m := 1) (by decide) p3
      obtain ⟨kd', b0, s0, x0, a0, q1, q2, q3, q4, rfl, rfl⟩ := h6 c (by rw [a1.2.2.2.1])
      have q4 : (goods (expertBlks k C) (W.tickets u 1 iu))[p]? = some (twoOf kd', x0, a0) := q4
      rw [List.getElem?_eq_getElem p1, p2] at q4
      simp only [Option.some.injEq, Prod.mk.injEq] at q4
      obtain ⟨f1, rfl, rfl⟩ := q4
      obtain rfl := kind_two (.inl rfl) (job_is T q2 q3).kinds q1.symm f1
      have h7 := (once_job U T O (c' := c') (n' := n) q2 (by
        have : b = a / wide_ (twoOf 1) ∧ s' = sliceOf (twoOf 1) x a := ⟨c3, c4⟩
        rw [← this.1, ← this.2]; exact h') (by decide)).2
      have h8 : W.tn u iu = m := a1.2.2.2.2.2.1
      omega
    · -- nor is it at this meeting itself: another comes first
      obtain ⟨i2, _, e, _, h2, h3, -, h4⟩ := mate_met_as huw.symm hr hpr (by rw [d1]; exact hsh)
      rw [d1] at h3
      have hlt2 := ev_lt h2
      have hp2 := past_of h2
      obtain ⟨n1, n2, n3, n4⟩ := g6 d hd
      have step : ∀ {y p q}, y < i2 → W.pc u y = p → Warp.succs p (line p).1 (line p).2 = [q] → W.pc u (y + 1) = q := fun {y p q} hy e1 e2 => by
        rcases (W.way u).goes (i := y) (by omega) with h | ⟨h, -⟩
        · exact ((W.way u).goes_len (i := y + 1) (by omega) h).elim
        · have h : W.pc u (y + 1) ∈ Warp.succs (W.pc u y) (line (W.pc u y)).1 (line (W.pc u y)).2 := h
          rw [e1, e2] at h; exact List.mem_singleton.1 h
      have after : iu < i2 := by
        rcases Nat.lt_trichotomy i2 iu with h5 | h5 | h5
        · have := meets_next hlt2 (a1.2.1.mono h5) (by rw [h3]; exact hsh)
          have := meets_up (show i2 + 1 ≤ iu from h5) a1.1.le a1.2.1
          omega
        · rw [h5, u3107] at h3; omega
        · exact h5
      have s1 := step after u3107 g1
      have o1 : iu + 1 ≠ i2 := by intro h5; rw [h5, h3] at s1; omega
      have s2 := step (by omega) s1 g2
      have o2 : iu + 1 + 1 ≠ i2 := by intro h5; rw [h5, h3] at s2; omega
      have s3 := step (by omega) s2 g3
      have o3 : iu + 1 + 1 + 1 ≠ i2 := by intro h5; rw [h5, h3] at s3; omega
      have m1 := meets_next (show iu + 1 + 1 + 1 < _ by omega) (hp2.mono (by omega)) (by rw [s3]; exact g4)
      have m2 := meets_up (show iu + 1 + 1 + 1 + 1 ≤ i2 by omega) hlt2.le hp2
      have m3 := meets_up (show iu ≤ iu + 1 + 1 + 1 by omega) (by omega) (hp2.mono (by omega))
      omega
  -- so the lane that drew the ticket is past that lane's next meeting
  obtain ⟨y, y1, y2, y3⟩ := meets_nth (w := z) (n := (W.st u iu).meets) z3.le z4 (by omega)
  have hzu : Mate z u := ⟨z1.1.trans huw.1.symm, z1.2.trans huw.2.symm⟩
  obtain ⟨i2, _, _, ea, eq, _, _, _, _, _, k1, kr, k2, k3, k4, k5⟩ := met_before hzu (by omega) (z4.mono (by omega)) y3
  have hlt2 := ev_lt k1
  have after : iu < i2 := by
    rcases Nat.lt_trichotomy i2 iu with h5 | h5 | h5
    · have := meets_next hlt2 (a1.2.1.mono h5) (by rw [k4]; exact y3)
      have := meets_up (show i2 + 1 ≤ iu from h5) a1.1.le a1.2.1
      omega
    · rw [h5, u3107] at k4; rw [← k4] at y3; rw [Option.isNone_iff_eq_none] at g5; rw [g5] at y3; cases y3
    · exact h5
  have hyz : y < jz := by
    refine Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 y1) fun h5 => ?_
    have ok := (pull_ahead d hd).1
    rw [h5, z6] at y3
    exact absurd y3 (by rw [(by decide +kernel : ∀ d ∈ pulls, (line d.p).2.mask = none) d hd]; decide)
  -- its gate has read the count on the ticket's side
  have hq := side_lt d z
  have hju : j < (W.runs u).length := j1.trans a1.1
  have hpj : W.Past u (j + 1) := a1.2.1.mono j1
  have hx1 : d.m = 1 ∧ d.two = false := ⟨d2, by have := congrArg Prod.fst d3; exact this.symm⟩
  obtain ⟨jp, p1, p2, e2, he2⟩ : ∃ jp ≤ j, AskAt (W.pc u jp) (d.side (home z)) ∧ ∃ a ∈ W.drawsOf 1 false (d.side (home z)), W.H.Before a ea ∧ 12 * b' + 12 ≤ W.rank_ 1 false (d.side (home z)) a + 1 := by
    have fin : ∀ {jp}, jp ≤ j → AskAt (W.pc u jp) (d.side (home z)) → W.ρ u jp 139938 = b' → ∃ jp ≤ j, AskAt (W.pc u jp) (d.side (home z)) ∧ ∃ a ∈ W.drawsOf 1 false (d.side (home z)), W.H.Before a ea ∧ 12 * b' + 12 ≤ W.rank_ 1 false (d.side (home z)) a + 1 := fun {jp} q1 q2 q3 => by
      obtain ⟨a, q4, e, c, x, q5, q6, q7⟩ := poll_draw U T O q2 (by omega) (hpj.mono (by omega)) (by omega)
      exact ⟨jp, q1, q2, a, q4, q6.trans (holds_ q5 k1 (by omega) (.inl ⟨rfl, kr⟩)), by rw [← q3]; exact q7⟩
    rcases (show d.side (home z) = 1 ∨ d.side (home z) = 0 by omega) with h5 | h5
    · exact fin le_rfl (.inr ⟨j2, h5⟩) hb'.symm
    · obtain ⟨f1, -, f3, f4⟩ := to_head W hju.le j2 (by decide)
      rw [show headOf 3092 = 3088 by decide +kernel] at f1 f3 f4
      have f5 := f3 (j - 3) (by omega) (by omega)
      rw [show 3088 + (j - 3 - (j - (3092 - 3088))) = 3089 by omega] at f5
      obtain ⟨-, -, -, f6⟩ := to_head W (show j - 3 ≤ _ by omega) f5 (by decide)
      rw [show headOf 3089 = 3088 by decide +kernel] at f6
      have e : W.ρ u (j - 3) 139938 = W.ρ u j 139938 := by
        rw [f4 139938 (.inl (by decide)), f6 139938 (.inl (by decide))]; congr 1
      exact fin (Nat.sub_le j 3) (.inl ⟨f5, h5⟩) (e.trans hb'.symm)
  obtain ⟨he2, p4, p5⟩ := he2
  -- and the ticket's draw comes later
  have he1 := draw_ev hd z8 z6
  rw [hx1.1, hx1.2] at he1
  have hbf : W.H.Before e2 e1 := p4.trans (k3.trans (holds_ k2 z8 hyz (.inl ⟨rfl, _, _, _, _, _, rfl⟩)))
  have hrank : W.rank_ 1 false (d.side (home z)) e2 < W.rank_ 1 false (d.side (home z)) e1 := by
    by_contra hle
    rcases draw_order U O.begins hq he2 he1 (Nat.not_lt.1 hle) with h5 | h5
    · rw [h5] at hbf; exact W.ha.time.1 _ hbf
    · exact W.ha.time.1 _ (hbf.trans h5)
  have few := few_draws U T O (m := 1) (by decide) MegaMoeEightGpus.kinds_all.2.1 _ hq
  have hlt := rank_lt he1
  have ha : a = W.rank_ 1 false (d.side (home z)) e1 := by
    have h5 := congrArg (·.2.2) d3
    simp only at h5
    rw [h5, z9, hx1.1, hx1.2, Nat.mod_mod, Nat.mod_eq_of_lt (hlt.trans few)]
  omega
end World
end Lachesis.MegaMoeEightGpus
