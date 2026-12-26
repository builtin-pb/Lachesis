import Kernels.MegaMoeEightGpus.Jobs9

/-! # No task is given twice -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem pulls_kinds : ∀ d ∈ pulls, (d.m = 0 → d.two = false) ∧ (d.m = 2 → d.two = true) := by decide
theorem kinds_all : (∃ d ∈ pulls, d.m = 0 ∧ d.two = false) ∧ (∃ d ∈ pulls, d.m = 1 ∧ d.two = false) ∧ (∃ d ∈ pulls, d.m = 1 ∧ d.two = true) ∧ ∃ d ∈ pulls, d.m = 2 ∧ d.two = true := by decide

/-- A list that ends with the ticket that ends its loop. -/
def Closed (B h : Nat) (two : Bool) (l : List Arith.Draw) : Prop := ∃ l0 x, l = l0 ++ [x] ∧ x.1 = two ∧ Bad B h x ∧ ∀ y ∈ l0, y.1 = two → ¬Bad B h y
theorem Closed.eq {B h : Nat} {two : Bool} {l l' : List Arith.Draw} (h1 : Closed B h two l) (h2 : Closed B h two l') (hp : l <+: l') : l = l' := by
  obtain ⟨l0, x, rfl, a1, a2, -⟩ := h1
  obtain ⟨l0', x', rfl, -, -, b3⟩ := h2
  rcases Nat.lt_or_eq_of_le hp.length_le with h3 | h3
  · exfalso
    have h4 : l0 ++ [x] <+: l0' := List.prefix_of_prefix_length_le hp (List.prefix_append ..) (by simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢; omega)
    exact b3 x (h4.subset (by simp)) a1 a2
  · exact hp.eq_of_length h3
theorem turn_closed {B h : Nat} (hh : h < 2) {two : Bool} {l d : List Arith.Draw} (T : Turn B h two d none) (hl : ∀ y ∈ l, y.1 = two → ¬Bad B h y) : Closed B h two (l ++ d) := by
  cases T with
  | none h1 h2 => exact ⟨l, _, rfl, rfl, ⟨h1, .inr h2⟩, hl⟩
  | @both a b h1 h2 h3 =>
    refine ⟨l ++ [(two, h, a)], (two, 1 - h, b), by simp, rfl, ⟨h3, .inl rfl⟩, fun y hy h4 => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact hl y hy h4
    · rw [List.mem_singleton] at hy; subst hy; unfold Bad; simp only; omega
theorem Arith.Takes.closed {B h : Nat} (hh : h < 2) {two : Bool} {l : List Arith.Draw} (T : Takes B h two false l) : Closed B h two l := by
  generalize ho : false = on at T
  cases T with
  | start => cases ho
  | @more l d g T0 T =>
    cases g with
    | some => cases ho
    | none => exact turn_closed hh T fun y hy _ => T0.fresh hh rfl y hy
theorem Arith.Rest.closed {B h : Nat} (hh : h < 2) {l : List Arith.Draw} (R : Rest B h l none) : Closed B h true l := by
  obtain ⟨φ, l', d, -, D, T, rfl⟩ := R
  exact turn_closed hh T (D.fresh hh)

theorem last_once {α : Type} [DecidableEq α] {l l' : List α} {x : α} (h : l ++ [x] <+: l' ++ [x]) (hc : (l' ++ [x]).count x ≤ 1) : l ++ [x] = l' ++ [x] := by
  rcases Nat.lt_or_eq_of_le h.length_le with h3 | h3
  · exfalso
    have h4 : l ++ [x] <+: l' := List.prefix_of_prefix_length_le h (List.prefix_append ..) (by simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢; omega)
    have h5 : 0 < l'.count x := List.count_pos_iff.2 (h4.subset (by simp))
    rw [List.count_append] at hc
    simp only [List.count_cons_self, List.count_nil] at hc; omega
  · exact h.eq_of_length h3

namespace World
variable {m : Nat} {two : Bool} {q : Nat} {z : Fin 74 → Thread k}
/-- **Of the tickets that a lane has drawn in vain** there are nine at most of one counter. -/
theorem spent_ (S : Sums W) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) :
    from_ two q (W.tickets t m i) ≤ sides two (Arith.lim (blksOf k C m) two) (W.tickets t m i) + 9 := by
  classical
  have T := W.way t
  have hh := home_lt t
  by_cases h0 : cnt (W.st t) (loopHead m) i = 0
  · rw [none_yet hm hi hp h0]; simp [from_]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨j, j1, j2, -, j3⟩ := T.last_visit hn
  have j2 : W.pc t j = loopHead m := j2
  have hj : j ≤ (W.runs t).length := by omega
  have hpj := hp.mono j1.le
  -- since the turn began: each shuffle once
  have h1 : from_ two q (W.tickets t m i) ≤ from_ two q (W.tickets t m j) + 8 := by
    unfold from_
    rw [count_tickets (W := W) (fun x => x.1 = two ∧ x.2.1 = q), count_tickets (W := W) (fun x => x.1 = two ∧ x.2.1 = q)]
    let P : Nat → Prop := fun i => ∃ y ∈ W.heardT t m i, y.1 = two ∧ y.2.1 = q
    have h2 : ((range i).filter P) ⊆ ((range j).filter P) ∪ ((Ico j i).filter P) := fun x hx => by
      obtain ⟨a, b⟩ := mem_filter.1 hx
      have a := mem_range.1 a
      by_cases h : x < j
      · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 h, b⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, a⟩, b⟩)
    have h3 : ((Ico j i).filter P).card ≤ ((pulls.map fun d => d.p + 1).toFinset).card := by
      have hs : ∀ x ∈ (Ico j i).filter P, ∃ d ∈ pulls, W.pc t x = d.p + 1 ∧ d.m = m := fun x hx => by
        obtain ⟨a, y, b, -⟩ := mem_filter.1 hx
        have a := (mem_Ico.1 a).2
        obtain ⟨d, hd, e1, e2, -⟩ := heard_is (show x < _ by omega) (hp.mono a.le) b
        exact ⟨d, hd, e1, e2⟩
      refine card_le_card_of_injOn (W.pc t) (fun x hx => ?_) fun x hx y hy h => ?_
      · obtain ⟨d, hd, e1, -⟩ := hs x (mem_coe.1 hx)
        exact mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨d, hd, e1.symm⟩))
      · have hx := mem_coe.1 hx; have hy := mem_coe.1 hy
        obtain ⟨d, hd, e1, rfl⟩ := hs x hx
        obtain ⟨a1, a2⟩ := mem_Ico.1 (mem_filter.1 hx).1
        obtain ⟨b1, b2⟩ := mem_Ico.1 (mem_filter.1 hy).1
        have hne : ∀ y, j ≤ y → y < i → W.pc t y = d.p + 1 → j < y := fun y b1 _ h4 => by
          rcases Nat.lt_or_eq_of_le b1 with h | h
          · exact h
          · exfalso; rw [← h, j2] at h4
            exact (by decide : ∀ d ∈ pulls, loopHead d.m ≠ d.p + 1) d hd h4
        have e2 : W.pc t y = d.p + 1 := h.symm.trans e1
        have same : ∀ y, j < y → y < i → cnt (W.st t) (loopHead d.m) y = cnt (W.st t) (loopHead d.m) (j + 1) := fun y c1 c2 => Look.cnt_same c1 fun a c3 c4 => j3 a (by omega) (by omega)
        exact T.once_eq (once_turns d hd) (show x < _ by omega) (show y < _ by omega) (by rw [show (W.st t x).pc = _ from e1]; simp) (by rw [show (W.st t y).pc = _ from e2]; simp) (by rw [same x (hne x a1 a2 e1) a2, same y (hne y b1 b2 e2) b2])
    have h4 : ((pulls.map fun d => d.p + 1).toFinset).card = 8 := by decide
    rw [h4] at h3
    exact ((card_le_card h2).trans (card_union_le _ _)).trans (Nat.add_le_add_left h3 _)
  have h2 : sides two (Arith.lim (blksOf k C m) two) (W.tickets t m j) ≤ sides two (Arith.lim (blksOf k C m) two) (W.tickets t m i) := by
    have := (tickets_pre (W := W) (t := t) (m := m) j1.le).sublist
    unfold sides got
    exact Nat.add_le_add this.countP_le this.countP_le
  have h3 : from_ two q (W.tickets t m j) ≤ sides two (Arith.lim (blksOf k C m) two) (W.tickets t m j) + 1 := by
    obtain ⟨d, hd, rfl, rfl⟩ := hx
    obtain ⟨k1, k2⟩ := pulls_kinds d hd
    have hcase : d.m = 0 ∨ d.m = 1 ∨ d.m = 2 := by omega
    rcases hcase with h | h | h
    · have j2 : W.pc t j = 1131 := by rw [j2, h]; rfl
      rw [k1 h, h]
      have := (sharedA.at_ fitA j hj hpj j2).1.spent hh q
      exact this.trans (Nat.add_le_add_left (by split <;> omega) _)
    · have j2 : W.pc t j = 2784 := by rw [j2, h]; rfl
      rw [h]
      obtain ⟨φ, D, -⟩ := began (fitE S t) j hj hpj j2
      have := D.spent hh (two := d.two) q
      exact this.trans (Nat.add_le_add_left (by split <;> omega) _)
    · have j2 : W.pc t j = 3126 := by rw [j2, h]; rfl
      rw [k2 h, h]
      have := (sharedD.at_ fitD j hj hpj j2).1.spent hh q
      exact this.trans (Nat.add_le_add_left (by split <;> omega) _)
  omega

/-- **The counters do not come round.** -/
theorem few_draws (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (hm : m < 3) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) : ∀ q < 2, (W.drawsOf m two q).card < 2 ^ 32 := by
  obtain ⟨z, Z⟩ := speakers W
  have hB : blksOf k C m ≤ 559 := by unfold blksOf; split; exacts [expert_few W.set, by have := (shared_few W.set).2; omega]
  exact small_ hB (T := fun s => W.tickets (z s) m (W.upTo (z s))) (fun s q hq => spent_ S hm hq hx (upTo_le _) (upTo_past _)) (fun q hq c => heard_le U O Z.upto hm hq hx c) fun q hq => draws_le Z hq
/-- **No ticket is heard twice**, of all pairs. -/
theorem ticket_once (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {F : Fin 74 → Nat} (Z : W.Upto z F) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) (c : Nat) : ∑ s, (W.tickets (z s) m (F s)).count (two, q, c) ≤ 1 := by
  refine (heard_le U O Z hm hq hx c).trans (card_le_one.2 fun a ha b hb => ?_)
  have hN := few_draws U S O hm hx q hq
  obtain ⟨a1, a2⟩ := mem_filter.1 ha
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  rw [mem_range] at a1 b1
  omega

/-! ## The tasks -/

/-- The loops before one that tells are over, those behind it not begun. -/
theorem others_ (S : Sums W) {u : Thread k} {iu : Nat} (hi : iu < (W.runs u).length) (hp : W.Past u iu) {T : List Term} {kd b s : Nat} (h : W.Tells1 u iu T kd b s) :
    (loopOf kd ≠ 0 → Closed (sharedBlks k) (home u) false (W.tickets u 0 iu)) ∧ (loopOf kd = 0 → W.tickets u 1 iu = []) ∧ (loopOf kd = 2 → Closed (expertBlks k C) (home u) true (W.tickets u 1 iu)) ∧ (loopOf kd ≠ 2 → W.tickets u 2 iu = []) := by
  have hh := home_lt u
  have l1 := fun (ha : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 2784, 0)] (W.pc u iu) = some 0) (hl : W.pc u iu < tlen) => (no_loop (W := W) (t := u) (m := 1) (K := 3117) (by decide) rfl sc0 scD (by decide) hi.le hp hl ha).1
  have l2 := fun (ha : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3126, 0)] (W.pc u iu) = some 0) (hl : W.pc u iu < tlen) => (no_loop (W := W) (t := u) (m := 2) (K := 3214) (by decide) rfl sd0 sdD (by decide) hi.le hp hl ha).1
  rcases h.at_ with ⟨rfl, p⟩ | ⟨hk, p⟩ | ⟨rfl, p⟩
  · exact ⟨fun h => absurd rfl h, fun _ => l1 (by rw [p]; decide) (by rw [p]; decide), fun h => absurd h (by decide), fun _ => l2 (by rw [p]; decide) (by rw [p]; decide)⟩
  · have e : loopOf kd = 1 := by rcases hk with rfl | rfl <;> rfl
    rw [e]
    exact ⟨fun _ => (after0 hi.le hp (by rw [p]; decide)).1.closed hh, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => l2 (by rw [p]; decide) (by rw [p]; decide)⟩
  · exact ⟨fun _ => (after0 hi.le hp (by rw [p]; decide)).1.closed hh, fun h => absurd h (by decide), fun _ => (after1 S hi.le hp (by rw [p]; decide)).1.closed hh, fun h => absurd rfl h⟩

/-- The turn told is as far on as the good tickets heard. -/
theorem Tells1.turn {u : Thread k} {iu : Nat} {T : List Term} {kd b s : Nat} (h : W.Tells1 u iu T kd b s) : W.tn u iu + 1 = (goods (sharedBlks k) (W.tickets u 0 iu)).length + ((goods (expertBlks k C) (W.tickets u 1 iu)).length + (goods (sharedBlks k) (W.tickets u 2 iu)).length) := by
  obtain ⟨l, h1, h2⟩ := h.got
  rw [← won_len, h1, List.length_append, h2]; rfl

theorem task_loop {kd : Nat} (h : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4) : loopOf kd < 3 ∧ ∃ d ∈ pulls, d.m = loopOf kd ∧ d.two = twoOf kd := by
  rcases h with rfl | rfl | rfl | rfl <;> decide
/-- What a lane has heard, its pair's speaker has. -/
theorem to_speaker {z : Fin 74 → Thread k} (Z : W.Speak z) {u : Thread k} {s : Fin 74} (hm : Mate u (z s)) {iu : Nat} (hi : iu ≤ (W.runs u).length) (hp : W.Past u iu) (m : Nat) : W.tickets u m iu <+: W.tickets (z s) m (W.upTo (z s)) :=
  (tickets_pre (le_upTo hi hp)).trans (tickets_order hm (upTo_le u) (upTo_le _) (upTo_past u) (upTo_past _) ((Z s).2.2 u hm))

/-- **No task is given twice.** -/
theorem once_job (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {c c' n n' kd b s : Nat} (h : W.Tasked c n kd b s) (h' : W.Tasked c' n' kd b s) (hk : kd ≠ 0) : ld c = ld c' ∧ n = n' := by
  classical
  obtain ⟨u, iu, T, a1, a2⟩ := task_at S h hk
  obtain ⟨u', iu', T', b1, b2⟩ := task_at S h' hk
  obtain ⟨hl, hx⟩ := task_loop a2.is_.kinds
  obtain ⟨l, x, a, a3, a4, a5, a6, -⟩ := a2.ticket
  obtain ⟨l', x', a', b3, b4, b5, b6, -⟩ := b2.ticket
  -- one ticket
  have hw : 0 < wide_ (twoOf kd) := by rcases wide_is (twoOf kd) with h | h <;> omega
  obtain ⟨rfl, rfl⟩ := task_inj (w := wide_ (twoOf kd)) (g := x) (x := a) (g' := x') (x' := a') hw (by unfold task; rw [← a5, ← b5]; unfold sliceOf at a6 b6; rw [← a6, ← b6])
  obtain ⟨z, Z⟩ := speakers W
  have mate : ∀ {c n x y : Nat} {u : Thread k} {iu : Nat}, W.Told8 c n x y u iu → ∃ s, Mate u (z s) ∧ 2 * s.val = ld c := fun {c n x y u iu} h => by
    have h1 := h.2.2.2.1
    have h2 := W.set.cta u
    have h3 : ld c % 2 = 0 := by unfold ld; omega
    exact ⟨⟨ld c / 2, by omega⟩, ⟨Fin.ext (by rw [(Z _).1, h1]; simp only; omega), h.2.2.2.2.1.trans (Z _).2.1.symm⟩, by simp only; omega⟩
  obtain ⟨s1, m1, e1⟩ := mate a1
  obtain ⟨s2, m2, e2⟩ := mate b1
  have in1 : (twoOf kd, x, a) ∈ W.tickets u (loopOf kd) iu := (List.mem_filter.1 (show _ ∈ goods _ _ by rw [a3]; simp)).1
  have in2 : (twoOf kd, x, a) ∈ W.tickets u' (loopOf kd) iu' := (List.mem_filter.1 (show _ ∈ goods _ _ by rw [b3]; simp)).1
  have p1 := to_speaker Z m1 a1.1.le a1.2.1
  have p2 := to_speaker Z m2 b1.1.le b1.2.1
  have once := ticket_once U S O Z.upto hl a4 hx a
  -- one pair
  have hs : s1 = s2 := by
    by_contra hne
    have h1 : 0 < (W.tickets (z s1) (loopOf kd) (W.upTo (z s1))).count (twoOf kd, x, a) := List.count_pos_iff.2 ((p1 _).subset in1)
    have h2 : 0 < (W.tickets (z s2) (loopOf kd) (W.upTo (z s2))).count (twoOf kd, x, a) := List.count_pos_iff.2 ((p2 _).subset in2)
    have h3 := sum_le_sum_of_subset (f := fun s => (W.tickets (z s) (loopOf kd) (W.upTo (z s))).count (twoOf kd, x, a)) (subset_univ ({s1, s2} : Finset (Fin 74)))
    rw [sum_pair hne] at h3; omega
  subst hs
  refine ⟨by omega, ?_⟩
  -- and one turn
  have hm : Mate u u' := ⟨m1.1.trans m2.1.symm, m1.2.trans m2.2.symm⟩
  have hh : home u = home u' := by unfold home; rw [hm.1]
  have cnt1 : ∀ l : List Arith.Draw, goods (blksOf k C (loopOf kd)) (W.tickets (z s1) (loopOf kd) (W.upTo (z s1))) = l → l.count (twoOf kd, x, a) ≤ 1 := fun l hl => by
    rw [← hl]
    refine (List.filter_sublist.count_le _).trans ((single_le_sum (f := fun s => (W.tickets (z s) (loopOf kd) (W.upTo (z s))).count (twoOf kd, x, a)) (fun _ _ => Nat.zero_le _) (mem_univ s1)).trans once)
  have small1 : (l ++ [(twoOf kd, x, a)]).count (twoOf kd, x, a) ≤ 1 := by rw [← a3]; exact ((goods_pre (p1 _)).sublist.count_le _).trans (cnt1 _ rfl)
  have small2 : (l' ++ [(twoOf kd, x, a)]).count (twoOf kd, x, a) ≤ 1 := by rw [← b3]; exact ((goods_pre (p2 _)).sublist.count_le _).trans (cnt1 _ rfl)
  -- the pair's lists are in order
  have order : ∀ m, W.tickets u m iu <+: W.tickets u' m iu' ∨ W.tickets u' m iu' <+: W.tickets u m iu := fun m => List.prefix_or_prefix_of_prefix (p1 m) (p2 m)
  have eq1 : (goods (blksOf k C (loopOf kd)) (W.tickets u (loopOf kd) iu)).length = (goods (blksOf k C (loopOf kd)) (W.tickets u' (loopOf kd) iu')).length := by
    rcases order (loopOf kd) with h1 | h1
    · have := goods_pre (B := blksOf k C (loopOf kd)) h1
      rw [a3, b3] at this ⊢; rw [last_once this small2]
    · have := goods_pre (B := blksOf k C (loopOf kd)) h1
      rw [a3, b3] at this ⊢; rw [last_once this small1]
  obtain ⟨o1, o2, o3, o4⟩ := others_ S a1.1 a1.2.1 a2
  obtain ⟨r1, r2, r3, r4⟩ := others_ S b1.1 b1.2.1 b2
  rw [← hh] at r1 r3
  have closed : ∀ {B m : Nat} {two : Bool}, Closed B (home u) two (W.tickets u m iu) → Closed B (home u) two (W.tickets u' m iu') → W.tickets u m iu = W.tickets u' m iu' := fun {B m two} c1 c2 => by
    rcases order m with h1 | h1
    · exact c1.eq c2 h1
    · exact (c2.eq c1 h1).symm
  have t1 := a2.turn; have t2 := b2.turn
  have n1 := a1.2.2.2.2.2.1; have n2 := b1.2.2.2.2.2.1
  have hl' : loopOf kd = 0 ∨ loopOf kd = 1 ∨ loopOf kd = 2 := by omega
  rcases hl' with hl' | hl' | hl' <;> rw [hl'] at o1 o2 o3 o4 r1 r2 r3 r4 eq1
  · rw [o2 rfl, o4 (by decide)] at t1; rw [r2 rfl, r4 (by decide)] at t2
    have eq1 : (goods (sharedBlks k) (W.tickets u 0 iu)).length = (goods (sharedBlks k) (W.tickets u' 0 iu')).length := eq1
    omega
  · rw [closed (o1 (by decide)) (r1 (by decide)), o4 (by decide)] at t1; rw [r4 (by decide)] at t2
    have eq1 : (goods (expertBlks k C) (W.tickets u 1 iu)).length = (goods (expertBlks k C) (W.tickets u' 1 iu')).length := eq1
    omega
  · rw [closed (o1 (by decide)) (r1 (by decide)), closed (o3 rfl) (r3 rfl)] at t1
    have eq1 : (goods (sharedBlks k) (W.tickets u 2 iu)).length = (goods (sharedBlks k) (W.tickets u' 2 iu')).length := eq1
    omega
end World
end Lachesis.MegaMoeEightGpus
