import Kernels.MegaMoeEightGpus.LackJ
import Kernels.MegaMoeEightGpus.Jobs16

/-! # A pair's scheduler that has stopped

A lane that rests has met its warp as often as any mate (`meets_most`); so what a mate has got of the tickets it has got too, and a mate has told no turn that it has not come to, but the one at whose gate it stands. And no lane stands at a gate that a mate has passed in the same turn (`gate_shut`): the counters only grow. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v w : Thread k} {i j n iv iw : Nat}

namespace World
/-- Whoever stands has done nothing behind its record. -/
theorem Stands.upto (h : W.Stands t i) {e : W.E} {i' j' : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i') j' y) : i' ≤ i := by
  rcases h with ⟨j, a, hh, -⟩ | ⟨h1, h2, h3⟩
  · rcases hh.last he with h | h <;> omega
  · by_contra hlt
    have hi' := ev_lt he
    obtain ⟨-, -, g3⟩ := (⟨rfl, rfl, by decide +kernel⟩ : True = True ∧ True = True ∧ Warp.succs 6486 (line 6486).1 (line 6486).2 = [])
    rcases (W.way t).goes h1 with h | ⟨h, -⟩
    · exact (W.way t).goes_len (i := i + 1) (by omega) h
    · rw [show (W.st t i).pc = 6486 from h3, g3] at h; cases h
/-- A lane's `n`-th meeting. -/
theorem meets_nth : ∀ {F : Nat}, F ≤ (W.runs w).length → W.Past w F → n < (W.st w F).meets → ∃ b < F, (W.st w b).meets = n ∧ (line (W.pc w b)).2.mask.isSome
  | 0, _, _, h => by
    have : (W.st w 0).meets = 0 := by rw [(W.tape w).start.1]; rfl
    omega
  | F + 1, hF, hp, h => by
    by_cases h1 : n < (W.st w F).meets
    · obtain ⟨b, h2, h3⟩ := meets_nth (by omega) (hp.mono (Nat.le_succ F)) h1; exact ⟨b, by omega, h3⟩
    · by_cases hm : (line (W.pc w F)).2.mask.isSome
      · have := meets_next (show F < _ by omega) hp hm; exact ⟨F, Nat.lt_succ_self F, by omega, hm⟩
      · have := (W.nx (List.getElem?_eq_getElem hF)).meets0 (by simpa using hm); omega
/-- **Who rests elsewhere than at a line where warps meet has met its warp as often as any mate.** -/
theorem meets_most (hv : W.Stands v iv) (hM : (line (W.pc v iv)).2.mask.isSome = false) (hm : Mate w v) (hi : iw ≤ (W.runs w).length) (hp : W.Past w iw) : (W.st w iw).meets ≤ (W.st v iv).meets := by
  by_contra hlt
  obtain ⟨b, h1, h2, h3⟩ := meets_nth (n := (W.st v iv).meets) hi hp (by omega)
  obtain ⟨i', _, e, _, h4, h5, -, h6⟩ := mate_met_as hm (by omega) (hp.mono h1) h3
  have h7 := hv.upto h4
  rcases Nat.lt_or_eq_of_le h7 with h8 | rfl
  · have h9 := meets_next (show i' < _ by have := hv.lt; omega) (hv.past.mono h8) (by rw [h5]; exact h3)
    have h10 := meets_up (show i' + 1 ≤ iv from h8) hv.lt.le hv.past
    omega
  · rw [h5] at hM; rw [hM] at h3; cases h3

/-! ## What a lane has got -/
theorem no_loop1 (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (h : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 2784, 0)] (W.pc t i) = some 0) : W.tickets t 1 i = [] ∧ cnt (W.st t) 3117 i = 0 :=
  no_loop (m := 1) (K := 3117) (by decide) rfl sc0 scD (by decide) hi hp hl h
theorem no_loop2 (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (h : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3126, 0)] (W.pc t i) = some 0) : W.tickets t 2 i = [] ∧ cnt (W.st t) 3214 i = 0 :=
  no_loop (m := 2) (K := 3214) (by decide) rfl sd0 sdD (by decide) hi hp hl h
/-- The tickets at a loop's wait are those at its head. -/
theorem from_head {H K m : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = K) (hH : headOf K = H) (hKH : H ≤ K ∧ K < len) (hq : ((List.range (K - H)).all fun x => quiet m (H + x)) = true) (E : Nat) (hE : E < H ∨ K ≤ E) :
    K - H ≤ i ∧ W.pc t (i - (K - H)) = H ∧ W.tickets t m i = W.tickets t m (i - (K - H)) ∧ cnt (W.st t) E i = cnt (W.st t) E (i - (K - H)) := by
  obtain ⟨h1, h2⟩ := (W.way t).stretch hi.le hpc hKH.2
  rw [hH] at h1 h2
  have h3 : ∀ y, i - (K - H) ≤ y → y < i → W.pc t y = K - (i - y) := fun y a b => by
    have := h2 (i - y) (by omega); rwa [show i - (i - y) = y by omega] at this
  refine ⟨h1, ?_, tickets_same (by omega) fun y a b => ?_, Look.cnt_same (by omega) fun y a b => ?_⟩
  · have := h2 (K - H) le_rfl; rw [show W.pc t (i - (K - H)) = K - (K - H) from this]; omega
  · rw [h3 y a b]; exact quiet_in hq (by omega) (by omega)
  · change W.pc t y ≠ _; rw [h3 y a b]; omega
theorem wait_heads : headOf 1137 = 1131 ∧ headOf 2791 = 2784 ∧ headOf 3132 = 3126 ∧ ((List.range 6).all fun x => quiet 0 (1131 + x)) = true ∧ ((List.range 7).all fun x => quiet 1 (2784 + x)) = true ∧ ((List.range 6).all fun x => quiet 2 (3126 + x)) = true := by decide +kernel
/-- **At a wait for a slot a lane has got as many tasks as it has ended turns**, in each loop. -/
theorem goods_wait (S : Sums W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ schedWaits ∨ 3215 ≤ W.pc t i ∧ W.pc t i < 3245) :
    (goods (sharedBlks k) (W.tickets t 0 i)).length = cnt (W.st t) 1210 i ∧ (goods (expertBlks k C) (W.tickets t 1 i)).length = cnt (W.st t) 3117 i ∧ (goods (sharedBlks k) (W.tickets t 2 i)).length = cnt (W.st t) 3214 i := by
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := wait_heads
  rcases hpc with hpc | hpc
  · simp only [schedWaits, List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with h | h | h | h
    · obtain ⟨c1, c2⟩ := no_loop1 hi.le hp (by rw [h]; decide) (by rw [h]; decide)
      obtain ⟨d1, d2⟩ := no_loop2 hi.le hp (by rw [h]; decide) (by rw [h]; decide)
      obtain ⟨e1, e2, e3, e4⟩ := from_head hi h a1 (by decide) b1 1210 (by decide)
      have e5 := (sharedA.at_ (W := W) (t := t) fitA (i - (1137 - 1131)) (by omega) (hp.mono (by omega)) e2).2
      rw [c1, c2, d1, d2, e3, e4]
      exact ⟨e5, by simp [goods], by simp [goods]⟩
    · exact (dead hi.le hp (by rw [h]; decide)).elim
    · obtain ⟨-, c2⟩ := after0 hi.le hp (by rw [h]; decide)
      obtain ⟨d1, d2⟩ := no_loop2 hi.le hp (by rw [h]; decide) (by rw [h]; decide)
      obtain ⟨e1, e2, e3, e4⟩ := from_head hi h a2 (by decide) b2 3117 (by decide)
      obtain ⟨_, -, -, -, e5⟩ := began (fitE S t) (i - (2791 - 2784)) (by omega) (hp.mono (by omega)) e2
      rw [d1, d2, e3, e4]
      exact ⟨c2, e5, by simp [goods]⟩
    · obtain ⟨-, c2⟩ := after0 hi.le hp (by rw [h]; decide)
      obtain ⟨-, d2⟩ := after1 S hi.le hp (by rw [h]; decide)
      obtain ⟨e1, e2, e3, e4⟩ := from_head hi h a3 (by decide) b3 3214 (by decide)
      have e5 := (sharedD.at_ (W := W) (t := t) fitD (i - (3132 - 3126)) (by omega) (hp.mono (by omega)) e2).2
      rw [e3, e4]
      exact ⟨c2, d2, e5⟩
  · exact ⟨(after0 hi.le hp (by omega)).2, (after1 S hi.le hp (by omega)).2, (after2 hi.le hp hpc).2⟩
theorem won_wait (S : Sums W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ schedWaits ∨ 3215 ≤ W.pc t i ∧ W.pc t i < 3245) : (W.won t i).length = W.tn t i := by
  obtain ⟨h1, h2, h3⟩ := goods_wait S hi hp hpc
  rw [won_len, tn_is hi.le hp, h1, h2, h3]; omega
/-- **At a gate it has got one more**, a second product of the tile for which it waits. -/
theorem won_gate (S : Sums W) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : 3005 ≤ W.pc t i ∧ W.pc t i < 3093) :
    ∃ l s, W.won t i = l ++ [(2, W.ρ t i 139938, s)] ∧ l.length = W.tn t i ∧ W.ρ t i 139938 < 559 := by
  obtain ⟨φ, x, a, l, -, -, -, -, h1, h2, h3, h4, h5, -⟩ := holding (fitE S t) (fun y hy => began (fitE S t) y (by omega)) hi hp (inn.2 hpc)
  obtain ⟨-, c2⟩ := after0 hi hp (by omega)
  obtain ⟨d1, d2⟩ := no_loop2 hi hp (by unfold tlen; omega) (by
    have : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3126, 0)] (W.pc t i) = some 0 := tab_eq (by decide) (a := 2626) (b := 3126) (by simp) (by omega) (by omega)
    exact this)
  have hE := expert_few (C := C) W.set
  refine ⟨(goods (sharedBlks k) (W.tickets t 0 i)).map (taskOf 0) ++ l.map (taskOf 1), sliceOf true x a, ?_, ?_, by rw [h5]; omega⟩
  · unfold won; rw [h1, d1, h5]; simp only [goods, List.filter_nil, List.map_nil, List.append_nil, List.map_append, List.map_cons, List.append_assoc]; rfl
  · rw [List.length_append, List.length_map, List.length_map, c2, h2, tn_is hi hp, d2]; omega
/-- **Who has told a task in a turn has got one more than the turns before**, and that task last. -/
theorem told_won (S : Sums W) {c kd : Nat} (h : W.Told8 c n 0 kd w iw) (hk : kd ≠ 0) : W.tn w iw = n ∧ ∃ l b s, W.won w iw = l ++ [(kd, b, s)] ∧ l.length = n ∧ W.pc w iw ≠ 3229 := by
  obtain ⟨-, T, h1, h2, ⟨h3, h4⟩ | ⟨kd', b, s, h3⟩⟩ := told_is S h
  · exact absurd (h2.trans (h4 0 (by decide))) hk
  · obtain rfl : kd = kd' := h2.trans h3.words.kind
    obtain ⟨l, h5, h6⟩ := h3.got
    exact ⟨h.2.2.2.2.2.1, l, b, s, h5, h6.trans h.2.2.2.2.2.1, by have := h3.at_; omega⟩

/-- The lines at which a scheduler's lane rests, behind the opening. -/
theorem sched_rest : (standLs.all fun p => !(roleAt p).testBit 14 || [119, 146, 278, 2721, 2743].any (Nat.beq p) || schedWaits.any (Nat.beq p) || Nat.beq p 3089 || Nat.beq p 3092 || Nat.beq p 3243 || Nat.beq p 3247 || Nat.beq p 6486) = true ∧ ((schedWaits ++ [3089, 3092, 3243, 6486]).all fun p => (line p).2.mask.isNone) = true := by decide +kernel
/-- **Where a scheduler's lane stands.** -/
theorem sched_where (S : W.Stuck) (h7 : wp v = 7) (h0 : rk v = 0) (hs : W.Stands v iv) :
    (W.pc v iv ∈ schedWaits ∨ W.pc v iv = 3243) ∧ W.Rests v iv ∨ (W.pc v iv = 3089 ∨ W.pc v iv = 3092) ∧ W.Rests v iv ∨ W.pc v iv = 3247 ∨ W.pc v iv = 6486 := by
  have hr := role hs.lt hs.past (stand_lt hs)
  rw [h7, h0] at hr
  have h1 := List.all_eq_true.1 sched_rest.1 _ (stands_in hs)
  rw [show (roleAt (W.pc v iv)).testBit 14 = true from hr] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at h1
  have rests : W.pc v iv ≠ 6486 → W.Rests v iv := fun h => hs.resolve_right fun h1 => h h1.2.2
  have mem : ∀ {L : List Nat}, L.any (Nat.beq (W.pc v iv)) = true → W.pc v iv ∈ L := fun h => by
    obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h
    rwa [show W.pc v iv = p from Nat.eq_of_beq_eq_true h3]
  have wlow : ∀ p ∈ schedWaits, p ≠ 6486 := by decide
  rcases h1 with (((((h | h) | h) | h) | h) | h) | h
  · exfalso
    have h2 := mem h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    refine no_fore S ?_ (rests (by omega))
    rcases h2 with h | h | h | h | h <;> simp [h]
  · have h2 := mem h
    exact .inl ⟨.inl h2, rests (wlow _ h2)⟩
  · exact .inr (.inl ⟨.inl h, rests (by omega)⟩)
  · exact .inr (.inl ⟨.inr h, rests (by omega)⟩)
  · exact .inl ⟨.inr h, rests (by omega)⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
/-- Behind the farewell's barrier a scheduler's lane goes only to the end. -/
theorem after_bar {J0 F : Nat} (hF : F ≤ (W.runs w).length) (h : W.pc w J0 = 3247) {x : Nat} (hx : J0 ≤ x) (hxF : x < F) : 3247 ≤ W.pc w x := by
  obtain ⟨g1, g2, g3⟩ : Warp.succs 3247 (line 3247).1 (line 3247).2 = [3248] ∧ (∀ q ∈ Warp.succs 3248 (line 3248).1 (line 3248).2, q = 6486) ∧ Warp.succs 6486 (line 6486).1 (line 6486).2 = [] := by decide +kernel
  have step : ∀ {y}, y + 1 < F → W.pc w (y + 1) ∈ Warp.succs (W.pc w y) (line (W.pc w y)).1 (line (W.pc w y)).2 := fun {y} hy => by
    rcases (W.way w).goes (i := y) (by omega) with h | ⟨h, -⟩
    · exact ((W.way w).goes_len (i := y + 1) (by omega) h).elim
    · exact h
  have key : ∀ d, J0 + 1 + d < F → W.pc w (J0 + 1 + d) = 3248 ∨ W.pc w (J0 + 1 + d) = 6486 := fun d => by
    induction d with
    | zero => intro hn; have := step hn; rw [h, g1] at this; exact .inl (List.mem_singleton.1 this)
    | succ d ih =>
      intro hn
      have h5 := step (y := J0 + 1 + d) (by omega)
      rcases ih (by omega) with h6 | h6
      · rw [h6] at h5; exact .inr (g2 _ h5)
      · rw [h6, g3] at h5; cases h5
  rcases Nat.lt_or_eq_of_le hx with h1 | rfl
  · have := key (x - (J0 + 1)) (by omega)
    rw [show J0 + 1 + (x - (J0 + 1)) = x by omega] at this; omega
  · omega
/-- **A scheduler's lane that stands has heard whatever ticket a mate has.** -/
theorem sched_most (S : W.Stuck) (h7 : wp v = 7) (h0 : rk v = 0) (hs : W.Stands v iv) (hm : Mate w v) (hi : iw ≤ (W.runs w).length) (hp : W.Past w iw) (m : Nat) : W.tickets w m iw <+: W.tickets v m iv := by
  by_cases hle : (W.st w iw).meets ≤ (W.st v iv).meets
  · exact tickets_order hm hi hs.lt.le hp hs.past hle
  have h3247 : W.pc v iv = 3247 := by
    by_contra hne
    refine hle (meets_most hs ?_ hm hi hp)
    have hmem : W.pc v iv ∈ schedWaits ++ [3089, 3092, 3243, 6486] := by
      rcases sched_where S h7 h0 hs with ⟨h | h, -⟩ | ⟨h | h, -⟩ | h | h
      · exact List.mem_append_left _ h
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · exact absurd h hne
      · rw [h]; decide
    have := List.all_eq_true.1 sched_rest.2 _ hmem
    rw [Option.isNone_iff_eq_none] at this; rw [this]; rfl
  obtain ⟨b, h1, h2, h3⟩ := meets_nth (n := (W.st v iv).meets) hi hp (by omega)
  obtain ⟨i', _, e, _, h4, h5, -, h6⟩ := mate_met_as hm (by omega) (hp.mono h1) h3
  have h8 : i' = iv := by
    rcases Nat.lt_or_eq_of_le (hs.upto h4) with h8 | h8
    · have h9 := meets_next (show i' < _ by have := hs.lt; omega) (hs.past.mono h8) (by rw [h5]; exact h3)
      have h10 := meets_up (show i' + 1 ≤ iv from h8) hs.lt.le hs.past
      omega
    · exact h8
  rw [h8, h3247] at h5
  rw [tickets_same (show b ≤ iw from h1.le) fun x a c => quiet_else fun hq => by
    have := after_bar hi h5.symm a c
    have : ∀ p ∈ shuffles, p < 3247 := by decide
    have := this _ hq; omega]
  exact tickets_order hm (h1.le.trans hi) hs.lt.le (hp.mono h1.le) hs.past h2.le
theorem won_most (S : W.Stuck) (h7 : wp v = 7) (h0 : rk v = 0) (hs : W.Stands v iv) (hm : Mate w v) (hi : iw ≤ (W.runs w).length) (hp : W.Past w iw) : (W.won w iw).length ≤ (W.won v iv).length := by
  have p0 := (goods_pre (B := sharedBlks k) (sched_most S h7 h0 hs hm hi hp 0)).length_le
  have p1 := (goods_pre (B := expertBlks k C) (sched_most S h7 h0 hs hm hi hp 1)).length_le
  have p2 := (goods_pre (B := sharedBlks k) (sched_most S h7 h0 hs hm hi hp 2)).length_le
  rw [won_len, won_len]; omega
end World
end Lachesis.MegaMoeEightGpus
