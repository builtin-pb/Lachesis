import Kernels.MegaMoe.Hits

/-!
# The task ring: who waits and who arrives

In each round `n` of its loop over tasks a warp's lane waits for slot `n % 2` to fill for the `n / 2`-th time, and frees it once; the scheduler's lanes 0 and 1 wait until the slot is free and fill the slot of the pair's block 0 and 1. All of this whatever a thread reads. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem mb_own (h : Setup k d C) (t : Thread k) {o : Nat} (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k d t).mbar (.sp .shared) (sa (rk t) o) = some (mb t.1 o) := by
  have := h.bytesOwn t (al := 8) (n := 8) ho (by decide) h8 (by decide)
  rw [adr_def] at this; exact this
theorem mb_both (h : Setup k d C) (t : Thread k) {c o : Nat} (hc : ld c = ld t.1) (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k d t).mbar .cluster (sa (c % 2) o) = some (mb c o) := by
  have := h.bytesBoth t hc (al := 8) (n := 8) ho (by decide) h8 (by decide)
  rw [adr_def] at this; exact this

namespace World

/-- A warp with a loop over tasks. -/
def Con (t : Thread k) : Prop := 4 ≤ wp t ∧ wp t ≠ 7
abbrev lp (t : Thread k) : Lp := lpOf (wp t) (rk t)

theorem lp_ok (t : Thread k) (P : Lp → Prop) (h : P laL ∧ P lbL ∧ P mmL ∧ P reL ∧ P epL) : P (lp t) := by
  unfold lp lpOf
  simp only [Bool.cond_eq_ite]
  split_ifs
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
theorem lp1 (t : Thread k) : (lp t).Ok := lp_ok t _ ⟨la_ok, lb_ok, mm_ok, re_ok, ep_ok⟩
theorem lp2 (t : Thread k) : Lp2 (lp t) := lp_ok t _ ⟨la2, lb2, mm2, re2, ep2⟩

/-- The rounds a thread's loop has begun when it waits, and ended when it arrives. -/
abbrev rnd (W : World k d C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) (lp t).K i

/-- **A lane's wait for its next task.** -/
theorem cons_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = (lp t).K) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ u0 u1, rc = ⟨[[.acc ⟨mb t.1 (205904 + 8 * (rnd W t i % 2)), .read (.strong .relaxed .cta) (.test (.parity (rnd W t i / 2 % 2 == 1))) u0⟩], [.acc ⟨mb t.1 (205904 + 8 * (rnd W t i % 2)), .read (.strong .acquire .cta) (.wait (.parity (rnd W t i / 2 % 2 == 1))) u1⟩]], []⟩ := by
  have o := lp1 t
  have p := lp2 t
  obtain ⟨x, a, q, p0, hint, hl, hq⟩ := p.lK
  obtain ⟨hK, -⟩ := p.low
  have N := W.nx hr
  have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
  obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := N.rec_wait hl' hv
  obtain ⟨s1, s2, -⟩ := o.slot (p := (lp t).K) ⟨p.pK.1, p.pK.2.1, p.pK.2.2.1⟩ (by rw [p.pK.2.2.2, ite_eq_right (lt_irrefl _)]) hi hpc
  rw [ite_eq_right (lt_irrefl _), Nat.sub_zero] at s1 s2
  have hs := p.site
  unfold lpOk at hs
  rw [Bool.and_eq_true, hl] at hs
  have e1 := val hi hp hpc hK _ _ hs.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  have e2 := val hi hp hpc hK _ _ hq (fun h => h _ (List.mem_singleton.2 rfl))
  rw [h1] at e1; rw [h3] at e2
  cases e1; cases e2
  rw [s1, mb_own W.set t (by unfold smBytes; omega) (by omega)] at h2
  cases h2
  rw [h4, s2]
  refine ⟨u0, u1, ?_⟩
  have : Phase.parity.odd (rnd W t i / 2 % 2) = (rnd W t i / 2 % 2 == 1) := by simp [Phase.odd]
  rw [this]

/-- **A lane frees its slot**, in the round of its last wait. -/
theorem cons_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = (lp t).A) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ n u, rnd W t i = n + 1 ∧ cnt (W.st t) (lp t).A i = n ∧ rc = ⟨[[.acc ⟨mb (ld t.1) (205920 + 8 * (n % 2)), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) u⟩]], []⟩ := by
  have o := lp1 t
  have p := lp2 t
  obtain ⟨x, a, tx, hl, hq⟩ := p.lA
  obtain ⟨-, hK⟩ := p.low
  have N := W.nx hr
  have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
  obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := N.rec_arrive hl' hv
  obtain ⟨s1, s2, s3⟩ := o.slot (p := (lp t).A) ⟨p.pA.1, lt_trans p.pK.2.1 p.pA.2.1, p.pA.2.2.1⟩ (by rw [p.pA.2.2.2.1, ite_eq_left p.pA.2.1]) hi hpc
  rw [ite_eq_left p.pA.2.1] at s1 s2
  have s3 := s3 p.pA.2.1
  have hA := (W.way t).pot p.hA hi.le (by rw [show (W.st t i).pc = (lp t).A from hpc]; exact p.pA.2.2.1) (by rw [show (W.st t i).pc = (lp t).A from hpc]; exact p.pA.2.2.2.2)
  have hB := (W.way t).pot o.hK hi.le (by rw [show (W.st t i).pc = (lp t).A from hpc]; exact p.pA.2.2.1) (by rw [show (W.st t i).pc = (lp t).A from hpc]; exact p.pA.2.2.2.1)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hA hB
  have hs := p.site
  unfold lpOk at hs
  rw [Bool.and_eq_true, hl] at hs
  have e1 := val hi hp hpc hK _ _ hs.2 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  have e2 := val hi hp hpc hK _ _ hq (fun h => rfl)
  rw [h1] at e1; rw [h5] at e2
  cases e1; cases e2; cases h3
  obtain ⟨n, hn⟩ : ∃ n, rnd W t i = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos s3).symm⟩
  have hn' : cnt (W.st t) (lp t).K i = n + 1 := hn
  rw [hn', Nat.add_sub_cancel] at s1
  rw [s1, show (0 : Nat) = ld t.1 % 2 by unfold ld; omega, mb_both W.set t (by unfold ld; omega) (by unfold smBytes; omega) (by omega)] at h2
  cases h2
  have hc : c.1 = 1 := by have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl; rw [this] at h4; cases h4; rfl
  refine ⟨n, u, hn, by omega, ?_⟩
  rw [h6, hc]; rfl

/-! ## The scheduler -/

/-- The lines at which the scheduler's lanes 0 and 1 fill a slot: an arrival, then the task's first and second half. -/
def fillA (p : Nat) : Bool := Nat.beq p 2684 || Nat.beq p 2705
def fillS (p : Nat) : Bool := Nat.beq p 2689 || Nat.beq p 2691 || Nat.beq p 2711 || Nat.beq p 2713
/-- Which half. -/
def half (p : Nat) : Nat := bif Nat.beq p 2691 || Nat.beq p 2713 then 1 else 0

theorem sites_w : isAt 1270 (.disp 955 32 0) [119713] (fun _ r _ σ => sa r (205920 + 8 * σ 119713)) = true ∧ isAt 1270 (.reg 951) [119715] (fun _ _ _ σ => (σ 119715 + 1) % 2) = true ∧
    isAt 2725 (.disp 2098 32 0) [119713] (fun _ r _ σ => sa r (205920 + 8 * ((σ 119713 + 1) % 2))) = true ∧ isAt 2725 (.reg 2093) [119713, 119715] (fun _ _ _ σ => (σ 119715 + σ 119713 + 1) % 2) = true := by decide +kernel
theorem sites_a : isAt 2684 (.disp 2069 32 0) [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true ∧ isAt 2684 (.reg 2068) [] (fun _ _ _ _ => 32) = true ∧
    isAt 2705 (.disp 2082 32 0) [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true ∧ isAt 2705 (.reg 2081) [] (fun _ _ _ _ => 32) = true := by decide +kernel
theorem sites_s : isAt 2689 (.disp 2074 32 0) [119713] (fun _ _ l σ => sa l (205568 + 32 * σ 119713)) = true ∧ isAt 2689 (.disp 2071 32 0) [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true ∧
    isAt 2691 (.disp 2075 32 0) [119713] (fun _ _ l σ => sa l (205584 + 32 * σ 119713)) = true ∧ isAt 2691 (.disp 2071 32 0) [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true ∧
    isAt 2711 (.disp 2087 32 0) [119713] (fun _ _ l σ => sa l (205568 + 32 * σ 119713)) = true ∧ isAt 2711 (.disp 2084 32 0) [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true ∧
    isAt 2713 (.disp 2089 32 0) [119713] (fun _ _ l σ => sa l (205584 + 32 * σ 119713)) = true ∧ isAt 2713 (.disp 2084 32 0) [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true := by decide +kernel

/-- Only lanes 0 and 1 fill slots: the others branched away. -/
theorem low_lane {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : fillA (W.pc t i) = true ∨ fillS (W.pc t i) = true) : ln t < 2 := by
  have key : ∀ p ∈ [2684, 2705, 2689, 2691, 2711, 2713], tryAt p (.var 2) (fun _ _ _ _ v => Nat.blt v 2) = true := by decide +kernel
  have hm : W.pc t i ∈ [2684, 2705, 2689, 2691, 2711, 2713] := by
    simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with (h | h) | ((h | h) | h) | h <;> rw [h] <;> decide
  have h24 : 24 ≤ W.pc t i := by
    have : ∀ p ∈ [2684, 2705, 2689, 2691, 2711, 2713], 24 ≤ p := by decide
    exact this _ hm
  obtain ⟨σ, h1, -⟩ := tried hi hp h24 (key _ hm)
  have := (fit hi.le hp h24).1.base 2 rfl
  rw [Nat.blt_eq] at h1
  simp only [Term.eval, this] at h1
  exact h1

/-- The scheduler's round: it has begun `n + 1` of them. -/
theorem sc_round {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hl : (p = 1270 ∧ True) ∨ (within scL.D p && decide (tab scL.lK p = some 0) && Nat.blt p len) = true) :
    ∃ n, cnt (W.st t) 1270 i = n + (if p = 1270 then 0 else 1) ∧ W.ρ t i 119713 = n % 2 ∧ W.ρ t i 119715 = n / 2 % 2 := by
  rcases hl with ⟨rfl, -⟩ | hl
  · obtain ⟨n, -, h2, h3, h4⟩ := sc_ok.round (p := 1270) (x := -1) (by decide +kernel) (by decide +kernel) (by decide) hi.le hpc
    have h2 : (cnt (W.st t) 1270 i : Int) = n + 1 + -1 := h2
    exact ⟨n, by simp only [ite_true]; omega, h3, h4⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hl
    obtain ⟨n, -, h2, h3, h4⟩ := sc_ok.round hl.1.1 hl.1.2 hl.2 hi.le hpc
    have h2 : (cnt (W.st t) 1270 i : Int) = n + 1 + 0 := h2
    have hne : p ≠ 1270 := by rintro rfl; exact absurd hl.1.2 (by decide +kernel)
    exact ⟨n, by simp only [hne, ite_false]; omega, h3, h4⟩

/-- **The scheduler waits until a slot is free**: at its `n`-th round, and at the end for the slot after its last. -/
theorem sc_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = 1270 ∨ W.pc t i = 2725) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ n u0 u1, cnt (W.st t) 1270 i = n ∧ rc = ⟨[[.acc ⟨mb t.1 (205920 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.test (.parity (n / 2 % 2 == 0))) u0⟩], [.acc ⟨mb t.1 (205920 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) u1⟩]], []⟩ := by
  have N := W.nx hr
  have par : ∀ n x, x = (n / 2 + 1) % 2 → Phase.parity.odd x = (n / 2 % 2 == 0) := fun n x h => by
    have : n / 2 % 2 = 0 ∨ n / 2 % 2 = 1 := by omega
    subst h
    rcases this with h | h <;> simp only [Phase.odd, h, show (n / 2 + 1) % 2 % 2 = (n / 2 % 2 + 1) % 2 by omega] <;> rfl
  rcases hpc with hpc | hpc
  · have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 1270 = (none, .waitLoop .relaxed .cluster 957 (.disp 955 32 0) .parity (.reg 951) [] 957 false (some (.reg 956))) by rfl)
    obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := N.rec_wait hl' hv
    obtain ⟨n, hn, s1, s2⟩ := sc_round hi hpc (.inl ⟨rfl, trivial⟩)
    have e1 := val hi hp hpc (by decide) _ _ sites_w.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hi hp hpc (by decide) _ _ sites_w.2.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    rw [h1] at e1; rw [h3] at e2
    cases e1; cases e2
    rw [s1, mb_own W.set t (by unfold smBytes; omega) (by omega)] at h2
    cases h2
    refine ⟨n, u0, u1, by simpa using hn, ?_⟩
    rw [h4, s2, par n _ (by omega)]
  · have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 2725 = (none, .waitLoop .relaxed .cluster 2100 (.disp 2098 32 0) .parity (.reg 2093) [] 2100 false (some (.reg 2099))) by rfl)
    obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := N.rec_wait hl' hv
    obtain ⟨n, hn, s1, s2⟩ := sc_round hi hpc (.inr (by decide +kernel))
    have e1 := val hi hp hpc (by decide) _ _ sites_w.2.2.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hi hp hpc (by decide) _ _ sites_w.2.2.2 (fun h => by rw [h 119713 (by decide), h 119715 (by decide)])
    rw [h1] at e1; rw [h3] at e2
    cases e1; cases e2
    rw [s1, show (n % 2 + 1) % 2 = (n + 1) % 2 by omega, mb_own W.set t (by unfold smBytes; omega) (by omega)] at h2
    cases h2
    refine ⟨n + 1, u0, u1, by simpa using hn, ?_⟩
    rw [h4, s1, s2, par (n + 1) _ (by omega)]

/-- **A lane of the scheduler arrives at the slot that it fills**, of the block of its own number in the pair. -/
theorem sc_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : fillA (W.pc t i) = true) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ n u, cnt (W.st t) 1270 i = n + 1 ∧ rc = ⟨[[.acc ⟨mb (ld t.1 + ln t) (205904 + 8 * (n % 2)), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 32) (some .ret) u⟩]], []⟩ := by
  have N := W.nx hr
  have hll := low_lane hi hp (.inl hpc)
  have hc1 : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
  have hw : ld (ld t.1 + ln t) = ld t.1 := by unfold ld; omega
  have hm : (ld t.1 + ln t) % 2 = ln t := by unfold ld; omega
  simp only [fillA, Bool.or_eq_true, Nat.beq_eq] at hpc
  rcases hpc with hpc | hpc
  · have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 2684 = (none, .arrive (.strong (.relaxed, .relaxed) .cluster) .cluster 2070 (.disp 2069 32 0) (.imm 1) (.reg 2068)) by rfl)
    obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := N.rec_arrive hl' hv
    obtain ⟨n, hn, s1, s2⟩ := sc_round hi hpc (.inr (by decide +kernel))
    have e1 := val hi hp hpc (by decide) _ _ sites_a.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hi hp hpc (by decide) _ _ sites_a.2.1 (fun h => rfl)
    rw [h1] at e1; rw [h5] at e2
    cases e1; cases e2; cases h3; cases h4
    have := mb_both W.set t (c := ld t.1 + ln t) hw (o := 205904 + 8 * (n % 2)) (by unfold smBytes; omega) (by omega)
    rw [hm] at this
    rw [s1, this] at h2; cases h2
    exact ⟨n, u, by simpa using hn, h6⟩
  · have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 2705 = (none, .arrive (.strong (.relaxed, .relaxed) .cluster) .cluster 2083 (.disp 2082 32 0) (.imm 1) (.reg 2081)) by rfl)
    obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := N.rec_arrive hl' hv
    obtain ⟨n, hn, s1, s2⟩ := sc_round hi hpc (.inr (by decide +kernel))
    have e1 := val hi hp hpc (by decide) _ _ sites_a.2.2.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hi hp hpc (by decide) _ _ sites_a.2.2.2 (fun h => rfl)
    rw [h1] at e1; rw [h5] at e2
    cases e1; cases e2; cases h3; cases h4
    have := mb_both W.set t (c := ld t.1 + ln t) hw (o := 205904 + 8 * (n % 2)) (by unfold smBytes; omega) (by omega)
    rw [hm] at this
    rw [s1, this] at h2; cases h2
    exact ⟨n, u, by simpa using hn, h6⟩

theorem fill_line {p : Nat} (h : fillS p = true) : ∃ a xs mb', line p = (none, .stAsync 4 a xs mb') ∧ xs.length = 4 ∧ isAt p a [119713] (fun _ _ l σ => sa l (205568 + 16 * half p + 32 * σ 119713)) = true ∧ isAt p mb' [119713] (fun _ _ l σ => sa l (205904 + 8 * σ 119713)) = true ∧
    (within scL.D p && decide (tab scL.lK p = some 0) && Nat.blt p len) = true ∧ 24 ≤ p := by
  simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sites_s
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact ⟨_, _, _, rfl, rfl, h1, h2, by decide +kernel, by decide⟩
  · exact ⟨_, _, _, rfl, rfl, h3, h4, by decide +kernel, by decide⟩
  · exact ⟨_, _, _, rfl, rfl, h5, h6, by decide +kernel, by decide⟩
  · exact ⟨_, _, _, rfl, rfl, h7, h8, by decide +kernel, by decide⟩

/-- **It writes a half of the task into the slot**, and signals its 16 bytes. -/
theorem sc_sig {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : fillS (W.pc t i) = true) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ n ls ys u, cnt (W.st t) 1270 i = n + 1 ∧ ls = (List.range 4).map (fun x => (List.range 4).map fun j => sm (ld t.1 + ln t) (205568 + 16 * half (W.pc t i) + 32 * (n % 2) + (x * 4 + j))) ∧
      (∃ a xs mb', line (W.pc t i) = (none, .stAsync 4 a xs mb') ∧ xs.mapM ((W.st t i).val (env k d t)) = some ys) ∧
      rc = ⟨[[.issue .elem]], [(ls.zip ys).map (fun (l, y) => ⟨l, .write .weak (y % 2 ^ 32)⟩) ++ [Access.signal (mb (ld t.1 + ln t) (205904 + 8 * (n % 2))) (.mb 0 (-16)) u]]⟩ := by
  have N := W.nx hr
  have hll := low_lane hi hp (.inr hpc)
  have hw : ld (ld t.1 + ln t) = ld t.1 := by unfold ld; omega
  have hm : (ld t.1 + ln t) % 2 = ln t := by unfold ld; omega
  obtain ⟨a, xs, mb', hl, hx, hs1, hs2, hs3, h24⟩ := fill_line hpc
  obtain ⟨v, q, ls, ys, lm, u, h1, h2, h3, h4, h5, h6⟩ := N.rec_async hl hv
  obtain ⟨n, hn, s1, s2⟩ := sc_round hi rfl (.inr hs3)
  have hne : W.pc t i ≠ 1270 := by intro h; rw [h] at hpc; cases hpc
  simp only [hne, ite_false] at hn
  have e1 := val hi hp rfl h24 _ _ hs1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  have e2 := val hi hp rfl h24 _ _ hs2 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  rw [h1] at e1; rw [h2] at e2
  cases e1; cases e2
  have hh : half (W.pc t i) ≤ 1 := by unfold half; cases Nat.beq (W.pc t i) 2691 || Nat.beq (W.pc t i) 2713 <;> decide
  have := mb_both W.set t (c := ld t.1 + ln t) hw (o := 205904 + 8 * (n % 2)) (by unfold smBytes; omega) (by omega)
  rw [hm] at this
  rw [s1, this] at h5; cases h5
  refine ⟨n, ls, ys, u, hn, ?_, ⟨a, xs, mb', hl, h4⟩, by rw [h6, hx]; rfl⟩
  rw [hx, s1] at h3
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
  obtain ⟨_, -, h3⟩ := h3
  have h7 : ∀ x ∈ List.range 4, ((List.range 4).mapM fun j => (env k d t).locate .cluster 1 (sa (ln t) (205568 + 16 * half (W.pc t i) + 32 * (n % 2)) + x * 4 + j)) = some ((List.range 4).map fun j => sm (ld t.1 + ln t) (205568 + 16 * half (W.pc t i) + 32 * (n % 2) + (x * 4 + j))) := fun x hx => mapM_all fun j hj => by
    rw [List.mem_range] at hx hj
    have := W.set.both t (c := ld t.1 + ln t) (al := 1) (o := 205568 + 16 * half (W.pc t i) + 32 * (n % 2) + (x * 4 + j)) hw (by unfold smBytes; omega) (Nat.mod_one _) (Nat.mod_one _)
    have e : sa (ln t) (205568 + 16 * half (W.pc t i) + 32 * (n % 2)) + x * 4 + j = adr (ld t.1 + ln t) (205568 + 16 * half (W.pc t i) + 32 * (n % 2) + (x * 4 + j)) := by
      rw [adr_def, hm]; simp only [sa]; omega
    rw [e]; exact this
  rw [mapM_all h7] at h3
  exact (Option.some.inj h3).symm
end World
end Lachesis.MegaMoe
