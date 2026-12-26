import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Turns

/-!
# The task ring: who waits and who arrives

In each round `n` of its loop over tasks a warp's lane waits for slot `n % 2` to fill for the `n / 2`-th time, and frees it once; the scheduler's lanes 0 and 1 wait until the slot is free and fill the slot of the pair's block 0 and 1. All of this whatever a thread reads. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem mb_own (h : Setup k C) (t : Thread k) {o : Nat} (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k t).mbar (.sp .shared) (sa (rk t) o) = some (mb k t.1 o) := by
  have := h.bytesOwn t (al := 8) (n := 8) ho (by decide) h8 (by decide)
  rw [adr_def] at this; exact this
theorem mb_both (h : Setup k C) (t : Thread k) {c o : Nat} (hc : ld c = ld t.1) (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k t).mbar .cluster (sa (c % 2) o) = some (mb k c o) := by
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
abbrev rnd (W : World k C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) (lp t).K i

/-- **A lane's wait for its next task.** -/
theorem cons_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = (lp t).K) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ u0 u1, rc = ⟨[[.acc ⟨mb k t.1 (229728 + 8 * (rnd W t i % 2)), .read (.strong .relaxed .cta) (.test (.parity (rnd W t i / 2 % 2 == 1))) u0⟩], [.acc ⟨mb k t.1 (229728 + 8 * (rnd W t i % 2)), .read (.strong .acquire .cta) (.wait (.parity (rnd W t i / 2 % 2 == 1))) u1⟩]], []⟩ := by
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
theorem cons_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = (lp t).A) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ n u, rnd W t i = n + 1 ∧ cnt (W.st t) (lp t).A i = n ∧ rc = ⟨[[.acc ⟨mb k (ld t.1) (229744 + 8 * (n % 2)), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) u⟩]], []⟩ := by
  have o := lp1 t
  have p := lp2 t
  obtain ⟨x, a, tx, hl, hq⟩ := p.lA
  have hK := p.low.2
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

end World

/-! ## The scheduler -/

/-- The lines at which the scheduler's lanes 0 and 1 fill a slot: an arrival, then the task's first and second half. The last of each are for the end mark. -/
def fillsA : List Nat := [1192, 2696, 3102, 3196, 3223]
def fillsS : List Nat := [1199, 2703, 3107, 3203, 3229, 1203, 2707, 3109, 3207, 3231]
def fillA (p : Nat) : Bool := fillsA.any (Nat.beq p)
def fillS (p : Nat) : Bool := fillsS.any (Nat.beq p)
/-- Which half. -/
def half (p : Nat) : Nat := bif [1203, 2707, 3109, 3207, 3231].any (Nat.beq p) then 1 else 0
theorem half_le (p : Nat) : half p ≤ 1 := by unfold half; cases [1203, 2707, 3109, 3207, 3231].any (Nat.beq p) <;> decide
theorem fillA_mem {p : Nat} : fillA p = true ↔ p ∈ fillsA := by simp [fillA]
theorem fillS_mem {p : Nat} : fillS p = true ↔ p ∈ fillsS := by simp [fillS]

/-- The slot's number at a line of the scheduler, and the phase's. -/
def sv (p : Nat) : Nat := ((schedPair p).getD (0, 0)).1
def pv (p : Nat) : Nat := ((schedPair p).getD (0, 0)).2

/-- Each wait of a turn is for the turn's slot to be free, the last one for the slot after the end mark's. -/
theorem waits_ok : (schedWaits.all fun p => Nat.blt 0 (sv p) && Nat.ble 24 p && Nat.blt p 6503 && match line p with
    | (none, .waitLoop .relaxed .cluster x a .parity q [] p0 false _) => Nat.beq x p0 && isAt p a [sv p] (fun _ r _ σ => World.sa r (229744 + 8 * σ (sv p))) && isAt p q [pv p] (fun _ _ _ σ => (σ (pv p) + 1) % 2)
    | _ => false) = true := by decide +kernel
theorem last_ok : isAt 3243 (.disp 2554 32 0) [sv 3243] (fun _ r _ σ => World.sa r (229744 + 8 * ((σ (sv 3243) + 1) % 2))) = true ∧ isAt 3243 (.reg 2549) [sv 3243, pv 3243] (fun _ _ _ σ => (σ (pv 3243) + σ (sv 3243) + 1) % 2) = true ∧ 0 < sv 3243 := by decide +kernel
theorem arrs_ok : (fillsA.all fun p => Nat.blt 0 (sv p) && Nat.ble 24 p && Nat.blt p 6503 && match line p with
    | (none, .arrive (.strong (.relaxed, .relaxed) .cluster) .cluster _ a (.imm 1) tx) => isAt p a [sv p] (fun _ _ l σ => World.sa l (229728 + 8 * σ (sv p))) && isAt p tx [] (fun _ _ _ _ => 32)
    | _ => false) = true := by decide +kernel
theorem sigs_ok : (fillsS.all fun p => Nat.blt 0 (sv p) && Nat.ble 24 p && Nat.blt p 6503 && match line p with
    | (none, .stAsync 4 a xs m) => Nat.beq xs.length 4 && isAt p a [sv p] (fun _ _ l σ => World.sa l (229376 + 16 * half p + 32 * σ (sv p))) && isAt p m [sv p] (fun _ _ l σ => World.sa l (229728 + 8 * σ (sv p)))
    | _ => false) = true := by decide +kernel
theorem fills_low : ((fillsA ++ fillsS).all fun p => tryAt p (.var 2) (fun _ _ _ _ v => Nat.blt v 2)) = true := by decide +kernel

theorem sv_pair {p : Nat} (h : 0 < sv p) : schedPair p = some (sv p, pv p) := by
  unfold sv pv at *; cases h1 : schedPair p with
  | none => rw [h1] at h; cases h
  | some x => rfl

namespace World
/-- Only lanes 0 and 1 fill slots: the others branched away. -/
theorem low_lane {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : fillA (W.pc t i) = true ∨ fillS (W.pc t i) = true) : ln t < 2 := by
  have hm : W.pc t i ∈ fillsA ++ fillsS := List.mem_append.2 (h.imp fillA_mem.1 fillS_mem.1)
  have h24 := (by decide : ∀ p ∈ fillsA ++ fillsS, 24 ≤ p ∧ p < 6503) _ hm
  obtain ⟨σ, h1, -⟩ := tried hi hp h24 (List.all_eq_true.1 fills_low _ hm)
  have := (fit hi.le hp h24).1.base 2 rfl
  rw [Nat.blt_eq] at h1
  simp only [Term.eval, this] at h1
  exact h1

/-- **What a wait of the scheduler waits for**: that the slot of turn `n` is free. At a loop's beginning it is the turn to come; at the end, the one after the end mark's. -/
def Awaits (W : World k C) (t : Thread k) (i n : Nat) : Prop := W.pc t i ∈ schedWaits ∧ W.tn t i = n ∨ W.pc t i = 3243 ∧ W.tn t i + 1 = n

/-- The operands of such a wait. -/
theorem sc_ready {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hn : W.Awaits t i n) (hp : W.Past t i) :
    ∃ x a q hint v vq, line (W.pc t i) = (none, .waitLoop .relaxed .cluster x a .parity q [] x false hint) ∧ (W.st t i).val (env k t) a = some v ∧ (env k t).mbar (.sp .shared) v = some (mb k t.1 (229744 + 8 * (n % 2))) ∧ (W.st t i).val (env k t) q = some vq ∧ Phase.parity.odd vq = (n / 2 % 2 == 0) := by
  have par : ∀ x, x = (n / 2 + 1) % 2 → Phase.parity.odd x = (n / 2 % 2 == 0) := fun x h => by
    have : n / 2 % 2 = 0 ∨ n / 2 % 2 = 1 := by omega
    subst h
    rcases this with h | h <;> simp only [Phase.odd, h, show (n / 2 + 1) % 2 % 2 = (n / 2 % 2 + 1) % 2 by omega] <;> rfl
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h := List.all_eq_true.1 waits_ok _ h1
    simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h⟩ := h
    split at h
    · rename_i x a q p0 hint hl
      simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h6⟩, h7⟩ := h
      obtain ⟨s1, s2⟩ := sched_pair hi.le rfl h5 (sv_pair h3) (by omega)
      have e1 := val hi hp rfl ⟨h4, h5⟩ _ _ h6 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
      have e2 := val hi hp rfl ⟨h4, h5⟩ _ _ h7 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
      rw [s1, h2] at e1; rw [s2, h2] at e2
      exact ⟨_, _, _, _, _, _, hl, e1, mb_own W.set t (by unfold smBytes; omega) (by omega), e2, par _ (by omega)⟩
    · cases h
  · obtain ⟨h6, h7, h3⟩ := last_ok
    obtain ⟨s1, s2⟩ := sched_pair hi.le h1 (by decide) (sv_pair h3) (by omega)
    have e1 := val hi hp h1 (by decide) _ _ h6 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hi hp h1 (by decide) _ _ h7 (fun h => by rw [h _ (.head _), h _ (.tail _ (.head _))])
    rw [s1, show (W.tn t i % 2 + 1) % 2 = n % 2 by omega] at e1; rw [s1, s2] at e2
    exact ⟨_, _, _, _, _, _, by rw [h1]; rfl, e1, mb_own W.set t (by unfold smBytes; omega) (by omega), e2, par _ (by omega)⟩

/-- **The scheduler waits until a slot is free.** -/
theorem sc_wait {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hn : W.Awaits t i n) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ u0 u1, rc = ⟨[[.acc ⟨mb k t.1 (229744 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.test (.parity (n / 2 % 2 == 0))) u0⟩], [.acc ⟨mb k t.1 (229744 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) u1⟩]], []⟩ := by
  obtain ⟨x, a, q, hint, v, vq, hl, e1, e2, e3, e4⟩ := sc_ready hi hn hp
  obtain ⟨v', l, vq', u0, u1, h1, h2, h3, h4⟩ := (W.nx hr).rec_wait hl hv
  rw [e1] at h1; cases h1
  rw [e2] at h2; cases h2
  rw [e3] at h3; cases h3
  exact ⟨u0, u1, by rw [h4, e4]⟩

/-- **A lane of the scheduler arrives at the slot that it fills**, of the block of its own number in the pair. -/
theorem sc_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : fillA (W.pc t i) = true) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ u, rc = ⟨[[.acc ⟨mb k (ld t.1 + ln t) (229728 + 8 * (W.tn t i % 2)), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 32) (some .ret) u⟩]], []⟩ := by
  have N := W.nx hr
  have hll := low_lane hi hp (.inl hpc)
  have hc1 : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
  have hw : ld (ld t.1 + ln t) = ld t.1 := by unfold ld; omega
  have hm : (ld t.1 + ln t) % 2 = ln t := by unfold ld; omega
  have h := List.all_eq_true.1 arrs_ok _ (fillA_mem.1 hpc)
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h⟩ := h
  split at h
  · rename_i x a tx hl
    rw [Bool.and_eq_true] at h
    obtain ⟨v, l, vn, c, vt, u, g1, g2, g3, g4, g5, g6⟩ := N.rec_arrive hl hv
    obtain ⟨s1, -⟩ := sched_pair hi.le rfl h5 (sv_pair h3) (by omega)
    have e1 := val hi hp rfl ⟨h4, h5⟩ _ _ h.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hi hp rfl ⟨h4, h5⟩ _ _ h.2 (fun h => rfl)
    rw [g1] at e1; rw [g5] at e2
    cases e1; cases e2; cases g3; cases g4
    have := mb_both W.set t (c := ld t.1 + ln t) hw (o := 229728 + 8 * (W.tn t i % 2)) (by unfold smBytes; omega) (by omega)
    rw [hm] at this
    rw [s1, this] at g2; cases g2
    exact ⟨u, g6⟩
  · cases h

/-- **It writes a half of the task into the slot**, and signals its 16 bytes. -/
theorem sc_sig {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : fillS (W.pc t i) = true) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ ls ys u, ls = (List.range 4).map (fun x => (List.range 4).map fun j => sm k (ld t.1 + ln t) (229376 + 16 * half (W.pc t i) + 32 * (W.tn t i % 2) + (x * 4 + j))) ∧
      (∃ a xs mb', line (W.pc t i) = (none, .stAsync 4 a xs mb') ∧ xs.length = 4 ∧ xs.mapM ((W.st t i).val (env k t)) = some ys) ∧
      rc = ⟨[[.issue .elem]], [(ls.zip ys).map (fun (l, y) => ⟨l, .write .weak (y % 2 ^ 32)⟩) ++ [Access.signal (mb k (ld t.1 + ln t) (229728 + 8 * (W.tn t i % 2))) (.mb 0 (-16)) u]]⟩ := by
  have N := W.nx hr
  have hll := low_lane hi hp (.inr hpc)
  have hw : ld (ld t.1 + ln t) = ld t.1 := by unfold ld; omega
  have hm : (ld t.1 + ln t) % 2 = ln t := by unfold ld; omega
  have h := List.all_eq_true.1 sigs_ok _ (fillS_mem.1 hpc)
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h03, h04⟩, h05⟩, h⟩ := h
  split at h
  swap; · cases h
  rename_i a xs mb' hl
  simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hs1⟩, hs2⟩ := h
  obtain ⟨v, q, ls, ys, lm, u, h1, h2, h3, h4, h5, h6⟩ := N.rec_async hl hv
  obtain ⟨s1, -⟩ := sched_pair hi.le rfl h05 (sv_pair h03) (by omega)
  have e1 := val hi hp rfl ⟨h04, h05⟩ _ _ hs1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  have e2 := val hi hp rfl ⟨h04, h05⟩ _ _ hs2 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  rw [h1] at e1; rw [h2] at e2
  cases e1; cases e2
  have hh := half_le (W.pc t i)
  have := mb_both W.set t (c := ld t.1 + ln t) hw (o := 229728 + 8 * (W.tn t i % 2)) (by unfold smBytes; omega) (by omega)
  rw [hm] at this
  rw [s1, this] at h5; cases h5
  refine ⟨ls, ys, u, ?_, ⟨a, xs, mb', hl, hx, h4⟩, by rw [h6, hx]; rfl⟩
  rw [hx, s1] at h3
  have hn2 : W.tn t i % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize W.tn t i % 2 = n at h3 hn2 ⊢
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
  obtain ⟨_, -, h3⟩ := h3
  have h7 : ∀ x ∈ List.range 4, ((List.range 4).mapM fun j => (env k t).locate .cluster 1 (sa (ln t) (229376 + 16 * half (W.pc t i) + 32 * n) + x * 4 + j)) = some ((List.range 4).map fun j => sm k (ld t.1 + ln t) (229376 + 16 * half (W.pc t i) + 32 * n + (x * 4 + j))) := fun x hx => mapM_all fun j hj => by
    rw [List.mem_range] at hx hj
    have := W.set.both t (c := ld t.1 + ln t) (al := 1) (o := 229376 + 16 * half (W.pc t i) + 32 * n + (x * 4 + j)) hw (by unfold smBytes; omega) (Nat.mod_one _) (Nat.mod_one _)
    have e : sa (ln t) (229376 + 16 * half (W.pc t i) + 32 * n) + x * 4 + j = adr (ld t.1 + ln t) (229376 + 16 * half (W.pc t i) + 32 * n + (x * 4 + j)) := by
      rw [adr_def, hm]; simp only [sa]; omega
    rw [e]; exact this
  rw [mapM_all h7] at h3
  exact (Option.some.inj h3).symm
end World
end Lachesis.MegaMoeEightGpus
