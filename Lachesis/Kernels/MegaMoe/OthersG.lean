import Kernels.MegaMoe.OthersF
import Kernels.MegaMoe.Told11

/-! # The experts' totals are told, and barrier 0's first two phases end -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec}

/-- How often a lane that tells a total has been at lines 292, 306 and 304, by line. -/
def c292 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 293, 0), (293, 311, 1)]
def c306 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 307, 0), (307, 311, 1)]
def c304 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 305, 0), (305, 311, 1)]
theorem tells_tab : tabX 3 [(283, 307)] c292 [(292, 1)] = true ∧ tabX 3 [(283, 307), (296, 307)] c306 [(306, 1)] = true ∧ tabX 3 [(283, 307), (296, 307)] c304 [(304, 1)] = true := by decide +kernel
theorem line283 : line 283 = (some (199, true), .bra 307) ∧ look (bankAt 283) 199 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit 15)) := by decide +kernel
theorem tog0 : together 280 = true ∧ (line 280).2.mask.isSome ∧ together 310 = true ∧ (line 310).2.mask.isSome := by decide +kernel

theorem high_of {x : Nat} (h : x / 2 ^ 32 = 147) : x &&& 18446744069414584320 = 631360192512 := by
  have h2 : (x &&& 18446744069414584320) / 2 ^ 32 = x / 2 ^ 32 &&& (2 ^ 32 - 1) := by rw [Nat.and_div_two_pow]; exact congrArg (x / 2 ^ 32 &&& ·) (by norm_num)
  have h3 : (x &&& 18446744069414584320) % 2 ^ 32 = x % 2 ^ 32 &&& 0 := by rw [Nat.and_mod_two_pow]
  rw [h] at h2
  have h4 : (147 : Nat) &&& (2 ^ 32 - 1) = 147 := by decide
  rw [h4] at h2; rw [Nat.and_zero] at h3
  omega

namespace World
/-- What a poll of a word on the device waits for. -/
theorem Halts.spin (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) {sm : Strength Rd} {w x y wd n : Nat} {ad m : Src Nat} {cm : Cmp} {sg : Bool} (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w x ad [(.setp cm wd sg, y, [.reg x, m])] y true)) (hm : m = .imm n ∨ ∃ r, m = .reg r ∧ r ≠ x ∧ (W.st t i).regs r = some n)
    {v : Nat} (ha : (W.st t i).val (env k d t) ad = some v) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) (h3 : v % w = 0) (h4 : 0 < w) :
    ∃ c u, a = ⟨gl k v w, .read sm (.wait c) u⟩ ∧ ∀ z, AluOp.apply (.setp cm wd sg) [z, n] = 0 → c.eval (.num z) = some true := by
  obtain ⟨-, -, rc, hr, hv, m0, hs⟩ := h.wait hno
  have N := W.nx hr
  have hb : (env k d t).bytes (.sp .global) w w v = some (gl k v w) := W.set.glBytes t (buf_room W).1 h1 (by omega) h4 h3
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  rw [← h5] at hs
  have hbl := ‹W.Halts t i j a›.blocks
  refine ⟨c, told.own 1, ?_, fun z hz => ?_⟩
  · match j, m0, hs with
    | 0, 0, hs => simp at hs; subst hs; cases hbl
    | 0, n + 1, hs => simp at hs
    | 1, 0, hs => simp at hs; exact hs.symm
    | 1, n + 1, hs => simp at hs
    | j + 2, _, hs => simp at hs
  · have hit : iter (env k d t) (W.st t i) x [(.setp cm wd sg, y, [.reg x, m])] z = some (((W.st t i).set x z).set y (AluOp.apply (.setp cm wd sg) [z, n])) := by
      have u1 : ∀ xs, (AluOp.setp cm wd sg).unspec xs = none := fun _ => rfl
      rcases hm with rfl | ⟨r, rfl, hrx, hn⟩
      · simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]; rfl
      · simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, hrx, ite_false, hn]; rfl
    rw [Cond.loop_iter g3 (by simp) z, hit, Option.bind_some]
    simp [TState.set, hz]

/-- A branch that is never taken, or always. -/
theorem shun_br {p q r : Nat} {c : Term} (hl : line p = (some (r, true), .bra q)) (hc : look (bankAt p) r = some c) (H : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → c.eval (W.ρ t i) = 0) (hq : q ≠ p + 1) : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → W.pc t (i + 1) = q → False := fun i h1 h2 h3 h4 =>
  (took_br h1 h3 hl hc).1 (by omega) (H i h1 h2 h3)
theorem shun_on {p q r : Nat} {c : Term} (hl : line p = (some (r, true), .bra q)) (hc : look (bankAt p) r = some c) (H : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → c.eval (W.ρ t i) ≠ 0) (hq : q ≠ p + 1) : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → W.pc t (i + 1) = p + 1 → False := fun i h1 h2 h3 h4 =>
  H i h1 h2 h3 ((took_br h1 h3 hl hc).2 (by omega))

theorem mask_low (hw : wp t < 4) : (255 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t
  exact (by decide : ∀ j < 8, (255 : Nat).testBit j = true) _ (by omega)

variable (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k)))
include S R

theorem not_open (h : W.pc t i ∈ [119, 146, 241]) : ¬W.Rests t i := fun hr => by
  have := stand_open S R (.inl hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega

/-- Warps 0 to 3 come to barrier 0, and pass it. -/
theorem come_280 (hw : wp t < 4) : W.Comes t 280 0 :=
  all_come S R (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') tog0.1 tog0.2.1 (fun {t i} hw hs => stand_ahead a280 (mask_low hw) shuns_nil hs fun hr h => not_open S R (by simpa using h) hr) (by decide) t hw
omit S R in
/-- Who stands at a barrier's line is of one of its warps. -/
theorem bar_warp {b : Fin 16} (hs : W.Stands t i) (hb : ∀ w < 16, barOf (W.pc t i) w = b) (hb' : barI (line (W.pc t i)).2 = true) : wp t ∈ barW b := by
  obtain ⟨b', h2, -, h4, -⟩ := bar_line hs.lt hs.past hb'
  rw [hb _ (W.wp_lt t)] at h2; rwa [h2] at h4
omit S R in
theorem in0 : wp t ∈ barW (0 : Fin 16) ↔ wp t < 4 := by
  change wp t ∈ [0, 1, 2, 3] ↔ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
omit S R in
theorem lap0 {m : Nat} (hi : i < (W.runs t).length) (h : tab [(0, 281, 0), (281, 311, 1), (311, 365, 2)] (W.pc t i) = some (m : Int)) : cntL (barLs 0) (W.st t) i = m := by
  have := lap_at ct0 (by decide) hi h; omega
theorem no_280 (hpc : W.pc t i = 280) : ¬W.Rests t i := fun h => by
  refine no_bar S (b := 0) (m := 0) (fun u hu hw => ?_) h (by rw [hpc]; decide) (bar_warp (b := 0) (.inl h) (by rw [hpc]; decide) (by rw [hpc]; decide +kernel)) (lap0 (Stands.lt (.inl h)) (by rw [hpc]; rfl))
  obtain ⟨i', h1, h2, h3, -, h5⟩ := come_280 S R (in0.1 hw)
  exact ⟨i', h1, h2, by rw [h3]; decide, lap0 h1 (by rw [h3]; rfl), h5⟩
theorem come_310 (hw : wp t < 4) : W.Comes t 310 0 :=
  all_come S R (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') tog0.2.2.1 tog0.2.2.2 (fun {t i} hw hs => stand_ahead a310 (mask_low hw) shuns_nil hs fun hr h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact not_open S R (by simp [h]) hr
    · exact not_open S R (by simp [h]) hr
    · exact not_open S R (by simp [h]) hr
    · exact no_280 S R h hr) (by decide) t hw
theorem no_310 (hpc : W.pc t i = 310) : ¬W.Rests t i := fun h => by
  refine no_bar S (b := 0) (m := 1) (fun u hu hw => ?_) h (by rw [hpc]; decide) (bar_warp (b := 0) (.inl h) (by rw [hpc]; decide) (by rw [hpc]; decide +kernel)) (lap0 (Stands.lt (.inl h)) (by rw [hpc]; rfl))
  obtain ⟨i', h1, h2, h3, -, h5⟩ := come_310 S R (in0.1 hw)
  exact ⟨i', h1, h2, by rw [h3]; decide, lap0 h1 (by rw [h3]; rfl), h5⟩

omit S R in
theorem shun283 (hw : wp t = 0) (hl : ln t < 16) : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = 283 → W.pc t (i + 1) = 307 → False :=
  shun_br line283.1 line283.2 (fun i h1 h2 h3 => by
    have h4 : W.ρ t i 1 = t.2.val := (tid_num h1.le).1
    have h5 : t.2.val = ln t := by unfold wp at hw; unfold ln; omega
    simp only [Term.eval, op_mov, op_gt, h4, h5]; rw [ite_eq_right (by omega)]) (by decide)
omit S R in
theorem mask0 (hw : wp t = 0) : (3 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t; exact (by decide : ∀ j < 2, (3 : Nat).testBit j = true) _ (by omega)

/-- Each block has told each expert's count. -/
theorem all_tell {c e : Nat} (hc : c < 148) (he : e < 16) : ∃ a, Tells W e a ∧ W.H.ctaOf a = c := by
  obtain ⟨u, h1, h2, h3⟩ := W.thread c 0 e hc (by decide) (by omega)
  obtain ⟨i, g1, g2, g3, -, -⟩ := come_310 S R (t := u) (by omega)
  have h4 := cnt_at (a := 1) tells_tab.1 (mask0 h2) (fun x hx => by rw [List.mem_singleton.1 hx]; exact shun283 h2 (by omega)) g1 g2 (by rw [g3]; rfl)
  obtain ⟨j, k1, k2, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) 292 i by omega)
  obtain ⟨x, pk, k3, -⟩ := at292 (show j < (W.runs u).length by omega) (g2.mono k1.le) k2
  obtain ⟨a, ha⟩ := g2 _ k1 ((own_of (List.getElem?_eq_getElem (show j < (W.runs u).length by omega))).2 (by rw [k3]; rfl) : ownAt W.runs u _ 0 0 = some _)
  exact ⟨a, h3 ▸ tells_at ha k2, (cta_own ha).trans h1⟩

/-- **Each expert's total is told**, and stored for the pulls. -/
theorem final_there {e : Nat} (he : e < 16) : (∃ a, Final W e a) ∧ ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t (i + 1) ∧ W.pc t i = 304 ∧ ln t = e := by
  classical
  choose f hf hfc using fun c : Fin 148 => all_tell S R c.isLt he
  have hcard : 148 ≤ (tellers W e).card := by
    have h1 : Finset.univ.image f ⊆ tellers W e := fun a ha => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha; exact mem_tellers.2 (hf c)
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ fun c c' h => Fin.ext (by rw [← hfc c, ← hfc c', h]), Finset.card_univ, Fintype.card_fin] at h2
  -- the last to tell
  obtain ⟨a, ha, hmax⟩ := (tellers W e).exists_max_image (fun a => ((tellers W e).filter (W.H.co · a)).card) (Finset.card_pos.1 (by omega))
  have hA := mem_tellers.1 ha
  have hall : ∀ b ∈ tellers W e, b ≠ a → W.H.co b a := fun b hb hne => by
    have hB := mem_tellers.1 hb
    obtain ⟨l, hl⟩ : ∃ l, l ∈ exw k 768 e := List.exists_mem_of_ne_nil _ (tell_tally W he).ne
    refine (W.ha.wf.co_total b a hB.facts.2.2.1 hA.facts.2.2.1 ⟨l, by unfold Exec.In; rwa [hB.facts.2.2.2.1], by unfold Exec.In; rwa [hA.facts.2.2.2.1]⟩ hne).resolve_right fun hc => ?_
    have h1 : insert a ((tellers W e).filter (W.H.co · a)) ⊆ (tellers W e).filter (W.H.co · b) := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨ha, hc⟩
      · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨x1, W.ha.wf.co_trans _ _ _ x2 hc ⟨l, by unfold Exec.In; rwa [(mem_tellers.1 x1).facts.2.2.2.1], by unfold Exec.In; rwa [hB.facts.2.2.2.1]⟩⟩
    have h2 := Finset.card_le_card h1
    have h3 : a ∉ (tellers W e).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
    rw [Finset.card_insert_of_notMem h3] at h2
    have := hmax b hb
    omega
  have hF : (tellers W e).filter (W.H.co · a) = (tellers W e).erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => by subst h; exact W.ha.wf.co_irrefl _ h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, hall x h2 h1⟩⟩
  have hle : (tellers W e).card ≤ 148 := by
    have h1 : (tellers W e).image W.H.ctaOf ⊆ Finset.range 148 := fun c hc => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_range.2 (mem_tellers.1 hx).facts.2.2.2.2.1
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injOn fun x hx y hy h => tells_inj (mem_tellers.1 (Finset.mem_coe.1 hx)) (mem_tellers.1 (Finset.mem_coe.1 hy)) h, Finset.card_range] at h2
  obtain ⟨n, hn, h147⟩ : ∃ n, W.H.rv a = .num n ∧ n / 2 ^ 32 = 147 := by
    refine ⟨_, (tell_tally W he).before W.ha a ha, ?_⟩
    rw [(exw_at W (by omega)).1, Nat.zero_add, show (tellers W e).filter (W.H.co · a) = (tellers W e).erase a from hF]
    have h1 : ((tellers W e).erase a).card = 147 := by rw [Finset.card_erase_of_mem ha]; omega
    have h2 : ∑ b ∈ (tellers W e).erase a, tellAdd W e b = ∑ b ∈ (tellers W e).erase a, (cellRows C (rows k) (W.H.ctaOf b) e).card + 147 * 4294967296 := by
      unfold tellAdd; rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h1]
    have h3 : ∑ b ∈ (tellers W e).erase a, (cellRows C (rows k) (W.H.ctaOf b) e).card ≤ 147 * 128 := by
      have := Finset.sum_le_card_nsmul ((tellers W e).erase a) (fun b => (cellRows C (rows k) (W.H.ctaOf b) e).card) 128 fun _ _ => rowsAt_card
      rw [h1] at this; simpa using this
    rw [h2]
    generalize ∑ b ∈ (tellers W e).erase a, (cellRows C (rows k) (W.H.ctaOf b) e).card = s at h3
    omega
  -- its lane goes on to the two stores
  obtain ⟨t, i, u, g1, g2, g3, g4, g5, g6⟩ := id hA
  obtain ⟨i', k1, k2, k3, -, -⟩ := come_310 S R (t := t) (by omega)
  have hi := ev_len g6
  obtain ⟨l292, -, -, h292, h304, h306⟩ := tell_lines
  have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, g6, Op.rv?, Op.mapR] using hn
  have shun : W.Shuns t [(283, 307), (296, 307)] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact shun283 g2 (by omega)
    · refine shun_br last_test.1 last_test.2 (fun j h1 h2 h3 => ?_) (by decide)
      obtain ⟨m1, m2, m3, m4⟩ := ans_seen W h1 h3 (q := 292) (by decide) (by decide)
      obtain rfl := only_once once292.1 hi m1 g1 m3
      obtain ⟨x, pk, q1, q2⟩ := at292 m1 (past_of g6) m3
      obtain ⟨-, h4⟩ := rec_one g6 (List.getElem?_eq_getElem m1) (by rw [q1])
      have hx : x = .num n := by rw [← hu]; injection h4 with h4; injection h4 with _ h4; injection h4 with _ _ _ h4 h5; exact h5.symm
      have hv : W.ρ t j 2436 = n % 2 ^ 64 := by
        rw [show (2436 : Nat) = ans 292 0 from rfl, m4 0 (by decide), l292]
        change ((W.st t _).regs 208).getD 0 = _
        rw [q2, hx, Option.getD_some]; rfl
      have h5 := W.ha.rv_num_lt hA.facts.2.1 hn
      rw [hA.facts.2.2.2.1, width_sum (exw_bits W), (exw_at W (by omega)).1] at h5
      simp only [Term.eval, op_ne, op_and, hv, Nat.mod_eq_of_lt h5, high_of h147]
      decide
  have c1 := cnt_at (a := 1) tells_tab.2.1 (mask0 g2) shun k1 k2 (by rw [k3]; rfl)
  have c2 := cnt_at (a := 1) tells_tab.2.2 (mask0 g2) shun k1 k2 (by rw [k3]; rfl)
  obtain ⟨j6, m1, m2, -⟩ := (W.way t).nth (show 0 < cnt (W.st t) 306 i' by omega)
  obtain ⟨j4, q1, q2, -⟩ := (W.way t).nth (show 0 < cnt (W.st t) 304 i' by omega)
  have hj6 : j6 < (W.runs t).length := by omega
  obtain ⟨x, hx⟩ := at306 hj6 (k2.mono m1.le) m2
  obtain ⟨b, hb⟩ := k2 _ m1 ((own_of (List.getElem?_eq_getElem hj6)).2 (by rw [hx]; rfl) : ownAt W.runs t _ 0 0 = some _)
  exact ⟨⟨b, g3 ▸ final_at hb m2⟩, t, j4, by omega, k2.mono q1, q2, g3⟩
end World
end Lachesis.MegaMoe
