import Kernels.GatedDelta.TruthSeq

/-! # What the loads of the host's lists return -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {n : Nat}

/-- In the body of a loop the counter is that of a task, and the other register is its prompt. -/
theorem seq_in (hn : n ≤ (H.runs t).length) {tk sq h1 h h2 e : Nat} {I1 I2 : List (Nat × Nat)}
    (L1 : H.Local t n I1 (fun v => v tk < B k * 32) fun v => [(sq, v tk / 32)]) (L2 : H.Local t n I2 (fun v => v tk < B k * 32) fun v => [(sq, v tk / 32)])
    (body : ∀ m ≤ n, (H.st t m).pc < Site.length → inS [(h, e)] (H.st t m).pc = true → ∃ v, (H.st t m).regs tk = some v ∧ v < B k * 32)
    (side : (closed [(h, e)] [(h1, h), (h2, h)] && (inS I1 h1 && inS I2 h2) && !inS [(h, e)] 0 && Nat.ble h e && (inS (spanOf sq) h1 && inS (spanOf sq) h2 && inS (spanOf tk) h1 && inS (spanOf tk) h2) &&
      ([tk, sq].all fun y => Nat.blt y regs && (defsOf y).all fun q => (!inS [(h, e)] q || [e].contains q) && !Nat.beq q h1 && !Nat.beq q h2) && !inS [(h, e)] (e + 1) && plain (line e).2 && !(line e).2.holds && Nat.blt h Site.length) = true) :
    ∀ i ≤ n, (H.st t i).pc < Site.length → inS [(h, e)] (H.st t i).pc = true → ∃ v, (H.st t i).regs tk = some v ∧ v < B k * 32 ∧ (H.st t i).regs sq = some (v / 32) := by
  have T := H.st_tape t
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at side
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2, s3⟩, s4⟩, s4'⟩, ⟨⟨s5, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩ := side
  rw [List.all_eq_true] at s9
  intro i hi hp hI
  refine T.hold H.setup s1 [tk, sq] [e] ?_ (n := n) hn (fun f => ∃ v, f tk = some v ∧ v < B k * 32 ∧ f sq = some (v / 32))
    (fun h ⟨v, a, b, c⟩ => ⟨v, (h tk (by simp)).trans a, b, (h sq (by simp)).trans c⟩) (fun h => by rw [s4] at h; cases h)
    (fun {i r} hi hr hx => ?_) (fun {i r} hi hr hx _ _ hq => by
      simp only [List.mem_singleton] at hx
      rw [T.on H.setup hr (by rw [hx]; exact s11) (.inl (by rw [hx]; exact s12)), hx, s10] at hq; cases hq) hi hp hI
  · refine List.all_eq_true.2 fun y hy => ?_
    have := s9 y hy
    simp only [Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨this.1, fun q hq => (this.2 q hq).1.1⟩
  · have hlt := T.lt H.setup hr
    have hk : ∀ y ∈ [tk, sq], (H.st t (i + 1)).regs y = (H.st t i).regs y := fun y hy => (T.went H.setup hr).keep y fun hm => by
      have := s9 y hy
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Nat.blt_eq] at this
      have hd := this.2 _ ((defs_iff hlt this.1).2 hm)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
      · have := hd.1.2; rw [hx] at this; simp at this
      · have := hd.2; rw [hx] at this; simp at this
    have hq : (H.st t (i + 1)).pc = h := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      exact hx.elim And.right And.right
    obtain ⟨v, h3, h4⟩ := body (i + 1) (by omega) (by rw [hq]; exact Nat.blt_eq.mp s13) (by rw [hq]; simp [inS, s4'])
    have h5 := (hk tk (by simp)).symm.trans h3
    have hv : H.num t i tk = v := by simp only [num, h5, Option.getD_some]
    refine ⟨v, h3, h4, ?_⟩
    rw [hk sq (by simp)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · have := L1 i hi.le hlt (by rw [hx]; exact s2) (show H.num t i tk < B k * 32 by rw [hv]; exact h4) _ (List.mem_singleton.2 rfl) (by rw [hx]; exact s5)
      rwa [hv] at this
    · have := L2 i hi.le hlt (by rw [hx]; exact s3) (show H.num t i tk < B k * 32 by rw [hv]; exact h4) _ (List.mem_singleton.2 rfl) (by rw [hx]; exact s6)
      rwa [hv] at this

/-- The counter, its bound and the prompt over the body of a loop. -/
def Prompt (H : History k d) (t : Thread k) (n tk sq h e : Nat) : Prop :=
  ∀ i ≤ n, (H.st t i).pc < Site.length → inS [(h, e)] (H.st t i).pc = true → ∃ v, (H.st t i).regs tk = some v ∧ v < B k * 32 ∧ (H.st t i).regs sq = some (v / 32)

variable (hn : n ≤ (H.runs t).length) (past : H.Past t n)
include hn past

theorem state_prompt : Prompt H t n 103 2373 2225 3855 :=
  seq_in hn (seq_stateE hn past) (seq_stateR hn past) (h1 := 2224) (h2 := 3871) (fun m hm hp hI => (task_all hn past m hm).2 hp (by simp [inS, bodies] at hI ⊢; omega)) (by decide +kernel)
theorem gate_prompt : Prompt H t n 103 4936 3921 4577 :=
  seq_in hn (seq_gateE hn past) (seq_gateR hn past) (h1 := 3920) (h2 := 4591) (fun m hm hp hI => (task_all hn past m hm).2 hp (by simp [inS, bodies] at hI ⊢; omega)) (by decide +kernel)
theorem beta_prompt : Prompt H t n 103 5699 4642 5279 :=
  seq_in hn (seq_betaE hn past) (seq_betaR hn past) (h1 := 4641) (h2 := 5293) (fun m hm hp hI => (task_all hn past m hm).2 hp (by simp [inS, bodies] at hI ⊢; omega)) (by decide +kernel)
theorem load_prompt : Prompt H t n 103 6479 5393 6341 :=
  seq_in hn (seq_loadE hn past) (seq_loadR hn past) (h1 := 5392) (h2 := 6357) (fun m hm hp hI => (task_all hn past m hm).2 hp (by simp [inS, bodies] at hI ⊢; omega)) (by decide +kernel)
theorem out_prompt : Prompt H t n 7308 7351 6480 7499 :=
  seq_in hn (seq_outE hn past) (seq_outR hn past) (h1 := 6479) (h2 := 7515) (fun m hm hp hI => (task_output hn past m hm).2 hp (by simp [inS] at hI ⊢; omega)) (by decide +kernel)
theorem input_prompt : Prompt H t n 458 314 539 2091 := by
  have T := H.st_tape t
  have L1 : H.Local t n [(534, 538)] (fun v => v 458 < B k * 32) fun v => [(314, v 458 / 32)] := by
    intro i hi hp hI _ z hz hs
    rw [List.mem_singleton] at hz; subst hz
    obtain ⟨v, h1, h2⟩ := T.hold H.setup (I := [(534, 538)]) (X := [(533, 534)]) (by decide +kernel) [458, 314] [] (by decide +kernel) hn (fun f => ∃ v, f 458 = some v ∧ f 314 = some (v / 32))
      (fun h ⟨v, a, b⟩ => ⟨v, (h 458 (by simp)).trans a, (h 314 (by simp)).trans b⟩) (fun h => by simp [inS] at h)
      (fun {i r} hi hr hx => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hx
        have hlt := T.lt H.setup hr
        obtain ⟨v, h1, h2⟩ := (task_all hn past i hi.le).2 hlt (by rw [hx.1]; rfl)
        have hv : H.num t i 103 = v := by simp only [num, h1, Option.getD_some]
        have h3 := seq_inputE hn past i hi.le hlt (by rw [hx.1]; rfl) (show H.num t i 103 < B k * 32 by rw [hv]; exact h2) _ (List.mem_singleton.2 rfl) (by rw [hx.1]; show inS (spanOf 314) 533 = true; decide +kernel)
        simp only [hv] at h3
        refine ⟨v, step_mov (H := H) (p := 533) (a := 103) rfl hr hx.1 h1, ?_⟩
        rw [(T.went H.setup hr).keep 314 (by rw [hx.1]; decide +kernel)]; exact h3) (by simp) hi hp hI
    simp only [num, h1, Option.getD_some]; exact h2
  exact seq_in hn L1 (seq_inputR hn past) (h1 := 538) (h2 := 2105) (fun m hm hp hI => (task_input hn past m hm).2 hp (by simp [inS] at hI ⊢; omega)) (by decide +kernel)

/-- The way from the prompt's number to a load. -/
def fetches (sq m ad bs p1 p2 pl h e : Nat) (X : List (Nat × Nat)) : Bool :=
  closed [(p1, pl)] X && (Nat.blt sq regs && (defsOf sq).all fun q => !inS [(p1, pl)] q) && (Nat.blt m regs && !inS [(p1, pl)] 0 && X.all fun z => !inS (spanOf m) z.2) &&
    (Nat.blt ad regs && !inS [(p1, pl)] 0 && X.all fun z => !inS (spanOf ad) z.2) && (inS (spanOf sq) p1 && inS (spanOf bs) p2 && inS (spanOf m) p2 && inS (spanOf ad) pl) &&
    (match (defsOf m).filter (inS [(p1, pl)]) with | [q] => Nat.beq q p1 | _ => false) && (match (defsOf ad).filter (inS [(p1, pl)]) with | [q] => Nat.beq q p2 | _ => false) &&
    (Nat.ble h p1 && Nat.ble p1 pl && Nat.ble pl e && Nat.blt pl Site.length) && !Nat.beq m sq && !Nat.beq bs m && !Nat.beq bs sq

omit hn past in
theorem only {l : List Nat} {p : Nat} (h : (match l with | [q] => Nat.beq q p | _ => false) = true) : l = [p] := by
  split at h
  · rw [Nat.eq_of_beq_eq_true h]
  · cases h

/-- **A load from one of the host's lists**, at the prompt of the task or the next. -/
theorem list_load {tk sq h e : Nat} (P : Prompt H t n tk sq h e) {m ad bs p1 p2 pl x o : Nat} {X : List (Nat × Nat)} {y : Arr} (l1 : line p1 = (none, .alu (.mulWide 32 true) m [.reg sq, .imm 4]))
    (l2 : line p2 = (none, .alu (.add 64) ad [.reg bs, .reg m])) (l3 : line pl = (none, .ld .weak (.sp .global) 4 [x] (.disp ad 64 (4 * o : Nat)))) (side : fetches sq m ad bs p1 p2 pl h e X = true)
    (base : H.Known t n [(bs, y.addr k)]) (hy : y ∉ [Arr.out, .pool, .work]) (size : 4 * (B k - 1 + o) + 4 ≤ y.size k) (al : y.addr k % 4 = 0)
    {i : Nat} {r : Rec} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = pl) :
    ∃ v, (H.st t i).regs tk = some v ∧ v < B k * 32 ∧ (H.st t (i + 1)).regs x = some (k.word (y.addr k + 4 * (v / 32 + o))) := by
  simp only [fetches, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq] at side
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2, s2'⟩, ⟨s3, s3'⟩, s3''⟩, ⟨s4, s4'⟩, s4''⟩, ⟨⟨s5, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, ⟨⟨s11, s12⟩, s13⟩, s14⟩, s15⟩, s16⟩, s17⟩ := side
  have ne : ∀ {a b : Nat}, Nat.beq a b = false → a ≠ b := fun h e => by rw [e, Nat.beq_refl] at h; cases h
  have still : ([sq].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(p1, pl)] q) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq]; exact ⟨s2, s2'⟩
  have dep : ∀ (v v' : Nat → Nat), (∀ y ∈ [sq], v y = v' y) → v sq = v' sq := fun v v' h => h _ (by simp)
  have L0 := (Local.nil (H := H) (t := t) (n := n) (I := [(p1, pl)]) (C := fun _ => True)).self hn sq (Nat.blt_eq.mpr s2)
  have L1 := L0.alu hn base s1 _ still p1 (ns := fun v => [v sq, 4]) l1 (only s9) (fun v => by simp [vals, opd]) (fun v v' h => ⟨id, by rw [dep v v' h]⟩)
    (by simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq]; exact ⟨⟨s3, s3'⟩, s3''⟩) (by simp only [detOp, regsOf, List.all_cons, List.all_nil, s5]; rfl)
  have L2 := L1.alu hn base s1 _ still p2 (ns := fun v => [y.addr k, AluOp.apply (.mulWide 32 true) [v sq, 4]]) l2 (only s10)
    (fun v => by simp [vals, opd, List.lookup_cons, beq_eq_false_iff_ne.mpr (ne s16), beq_eq_false_iff_ne.mpr (ne s17)]) (fun v v' h => ⟨id, by rw [dep v v' h]⟩)
    (by simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq]; exact ⟨⟨s4, s4'⟩, s4''⟩) (by simp only [detOp, regsOf, List.all_cons, List.all_nil, s6, s7]; rfl)
  have hlt := (H.st_tape t).lt H.setup hr
  obtain ⟨v, h1, h2, h3⟩ := P i hi.le hlt (by rw [hp]; simp [inS]; omega)
  have a1 := L2 i hi.le hlt (by rw [hp]; simp [inS, s12]) trivial _ (List.mem_cons_self ..) (by rw [hp]; exact s8)
  have big := (tasks_total H.setup).2
  have below := H.setup.below y
  have hs : v / 32 < B k := by omega
  simp only [num, h3, Option.getD_some] at a1
  rw [mulWide32 true (by omega) (by decide), a_add, Nat.mod_eq_of_lt (by omega)] at a1
  refine ⟨v, h1, h2, word_at hr (past i hi) hp l3 hy (by omega) al ?_⟩
  simp only [TState.val, a1]
  have := @ofInt_nat 64 (y.addr k + 4 * (v / 32 + o)) (by omega)
  rw [← this]
  refine congrArg (fun z => some (ofInt 64 z)) ?_
  push_cast; ring

theorem known_lists : H.Known t n [(66, Arr.addr k .cu)] ∧ H.Known t n [(78, Arr.addr k .rd)] ∧ H.Known t n [(79, Arr.addr k .wr)] :=
  ⟨(Known.nil (H := H) (t := t) (n := n)).par hn past 42 0 rfl (by decide +kernel) rfl (by decide +kernel), (Known.nil (H := H) (t := t) (n := n)).par hn past 54 0 rfl (by decide +kernel) rfl (by decide +kernel),
    (Known.nil (H := H) (t := t) (n := n)).par hn past 55 0 rfl (by decide +kernel) rfl (by decide +kernel)⟩

/-- The loads of the lists: the line, the counter, and what they return for a counter's value. -/
def lists : List (Nat × Nat × Nat × Arr × Nat) := [(541, 463, 458, .cu, 0), (542, 464, 458, .cu, 1), (2227, 2386, 103, .cu, 0), (2228, 2387, 103, .cu, 1), (2243, 2401, 103, .rd, 0), (3747, 4680, 103, .wr, 0),
  (3923, 4943, 103, .cu, 0), (3924, 4944, 103, .cu, 1), (4644, 5715, 103, .cu, 0), (4645, 5716, 103, .cu, 1), (5395, 6486, 103, .cu, 0), (5396, 6487, 103, .cu, 1), (6482, 7359, 7308, .cu, 0), (6483, 7360, 7308, .cu, 1)]

theorem lists_right {pl x tk o : Nat} {y : Arr} (hx : (pl, x, tk, y, o) ∈ lists) {i : Nat} {r : Rec} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = pl) :
    ∃ v, (H.st t i).regs tk = some v ∧ v < B k * 32 ∧ (H.st t (i + 1)).regs x = some (k.word (y.addr k + 4 * (v / 32 + o))) := by
  obtain ⟨c1, c2, c3⟩ := known_lists hn past
  have h := H.setup.host.batch
  have A1 : 4 ∣ Arr.addr k .cu := H.setup.host.aligned .cu
  have A2 : 4 ∣ Arr.addr k .rd := H.setup.host.aligned .rd
  have A3 : 4 ∣ Arr.addr k .wr := H.setup.host.aligned .wr
  have s1 : 4 * (B k - 1 + 0) + 4 ≤ Arr.size k .cu := by rw [Arr.size]; omega
  have s2 : 4 * (B k - 1 + 1) + 4 ≤ Arr.size k .cu := by rw [Arr.size]; omega
  have s3 : 4 * (B k - 1 + 0) + 4 ≤ Arr.size k .rd := by rw [Arr.size]; omega
  have s4 : 4 * (B k - 1 + 0) + 4 ≤ Arr.size k .wr := by rw [Arr.size]; omega
  simp only [lists, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact list_load hn past (input_prompt hn past) (m := 461) (ad := 462) (bs := 66) (p1 := 539) (p2 := 540) (X := [(538, 539), (2105, 539)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s1 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (input_prompt hn past) (m := 461) (ad := 462) (bs := 66) (p1 := 539) (p2 := 540) (X := [(538, 539), (2105, 539)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s2 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (state_prompt hn past) (m := 2384) (ad := 2385) (bs := 66) (p1 := 2225) (p2 := 2226) (X := [(2224, 2225), (3871, 2225)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s1 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (state_prompt hn past) (m := 2384) (ad := 2385) (bs := 66) (p1 := 2225) (p2 := 2226) (X := [(2224, 2225), (3871, 2225)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s2 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (state_prompt hn past) (m := 2384) (ad := 2400) (bs := 78) (p1 := 2225) (p2 := 2242) (X := [(2224, 2225), (3871, 2225)]) rfl rfl rfl (by decide +kernel) c2 (by decide) s3 (Nat.mod_eq_zero_of_dvd A2) hi hr hp
  · exact list_load hn past (state_prompt hn past) (m := 4678) (ad := 4679) (bs := 79) (p1 := 3745) (p2 := 3746) (X := [(3744, 3745), (2437, 3745)]) rfl rfl rfl (by decide +kernel) c3 (by decide) s4 (Nat.mod_eq_zero_of_dvd A3) hi hr hp
  · exact list_load hn past (gate_prompt hn past) (m := 4941) (ad := 4942) (bs := 66) (p1 := 3921) (p2 := 3922) (X := [(3920, 3921), (4591, 3921)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s1 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (gate_prompt hn past) (m := 4941) (ad := 4942) (bs := 66) (p1 := 3921) (p2 := 3922) (X := [(3920, 3921), (4591, 3921)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s2 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (beta_prompt hn past) (m := 5713) (ad := 5714) (bs := 66) (p1 := 4642) (p2 := 4643) (X := [(4641, 4642), (5293, 4642)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s1 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (beta_prompt hn past) (m := 5713) (ad := 5714) (bs := 66) (p1 := 4642) (p2 := 4643) (X := [(4641, 4642), (5293, 4642)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s2 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (load_prompt hn past) (m := 6484) (ad := 6485) (bs := 66) (p1 := 5393) (p2 := 5394) (X := [(5392, 5393), (6357, 5393)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s1 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (load_prompt hn past) (m := 6484) (ad := 6485) (bs := 66) (p1 := 5393) (p2 := 5394) (X := [(5392, 5393), (6357, 5393)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s2 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (out_prompt hn past) (m := 7357) (ad := 7358) (bs := 66) (p1 := 6480) (p2 := 6481) (X := [(6479, 6480), (7515, 6480)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s1 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
  · exact list_load hn past (out_prompt hn past) (m := 7357) (ad := 7358) (bs := 66) (p1 := 6480) (p2 := 6481) (X := [(6479, 6480), (7515, 6480)]) rfl rfl rfl (by decide +kernel) c1 (by decide) s2 (Nat.mod_eq_zero_of_dvd A1) hi hr hp
end History
end Lachesis.GatedDelta
