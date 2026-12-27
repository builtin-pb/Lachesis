import Kernels.GatedDelta.TruthLoadRound

/-! # Every copy reads the map of its task -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t L : Thread k} {n i j m b : Nat} {r : Rec} {q : Fin 4}

/-- What a read of a map of the loader is from: the lane's own seeds and edits. -/
theorem load_src {x : H.E} (hq : q ≠ 3) (hL : leads k t) (w9 : wp t = 9) (hfp : H.X.fp x = gl k (work k t.1 q) 128) : ∀ w l, H.X.rf w l x →
    H.X.IsInit w ∨ ∃ j, (H.Seeds t q j ∨ H.Edits t q j) ∧ ∃ p z, H.X.ev w = .own t (t, j) p z := by
  intro w l rf
  have s := H.setup
  have h1 := H.ok.wf.rf_wf _ _ _ rf
  have hl : l ∈ gl k (work k t.1 q) 128 := by have := h1.2.2.2; unfold Exec.In at this; rwa [hfp] at this
  rcases map_writer h1.1 h1.2.2.1 hl with h | ⟨u, hu, i, hs, p, z, he⟩ | ⟨u, i, hcp⟩
  · exact .inl h
  · have past := H.past_of he
    have hlen : i < (H.runs u).length := by rcases hs with h | h <;> exact h.2.2
    have h2 : 5306 ≤ (H.st u i).pc ∧ (H.st u i).pc ≤ 6423 := by
      rcases hs with h | h
      · have := (lines9 hq h.2.1).1 h.1; omega
      · have := (lines9 hq h.2.1).2 h.1; omega
    have wu := at_loader hlen.le past le_rfl (by rw [inS_iff]; simp; omega)
    have lu := leader (List.getElem?_eq_getElem hlen) (H.load_well wu past) (List.mem_append.2 (hs.imp (·.1) (·.1)))
    obtain rfl := leads_eq hu (wu.trans w9.symm) lu hL
    exact .inr ⟨i, hs, p, z, he⟩
  · exfalso
    obtain ⟨y', hy', e⟩ := (copies_edits H w).1 u i l hcp
    obtain ⟨j, hj, e'⟩ := mem_gl hl
    have := KLaunch.allocLoc_inj e e'
    have b := s.work_bounds t.1.isLt q.isLt
    rcases s.host.apart .out (by decide) .work (by decide) with hh | hh <;> omega

/-- Every edit of a map of the loader finds the map with the length that was last put in it. -/
theorem load_edits (hq : q ≠ 3) (hL : leads k t) : ∀ i, H.Edits t q i → ∀ e p z, H.X.ev e = .own t (t, i) p z → ∃ v, H.X.rv e = .num v ∧ k.mapOf v = some (view k q (H.dimAt t q i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hed e p z he
    have past := H.past_of he
    have hlen := hed.2.2
    have h2 := (lines9 hq hed.2.1).2 hed.1
    have w9 := at_loader hlen.le past le_rfl (by rw [inS_iff]; simp; omega)
    obtain ⟨_, _, rfl, rfl⟩ := edit_own hed he
    have S := edit_sees hed he (load_src hq hL w9 (by simp [Exec.fp, he, Ev.fp]))
    exact map_value S past (load_seeded hL hlen.le past (H.load_well w9 past) ((H.st_tape t).lt H.setup (List.getElem?_eq_getElem hlen)) (by rw [inS_iff]; simp; omega) hq)
      (fun i j a b _ _ => load_order hq a b) (load_dims hlen.le past hq) fun j hj hed e p z he _ => ih j hj hed e p z he

/-- **A loader's copy reads the map of its task.** -/
theorem load_right {f s : H.E} {v : Val} {o : AsyncOp} (hq : q ≠ 3) (hL : leads k t) (hlen : i < (H.runs t).length) (past : H.Past t i) (hI : inS [(5477, 6341)] (H.st t i).pc = true) (ac : H.Acquired t q i)
    (hs : H.X.ev s = .own t (t, i) 0 (.issue o)) (hob : o = .bulkMb ∨ o = .bulkGroup)
    (hf : H.X.ev f = .unit s ⟨gl k (work k t.1 q) 128, .read .weak (.feed (.map (work k t.1 q))) v⟩) {g : Nat} (hg : H.turns t i = g + 1) :
    ∃ n, v = .num n ∧ k.mapOf n = some (view k q (rowEnd k t.1 g)) := by
  have T := H.st_tape t
  obtain ⟨b, h1, h2, h3, before, after⟩ := load_round hq hL hlen past hI ac hs hob hf
  have w9 : wp t = 9 := at_loader hlen.le past le_rfl (by rw [inS_iff] at hI ⊢; simp at hI ⊢; omega)
  have hfp : H.X.fp f = gl k (work k t.1 q) 128 := by simp [Exec.fp, hf, Ev.fp]
  have pb := past.mono h1.le
  have S : Sees (H := H) (L := t) (q := q) b f := by
    refine ⟨by simp [Exec.Reads, Exec.acc?, hf, Op.reads], hfp, before, fun w l rf => ?_⟩
    rcases load_src hq hL w9 hfp w l rf with h | ⟨j, hs', p, z, he⟩
    · exact .inl h
    · refine .inr ⟨j, ?_, hs', p, z, he⟩
      by_contra h
      exact H.ok.cohCause _ _ (.inl ⟨l, rf⟩) (after j (by omega) hs' w p z he)
  obtain ⟨n, a1, a2⟩ := map_value S pb (load_seeded hL (by omega) pb (H.load_well w9 pb) (by rw [h2]; decide) (by rw [h2]; rfl) hq)
    (fun i j a b _ _ => load_order hq a b) (load_dims (by omega) pb hq) fun j _ hed e p z he _ => load_edits hq hL j hed e p z he
  have h4 : H.X.rv f = v := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
  have tb : H.turns t i = H.turns t b + 1 := by
    rw [turns_still (H := H) (t := t) (a := b + 1) (b := i) h1 fun j j1 j2 => ?_, turns, h2]; · rfl
    have := h3 j (by omega) j2.le
    simp only [inS_iff, List.mem_singleton, exists_eq_left] at this
    simp [Tree.published]; omega
  refine ⟨n, h4.symm.trans a1, ?_⟩
  rw [a2, load_last hq hL hlen.le past h1 h2, show H.turns t b = g by omega]

/-- **At the lap's barrier the output's map has the length of the task at hand.** -/
theorem out_last (hL : leads k L) (hn : n ≤ (H.runs L).length) (past : H.Past L n) (hb : b ≤ n) (hbl : b < (H.runs L).length) (hp : (H.st L b).pc = 6532) :
    ∃ v, (H.st L b).regs 7308 = some v ∧ H.dimAt L 3 b = start k (v / 32 + 1) := by
  have TL := H.st_tape L
  have w11 : wp L = 11 := at_out hn past hb (by rw [hp]; rfl)
  have hltb := TL.lt H.setup (List.getElem?_eq_getElem (l := H.runs L) (i := b) (by omega))
  obtain ⟨s, h1, h2, h3⟩ := since (H := H) (t := L) (I := [(6505, 6532)]) (X := [(6504, 6505)]) (by decide +kernel) (by decide) (i := b) (by omega) hltb (by rw [hp]; rfl)
  simp only [List.mem_singleton, Prod.mk.injEq] at h2
  have tu := in_turn (H := H) (t := L) (n := n) hn h2.2 h1 hb hp (by decide) [6507] (by decide +kernel) fun x hx _ _ => known_leds hn (H.out_well w11 past) hL x (by simp at hx ⊢; omega)
  obtain ⟨t0, t0'⟩ := tu (6511 - 6505) (by omega)
  obtain ⟨t1, t2⟩ := tu (6513 - 6505) (by omega)
  have he : H.Edits L 3 (s + 1 + (6513 - 6505)) := ⟨by rw [t2]; decide, by rw [t2]; decide, by omega⟩
  have eb : s + 1 + (6532 - 6505) = b := by
    obtain ⟨u1, u2⟩ := tu (6532 - 6505) (by omega)
    rcases u1.lt_or_eq with h | h
    · exfalso
      have hr := List.getElem?_eq_getElem (l := H.runs L) (i := s + 1 + (6532 - 6505)) (by omega)
      have h9 := TL.on' H.setup hr (by rw [u2]; rfl) (TL.lt H.setup (List.getElem?_eq_getElem (l := H.runs L) (i := s + 1 + (6532 - 6505) + 1) (by omega)))
      have := h3 _ (show s < s + 1 + (6532 - 6505) + 1 by omega) (by omega)
      rw [h9, u2] at this; cases this
    · exact h
  have hlt1 := TL.lt H.setup (List.getElem?_eq_getElem (l := H.runs L) (i := s + 1 + (6513 - 6505)) (by omega))
  obtain ⟨v, a1, a2, -, a3⟩ := out_rows hn past (i := s + 1 + (6513 - 6505)) (by omega) hlt1 (by rw [t2]; rfl)
  have K := (Known.nil (H := H) (t := L) (n := n)).par hn past 65 0 (x := 91) rfl (by decide +kernel) rfl (by decide +kernel)
  have K := K.pick 91 (c' := T k) rfl H.setup.host.height .nil
  have lo := ((Local.nil (H := H) (t := L) (n := n) (I := [(6511, 6513)]) (C := fun _ => True)).self hn 7363 rfl).alu hn K (X := [(6510, 6511)]) (by decide +kernel) [7363] (by decide +kernel) 6511
    (ns := fun v => [v 7363, 1]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 7363 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have lo := lo.alu hn K (X := [(6510, 6511)]) (by decide +kernel) [7363] (by decide +kernel) 6512
    (ns := fun v => [AluOp.apply (.max 32 true) [v 7363, 1], T k]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 7363 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have h5 := lo (s + 1 + (6513 - 6505)) (by omega) hlt1 (by rw [t2]; rfl) trivial _ (List.mem_cons_self ..) (by rw [t2]; show inS (spanOf 7385) 6513 = true; decide +kernel)
  have h6 := start_pos H.setup (b := v / 32) (by omega)
  have h7 := (H.setup.clamp (a := start k (v / 32 + 1)) rfl rfl).2.2 h6.1 h6.2
  simp only [num, a3, Option.getD_some] at h5
  rw [h7] at h5
  have keep : ∀ j, s + 1 + (6513 - 6505) ≤ j → j ≤ b → (H.st L j).regs 7308 = some v := by
    intro j h8
    induction j, h8 using Nat.le_induction with
    | base => intro _; exact a1
    | succ j h8 ih =>
      intro h9
      rw [← ih (by omega)]
      have hr := List.getElem?_eq_getElem (l := H.runs L) (i := j) (by omega)
      refine (TL.went H.setup hr).keep 7308 fun hm => ?_
      have hd := (defs_iff (TL.lt H.setup hr) (r := 7308) (by decide)).2 hm
      have := h3 j (by omega) (by omega)
      rw [show defsOf 7308 = [6427, 7499] by decide +kernel] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with h | h <;> rw [h] at this <;> cases this
  refine ⟨v, keep b t1 le_rfl, dimAt_last (j := s + 1 + (6513 - 6505)) (by omega) he (by rw [t2]; decide) (by rw [t2, show dimReg 6513 = 7385 by decide, num, h5]; rfl) fun m m1 m2 hm hd => ?_⟩
  obtain ⟨u1, u2⟩ := tu (m - (s + 1)) (by omega)
  rw [show s + 1 + (m - (s + 1)) = m by omega] at u2
  have h8 := (lines3 hm.2.1).2 hm.1
  simp only [isDim, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hd
  omega

/-- **An output's copy reads the map of its task.** -/
theorem out_right {f s : H.E} {v : Val} (hp : (H.st t i).pc ∈ copyLines) (past : H.Past t i) (hlen : i < (H.runs t).length)
    (hs : H.X.ev s = .own t (t, i) 0 (.issue .bulkGroup)) (hf : H.X.ev f = .unit s ⟨gl k (work k t.1 3) 128, .read .weak (.feed (.map (work k t.1 3))) v⟩) {g : Nat} (hg : H.turns t i = g + 1) :
    ∃ n, v = .num n ∧ k.mapOf n = some (view k 3 (rowEnd k t.1 g)) := by
  have hlt := (H.st_tape t).lt H.setup (List.getElem?_eq_getElem hlen)
  have w := at_out hlen.le past le_rfl (by rcases copy_lines hp with h | h <;> rw [h] <;> rfl)
  obtain ⟨L, hc, hw, hL⟩ := H.exists_leader t
  obtain ⟨b, hb, pb, hpc, htk, before, after⟩ := copy_round hp past hlen hs hf hc hw
  have wL : wp L = 11 := hw.trans w
  have hfp : H.X.fp f = gl k (work k t.1 3) 128 := by simp [Exec.fp, hf, Ev.fp]
  have S : Sees (H := H) (L := L) (q := 3) b f := by
    refine ⟨by simp [Exec.Reads, Exec.acc?, hf, Op.reads], by rw [hfp, hc]; rfl, before, fun w l rf => ?_⟩
    have h1 := H.ok.wf.rf_wf _ _ _ rf
    have hl : l ∈ gl k (work k t.1 (3 : Fin 4)) 128 := by have := h1.2.2.2; unfold Exec.In at this; rwa [hfp] at this
    rcases map_writer h1.1 h1.2.2.1 hl with h | ⟨u, hu, j, hs', p, z, he⟩ | ⟨u, i, hcp⟩
    · exact .inl h
    · have pastu := H.past_of he
      have hlenu : j < (H.runs u).length := by rcases hs' with h | h <;> exact h.2.2
      have h2 : 6426 ≤ (H.st u j).pc ∧ (H.st u j).pc ≤ 7595 := by
        rcases hs' with h | h
        · have := (lines3 h.2.1).1 h.1; omega
        · have := (lines3 h.2.1).2 h.1; omega
      have wu := at_out hlenu.le pastu le_rfl (by rw [inS_iff]; simp; omega)
      have lu := leader (List.getElem?_eq_getElem hlenu) (H.out_well wu pastu) (List.mem_append.2 (hs'.imp (·.1) (·.1)))
      obtain rfl := leads_eq (hu.trans hc.symm) (wu.trans wL.symm) lu hL
      refine .inr ⟨j, ?_, hs', p, z, he⟩
      by_contra h
      exact H.ok.cohCause _ _ (.inl ⟨l, rf⟩) (after j (by omega) hs' w p z he)
    · exfalso
      obtain ⟨y', hy', e⟩ := (copies_edits H w).1 u i l hcp
      obtain ⟨j, hj, e'⟩ := mem_gl hl
      have := KLaunch.allocLoc_inj e e'
      have b := H.setup.work_bounds t.1.isLt (j := 3) (by decide)
      rcases H.setup.host.apart .out (by decide) .work (by decide) with hh | hh <;> simp only [show ((3 : Fin 4) : Nat) = 3 from rfl] at * <;> omega
  obtain ⟨n, a1, a2⟩ := map_value S pb (out_all hL hb.le pb ((H.st_tape L).lt H.setup (List.getElem?_eq_getElem hb)) (by rw [hpc]; rfl)) (fun i j a b _ _ => out_order i j a b) (out_dims hb.le pb)
    fun j _ hed e p z he _ => (copies_edits H e).2 L j p z hed he
  have h4 : H.X.rv f = v := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
  obtain ⟨g', e1, e2⟩ := (out_laps hlen.le past i le_rfl hlt).2 (by rcases copy_lines hp with h | h <;> rw [h] <;> rfl)
  obtain rfl : g' = g := by omega
  obtain ⟨v0, b1, b2⟩ := out_last hL hb.le pb le_rfl hb hpc
  rw [htk, e2] at b1; cases b1
  exact ⟨n, h4.symm.trans a1, by rw [a2, b2]; rfl⟩

theorem boxTab_acq : boxTab.all (fun e => match e.2.2.2 with
  | 0 => inS [(5557, 5740), (5790, 5857), (5916, 6336)] e.1 | 1 => inS [(5519, 5740), (5757, 5857), (5876, 6336)] e.1
  | 2 => inS [(5595, 5740), (5824, 5857), (5956, 6336)] e.1 | _ => true) = true := by decide +kernel

def placed : List (Nat × Nat) := [(2303, 0), (7345, 3), (6482, 1), (6568, 1), (6574, 1), (6582, 1), (6632, 2), (6639, 2), (6647, 2), (6669, 1), (6678, 1), (6733, 2), (6742, 2), (6821, 2), (6828, 2), (6843, 2), (6860, 1), (6866, 1), (6875, 1), (6926, 2), (6933, 2), (6942, 2), (6970, 1), (6978, 1), (7023, 2), (7033, 2), (7074, 1), (7080, 1), (7131, 2), (7137, 2), (7160, 1), (7166, 1), (7213, 2), (7219, 2)]

theorem boxTab_placed : boxTab.all (fun e => placed.lookup e.2.2.1 == some e.2.2.2) = true := by decide +kernel

theorem places_eq : places t = placed.map fun e => (e.1, work k t.1 e.2) := rfl

theorem box_place {e : Nat × Nat × Nat × Nat} (he : e ∈ boxTab) : (places t).lookup e.2.2.1 = some (work k t.1 e.2.2.2) := by
  have h := List.all_eq_true.1 boxTab_placed e he
  rw [beq_iff_eq] at h
  rw [places_eq]
  generalize placed = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, a'⟩ := a
    simp only [List.map_cons, List.lookup_cons] at h ⊢
    cases hb : e.2.2.1 == a <;> simp only [hb] at h ⊢
    · exact ih h
    · rw [Option.some.inj h]

/-- **Every copy under a map in memory reads the map of its task.** -/
theorem boxes {t : Thread k} {i : Nat} {r : Rec} {j : Fin 4} {x : Told} {o : AsyncOp} (hr : (H.runs t)[i]? = some r) (here : H.Here t i) (hob : o = .bulkMb ∨ o = .bulkGroup)
    (hst : Walk.starts (work k t.1 j) (gl k (work k t.1 j) 128) x o r) (g : Nat) (hg : H.turns t i = g + 1) : Walk.readsView k j (rowEnd k t.1 g) x := by
  have T' := H.st_tape t
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  have hlt := T'.lt H.setup hr
  have past : H.Past t i := fun m hm => here.mono hm.le
  obtain ⟨⟨tail, hun⟩, rest, how, hrest⟩ := hst
  have hc := T'.fetch H.setup hr
  have hsr := srcs_some (fun x => T'.some_ H.setup hr (x := x)) (e := env k d t)
  have hv : Valid (env k d t) (H.st t i) r (H.st t (i + 1)) := (T'.next hr).resolve_right fun hf => by
    have := (hf.of_set hc hsr).1; rw [this] at hun; cases hun
  have nomeet : ¬∃ l o ins, MeetR r l o ins := by
    rintro ⟨l, o', ins, a, b, h⟩
    obtain ⟨st, h1, h2⟩ := bind_getElem_mem h
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    rw [how] at h1
    rcases List.mem_cons.1 h1 with rfl | h1
    · simp at h2
    · rw [hrest _ h1] at h2; simp at h2
  obtain ⟨g', a, hc', F⟩ := stepFacts hv
  rw [hc'] at hc
  have hsv : ∃ u v, step (env k d t) (H.st t i) u v g' a = some (r, H.st t (i + 1)) := by
    unfold Valid at hv; rw [hc'] at hv; exact hv
  obtain ⟨hgd, u, v, hstep⟩ : g'.eval (env k d t) (H.st t i) = some true ∧ ∃ u v, Instr.step (env k d t) (H.st t i) u v a = some (r, H.st t (i + 1)) := by
    rcases post_of_step hsv with ⟨a, b, c, h⟩ | ⟨-, h, -⟩
    · exact ⟨a, b, c, h⟩
    · rw [h] at hun; cases hun
  have hla : line (H.st t i).pc = (g', a) := (Option.some.inj hc).symm
  have hmask : a.mask = none := by
    by_contra h
    obtain ⟨o', ins, h⟩ := F.fires hgd (Option.isSome_iff_ne_none.2 h)
    exact nomeet ⟨_, _, _, h⟩
  have fit := (line_is hlt).fits
  rw [hla] at fit
  obtain ⟨dw, sw, dst, src, sz, mb, cm, gg, rfl⟩ := bulk_only fit hstep how hob hmask
  have h1 := List.all_eq_true.1 boxTab_all _ (List.mem_range.2 hlt)
  rw [hla] at h1
  obtain ⟨e, he, hep⟩ := List.any_eq_true.1 h1
  have hep := Nat.eq_of_beq_eq_true hep
  have hform := List.all_eq_true.1 boxTab_form e he
  rw [hep, hla] at hform
  have hplace : inS (spanOf e.2.2.1) (H.st t i).pc = true → (H.st t i).regs e.2.2.1 = some (work k t.1 e.2.2.2) := fun h =>
    (known_places hlen.le past).get le_rfl rfl _ (box_place he) (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr hlt, h⟩)
  have glb : ∀ q < 4, (env k d t).bytes (.sp .global) 128 128 (work k t.1 q) = some (gl k (work k t.1 q) 128) := fun q hq => H.setup.work_bytes t hq
  have events : ∃ s f, H.X.ev s = .own t (t, i) 0 (.issue o) ∧ H.X.ev f = .unit s ⟨gl k (work k t.1 j) 128, .read .weak (.feed (.map (work k t.1 j))) (x.unit 0 0)⟩ := by
    have h0 : ownAt H.runs t i 0 0 = some (.issue o) := by rw [own_at hr, how]; rfl
    obtain ⟨s0, hs0⟩ := here i le_rfl h0
    obtain ⟨f, s', c', hf, hs', name, hc'⟩ := H.units hs0 hr (u := 0) (i := 0) (b := Walk.descriptor (work k t.1 j) (gl k (work k t.1 j) 128) x) (by rw [hun]; rfl) (x := .issue o) h0
    have hc'' := Walk.read_named (b := c') (l := gl k (work k t.1 j) 128) (v := x.unit 0 0) (u := .feed (.map (work k t.1 j))) hc'
    subst hc''
    exact ⟨s', f, hs', hf⟩
  obtain ⟨s, f, hs, hf⟩ := events
  have same : ∀ {q lm y op}, q < 4 → Walk.starts (work k t.1 q) lm y op r → (j : Nat) = q ∧ o = op := fun {q lm y op} hq h => by
    obtain ⟨⟨tail', h1⟩, rest', h2, -⟩ := h
    rw [hun] at h1; rw [how] at h2
    simp only [Walk.descriptor, List.cons.injEq, Access.mk.injEq, Op.read.injEq, Use.feed.injEq, AsyncOperand.map.injEq, Ev.issue.injEq, and_true, true_and] at h1 h2
    exact ⟨(work_inj (k := k) (c := t.1) (c' := t.1) (o := 0) (o' := 0) j.isLt hq (by decide) (by decide) (by simpa using h1.1.2.1)).2.1, h2.1⟩
  split at hform
  · rename_i dst' sz' r' cs bar hl
    cases hl
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hform
    obtain ⟨⟨⟨rfl, f1⟩, f3⟩, f2⟩ := hform
    obtain ⟨dv, _, _, _, _, hdv, -⟩ := Front.bulk_units hstep
    have hh := (Walk.mapped_head hdv (show TState.val _ _ (.reg _) = _ from hplace f1) (ite_eq_left rfl) (H.setup.workspace_dynamic (p := t) (j := e.2.2.2) (by omega)) (glb _ (by omega)) hstep).1
    obtain ⟨q1, q2⟩ := same (by omega) hh
    have q3 : j ≠ 3 := by rintro rfl; have : ((3 : Fin 4) : Nat) = 3 := rfl; omega
    have hI : inS [(5477, 6341)] (H.st t i).pc = true := by rw [inS_iff] at f2 ⊢; simp at f2 ⊢; omega
    have ha := List.all_eq_true.1 boxTab_acq e he
    have w9 : wp t = 9 := at_loader hlen.le past le_rfl (by rw [inS_iff] at hI ⊢; simp at hI ⊢; omega)
    have ac : H.Acquired t j i := by
      obtain ⟨a0, a1, a2⟩ := acquired_all hlen.le past le_rfl hlt
      rw [hep, ← q1] at ha
      have h3 : (j : Nat) = 0 ∨ (j : Nat) = 1 ∨ (j : Nat) = 2 := by omega
      rcases h3 with h | h | h <;> rw [h] at ha ⊢
      · exact a0 ha
      · exact a1 ha
      · exact a2 ha
    have hL : leads k t := by
      have h := List.all_eq_true.1 boxTab_led e he
      rw [Bool.or_eq_true] at h
      have h := h.resolve_left fun h => by have := Nat.eq_of_beq_eq_true h; omega
      unfold ledBy at h
      split at h
      · rename_i x a m b a' b' c l1 l2 l3
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, d1⟩, d2⟩, cl⟩, le⟩, sd⟩ := h
        have d1 : defsOf a = [e.2.1] := by
          split at d1
          · rename_i h; rw [h, Nat.eq_of_beq_eq_true d1]
          · cases d1
        have d2 : defsOf b = [e.2.1 + 1] := by
          split at d2
          · rename_i h; rw [h, Nat.eq_of_beq_eq_true d2]
          · cases d2
        refine led hlen.le (H.load_well w9 past) e.2.1 l1 l2 l3 d1 d2 cl (by simpa only [Bool.and_eq_true, and_assoc] using sd) le_rfl ?_ hlt
        rw [hep, inS_iff]; simp only [List.mem_singleton, exists_eq_left]
        rw [hep] at le
        exact ⟨Nat.le_of_ble_eq_true le, le_rfl⟩
      · cases h
    exact load_right q3 hL hlen past hI ac hs hob hf hg
  · rename_i r' src' cs hl
    cases hl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hform
    obtain ⟨⟨⟨rfl, f1⟩, f2⟩, f3⟩ := hform
    obtain ⟨_, sv, _, _, _, -, hsv, -⟩ := Front.bulk_units hstep
    have hh := (Walk.mapped_head (show TState.val _ _ (.reg _) = _ from hplace f1) hsv (ite_eq_right (by decide)) (H.setup.workspace_dynamic (p := t) (j := e.2.2.2) (by omega)) (glb _ (by omega)) hstep).1
    obtain ⟨q1, q2⟩ := same (by omega) hh
    obtain rfl : j = 3 := Fin.ext (q1.trans f2)
    subst q2
    exact out_right (List.contains_iff_mem.1 f3) past hlen hs hf hg
  · cases hform

end History
end Lachesis.GatedDelta
