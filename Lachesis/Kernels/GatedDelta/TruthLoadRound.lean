import Kernels.GatedDelta.TruthBox

/-! # The round of a loader's copy

A copy of the elected lane of warp 9 comes after all the edits that the lane made before the barrier of the lap,
and what the lane edits later comes after the copy has read the map. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The lines of the acquires, the register of the address in each. -/
def acqReg (p : Nat) : Nat := match p with
  | 5556 | 5789 | 5915 => 2303 | 5518 => 6568 | 5756 => 6482 | 5875 => 6860 | 5594 => 6632 | 5823 => 6821 | 5955 => 6926 | _ => 0

namespace History
variable {H : History k d} {t L : Thread k} {n i j m b : Nat} {r : Rec} {q : Fin 4}

/-- A copy's read of its map is before what comes after a wait for the reads of its group. -/
theorem before_edit_read {x s c w f : H.E} {i j m D : Nat} {o : AsyncOp} {v : Val} {ls : List Loc} (gx : H.X.proxy x = .generic) (hs : H.X.ev s = .own t (t, i) 0 (.issue o)) (hob : o.bulk = true)
    (hf : H.X.ev f = .unit s ⟨ls, .read .weak (.feed (.map D)) v⟩) (hc : H.X.ev c = .own t (t, j) 0 (.commitGroup true)) (hw : H.X.ev w = .own t (t, m) 0 (.asyncWait (.groupRead 0))) (hij : i < j) (hjm : j < m)
    (path : H.X.BasePath w x) : H.X.Cause f x := by
  have pf : H.X.proxy f = .tensormap := by simp [Exec.proxy, hf, Op.operand?]
  have ne : f ≠ x := by rintro rfl; rw [gx] at pf; cases pf
  have is : H.X.issueOf f = some s := by simp [Exec.issueOf, hf]
  have op : H.X.asyncOp s = some o := by simp [Exec.asyncOp, hs]
  have done : H.X.CompletedBy f w := by
    refine ⟨by simp [Exec.obj, Exec.acc?, hf, Op.obj], .inr ⟨s, o, ⟨is, op⟩, ?_⟩⟩
    unfold Exec.TrackedByArm
    rw [hw]
    exact ⟨.inr pf, ⟨c, H.po hs hc (.inl hij), by simp [Exec.IsCommitGroup, hc], H.po hc hw (.inl hjm)⟩, by simp [Exec.operand?, Exec.acc?, hf, Op.operand?]⟩
  exact .inl ⟨ne, .inr ⟨w, done.reach, .inr (.inr (.inr ⟨⟨s, is, by simp [op, hob]⟩, done, .inl pf⟩)), .inl ⟨gx, .inl ⟨by simp, path.along f⟩⟩⟩⟩

/-- The generic accesses of a map's lane. -/
theorem own_acc (hs : H.Seeds L q j ∨ H.Edits L q j) {e : H.E} {p z} (he : H.X.ev e = .own L (L, j) p z) : H.X.proxy e = .generic ∧ H.X.tcgen05 e = false := by
  rcases hs with hs | hs
  · obtain ⟨_, -, rfl, rfl⟩ := seed_own hs he
    exact ⟨by simp [Exec.proxy, he], by simp [Exec.tcgen05, he]⟩
  · obtain ⟨_, _, rfl, rfl⟩ := edit_own hs he
    exact ⟨by simp [Exec.proxy, he], by simp [Exec.tcgen05, he]⟩

/-- Once in the lap's work, the lane has passed the lap's barrier. -/
theorem in_lap (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hlt : (H.st t i).pc < Site.length) (hI : inS [(5477, 6341)] (H.st t i).pc = true) :
    ∃ b < i, (H.st t b).pc = 5476 ∧ (H.st t (b + 1)).pc = 5477 ∧ ∀ j, b < j → j ≤ i → inS [(5477, 6341)] (H.st t j).pc = true := by
  have T := H.st_tape t
  obtain ⟨b, h1, h2, h3⟩ := since (H := H) (t := t) (I := [(5477, 6341)]) (X := [(5476, 5477), (5410, 6337)]) (by decide +kernel) (by decide) (hi.trans hn) hlt hI
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
  rcases h2 with h2 | ⟨hp, hq⟩
  · exact ⟨b, h1, h2.1, h2.2, h3⟩
  · exfalso
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := b) (by omega)
    obtain ⟨v, -, a, b', c⟩ := load_rows hn past (i := b) (by omega) (T.lt H.setup hr) (by rw [hp]; rfl)
    have := load_goes (H := H) (t := t) hn b (by omega) (T.lt H.setup hr) (by rw [hp]; rfl) ⟨v / 32, by omega, by simp only [num, b', Option.getD_some], by simp only [num, c, Option.getD_some]⟩ _ (List.mem_singleton.2 rfl) (by rw [hp]; show inS (spanOf 6500) 5410 = true; decide +kernel)
    have := falls hr hp rfl this
    rw [hq, hp] at this; cases this

theorem acq_ev {p : Nat} (hi : i < (H.runs t).length) (past : H.Past t (i + 1)) (hq : q ≠ 3) (hp : (H.st t i).pc = p) (hm : p ∈ acquires q) : ∃ g, H.X.ev g = .own t (t, i) 0 (.fence (.tmapAcquire (work k t.1 q))) := by
  have go : ∀ {x}, line p = (none, .tmapAcquire (.disp x 64 (0 : Nat))) → (H.st t i).regs x = some (work k t.1 q) → ∃ g, H.X.ev g = .own t (t, i) 0 (.fence (.tmapAcquire (work k t.1 q))) := fun {x} hl hv =>
    act (H := H) (t := t) hi past hp (z := (H.st t i).adv) hl fun _ _ => by
      have b1 := (H.setup.work_bounds t.1.isLt (j := q) q.isLt)
      have b2 := H.setup.below .work
      simp only [Instr.step, disp_val hv (show work k t.1 q + 0 < 2 ^ 64 by omega), Nat.add_zero, Option.bind_eq_bind, Option.bind_some]
      rw [H.setup.glBytes t (H.setup.buffer .work) b1.1 b1.2.1 (by decide) (by decide) (Nat.mod_one _)]
      rfl
  have K := (known_places (H := H) (t := t) (n := i) hi.le (past.mono (by omega)))
  have h3 : (q : Nat) = 0 ∨ (q : Nat) = 1 ∨ (q : Nat) = 2 := by have := q.isLt; have : (q : Nat) ≠ 3 := fun h => hq (Fin.ext h); omega
  rcases h3 with h | h | h <;> rw [h] at hm go ⊢ <;> simp only [acquires, List.mem_cons, List.not_mem_nil, or_false] at hm <;> rcases hm with rfl | rfl | rfl
  · exact go (x := 2303) rfl (K.get le_rfl hp 2303 rfl (by decide +kernel))
  · exact go (x := 2303) rfl (K.get le_rfl hp 2303 rfl (by decide +kernel))
  · exact go (x := 2303) rfl (K.get le_rfl hp 2303 rfl (by decide +kernel))
  · exact go (x := 6568) rfl (K.get le_rfl hp 6568 rfl (by decide +kernel))
  · exact go (x := 6482) rfl (K.get le_rfl hp 6482 rfl (by decide +kernel))
  · exact go (x := 6860) rfl (K.get le_rfl hp 6860 rfl (by decide +kernel))
  · exact go (x := 6632) rfl (K.get le_rfl hp 6632 rfl (by decide +kernel))
  · exact go (x := 6821) rfl (K.get le_rfl hp 6821 rfl (by decide +kernel))
  · exact go (x := 6926) rfl (K.get le_rfl hp 6926 rfl (by decide +kernel))

/-- **The round of a loader's copy.** -/
theorem load_round {f s : H.E} {v : Val} {o : AsyncOp} (hq : q ≠ 3) (hL : leads k t) (hlen : i < (H.runs t).length) (past : H.Past t i) (hI : inS [(5477, 6341)] (H.st t i).pc = true) (ac : H.Acquired t q i)
    (hs : H.X.ev s = .own t (t, i) 0 (.issue o)) (hob : o = .bulkMb ∨ o = .bulkGroup)
    (hf : H.X.ev f = .unit s ⟨gl k (work k t.1 q) 128, .read .weak (.feed (.map (work k t.1 q))) v⟩) :
    ∃ b < i, (H.st t b).pc = 5476 ∧ (∀ j, b < j → j ≤ i → inS [(5477, 6341)] (H.st t j).pc = true) ∧
      (∀ j < b, H.Seeds t q j ∨ H.Edits t q j → ∀ e p z, H.X.ev e = .own t (t, j) p z → e ≠ f ∧ H.X.Cause e f) ∧
      ∀ j, b ≤ j → H.Seeds t q j ∨ H.Edits t q j → ∀ e p z, H.X.ev e = .own t (t, j) p z → H.X.Cause f e := by
  have T := H.st_tape t
  have hlt := T.lt H.setup (List.getElem?_eq_getElem hlen)
  obtain ⟨b, h1, h2, h3, h4⟩ := in_lap hlen.le past le_rfl hlt hI
  have w9 : wp t = 9 := at_loader hlen.le past le_rfl (by rw [inS_iff] at hI ⊢; simp at hI ⊢; omega)
  have tco : o.tcgen05 = false := by rcases hob with rfl | rfl <;> rfl
  have obk : o.bulk = true := by rcases hob with rfl | rfl <;> rfl
  refine ⟨b, h1, h2, h4, fun j hj hs' e p z he => ?_, fun j hj hs' e p z he => ?_⟩
  · obtain ⟨g1, g2⟩ := own_acc hs' he
    obtain ⟨a, a1, a2, a3⟩ := ac
    have a4 : b < a := by
      by_contra h
      have := a3 b (by omega) h1.le
      rw [h2] at this; cases this
    have a5 : b + 1 < a := by
      rcases (show b + 1 ≤ a by omega).lt_or_eq with h | h
      · exact h
      · rw [← h, h3] at a2
        have : ∀ q : Fin 4, 5477 ∉ acquires q := by decide
        exact (this _ a2).elim
    obtain ⟨x, hx⟩ := act (H := H) (t := t) (i := b + 1) (by omega) (past.mono (by omega)) h3 (a := .fence (.tmapRelease none)) rfl (fun _ _ => rfl)
    obtain ⟨g, hg⟩ := acq_ev (H := H) (t := t) (i := a) (by omega) (past.mono (by omega)) hq rfl a2
    exact edit_before g1 hx hg hs tco hf a5 a1 (ord he hx (by omega) g2 (by simp [Exec.tcgen05, hx]))
  · obtain ⟨g1, g2⟩ := own_acc hs' he
    have hjl : j < (H.runs t).length := by rcases hs' with h | h <;> exact h.2.2
    have pastj := H.past_of he
    have hltj := T.lt H.setup (List.getElem?_eq_getElem hjl)
    have rgn : 5420 ≤ (H.st t j).pc ∧ (H.st t j).pc ≤ 5475 := by
      rcases hs' with hs' | hs'
      · exfalso
        have h1 := (lines9 hq hs'.2.1).1 hs'.1
        have := left (H := H) (t := t) (I := [(0, 5358)]) (by decide +kernel) (i := b) (j := j) (by rw [h2]; rfl) hj hjl.le hltj
        rw [← Bool.not_eq_true, inS_iff] at this; simp at this; omega
      · exact (lines9 hq hs'.2.1).2 hs'.1
    have hbj : b < j := by
      rcases hj.lt_or_eq with h | rfl
      · exact h
      · omega
    obtain ⟨j3, c1, c2, c3⟩ := since (H := H) (t := t) (I := [(5417, 5476)]) (X := [(5416, 5417)]) (by decide +kernel) (by decide) hjl.le hltj (by rw [inS_iff]; simp; omega)
    simp only [List.mem_singleton, Prod.mk.injEq] at c2
    have c4 : b < j3 := by
      by_contra h
      have := c3 (b + 1) (by omega) (by omega)
      rw [h3] at this; cases this
    have hlt3 := T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := j3) (by omega))
    obtain ⟨j4, e1, e2, e3⟩ := since (H := H) (t := t) (I := [(5411, 5416)]) (X := [(5410, 5411)]) (by decide +kernel) (by decide) (i := j3) (by omega) hlt3 (by rw [c2.1]; rfl)
    simp only [List.mem_singleton, Prod.mk.injEq] at e2
    have e4 : b < j4 := by
      by_contra h
      have := e3 (b + 1) (by omega) (by omega)
      rw [h3] at this; cases this
    have e5 : i < j4 := by
      by_contra h
      have := h4 j4 e4 (by omega)
      rw [e2.1] at this; cases this
    have tu := in_turn (H := H) (t := t) (n := j) hjl.le e2.2 e1 (by omega) c2.1 (by decide) [5413] (by decide +kernel) fun x hx _ _ => known_leds hjl.le (H.load_well w9 pastj) hL x (by simp at hx ⊢; omega)
    obtain ⟨t1, t2⟩ := tu 3 (by omega)
    obtain ⟨t3, t4⟩ := tu 4 (by omega)
    obtain ⟨c, hc⟩ := act (H := H) (t := t) (by omega) (pastj.mono (by omega)) t2 (a := .groupCommit true) rfl (fun _ _ => rfl)
    obtain ⟨w, hw⟩ := act (H := H) (t := t) (by omega) (pastj.mono (by omega)) t4 (a := .asyncWait (.groupRead 0)) rfl (fun _ _ => rfl)
    exact before_edit_read g1 hs obk hf hc hw (by omega) (by omega) (ord hw he (by omega) (by simp [Exec.tcgen05, hw]) g2)

/-- The length that the last edit of a map before a record put in it. -/
theorem dimAt_last {j v : Nat} (hj : j < b) (he : H.Edits L q j) (hd : isDim (H.st L j).pc = true) (hv : H.num L j (dimReg (H.st L j).pc) = v)
    (no : ∀ m, j < m → m < b → H.Edits L q m → isDim (H.st L m).pc = true → False) : H.dimAt L q b = v := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases (show j ≤ b by omega).lt_or_eq with h | rfl
    · rw [dimAt, ite_eq_right fun h' => no b h (by omega) h'.1 h'.2]
      exact ih h fun m h1 h2 => no m h1 (by omega)
    · rw [dimAt, ite_eq_left ⟨he, hd⟩, hv]

theorem turns_still {a : Nat} : ∀ {b}, a ≤ b → (∀ j, a ≤ j → j < b → Tree.published (H.st t j).pc = false) → H.turns t b = H.turns t a
  | 0, h, _ => by rw [show a = 0 by omega]
  | b + 1, h, no => by
    rcases h.lt_or_eq with h | rfl
    · rw [turns, no b (by omega) (by omega), turns_still (by omega) fun j h1 h2 => no j h1 (by omega)]; rfl
    · rfl

theorem dims9 : ∀ q : Fin 4, q ≠ 3 → ∃ p, 5420 ≤ p ∧ p ≤ 5475 ∧ p ∈ editLines ∧ lineMap p = q ∧ isDim p = true ∧ ∀ p' ∈ editLines, lineMap p' = q → isDim p' = true → p' = p := by
  intro q hq
  have key : ∀ q : Fin 3, let p := [5423, 5442, 5461][q]; 5420 ≤ p ∧ p ≤ 5475 ∧ p ∈ editLines ∧ lineMap p = q.castSucc ∧ isDim p = true ∧ ∀ p' ∈ editLines, lineMap p' = q.castSucc → isDim p' = true → p' = p := by decide +kernel
  exact ⟨_, key ⟨q, by have := q.isLt; have : (q : Nat) ≠ 3 := fun h => hq (Fin.ext h); omega⟩⟩

/-- **At the lap's barrier each of the loader's maps has the length of the task at hand.** -/
theorem load_last (hq : q ≠ 3) (hL : leads k t) (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hb : b < n) (hp : (H.st t b).pc = 5476) : H.dimAt t q b = rowEnd k t.1 (H.turns t b) := by
  have T := H.st_tape t
  have w9 : wp t = 9 := at_loader hn past hb.le (by rw [hp]; rfl)
  have hltb := T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := b) (by omega))
  obtain ⟨s, h1, h2, h3⟩ := since (H := H) (t := t) (I := [(5417, 5476)]) (X := [(5416, 5417)]) (by decide +kernel) (by decide) (i := b) (by omega) hltb (by rw [hp]; rfl)
  simp only [List.mem_singleton, Prod.mk.injEq] at h2
  have tu := in_turn (H := H) (t := t) (n := n) hn h2.2 h1 hb.le hp (by decide) [5419, 5438, 5457] (by decide +kernel) fun x hx _ _ => known_leds hn (H.load_well w9 past) hL x (by simp at hx ⊢; omega)
  obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := dims9 q hq
  obtain ⟨t1, t2⟩ := tu (p - 5417) (by omega)
  obtain ⟨-, te⟩ := tu (5476 - 5417) (by omega)
  rw [show 5417 + (p - 5417) = p by omega] at t2
  have eb : s + 1 + (5476 - 5417) = b := by
    obtain ⟨u1, u2⟩ := tu (5476 - 5417) (by omega)
    rcases u1.lt_or_eq with h | h
    · exfalso
      have hr := List.getElem?_eq_getElem (l := H.runs t) (i := s + 1 + (5476 - 5417)) (by omega)
      have h9 := T.on' H.setup hr (by rw [u2]; rfl) (T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := s + 1 + (5476 - 5417) + 1) (by omega)))
      have := h3 _ (show s < s + 1 + (5476 - 5417) + 1 by omega) (by omega)
      rw [h9, u2] at this; cases this
    · exact h
  have he : H.Edits t q (s + 1 + (p - 5417)) := ⟨by rw [t2]; exact p3, by rw [t2]; exact p4, by omega⟩
  obtain ⟨v, a1, a2, a3⟩ := load_dim hn past (i := s + 1 + (p - 5417)) (by omega) hq he (by rw [t2]; exact p5)
  have still : ∀ j, s < j → j < b → Tree.published (H.st t j).pc = false := fun j j1 j2 => by
    obtain ⟨u1, u2⟩ := tu (j - (s + 1)) (by omega)
    rw [show s + 1 + (j - (s + 1)) = j by omega] at u2
    rw [u2]; simp [Tree.published]; omega
  have tb := turns_still (H := H) (t := t) (a := s + 1 + (p - 5417)) (b := b) t1 fun j j1 j2 => still j (by omega) j2
  have := (load_laps hn past (s + 1 + (p - 5417)) (by omega) (T.lt H.setup (List.getElem?_eq_getElem (by omega)))).1 (by rw [t2, inS_iff]; simp; omega)
  rw [a1, ← tb] at this; cases this
  refine dimAt_last (j := s + 1 + (p - 5417)) (by omega) he (by rw [t2]; exact p5) a3 fun m m1 m2 hm hd => ?_
  obtain ⟨u1, u2⟩ := tu (m - (s + 1)) (by omega)
  rw [show s + 1 + (m - (s + 1)) = m by omega] at u2
  have := p6 _ hm.1 hm.2.1 hd
  omega

end History
end Lachesis.GatedDelta
