import Kernels.MegaMoeEightGpus.OwnTail
import Kernels.MegaMoeEightGpus.OwnOld

/-! # The first 114,688 bytes of a block's array are safe

They are used twice: by the counts, the pulls, the epilogue's rows and scales and the stages of tokens, and after the block's last barrier but one by the last copies. A lane of the last part passes that barrier and then a proxy fence, line 5804, so the first use is over before all of the second. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **What is asked of a place's first use**, that the last part may use it again: it is safe; a use from another block is in the block's lifetime; each use names the place by the block's array, is generic or fenced by any proxy fence of the block's shared memory; what one unit writes there it does not read; and one that reads and writes names only places used so. -/
structure FirstUse (W : World k C) (c o : Nat) : Prop where
  safe : SafeOld W c o
  life : k.prog.Complete W.X.all → ∀ {e}, Old W e → W.H.Remote e (sm k c o) → W.H.InLifetime (k.κ.val, c) e
  address : ∀ {e}, Old W e → W.H.IsMemOp e → W.H.In e (sm k c o) → W.H.address e = some 0
  fenced : ∀ {e f : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat}, Old W e → W.H.IsMemOp e → W.H.In e (sm k c o) → W.H.ev f = .own t r j (.fence (.proxy (.sp .shared))) → t.1.val = c → W.H.proxy e = .generic ∨ W.H.ProxyFence f f e
  apart : ∀ {a b}, Old W a → Old W b → W.H.Writes a → W.H.Reads b → W.H.In a (sm k c o) → W.H.In b (sm k c o) → a ≠ b → ¬W.H.SameUnit a b
  both : ∀ {e}, Old W e → W.H.Reads e → W.H.Writes e → W.H.In e (sm k c o) → ∀ l, W.H.In e l → ∃ o' < 114688, l = sm k c o'

namespace World
/-- An asynchronous use of one block's shared memory is fenced by any proxy fence there. -/
theorem InSmem.fenced {c : Nat} {e e0 f : W.E} {b : Access Loc W.E .unit} (M : InSmem W c e e0 b) {t : Thread k} {r : k.Th × Nat} {j : Nat} (hf : W.H.ev f = .own t r j (.fence (.proxy (.sp .shared)))) (hc : t.1.val = c) : W.H.ProxyFence f f e := by
  have hfc : W.H.ctaOf f = (k.κ.val, c) := (cta_own hf).trans (by rw [hc])
  refine ProxyFence.shared hf M.proxy (M.cta.trans hfc.symm) fun l hl => ?_
  obtain ⟨o', rfl⟩ := M.mem hl
  exact ⟨(home_sm W c o').2, by rw [hfc]; exact (home_sm W c o').1⟩

/-- **The first use of the warps' places for rows.** -/
theorem row_early (TN : ToldAll W) (F : Fetched W) {c o : Nat} (h1 : 1536 ≤ o) (h2 : o < 30720) : FirstUse W c o where
  safe := row_old TN F c o h1 h2
  life := fun _ _ h ⟨hm, hl, _, hno⟩ => by
    obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F h hm hl h1 h2
    obtain ⟨-, y, he0⟩ := U.at_
    refine (hno ?_).elim
    rw [(home_sm W c o).1]; unfold Exec.originCta; rw [U.mem.ev]; exact (cta_own he0).trans (by rw [U.cta])
  address := fun h hm hl => by obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F h hm hl h1 h2; exact U.mem.address
  fenced := fun h hm hl hf hc => by obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F h hm hl h1 h2; exact .inr (InSmem.fenced U.mem hf hc)
  apart := fun h h' hw hr hl hl' _ hsu => by
    obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F h (.inr hw) hl h1 h2
    obtain ⟨wr', e0', t', i', b', V⟩ := row_use TN F h' (.inl hr) hl' h1 h2
    obtain rfl := U.writes.1.1 hw
    obtain rfl := V.writes.2.1 hr
    have hu := U.how; have hv := V.how
    simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
    obtain ⟨i0, g1, g2⟩ := hsu
    simp only [Exec.issueOf, U.mem.ev, V.mem.ev, Option.some.injEq] at g1 g2
    subst g1; subst g2
    rw [hu.2.1] at hv
    cases hv.2.1
  both := fun h hr hw hl => by
    obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F h (.inl hr) hl h1 h2
    have := U.writes.1.1 hw; have := U.writes.2.1 hr; simp_all

/-- **The first use is before the second**: the barrier brings it to the lane, whose proxy fence covers both. -/
theorem old_late {c o i n : Nat} {wr : Bool} {a e : W.E} {t : Thread k} (H : FirstUse W c o) (ha : Old W a) (hm : W.H.IsMemOp a) (hl : W.H.In a (sm k c o)) (U : LateUse W c o wr e t i n) (hne : a ≠ e) : W.H.Cause a e := by
  have T := W.way t
  obtain ⟨h1, h2, -, e1, y, he1, htc, hroot⟩ := U.own
  have hin : within [(5804, 6483)] (W.st t i).pc = true := by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
    change 5804 ≤ W.pc t i ∧ W.pc t i < 6483; omega
  have hlt : (W.st t i).pc < tlen := by change W.pc t i < tlen; unfold tlen; omega
  obtain ⟨j, j1, j2, -⟩ := T.since_dom c5803 U.lt.le hin hlt
  have j2 : W.pc t j = 5803 := j2
  have tb : ∀ q < 6483, 5804 ≤ q → tab [(0, 5804, 0), (5804, 6483, 1), (6483, 6486, 0), (6487, 6502, 0)] q = some (1 : Int) := fun q g1 g2 => by
    simp only [tab, List.find?, show (Nat.ble 0 q && Nat.blt q 5804) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 5804 q && Nat.blt q 6483) = true from by rw [ble_dec, blt_dec]; simp; omega]; rfl
  have one := T.pot x5803 U.lt.le hlt (tb _ (by change W.pc t i < 6483; omega) (by change 5804 ≤ W.pc t i; omega))
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at one
  have j3 : W.pc t (j + 1) = 5804 := by
    have hj : j < (W.runs t).length := j1.trans U.lt
    rcases T.goes hj with g | ⟨g, -⟩
    · have hj1 := T.pc_in (i := j + 1) (by have := U.lt; omega)
      rw [g] at hj1; exact absurd hj1 (Nat.lt_irrefl _)
    · rw [show (W.st t j).pc = 5803 from j2, tail_meet.2.2.2, List.mem_singleton] at g; exact g
  have hji : j + 1 < i := by
    rcases Nat.lt_or_eq_of_le (show j + 1 ≤ i from j1) with h | h
    · exact h
    · rw [h] at j3; omega
  have onef : cnt (W.st t) 5803 (j + 1) = 1 := by
    have g1 := T.cnt_mono (K := 5803) hji.le
    have g2 : cnt (W.st t) 5803 (j + 1) = cnt (W.st t) 5803 j + 1 := by simp only [cnt, show (W.st t j).pc = 5803 from j2, ite_true]
    omega
  obtain ⟨f, hf⟩ := fence_there he1 hji ((congrArg line j3).trans tail_fences.2)
  have cf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
  have hof := H.safe.over ha hm hl U.cta U.warp onef hf cf
  have hS : W.H.Surfaces a f := (H.fenced ha hm hl hf U.cta).imp id .inl
  have hp := path hf he1 (.inl hji) cf htc
  have ad := (H.address ha hm hl).trans U.address.symm
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, -, fp, v, he, -⟩ := h
    rcases hroot with rfl | hroot
    · exact .inl (ProxyPreserved.cross hne hof hS (.inl (proxy_own he (by simp))) hp ad)
    · simp [Exec.issueOf, he] at hroot
  · simp only [ite_true] at h
    obtain ⟨-, -, e0, b, he0, M, -⟩ := h
    obtain rfl : e1 = e0 := by
      rcases hroot with rfl | hroot
      · rw [M.ev] at he1; cases he1
      · simpa [Exec.issueOf, M.ev, eq_comm] using hroot
    exact .inl (ProxyPreserved.cross hne hof hS (.inr (InSmem.fenced M hf U.cta)) (hp.trans (IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, M.ev, M.obj], by simp [Exec.issueOf, M.ev]⟩)) ad)

/-- Whose an event is. -/
theorem of_any {e : W.E} (h : ¬W.H.IsInit e) (hl : ∃ c o, W.H.In e (sm k c o)) : ∃ t i, W.Of e t i := by
  obtain ⟨c, o, hl⟩ := hl
  rw [sm_def] at hl
  rcases mine hl (by intro _ _ h; cases h) with ⟨v, h'⟩ | ⟨t, -, ⟨i, j, x, hev, -⟩ | ⟨i0, b, n0, x0, hev, hlb, -⟩⟩
  · exact absurd ⟨_, _, h'⟩ h
  · exact ⟨t, i, e, j, x, hev, .inl rfl⟩
  · obtain ⟨t, n, u, j, rc, b0, x, -, -, h4, -⟩ := unit_pos hev (.inl ⟨_, hlb⟩)
    exact ⟨t, n, i0, _, _, h4, .inr (by simp [Exec.issueOf, hev])⟩

/-- **What is written there is a number**, by the last copies as before them. -/
theorem low_num (TN : ToldAll W) (F : Fetched W) {c : Nat} (H : ∀ o < 114688, FirstUse W c o) : ∀ e : W.E, ¬W.H.IsInit e → W.H.Writes e → (∃ o < 114688, W.H.In e (sm k c o)) → ∃ n, W.H.wv e = .num n := by
  intro e
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => ¬W.H.IsInit e → W.H.Writes e → (∃ o < 114688, W.H.In e (sm k c o)) → ∃ n, W.H.wv e = .num n) (fun e ih hi hw ⟨o, ho, hl⟩ => ?_) e
  obtain ⟨t, i, hof⟩ := of_any hi ⟨c, o, hl⟩
  by_cases h0 : cnt (W.st t) 5803 i = 0
  swap
  · obtain ⟨wr, n, U⟩ := late_use TN F hof h0 (.inr hw) hl ho
    obtain rfl := U.writes.1.1 hw
    have h := U.how
    simp only [ite_true] at h
    obtain ⟨-, -, e0, b, -, M, r, hb, n, hn⟩ := h
    have hev := M.ev
    rcases b with ⟨fp, op⟩
    subst hb
    exact ⟨n, by simp only [Exec.wv, hev, Exec.acc?]; exact hn⟩
  have hold : Old W e := ⟨t, i, hof, h0⟩
  refine ((H o ho).safe.data hold (.inr hw) hl).2.2 hw fun hr => (W.ha.wf.rv_wf e hr).number fun w l hrf => ?_
  obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨o', ho', rfl⟩ := (H o ho).both hold hr hw hl _ hl2
  by_cases hiw : W.H.IsInit w
  · exact init_sm hiw hl1
  · obtain ⟨n, hn⟩ := ih w (.single (.inr (.inr ⟨_, hrf⟩))) hiw hiw hw' ⟨_, ho', hl1⟩
    rw [hn]; rfl

/-- **The first 114,688 bytes of a block's array are safe.** -/
theorem front_of (TN : ToldAll W) (F : Fetched W) (E : ∀ c, ∀ o < 114688, FirstUse W c o) : SafeSm W 0 114688 := by
  intro c o _ ho
  have H := E c o ho
  have two : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm k c o) → Old W e ∨ ∃ wr t i n, LateUse W c o wr e t i n := fun {e} hi hm hl => by
    obtain ⟨t, i, hof⟩ := of_any hi ⟨c, o, hl⟩
    by_cases h0 : cnt (W.st t) 5803 i = 0
    · exact .inl ⟨t, i, hof, h0⟩
    · obtain ⟨wr, n, U⟩ := late_use TN F hof h0 hm hl ho
      exact .inr ⟨wr, t, i, n, U⟩
  have num : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.Writes e → W.H.In e (sm k c o) → ∃ n, W.H.wv e = .num n := fun hi hw hl => low_num TN F (E c) _ hi hw ⟨o, ho, hl⟩
  obtain ⟨hh, hsp⟩ := home_sm W c o
  refine ⟨fun {a b} hne hw hm hia hib hla hlb hsu => ?_, fun {r w} hr hir hob hlr hw hlw => ?_, fun hF {e} hi hm hl op hop => ?_, fun {a b} hco _ hob hwo hib hla hlb => ?_, fun _ _ _ _ _ _ => by rw [hsp]; decide, fun hd {e} hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · rcases two hia (.inr hw) hla with A | ⟨wr, t, i, n, U⟩ <;> rcases two hib hm hlb with B | ⟨wr', t', i', n', V⟩
    · refine H.safe.order A B hne hw hm hla hlb fun h => ?_
      have hop := hsu h
      have hr : W.H.Reads b := by
        unfold Exec.operand? at hop
        unfold Exec.Reads
        cases hacc : W.H.acc? b with
        | none => rw [hacc] at hop; cases hop
        | some x => rcases x with ⟨fp, op⟩; rw [hacc] at hop; cases op <;> first | (simp [Op.reads]; done) | (simp [Op.operand?] at hop; done)
      exact H.apart A B hw hr hla hlb hne h
    · exact .inr (.inl (old_late H A (.inr hw) hla V hne))
    · exact .inr (.inr (.inl (old_late H B hm hlb U hne.symm)))
    · exact .inr ((U.order TN V hne (U.writes.1.1 hw)).imp_right .inl)
  · by_cases hiw : W.H.IsInit w
    · obtain ⟨x, hxw, hxi, hxl, hxr, hc⟩ : ∃ x, W.H.Writes x ∧ ¬W.H.IsInit x ∧ W.H.In x (sm k c o) ∧ x ≠ r ∧ W.H.Cause x r := by
        rcases two hir (.inl hr) hlr with A | ⟨wr, t, i, n, U⟩
        · obtain ⟨x, -, g1, g2, g3, g4, g5⟩ := H.safe.cover A hr hlr
          exact ⟨x, g1, g2, g3, g4, g5⟩
        · obtain rfl := U.writes.2.1 hr
          obtain ⟨x, t', i', V, g1, g2, g3⟩ := U.covered TN F ho
          have hw := V.writes.1.2 rfl
          refine ⟨x, hw, ?_, g1, g2, g3⟩
          obtain ⟨-, -, -, _, _, g4, -, rfl | g5⟩ := V.own
          · exact not_init_own g4
          · obtain ⟨b, hb⟩ := issue_unit g5; rintro ⟨_, _, h⟩; rw [hb] at h; cases h
      exact .inr (.inr ⟨x, hxw, hxl, W.ha.wf.co_init _ _ hiw hxw ⟨_, hlw, hxl⟩ (by rintro rfl; exact hxi hiw), hxr, hc⟩)
    · exact .inl (num hiw hw hlw)
  · rcases two hi hm hl with A | ⟨wr, t, i, n, U⟩
    · obtain ⟨g1, g2, -⟩ := H.safe.data A hm hl
      exact g2 op hop fun hr => hF.value W.ha hr g1
    · have h := U.how
      cases wr
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨-, -, fp, v, he, -⟩ := h
        have D := Data.read he
        exact D.2.2 op hop fun hr => hF.value W.ha hr D.1
      · simp only [ite_true] at h
        obtain ⟨-, -, e0, b, -, M, r, hb, -⟩ := h
        have hev := M.ev
        rcases b with ⟨fp, op'⟩
        subst hb
        have D := Data.copy hev
        exact D.2.2 op hop fun hr => hF.value W.ha hr D.1
  · by_cases hia : W.H.IsInit a
    · rw [init_sm hia hla] at hob; cases hob
    · obtain ⟨n, hn⟩ := num hia (W.ha.wf.co_wf _ _ hco).1 hla
      rw [hn] at hob; cases hob
  · obtain ⟨hm, hl, hs, hno⟩ := id hr
    rcases two hr.not_init hm hl with A | ⟨wr, t, i, n, U⟩
    · rw [hh]; exact H.life hd A hr
    · exfalso
      refine hno ?_
      rw [hh]
      obtain ⟨-, -, -, e1, y, he1, -, rfl | hroot⟩ := U.own
      · unfold Exec.originCta; rw [he1]; exact (cta_own he1).trans (by rw [U.cta])
      · obtain ⟨b, hb⟩ := issue_unit hroot
        unfold Exec.originCta; rw [hb]; exact (cta_own he1).trans (by rw [U.cta])
  · obtain ⟨n, hn⟩ := num hi hw hl
    rw [hn]; rfl
end World
end Lachesis.MegaMoeEightGpus
