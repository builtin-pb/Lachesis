import Kernels.MegaMoe.OwnEarly

/-! # The first 65,536 bytes of a block's array are safe

They are used twice: by the tasks and the pulls, and after the block's last barrier but one by the last copy. A lane of the last copy passes that barrier and then a proxy fence, line 5431, so the first use is over before all of the second. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- **The first use is before the second**: the barrier brings it to the lane, whose proxy fence covers both. -/
theorem old_late (TN : Totals W N) {c o i : Nat} {wr : Bool} {a e : W.E} {t : Thread k} (H : SafeOld W c o) (ha : Old W a) (hm : W.H.IsMemOp a) (hl : W.H.In a (sm c o)) (ho : o < 65536) (U : LateUse W c o wr e t i) (hne : a ≠ e) : W.H.Cause a e := by
  have T := W.way t
  obtain ⟨h1, h2, e1, y, he1, htc, hroot⟩ := U.own
  have hin : within [(5431, 5873)] (W.st t i).pc = true := by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
    change 5431 ≤ W.pc t i ∧ W.pc t i < 5873; omega
  obtain ⟨j, j1, j2, -⟩ := T.since_dom c5430 U.lt.le hin (T.pc_lt U.lt)
  have j2 : W.pc t j = 5430 := j2
  have tb : ∀ q < 5873, 5431 ≤ q → tab [(0, 5431, 0), (5431, 5873, 1), (5873, 5923, 0), (5924, 5929, 0)] q = some (1 : Int) := fun q g1 g2 => by
    simp only [tab, List.find?, show (Nat.ble 0 q && Nat.blt q 5431) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 5431 q && Nat.blt q 5873) = true from by rw [ble_dec, blt_dec]; simp; omega]; rfl
  have one := T.pot x5430 U.lt.le (T.pc_lt U.lt) (tb _ (by change W.pc t i < 5873; omega) (by change 5431 ≤ W.pc t i; omega))
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at one
  have j3 : W.pc t (j + 1) = 5431 := by
    have hj : j < (W.runs t).length := j1.trans U.lt
    rcases T.goes hj with g | ⟨g, -⟩
    · have hj1 := T.pc_lt (i := j + 1) (by have := U.lt; omega)
      rw [g] at hj1; exact absurd hj1 (Nat.lt_irrefl _)
    · rw [show (W.st t j).pc = 5430 from j2, ldLd_lines.2.2.2.2.2.2, List.mem_singleton] at g; exact g
  have hji : j + 1 < i := by
    rcases Nat.lt_or_eq_of_le (show j + 1 ≤ i from j1) with h | h
    · exact h
    · rw [h] at j3; omega
  have onef : cnt (W.st t) 5430 (j + 1) = 1 := by
    have g1 := T.cnt_mono (K := 5430) hji.le
    have g2 : cnt (W.st t) 5430 (j + 1) = cnt (W.st t) 5430 j + 1 := by simp only [cnt, show (W.st t j).pc = 5430 from j2, ite_true]
    omega
  obtain ⟨f, hf⟩ := fence_there he1 hji ((congrArg line j3).trans ldLd_lines.2.2.1)
  have cf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
  have hof := H.over ha hm hl U.cta U.warp onef hf cf
  have hS : W.H.Surfaces a f := (old_fenced TN ha hm hl ho hf U.cta).imp id .inl
  have hp := path hf he1 (.inl hji) cf htc
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, fp, v, he⟩ := h
    rcases hroot with rfl | hroot
    · exact .inl (ProxyPreserved.cross hne hof hS (.inl (proxy_own he (by simp))) hp)
    · simp [Exec.issueOf, he] at hroot
  · simp only [ite_true] at h
    obtain ⟨-, e0, b, he0, M, -⟩ := h
    obtain rfl : e1 = e0 := by
      rcases hroot with rfl | hroot
      · rw [M.ev] at he1; cases he1
      · simpa [Exec.issueOf, M.ev, eq_comm] using hroot
    have hfc : W.H.ctaOf f = c := (cta_own hf).trans U.cta
    refine .inl (ProxyPreserved.cross hne hof hS (.inr (ProxyFence.shared hf M.proxy (M.cta.trans hfc.symm) fun l hl => ?_)) (hp.trans (IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, M.ev, M.obj], by simp [Exec.issueOf, M.ev]⟩)))
    obtain ⟨o', rfl⟩ := M.fp l (by unfold Exec.In Exec.fp at hl; rw [M.ev] at hl; exact hl)
    exact ⟨(home_sm W c o').2.1, by rw [hfc]; exact (home_sm W c o').1⟩

/-- **The first 65,536 bytes of a block's array are safe**, if the results are, from which the last copy takes its rows. -/
theorem safe_front (hx : (k.prog d).Executes W.runs W.H) (TN : Totals W N) (R : SafeBuf W 300532992 371311872) : SafeSm W 0 65536 := by
  intro c o _ ho
  have H := all_old hx TN c o ho
  have two : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm c o) → Old W e ∨ ∃ wr t i, LateUse W c o wr e t i := fun {e} hi hm hl => by
    obtain ⟨t, i, hof⟩ := of_any hi
    by_cases h0 : cnt (W.st t) 5430 i = 0
    · exact .inl ⟨t, i, hof, h0⟩
    · obtain ⟨wr, U⟩ := late_use TN R hof h0 hi hm hl ho
      exact .inr ⟨wr, t, i, U⟩
  have num : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.Writes e → W.H.In e (sm c o) → ∃ n, W.H.wv e = .num n := fun hi hw hl => low_num TN R _ hi hw ⟨c, o, ho, hl⟩
  obtain ⟨hh, hsp, -⟩ := home_sm W c o
  refine ⟨fun {a b} hne hw hm hia hib hla hlb hsu => ?_, fun {r w} hr hir hob hlr hw hlw => ?_, fun hF {e} hi hm hl op hop => ?_, fun {a b} hco _ hob hwo hib hla hlb => ?_, fun _ _ _ _ _ _ => by rw [hsp]; decide, fun hd {e} hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · rcases two hia (.inr hw) hla with A | ⟨wr, t, i, U⟩ <;> rcases two hib hm hlb with B | ⟨wr', t', i', V⟩
    · exact H.order A B hne hw hm hla hlb hsu
    · exact .inr (.inl (old_late TN H A (.inr hw) hla ho V hne))
    · exact .inr (.inr (.inl (old_late TN H B hm hlb ho U hne.symm)))
    · exact .inr ((U.order TN V hne (U.writes.1.1 hw)).imp_right .inl)
  · by_cases hiw : W.H.IsInit w
    · obtain ⟨x, hxw, hxi, hxl, hxr, hc⟩ : ∃ x, W.H.Writes x ∧ ¬W.H.IsInit x ∧ W.H.In x (sm c o) ∧ x ≠ r ∧ W.H.Cause x r := by
        rcases two hir (.inl hr) hlr with A | ⟨wr, t, i, U⟩
        · obtain ⟨x, -, g1, g2, g3, g4, g5⟩ := H.cover A hr hlr
          exact ⟨x, g1, g2, g3, g4, g5⟩
        · obtain rfl := U.writes.2.1 hr
          obtain ⟨x, t', i', V, g1, g2, g3, -⟩ := U.covered TN R ho
          have hw := V.writes.1.2 rfl
          refine ⟨x, hw, ?_, g1, g2, g3⟩
          obtain ⟨-, -, _, _, g4, -, rfl | g5⟩ := V.own
          · exact not_init_own g4
          · obtain ⟨b, hb⟩ := issue_unit g5; exact unit_new hb
      exact .inr (.inr ⟨x, hxw, hxl, W.ha.wf.co_init _ _ hiw hxw ⟨_, hlw, hxl⟩ (by rintro rfl; exact hxi hiw), hxr, hc⟩)
    · exact .inl (num hiw hw hlw)
  · rcases two hi hm hl with A | ⟨wr, t, i, U⟩
    · obtain ⟨g1, g2, -⟩ := H.data A hm hl
      exact g2 op hop fun hr => hF.value W.ha hr g1
    · have h := U.how
      cases wr
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨-, fp, v, he⟩ := h
        have D := Data.read he
        exact D.2.2 op hop fun hr => hF.value W.ha hr D.1
      · simp only [ite_true] at h
        obtain ⟨-, e0, b, -, M, r, hb, -⟩ := h
        have hev := M.ev
        rcases b with ⟨fp, op'⟩
        subst hb
        have D := Data.copy hev
        exact D.2.2 op hop fun hr => hF.value W.ha hr D.1
  · by_cases hia : W.H.IsInit a
    · rw [init_sm hia hla] at hob; cases hob
    · obtain ⟨n, hn⟩ := num hia (W.ha.wf.co_wf _ _ hco).1 hla
      rw [hn] at hob; cases hob
  · rw [hh]
    obtain ⟨hm, hl, hs, hno⟩ := id hr
    rcases two hr.not_init hm hl with A | ⟨wr, t, i, U⟩
    · exact H.life hd A hr
    · exfalso
      refine hno ?_
      rw [hh]
      obtain ⟨-, -, e1, y, he1, -, rfl | hroot⟩ := U.own
      · unfold Exec.originCta; rw [he1]; exact (cta_own he1).trans U.cta
      · obtain ⟨b, hb⟩ := issue_unit hroot
        unfold Exec.originCta; rw [hb]; exact (cta_own he1).trans U.cta
  · obtain ⟨n, hn⟩ := num hi hw hl
    rw [hn]; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_front
