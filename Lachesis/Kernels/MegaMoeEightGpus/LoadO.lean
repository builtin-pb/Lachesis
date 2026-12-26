import Kernels.MegaMoeEightGpus.LoadP
import Kernels.MegaMoeEightGpus.Stage

/-! # The steps from which the orders of the stages' uses are made

A fill is over with its unit's signal, which the waits for a full stage hear; what the matrix unit takes is over with its commit, which the loaders' waits hear. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- The number of a fill among the updates of its block's word. -/
def slotOf (c j : Nat) : Nat := if c % 2 = 0 then j else j - 1

/-- **A fill is over with the signal of its unit**, an update of the word that says the stage is full. -/
theorem fill_signal (TN : Sums W) (TA : ToldAll W) {c j g : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) :
    ∃ (s : W.E) (l : List Loc) (u : Upd) (v : Val), W.H.ev s = .unit i0 (.signal l u v) ∧ W.H.CompletedBy e s ∧ (stageP W).arr ⟨true, c, g % 6⟩ (g / 6) (slotOf c j) s := by
  have hp := past_of F.issue
  have hi := ev_lt F.issue
  have hv := valid_ev TA F.issue
  have hr := List.getElem?_eq_getElem hi
  have hj := (puts_full _ F.line).2
  have hfull := (puts_full _ F.line).1
  obtain ⟨ls, ld', lf, u0, u1, k1, -⟩ := put_rec TN F.line hi hp hr hv F.step
  have hz : ((W.runs t)[i].unit[0]?).bind (·[2]?) = some (.signal (mb k t.1 (229472 + 8 * (g % 6))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1) := by rw [k1]; rfl
  obtain ⟨s, i1, b1, g1, g2, name', g3⟩ := W.X.units F.issue hr hz ((own_of hr).2 (by rw [k1]; rfl) : ownAt W.X.all t i 0 0 = some (.issue .bulkMb))
  obtain rfl : i1 = i0 := own_one hr (by rw [k1]; rfl : (W.runs t)[i].own[0]? = some [.issue .bulkMb]) g2 F.issue
  have hb1 : b1 = .signal (mb k t.1 (229472 + 8 * (g % 6))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1 := by
    obtain ⟨fp, op⟩ := b1
    injection g3 with g4 g5
    simp only at g4 g5
    subst g4
    cases op <;> simp [Op.mapR, Access.signal] at g5
    obtain ⟨rfl, rfl, rfl, rfl⟩ := g5; rfl
  subst hb1
  have ho : W.H.obj s := by simp [Exec.obj, Exec.acc?, g1, Access.signal, Op.obj, Upd.obj]
  have hroot : W.H.issueOf s = some i1 := by simp [Exec.issueOf, g1]
  have hob : W.H.obj e = false := by
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.obj, Exec.acc?, F.ev, h, Op.obj]
  refine ⟨s, _, _, _, g1, ⟨hob, .inl ⟨⟨i1, by simp [Exec.issueOf, F.ev], hroot⟩, ho⟩⟩, ?_⟩
  have hin : W.H.In s (sm k c (229472 + 8 * (g % 6))) := by
    have : sm k c (229472 + 8 * (g % 6)) ∈ mb k t.1 (229472 + 8 * (g % 6)) := mem_mb.2 ⟨F.cta.symm, by omega, by omega⟩
    exact (in_unit g1).2 this
  obtain ⟨m, p, ha⟩ := full_hit TN (w := ⟨true, c, g % 6⟩) hi hp hfull hr hv F.issue (.inr hroot) (by simp [Exec.Writes, Exec.acc?, g1, Access.signal, Op.writes]) (Nat.mod_lt _ (by decide)) hin (by simp only [SW.off, ite_true]; omega)
  have ha' := ha
  obtain ⟨-, t', i', j', i0', h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ := arr_full.1 ha
  obtain ⟨j1, y1, h8⟩ := h7.root
  have h9 : i0' = i1 := by
    rcases h7.upd with ⟨h, sm, w', v', h', -⟩ | ⟨v', h'⟩
    · rw [g1] at h'; cases h'
    · have : W.H.issueOf s = some i0' := by simp [Exec.issueOf, h']
      exact Option.some.inj (this.symm.trans hroot)
  rw [h9, F.issue] at h8
  obtain ⟨rfl, -, rfl, -⟩ : t = t' ∧ t = t' ∧ i = i' ∧ 0 = j1 ∧ _ = y1 := by simpa [and_assoc] using h8
  have hjj : j' = j := (by decide : ∀ x ∈ fullL, ∀ y ∈ fullL, x.1 = y.1 → x.2 = y.2) _ h3 _ hfull rfl
  subst hjj
  have hm : m = g / 6 := by rw [F.step] at h4; omega
  have hps : p = slotOf c j' := by
    rw [h6]; unfold slotOf
    by_cases hc : c % 2 = 0 <;> simp only [hc, true_or, false_or, ite_true, ite_false]
    rw [ite_eq_right (by omega)]
  rw [hm, hps] at ha'; exact ha'

/-- **Who has waited for the full stage of its own block has heard the fills** of that step and of earlier ones. -/
theorem fill_wait (TN : Sums W) (TA : ToldAll W) {c j g m : Nat} {e i0 q : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (hq : (stageP W).wait ⟨true, c, g % 6⟩ m q) (hm : g / 6 < m) : W.H.BaseCause e q := by
  obtain ⟨s, l, u, v, h1, h2, h3⟩ := fill_signal TN TA F
  have hj := (puts_full _ F.line).2
  obtain ⟨a, h4, h5, h6⟩ := (((stage_ruled TN).good W.ha q).wait hq).reached (g / 6) hm (slotOf c j) ((stage_ruled TN).bounds h3)
  obtain rfl := stage_unique TN h3 h4
  obtain ⟨-, t1, i1, j1, i01, k1, k2, k3, k4, ⟨k5, -⟩, k6⟩ := arr_full.1 h3
  obtain ⟨-, u', iu, gu, o, sc, vu, r1, r2, r3, r4, r5, r6, r7⟩ := hq
  simp only [ite_true] at r2 r5 r6
  have hqe := r7
  obtain ⟨o', sc', v', w1, w2, w3, w4⟩ := stage_is r7 ⟨by omega, by omega⟩ r3
  simp only [Access.mk.injEq, Op.read.injEq, Strength.strong.injEq] at w3
  obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := w3
  have hlt : 1288 ≤ W.pc u' iu := by
    rw [r6.1] at r3
    exact (by decide : ∀ r < 2, ∀ p ∈ stLs 6 r, 1288 ≤ p) _ (rk_lt u') _ r3
  obtain ⟨x, z, hu⟩ := updOf_mb W c (6 * (g / 6) + g % 6) j1
  rw [hu] at k6
  have hoff : (SW.mk true c (g % 6)).off = 229472 + 8 * (g % 6) := rfl
  rw [hoff] at r7
  have hld : ld t1.1 = ld c := by split at k5 <;> [(rw [k5.2]; unfold ld; omega); rw [k5]]
  obtain ⟨k7, k8⟩ := heard_mk k6 r7 r2 (wait_scopes.1 _ w1) hld false (fun sm w v he => by rw [h1] at he; cases he) (fun h => by cases h) h5 h6
  rw [w2 hlt] at r7
  have hs := k7.sync (k8 rfl) (acq_wait r7)
  exact h2.reach.path (hs.base (by simp [Exec.IsRestrictedFence, h1]) (by simp [Exec.IsRestrictedFence, r7]))

theorem heads_wait {t : Thread k} {i : Nat} {q : W.E} {l : List Loc} {sq : Scope} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨l, .read (.strong .acquire sq) (.wait cd) v⟩)) : W.H.AcqPattern q q :=
  ⟨Exec.heads_own hq rfl (by simp [Op.query, Op.blocks]), acq_wait hq, .inl rfl⟩

theorem relay_lines : ∀ x ∈ fullL, x.2 = 2 → headOf x.1 ≤ x.1 - 3 ∧ 3 < x.1 ∧ x.1 < len ∧ line (x.1 - 3) = (none, .fence (.restricted (.sharedCta false))) ∧ ∀ y ∈ stLs 6 1, y < x.1 - 3 ∨ x.1 < y := by decide +kernel

/-- **What a relay's wait has heard of its block's memory, the matrix unit's wait has**: the relay's fence is for just that. -/
theorem relay_on (TN : Sums W) {c s m : Nat} {q : W.E} (hq : (stageP W).wait ⟨true, c, s⟩ (m + 1) q) (hc : c % 2 = 0) :
    ∃ q', (stageP W).wait ⟨true, c + 1, s⟩ (m + 1) q' ∧ ∀ x, W.H.IsMemOp x → (∀ l, W.H.In x l → ∃ o, l = sm k (c + 1) o) → W.H.Along x q' q := by
  obtain ⟨hs, u', iq, gu, o, sc, vu, r1, r2, r3, r4, r5, r6, r7⟩ := hq
  simp only [ite_true] at hs r2 r5 r6
  obtain ⟨o', sc', v', w1, w2, w3, -⟩ := stage_is r7 ⟨by omega, by omega⟩ r3
  simp only [Access.mk.injEq, Op.read.injEq, Strength.strong.injEq] at w3
  obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := w3
  have hrk : rk u' = 0 := by unfold rk; omega
  rw [r6.1] at r3
  obtain ⟨u, iu, x, a, i0, k1, k2, k3, k4, k5, k6, k7, -⟩ := full_heard TN r7 r6.1 r3 r4 le_rfl rfl (show 2 < 7 by decide) (fun _ => hrk)
  rw [hrk] at r3
  have r3' : W.pc u' iq ∈ [2181, 2280] := r3
  have hsc : sc = .cluster := wait_scopes.2.2 _ w1 (by simpa using r3')
  have ho : o = .acquire := w2 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at r3'; omega)
  subst hsc ho
  simp only [ite_true] at k5 k6
  -- the arrival, its fence, and the relay's own wait
  have hr := List.getElem?_eq_getElem k1
  obtain ⟨sem, u0, hsem, hrc⟩ : ∃ sem u0, sem = semA true ∧ (W.runs u)[iu] = ⟨[[.acc ⟨mb k (ld u.1) (229472 + 8 * (gu % 6)), .rmw sem (updOf W u.1 gu 2) (some .ret) u0⟩]], []⟩ := by
    rcases full_rec TN k3 k1 k2 rfl k4 hr (hit_valid k7.hit hr) with ⟨sem, u0, ⟨-, h⟩, h'⟩ | ⟨h, -⟩
    · exact ⟨sem, u0, h, h'⟩
    · omega
  obtain ⟨ha, w', v', hev⟩ : a = i0 ∧ ∃ w v, W.H.ev a = .own u (u, iu) 0 (.acc ⟨mb k u'.1 (229472 + 8 * (gu % 6)), .rmw (semA true) x w v⟩) := by
    rcases k7.hit.upd with ⟨h, sm, w, v, h', -⟩ | ⟨v, h'⟩
    · refine ⟨h, w, v, ?_⟩
      have := rmw_sem (rec_sem hr h' hrc)
      rw [← hsem, ← this]; exact h'
    · obtain ⟨-, h1, -⟩ := hit_issue k7.hit (e0 := i0) (by simp [Exec.issueOf, h']) hr
      rw [hrc] at h1; exact absurd rfl h1
  subst ha
  obtain ⟨l1, l2, l3, l4, l5⟩ := relay_lines _ k3 rfl
  have l2 : 3 < W.pc u iu := l2
  obtain ⟨p1, p2, p3, -⟩ := (W.way u).at_ k1.le (p := W.pc u iu) (q := W.pc u iu - 3) rfl l3 l1 (by omega)
  obtain ⟨jq, q', oq, sq, vq, q1, q2, q3, -, q5, q6⟩ := stage_there TN ⟨by omega, by omega⟩ hev (n := gu) (by omega)
  rw [k6, k5.1] at q2
  have hjq : jq < iu - 3 := by
    have near : ∀ n ≤ 3, W.pc u (iu - n) = W.pc u iu - n := fun n hn => ((W.way u).stretch k1.le (p := W.pc u iu) rfl l3).2 n (by have l1 : headOf (W.pc u iu) ≤ W.pc u iu - 3 := l1; omega)
    have h1 : W.pc u jq < W.pc u iu - 3 ∨ W.pc u iu < W.pc u jq := l5 _ q2
    by_contra hc
    obtain ⟨n, h2, h3⟩ : ∃ n ≤ 3, jq = iu - n := ⟨iu - jq, by omega, by omega⟩
    rw [h3, near n h2] at h1; omega
  have p2 : W.pc u (iu - 3) = W.pc u iu - 3 := by rw [show iu - 3 = iu - (W.pc u iu - (W.pc u iu - 3)) by omega]; exact p2
  obtain ⟨f, hf⟩ := fence_there hev (i1 := iu - 3) (by omega) (f := .restricted (.sharedCta false)) (by rw [p2]; exact l4)
  refine ⟨q', ?_, fun x hx hl => ?_⟩
  · have h1 : u.1.val = c + 1 := by have := k5.1; have := k5.2; unfold rk ld at *; omega
    rw [k6, h1, show lapW 6 gu = m + 1 by unfold lapW; rw [ite_eq_left rfl]; omega, r5] at q6
    exact q6
  · have h1 : u.1.val = c + 1 := by have := k5.1; have := k5.2; unfold rk ld at *; omega
    have cq : W.H.tcgen05 q' = false := by simp [Exec.tcgen05, q5]
    have cf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
    have hcl : W.H.cluOf f = W.H.cluOf q := by rw [clu_own hf, clu_own r7, k5.2, show ld u'.1.val = u'.1.val by unfold ld; omega]
    have hne : f ≠ q := by rintro rfl; rw [hf] at r7; cases r7
    have hsy : W.H.Sync f q := by
      refine ⟨.inr ⟨a, q, ⟨by simp [Exec.rel, hf], .inr ⟨by simp [Exec.strong, Exec.scope?, Exec.acc?, hev, semA, Op.scope?], .inl ⟨po hf hev (.inl (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) q1) (by decide))), .inl (by simp [Exec.Writes, Exec.acc?, hf])⟩⟩⟩, k7.obs, heads_wait r7⟩, ⟨.inr ⟨?_, ?_⟩, ?_, fun h => ?_⟩, hne⟩
      · simp [Exec.ScopeIncludes, Exec.scope?, hf, hcl]
      · simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, r7, Op.scope?, hcl]
      · rw [proxy_own r7 (by simp)]; simp [Exec.proxy, hf]
      · exfalso; rcases h with h | h <;> simp [Exec.Reads, Exec.Writes, Exec.acc?, hf] at h
    refine Relation.ReflTransGen.head (.inl (.ordinary (po q5 hf (.inl hjq)) cq cf)) (.single (.inr (.inl ⟨hsy, ?_, restricts_all (by simp [Exec.IsRestrictedFence, r7]) x⟩)))
    unfold Exec.Restricts
    rw [hf]
    refine ⟨hx, fun l hin => ?_⟩
    obtain ⟨o1, rfl⟩ := hl l hin
    obtain ⟨g1, g2⟩ := home_sm W (c + 1) o1
    exact ⟨g2, by rw [g1, cta_own hf, h1]⟩

theorem fill_mem {c j g : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) : W.H.Writes e ∧ W.H.IsMemOp e ∧ ∀ l, W.H.In e l → ∃ o, l = sm k c o := by
  have hw : W.H.Writes e := by rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Writes, Exec.acc?, F.ev, h, Op.writes]
  refine ⟨hw, .inr hw, fun l hl => ?_⟩
  refine F.fp l ?_
  unfold Exec.In at hl
  rwa [fp_unit_lone F.ev fun l hl => by obtain ⟨o, rfl⟩ := F.fp l hl; infer_instance] at hl

/-- **Who of the matrix unit has waited for a full stage has heard the fills in both blocks**, of that step and of earlier ones. -/
theorem fill_heard (TN : Sums W) (TA : ToldAll W) {c j g m : Nat} {e i0 q : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (hq : (stageP W).wait ⟨true, ld c, g % 6⟩ (m + 1) q) (hm : g / 6 ≤ m) : W.H.BaseCause e q := by
  obtain ⟨-, h2, h3⟩ := fill_mem F
  by_cases hc : c % 2 = 0
  · rw [show ld c = c by unfold ld; omega] at hq
    exact fill_wait TN TA F hq (by omega)
  · obtain ⟨q', h4, h5⟩ := relay_on TN hq (by unfold ld; omega)
    rw [show ld c + 1 = c by unfold ld; omega] at h4 h5
    exact (fill_wait TN TA F h4 (by omega)).trans (h5 e h2 h3)
end World
end Lachesis.MegaMoeEightGpus
