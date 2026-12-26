import Kernels.MegaMoeEightGpus.Full
import Kernels.MegaMoeEightGpus.Heard
import Kernels.MegaMoeEightGpus.Behind
import Kernels.MegaMoeEightGpus.BarX

/-! # What a warp's barrier carries from one lane to another -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

private theorem cntL_cons {K : Nat} {L : List Nat} (h : K ∉ L) (st : Nat → State) : ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i
  | 0 => rfl
  | i + 1 => by
    simp only [cntL, cnt, cntL_cons h st i, List.mem_cons]
    by_cases h1 : (st i).pc = K
    · have : (st i).pc ∉ L := h1 ▸ h
      simp only [h1, true_or, ite_true, show K ∉ L from h, ite_false]; omega
    · simp only [h1, false_or, ite_false]; omega
private theorem cntL_nil (st : Nat → State) : ∀ i, cntL [] st i = 0
  | 0 => rfl
  | i + 1 => by simp [cntL, cntL_nil st i]
theorem cntL_congr {st st' : Nat → State} {i j : Nat} : ∀ {L : List Nat}, L.Nodup → (∀ K ∈ L, cnt st K i = cnt st' K j) → cntL L st i = cntL L st' j
  | [], _, _ => by rw [cntL_nil, cntL_nil]
  | K :: L, h, h1 => by
    rw [List.nodup_cons] at h
    rw [cntL_cons h.1, cntL_cons h.1, h1 K (.head _), cntL_congr h.2 fun K' h' => h1 K' (.tail _ h')]

/-- A warp's barriers, at lines that all its lanes come to. -/
def syncLs (L : List Nat) : Bool := decide L.Nodup && L.all fun p => together p && match line p with | (none, .barWarp _) => true | _ => false
theorem syncLs_at {L : List Nat} (h : syncLs L = true) {p : Nat} (hp : p ∈ L) : together p = true ∧ ∃ m, line p = (none, .barWarp m) := by
  simp only [syncLs, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 p hp
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  split at h2
  · rename_i m h3; exact ⟨m, h3⟩
  · cases h2
theorem syncLs_lt {L : List Nat} (h : syncLs L = true) {p : Nat} (hp : p ∈ L) (hl : p < len) : p < tlen := by
  obtain ⟨-, m, h1⟩ := syncLs_at h hp
  by_contra h2
  have h3 : p = 6503 ∨ p = 6504 := by unfold len at hl; unfold tlen at h2; omega
  rcases h3 with rfl | rfl <;> cases h1
theorem syncLs_nodup {L : List Nat} (h : syncLs L = true) : L.Nodup := by
  simp only [syncLs, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- From line `p` a thread goes line by line to `B`. -/
def flat (p B : Nat) : Bool := (List.range (B - p)).all fun j => decide (Warp.succs (p + j) (line (p + j)).1 (line (p + j)).2 = [p + j + 1])

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- A thread that stands at a line of the text behind the first has a record before. -/
theorem stepped {t : Thread k} {j q : Nat} (h : W.pc t j = q) (h0 : 0 < q) (h1 : q < 6503) : ∃ m, j = m + 1 := by
  cases j with
  | zero => have h2 := (W.way t).pc0.symm.trans h; rcases (W.way t).code.cases with ⟨-, h3⟩ | ⟨-, h3⟩ <;> omega
  | succ m => exact ⟨m, rfl⟩
theorem Mate.symm {t u : Thread k} (h : Mate t u) : Mate u t := ⟨h.1.symm, h.2.symm⟩
theorem Mate.trans {t u v : Thread k} (h : Mate t u) (h' : Mate u v) : Mate t v := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem Mate.eq {t u : Thread k} (h : Mate t u) (hl : ln t = ln u) : t = u := thr_ext (congrArg Fin.val h.1) h.2 hl

theorem ev_lt {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos h; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1

/-- **Mates that come to a meeting line for the same time come to one meeting.** -/
theorem same_visit {t u : Thread k} (hm : Mate t u) {K i j : Nat} (hK : together K = true) (hK' : (line K).2.mask.isSome) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t (i + 1)) (hp' : W.Past u (j + 1))
    (h1 : W.pc t i = K) (h2 : W.pc u j = K) (hc : cnt (W.st t) K i = cnt (W.st u) K j) : (W.st t i).meets = (W.st u j).meets := by
  have key : ∀ {t u : Thread k} {i j : Nat}, Mate t u → i < (W.runs t).length → j < (W.runs u).length → W.Past t (i + 1) → W.Past u (j + 1) → W.pc t i = K → W.pc u j = K → cnt (W.st t) K i = cnt (W.st u) K j → ¬(W.st u j).meets < (W.st t i).meets := fun {t u i j} hm hi hj hp hp' h1 h2 hc hlt => by
    have h3 := meets_next hj hp' (by rw [h2]; exact hK')
    have h4 := behind_cnt hm (F := j + 1) hi hj (hp.mono (Nat.le_succ i)) hp' (by rw [h1]; exact hK') (by omega) hK
    have h5 : (W.st u j).pc = K := h2
    simp only [cnt, h5, ite_true] at h4; omega
  have a := key hm hi hj hp hp' h1 h2 hc
  have b := key hm.symm hj hi hp' hp h2 h1 hc.symm
  omega

/-- Mates at one meeting are at one line, and have been at each line of all lanes as often. -/
theorem at_meet {t u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : (line (W.pc t i)).2.mask.isSome) (h2 : (line (W.pc u j)).2.mask.isSome) (h : (W.st t i).meets = (W.st u j).meets) :
    W.pc t i = W.pc u j ∧ Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i j :=
  let h3 := ((prem W).meet hm hi hj hp hp' (W.clean hp) (W.clean hp') h1 h2 trivial h).1
  ⟨h3.2, h3.1⟩

/-- What a lane records at its warp's barrier, if it is more than a failure. -/
theorem warp_rec {t : Thread k} {i : Nat} {m : Src Nat} (hi : i < (W.runs t).length) (hl : line (W.pc t i) = (none, .barWarp m)) (hf : (W.runs t)[i].fails = false ∨ ∃ st ∈ (W.runs t)[i].own, ∃ b, Ev.acc b ∈ st) :
    ∃ (o : Offer) (y : Offers) (u v : Val), (W.runs t)[i].own = [[.meet (k.own (.meet t.1 (wp t) full (W.st t i).meets)) o y, .acc ⟨[k.own (.meet t.1 (wp t) full (W.st t i).meets)], .rmw (.strong (.relaxed, .release) .cta) .rendezvousArrive none u⟩], [.acc ⟨[k.own (.meet t.1 (wp t) full (W.st t i).meets)], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩]] := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  generalize (W.runs t)[i] = r at *
  have hv : Valid (env k t) (W.st t i) r (W.st t (i + 1)) := by
    rcases N.next with h | h
    · exact h
    · exfalso
      rcases hf with hf | ⟨st, h1, b, h2⟩
      · rw [h.fail] at hf; cases hf
      · rw [(N.fails hl h).1] at h1
        rw [List.mem_singleton.1 h1] at h2; simp at h2
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  have hm := N.whole hl rfl
  simp only [Instr.step] at h
  unfold meetStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, m1, h2, vm, h3, _, -, h1, -⟩ := h
  have h4 : vm % 2 ^ 32 = full := by simpa [Instr.maskAt, h2, h3] using hm
  rw [h4] at h1
  split at h1
  · simp only [Option.isSome_some, ↓reduceIte, List.append_nil] at h1
    refine ⟨⟨(W.st t i).pc, 0⟩, told.ins, told.own 0, told.own 1, ?_⟩
    rw [← h1, ← meet_word (t := t), ← W.set.peers t]; rfl
  · exfalso
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
    rcases hf with hf | ⟨st, h2, b, h3⟩
    · rw [← h1, StepOut.fail_fails] at hf; cases hf
    · rw [← h1] at h2
      simp only [StepOut.fail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> simp [meetEv] at h3

/-- As `warp_heard`, with the mate's wait that has heard the arrival. -/
theorem warp_waited {t u : Thread k} (hm : Mate t u) {L : List Nat} (hL : syncLs L = true) {n i2 j2 : Nat} {e2 : W.E} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own u (u, i2) j2 y2) (c2 : W.H.tcgen05 e2 = false) (hn : n < cntL L (W.st u) i2) :
    ∃ (i : Nat) (a : W.E) (j : Nat) (y : Ev Loc), i < (W.runs t).length ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ W.H.ev a = .own t (t, i) j y ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e2 ∧ W.H.Before a e2 ∧ ∃ i' < i2, W.pc u i' ∈ L ∧ cntL L (W.st u) i' = n ∧ Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i' ∧ (W.H.Writes a ∧ W.H.Reads a) ∧ ∃ (q : W.E) (l : List Loc) (sc : Scope) (d : Cond) (v : Val), W.H.ev q = .own u (u, i') 1 (.acc ⟨l, .read (.strong .acquire sc) (.wait d) v⟩) ∧ W.H.Before a q := by
  -- the visit of number `n`
  have hv : ∃ i < i2, (W.st u i).pc ∈ L ∧ cntL L (W.st u) i = n := by
    clear h2
    induction i2 with
    | zero => simp [cntL] at hn
    | succ i2 ih =>
      by_cases h : n < cntL L (W.st u) i2
      · obtain ⟨i, h1, h3⟩ := ih h; exact ⟨i, by omega, h3⟩
      · obtain ⟨j, h3, h4, h5⟩ := cntL_last (L := L) (st := W.st u) (i := i2 + 1) (n := n) (by simp only [cntL] at hn ⊢; split at hn <;> simp_all <;> omega)
        exact ⟨j, h3, h4, h5⟩
  obtain ⟨i', hlt, hpc, hc⟩ := hv
  obtain ⟨hK, m, hl⟩ := syncLs_at hL hpc
  have hpu := past_of h2
  have hi' : i' < (W.runs u).length := hlt.trans (ev_lt h2)
  obtain ⟨x, y, v0, v1, hrec⟩ := warp_rec hi' hl (.inl (W.all_good (List.getElem?_eq_getElem hi') (by rw [hl]; rfl) (hpu i' hlt) (hpu.mono hlt.le)))
  obtain ⟨q, hq⟩ := hpu i' hlt ((own_of (List.getElem?_eq_getElem hi')).2 (by rw [hrec]; rfl) : ownAt W.runs u i' 1 0 = some _)
  obtain ⟨z, hz, hrf, a, ⟨i, k', s1, u1, ha, j, o, ins, hme⟩, hco⟩ := Crew.joined W.set W.later W.he covered W.ha hq (congrArg Fin.val hm.1) hm.2
  have hit := ev_lt ha
  have hpt := past_of ha
  have hr := List.getElem?_eq_getElem hit
  obtain ⟨m1, m2, -, -, -⟩ := meets_at hr ⟨k', j, (own_of hr).1 hme⟩
  injection (Prod.mk.inj m2).2 with _ _ _ m2
  obtain ⟨p1, T⟩ := at_meet hm hit hi' hpt (hpu.mono hlt.le) m1 (by rw [show line (W.pc u i') = _ from hl]; rfl) m2.symm
  obtain ⟨m', hl'⟩ : ∃ m', line (W.pc t i) = (none, .barWarp m') := ⟨m, by rw [p1]; exact hl⟩
  obtain ⟨i0, n0, rc, g1, g2, g3⟩ := own_pos ha
  cases g1
  obtain rfl := Option.some.inj (hr.symm.trans g2)
  obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
  obtain ⟨x', y', w0, w1, hrec'⟩ := warp_rec hit hl' (.inr ⟨st, List.mem_of_getElem? g4, _, List.mem_of_getElem? g5⟩)
  have hs1 : k' = 0 ∧ s1 = .strong (.relaxed, .release) .cta := by
    rw [hrec'] at g3
    match k', n0, g3 with
    | 0, 0, g3 => simp at g3
    | 0, 1, g3 => simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at g3; injection g3 with _ g3; injection g3 with _ g3; exact ⟨rfl, g3.symm⟩
    | 0, n + 2, g3 => simp at g3
    | 1, 0, g3 => simp at g3
    | 1, n + 1, g3 => simp at g3
    | k + 2, _, g3 => simp at g3
  obtain ⟨rfl, rfl⟩ := hs1
  have hC := Crew.meet_counted W.later W.he u.1 (wp u) full (W.st u i').meets
  let A := (Exec.Counted.finite W.he (k.own (.meet u.1 (wp u) full (W.st u i').meets))).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (k.own (.meet u.1 (wp u) full (W.st u i').meets)) a := by simp [A]
  obtain ⟨hbf, hsy⟩ := Counted.hear W.ha hC hA hq ⟨_, _, _, _, _, ha⟩ hz hrf hco
  have hcta : W.H.ctaOf a = W.H.ctaOf q := by rw [cta_own ha, cta_own hq, hm.1]
  have S : W.H.Sync a q := by
    refine hsy (by simp [Exec.rel, Exec.acc?, ha, Op.rel]) (by simp [Exec.acq, Exec.acc?, hq, Op.acq]) (.of_acc ha hq (.inr ⟨?_, ?_⟩))
    · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, hcta]
    · simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, hcta]
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, ha]
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  refine ⟨i, a, 0, _, hit, by rw [p1]; exact hpc, ?_, ha, ca, (Relation.TransGen.single (S.edge (not_restrictedFence_acc ha) (not_restrictedFence_acc hq))).trans (path hq h2 (.inl hlt) cq c2), hbf.trans (.single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), po hq h2 (.inl hlt), .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq])⟩))), i', hlt, hpc, hc, T, ⟨by simp [Exec.Writes, Exec.acc?, ha, Op.writes, Op.mapR], by simp [Exec.Reads, Exec.acc?, ha, Op.reads, Op.mapR]⟩, q, _, _, _, _, hq, hbf⟩
  rw [← hc]
  exact cntL_congr (syncLs_nodup hL) fun K hK => T.cnt K (syncLs_at hL hK).1

/-- **Past its warp's barrier a lane has heard all that a mate did before it**, and the mate has come there. -/
theorem warp_heard {t u : Thread k} (hm : Mate t u) {L : List Nat} (hL : syncLs L = true) {n i2 j2 : Nat} {e2 : W.E} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own u (u, i2) j2 y2) (c2 : W.H.tcgen05 e2 = false) (hn : n < cntL L (W.st u) i2) :
    ∃ (i : Nat) (a : W.E) (j : Nat) (y : Ev Loc), i < (W.runs t).length ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ W.H.ev a = .own t (t, i) j y ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e2 ∧ W.H.Before a e2 ∧ ∃ i' < i2, W.pc u i' ∈ L ∧ cntL L (W.st u) i' = n ∧ Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i' := by
  obtain ⟨i, a, j, y, g1, g2, g3, g4, g5, g6, g7, i', g8, g9, g10, T, -⟩ := warp_waited hm hL h2 c2 hn
  exact ⟨i, a, j, y, g1, g2, g3, g4, g5, g6, g7, i', g8, g9, g10, T⟩

/-- **A lane past its warp's barrier `B` after the election at `K` has a mate that was elected there and has done line `p`**, and all that line did is before what follows the barrier. -/
theorem chosen {t : Thread k} {K p B : Nat} {δ : Nat → Option Int} (ok : soleOk K p = true) (hs : straightOk K p = true) (hKp : K + 1 < p) (hpB : p < B) (tK : together K = true) (sK : sharedVar (ans K 0) = true) (hB : syncLs [B] = true)
    (hs' : flat p B = true) (hKB : ∀ q < tlen, potOk δ [(K, 1), (B, -1)] q = true) {β : Int} (hx : δ B = some β)
    {i' i2 j2 : Nat} {e2 : W.E} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (c2 : W.H.tcgen05 e2 = false) (hlt : i' < i2) (hpc : W.pc t i' = B) (h0 : 0 < cnt (W.st t) K i') :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ (∀ K', together K' = true → K' < p ∨ B ≤ K' → cnt (W.st u) K' j = cnt (W.st t) K' i') ∧
      ∀ {e1 : W.E} {j1 : Nat} {y1 : Ev Loc}, W.H.ev e1 = .own u (u, j) j1 y1 → W.H.tcgen05 e1 = false → W.H.BasePath e1 e2 ∧ (W.H.blocks e1 = true → W.H.acq e1 = true → W.H.Before e1 e2) := by
  have T := W.way t
  have hpt := past_of h2
  have hi2 := ev_lt h2
  obtain ⟨x, c, a, m, t0, hK, hK1, hne, l1, l2⟩ := sole_lines ok
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show cnt (W.st t) K i' ≠ 0 by omega)
  obtain ⟨jk, k1, k2, k3, -⟩ := T.last_visit hn
  have kl : jk < (W.runs t).length := by omega
  have k2 : W.pc t jk = K := k2
  have k4 : W.pc t (jk + 1) = K + 1 := by
    have hr := List.getElem?_eq_getElem kl
    have hl : line (W.st t jk).pc = (none, .elect x c m) := (congrArg line k2).trans hK
    have hf := W.clean hpt (show jk < i2 by omega) hr (by rw [show line (W.pc t jk) = _ from hl]; rfl)
    have := (W.nx hr).straight hl rfl (.inr hf)
    rw [show W.pc t (jk + 1) = _ from this, show (W.st t jk).pc = K from k2]
  obtain ⟨l, h32, -, k5, -⟩ := mark (W := W) (t := t) (j := jk) (by omega) k2 k4 (W.clean (hpt.mono (by omega))) hK hK1 hne l1 l2
  obtain ⟨u, u1, u2, u3⟩ := W.thread t.1.val (wp t) l (W.set.cta t) (W.wp_lt t) h32
  have hm : Mate u t := ⟨Fin.ext u1, u2⟩
  have hBm : B ∈ [B] := .head _
  obtain ⟨ib, a0, ja, ya, b1, b2, b3, b4, b5, b6, b6', i3, b7, b8, b9, T1⟩ := warp_heard hm hB h2 c2 (n := cntL [B] (W.st t) i') (by
    have := cntL_mono (L := [B]) (st := W.st t) (show i' + 1 ≤ i2 from hlt)
    simp only [cntL, show (W.st t i').pc ∈ [B] from by rw [show (W.st t i').pc = B from hpc]; exact hBm, ite_true] at this; omega)
  obtain rfl : i3 = i' := cntL_inj b8 (by rw [show (W.st t i').pc = B from hpc]; exact hBm) b9
  have b2 : W.pc u ib = B := List.mem_singleton.1 b2
  have hpu := past_of b4
  have h4 : cnt (W.st u) K ib = n + 1 := (T1.cnt K tK).trans hn
  obtain ⟨jk', c1, c3, c4, c5⟩ := (W.way u).last_visit h4
  have c3 : W.pc u jk' = K := c3
  have hkm : (line K).2.mask.isSome := by rw [hK]; rfl
  have hme := same_visit hm tK hkm (show jk' < (W.runs u).length by omega) kl (hpu.mono (by omega)) (hpt.mono (by omega)) c3 k2 (c4.trans k3.symm)
  obtain ⟨-, -, h6⟩ := (prem W).alike hm (show jk' < (W.runs u).length by omega) kl (hpu.mono c1.le) (hpt.mono (by omega)) (W.clean (hpu.mono (by omega))) (W.clean (hpt.mono (by omega))) (by rw [c3]; exact hkm) (by rw [k2]; exact hkm) trivial hme
  rw [c3] at h6
  have h7 := h6 0 x (by rw [hK]; rfl) sK
  have h8 := (W.way u).gave (i := jk') (by omega) (k := 0) (r := x) (by rw [show (W.st u jk').pc = K from c3, hK]; rfl) (by decide)
  have h9 := T.gave (i := jk) (by omega) (k := 0) (r := x) (by rw [show (W.st t jk).pc = K from k2, hK]; rfl) (by decide)
  rw [show (W.st u jk').pc = K from c3, h7] at h8
  rw [show (W.st t jk).pc = K from k2] at h9
  have h10 : W.ρ u (jk' + 1) (ans K 0) = ln u := by rw [h8, ← h9, u3]; exact k5
  have go := goes_on ok hs b1 (by rw [b2]; omega) c3 c1.le (W.clean (hpu.mono (by omega))) h10 hKp (p - K) le_rfl
  have hj : jk' + (p - K) < ib := by
    rcases Nat.lt_or_eq_of_le go.1 with h | h
    · exact h
    · have := go.2; rw [h, b2] at this; omega
  have hpj : W.pc u (jk' + (p - K)) = p := by rw [go.2]; omega
  generalize hJ : jk' + (p - K) = J at *
  -- from `p` straight to `B`, and that is the visit
  have U := W.way u
  have str : ∀ m ≤ B - p, J + m ≤ ib ∧ W.pc u (J + m) = p + m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hj.le, hpj⟩
    | succ m ih =>
      intro hm'
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hlt : J + m < ib := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · rw [h, b2] at h2; omega
      refine ⟨hlt, ?_⟩
      have h3 := List.all_eq_true.1 hs' m (List.mem_range.2 (by omega))
      rcases U.goes (i := J + m) (by omega) with h4 | ⟨h4, -⟩
      · exfalso
        have h5 := U.pc_in (i := J + m + 1) (by omega)
        exact absurd h4 (by omega)
      · rw [show (W.st u (J + m)).pc = p + m from h2, of_decide_eq_true h3, List.mem_singleton] at h4
        exact h4
  have hBj := str (B - p) le_rfl
  have hib : J + (B - p) = ib := by
    have e1 : W.pc u (J + (B - p)) = B := by rw [hBj.2]; omega
    have hBl : B < tlen := syncLs_lt hB hBm (by rw [← b2]; exact U.pc_lt b1)
    have w1 := U.pot hKB (i := J + (B - p)) (by omega) (a := β) (by rw [show (W.st u _).pc = B from e1]; exact hBl) (by rw [show (W.st u _).pc = B from e1]; exact hx)
    have w2 := U.pot hKB (i := ib) b1.le (a := β) (by rw [show (W.st u _).pc = B from b2]; exact hBl) (by rw [show (W.st u _).pc = B from b2]; exact hx)
    have k1 := U.cnt_mono (K := K) (show jk' + 1 ≤ J + (B - p) by omega)
    have k2 := U.cnt_mono (K := K) hBj.1
    have k3 : cnt (W.st u) K (jk' + 1) = n + 1 := by simp only [cnt, show (W.st u jk').pc = K from c3, ite_true, c4]
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at w1 w2
    exact U.visit_eq e1 b2 (by omega)
  refine ⟨u, J, hm, hpj, by omega, hpu.mono hj.le, hpu _ hj, fun K' h1 h2 => ?_, fun h1 c1 => ⟨(path h1 b4 (.inl hj) c1 b5).trans b6, fun h2 h3 => .trans (.single (.inl (.inl ⟨.inl h2, po h1 b4 (.inl hj), .inl h3⟩))) b6'⟩⟩
  rw [← T1.cnt K' h1, ← hib]
  have : ∀ m ≤ B - p, cnt (W.st u) K' (J + m) = cnt (W.st u) K' J := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm'
      have h3 : (W.st u (J + m)).pc = p + m := (str m (by omega)).2
      rw [← Nat.add_assoc]
      simp only [cnt, h3]
      rw [ih (by omega), ite_eq_right (by omega), Nat.add_zero]
  exact (this _ le_rfl).symm
end World
end Lachesis.MegaMoeEightGpus
