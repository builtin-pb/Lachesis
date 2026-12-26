import Kernels.MegaMoe.Parts

/-! # What a lane of the first part did before its warp's barrier is before what a mate does after it

The general statement is `World.warp_cross` (`OwnCross`), which rests on this part's result; here it is for one line, from less. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- What a lane records at its warp's barrier, if it is more than a failure. -/
theorem pull_rec {t : Thread k} {i : Nat} {m : Src Nat} (hi : i < (W.runs t).length) (hl : line (W.pc t i) = (none, .barWarp m)) (hf : (W.runs t)[i].fails = false ∨ ∃ st ∈ (W.runs t)[i].own, ∃ b, Ev.acc b ∈ st) :
    ∃ (o : Offer) (y : Offers) (u v : Val), (W.runs t)[i].own = [[.meet (.meet t.1 (wp t) full (W.st t i).meets) o y, .acc ⟨[.meet t.1 (wp t) full (W.st t i).meets], .rmw (.strong (.relaxed, .release) .cta) .rendezvousArrive none u⟩], [.acc ⟨[.meet t.1 (wp t) full (W.st t i).meets], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩]] := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  generalize (W.runs t)[i] = r at *
  have hv : Valid (env k d t) (W.st t i) r (W.st t (i + 1)) := by
    rcases N.next with h | h
    · exact h
    · exfalso
      rcases hf with hf | ⟨st, h1, b, h2⟩
      · rw [h.fail] at hf; cases hf
      · rw [(N.fails hl h).1] at h1
        rw [List.mem_singleton.1 h1] at h2; simp at h2
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  obtain ⟨h1, -⟩ := meet_full (by fullmask) (barWarp_step h)
  split at h1
  · simp only [Option.isSome_some, ↓reduceIte, List.append_nil] at h1
    refine ⟨⟨(W.st t i).pc, 0⟩, told.ins, told.own 0, told.own 1, ?_⟩
    rw [← h1, ← meet_word (t := t), ← W.set.peers (t := t)]; rfl
  · exfalso
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
    rcases hf with hf | ⟨st, h2, b, h3⟩
    · rw [← h1, StepOut.fail_fails] at hf; cases hf
    · rw [← h1] at h2
      simp only [StepOut.fail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> simp [meetEv] at h3

/-- **What a lane did before its warp's barrier at line `K` is before what a mate does after it.** -/
theorem mate_cross {t u : Thread k} (hm : Mate t u) {K : Nat} (hK : together K = true) {m : Src Nat} (hL : line K = (none, .barWarp m)) {i1 j1 i2 j2 : Nat} {e1 e2 : W.E} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own t (t, i1) j1 y1) (h2 : W.H.ev e2 = .own u (u, i2) j2 y2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false)
    (hn : W.pc t i1 ≠ K) (hlt : cnt (W.st t) K i1 < cnt (W.st u) K i2) : W.H.BasePath e1 e2 := by
  obtain ⟨i', hlt, hpc, hc⟩ := (W.way u).nth hlt
  have hpc : W.pc u i' = K := hpc
  have hl : line (W.pc u i') = _ := (congrArg line hpc).trans hL
  have hpu := past_of h2
  have hi' : i' < (W.runs u).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos h2; cases e; have := (List.getElem?_eq_some_iff.1 hr).1; omega
  obtain ⟨x, y, v0, v1, hrec⟩ := pull_rec hi' hl (.inl (W.all_good (List.getElem?_eq_getElem hi') (by rw [hl]; rfl) (hpu i' hlt) (hpu.mono hlt.le)))
  obtain ⟨q, hq⟩ := hpu i' hlt ((own_of (List.getElem?_eq_getElem hi')).2 (by rw [hrec]; rfl) : ownAt W.runs u i' 1 0 = some _)
  obtain ⟨z, hz, hrf, a, ⟨i, k', s1, u1, ha, j, o, ins, hme⟩, hco⟩ := World.has_joined hq (congrArg Fin.val hm.1) hm.2
  have hit : i < (W.runs t).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos ha; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hpt := past_of ha
  have hr := List.getElem?_eq_getElem hit
  obtain ⟨m1, m2, -, -, -⟩ := meets_at hr ⟨k', j, (own_of hr).1 hme⟩
  injection m2 with _ _ _ m2
  obtain ⟨⟨T, p1⟩, -⟩ := (prem W).meet hm hit hi' hpt (hpu.mono hlt.le) (W.clean hpt) (W.clean (hpu.mono hlt.le)) m1 (by rw [show line (W.pc u i') = _ from hl]; rfl) trivial m2.symm
  obtain ⟨m', hl'⟩ : ∃ m', line (W.pc t i) = (none, .barWarp m') := ⟨m, by rw [p1]; exact hl⟩
  obtain ⟨i0, n0, rc, g1, g2, g3⟩ := own_pos ha
  cases g1
  obtain rfl := Option.some.inj (hr.symm.trans g2)
  obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
  obtain ⟨x', y', w0, w1, hrec'⟩ := pull_rec hit hl' (.inr ⟨st, List.mem_of_getElem? g4, _, List.mem_of_getElem? g5⟩)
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
  have hC := W.met_counted u.1 (wp u) (W.st u i').meets
  let A := (Exec.Counted.finite W.he (.meet u.1 (wp u) full (W.st u i').meets)).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (.meet u.1 (wp u) full (W.st u i').meets) a := by simp [A]
  obtain ⟨-, hsy⟩ := Counted.hear W.ha hC hA hq ⟨_, _, _, _, _, ha⟩ hz hrf hco
  have hcta : W.H.ctaOf a = W.H.ctaOf q := by rw [cta_own ha, cta_own hq, hm.1]
  have S : W.H.Sync a q := by
    refine hsy (by simp [Exec.rel, Exec.acc?, ha, Op.rel]) (by simp [Exec.acq, Exec.acc?, hq, Op.acq]) (.of_acc ha hq (.inr ⟨?_, ?_⟩))
    · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, hcta]
    · simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, hcta]
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, ha]
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  have hci : cnt (W.st t) K i = cnt (W.st t) K i1 := (T.cnt K hK).trans hc
  have hpi : W.pc t i = K := p1.trans hpc
  refine ((path h1 ha (.inl ?_) c1 ca).trans (Relation.TransGen.single (S.edge (not_restrictedFence_acc ha) (not_restrictedFence_acc hq)))).trans (path hq h2 (.inl hlt) cq c2)
  rcases Nat.lt_trichotomy i1 i with h | h | h
  · exact h
  · subst h; exact absurd hpi hn
  · have := (W.way t).cnt_mono (K := K) (show i + 1 ≤ i1 from h)
    simp only [cnt, show (W.st t i).pc = K from hpi, ite_true] at this; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.mate_cross
