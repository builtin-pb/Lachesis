import Kernels.MegaMhc.Cross

/-! # What the signals of commits and copies, and the waits of `tcgen05.st` and `ld`, carry

An operation's accesses are its unit's, which program order does not reach. A signal completes them (`CompletedBy`), and what the signal reaches, the access reaches with it (`CompletedBy.reach`, `BaseCause.path`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

section
variable {S : Launches} {X : Run S} {u : Threads S} {a i0 : X.E} {j k : Nat} {c : AsyncOp}

/-- **A `tcgen05.wait` completes the thread's stores, or loads, before it**, and a before-fence past it takes them on. -/
theorem Run.waited {store : Bool} {w f : X.E} {j1 j2 k1 k2 : Nat} (h : X.H.ev i0 = .own u (u, j) k (.issue (if store then .tcSt else .tcLd))) (ha : X.H.issueOf a = some i0) (ho : X.H.obj a = false)
    (hw : X.H.ev w = .own u (u, j1) k1 (.asyncWait (.tc store))) (hf : X.H.ev f = .own u (u, j2) k2 (.fence .tcBefore)) (h1 : j < j1) (h2 : j1 < j2) : X.H.CompletedBy a w ∧ X.H.BasePath w f := by
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  exact ⟨⟨ho, .inr ⟨i0, if store then .tcSt else .tcLd, ⟨ha, by simp [Exec.asyncOp, h]⟩, by simp only [TrackedByArm, hw]; exact ⟨Prog.po_own hro h hw (.inl h1), trivial⟩⟩⟩,
    CausalPo.base ⟨Prog.po_own hro hw hf (.inl h2), allocator_wait hw, .inl (by simp [tcgen05, hw, hf])⟩⟩

/-- An after-fence comes before every access of the `tcgen05` operations its thread issues past it. -/
theorem Run.fence_on {f : X.E} {j1 k1 : Nat} (hf : X.H.ev f = .own u (u, j1) k1 (.fence .tcAfter)) (h : X.H.ev i0 = .own u (u, j) k (.issue c)) (hc : c.tcgen05 = true) (h1 : j1 < j) (ha : X.H.issueOf a = some i0) (ho : X.H.obj a = false) : X.H.BasePath f a := by
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  exact (CausalPo.base ⟨Prog.po_own hro hf h (.inl h1), allocator_fence hf, .inl (by simp [tcgen05, hf, h, hc])⟩).trans (IssueEdge.base ⟨ho, ha⟩)
end

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}

/-- **A commit's arrival completes the MMAs its thread issued before it**, and a wait for its phase takes them on. -/
theorem Begun.committed (B : W.Begun) {u u' : Threads S} (hκ : u'.1 = u.1) (hc : u'.2.1.val = u.2.1.val) {x : Nat} (hx : x ∈ words) (hcom : commits.contains x = true) (hu : holds x (W.who u).w (W.who u).el = true) {i0 a e' : X.E} {j k i' k' : Nat} {c : AsyncOp} {z' : Ev Loc}
    (h : X.H.ev i0 = .own u (u, j) k (.issue c)) (hcc : c.committed = true) (ha : X.H.issueOf a = some i0) (ho : X.H.obj a = false) (h' : X.H.ev e' = .own u' (u', i') k' z') (lt : W.arrs u x (j + 1) < W.hops u' x i') (c' : X.H.Enters e') :
    ∃ s, X.H.CompletedBy a s ∧ X.H.BasePath s e' := by
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h'
  obtain ⟨ia, iq, m, m', b, s, q, h1, h2, h3, h4, h5, h6, -, h8, -, h10, h11, h12, -, h14⟩ := B.cross hκ hc hx hu (List.getElem?_eq_some_iff.1 hr).1.le (Run.here h') lt
  obtain ⟨o, x', kk⟩ := m
  obtain ⟨o', x'', kk'⟩ := m'
  cases h11
  obtain ⟨v, h12⟩ := h12
  cases kk with
  | init => cases h5
  | hop => cases h5
  | cp b => exact (h6 b rfl).elim
  | arr n tx =>
    obtain ⟨j, y, g1, g2, -⟩ := h3
    have := List.all_eq_true.1 (List.all_eq_true.1 commits_all y.1 (Tag.mem_all _ (W.tag_ok u g1))) _ g2
    simp only at this h4
    rw [h4, hcom] at this; cases this
  | com =>
    obtain ⟨is, v', g1, g2⟩ := h8
    exact ⟨s, commit_reports ⟨ha, by simp [Exec.asyncOp, h]⟩ ho hcc (Prog.po_own hro h g1 (.inl (by omega))) (by simp [Exec.asyncOp, g1]) g2, h14.trans (Run.path h12 h' (.inl h2) (.inl (by simp [tcgen05, h12])) c')⟩

/-- **A copy's signal completes the copy**, its reads and writes, and a wait for its phase takes them on. -/
theorem Begun.copied (B : W.Begun) {u u' : Threads S} (hκ : u'.1 = u.1) (hc : u'.2.1.val = u.2.1.val) {j : Nat} {m : Mark} {b : Nat} (hm : W.Marks u j m) (hk : m.k = .cp b) {i0 a e' : X.E} {i' k' : Nat} {z' : Ev Loc}
    (h : X.H.ev i0 = .own u (u, j) 0 (.issue .bulkMb)) (ha : X.H.issueOf a = some i0) (ho : X.H.obj a = false) (h' : X.H.ev e' = .own u' (u', i') k' z') (lt : W.arrs u m.a j < W.hops u' m.a i') (c' : X.H.Enters e') :
    ∃ s, X.H.CompletedBy a s ∧ X.H.BasePath s e' := by
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h'
  obtain ⟨iq, h1, m', b', q, h2, h3, h4, h5, h6⟩ := W.hop_there u' (w := ⟨u.1, u.2.1.val, m.a⟩) hκ hc (Nat.zero_lt_of_lt lt) le_rfl (List.getElem?_eq_some_iff.1 hr).1.le (Run.here h')
  have hb : m.k.brings = true := by rw [hk]; rfl
  have hf := W.form u hm hb
  rw [hk] at hf
  have hf : (parts m.a)[(W.cnt u m.a j).c]? = some b := hf
  have hs : W.seatOf u j m = count m.a + (W.cnt u m.a j).c := by unfold seatOf; rw [hk]
  obtain ⟨s, ⟨v, ia, n, g1, g2, g3, g4, g5, g6, g7, g8⟩, -, -, k4⟩ := B.heard h6 lt (p := W.seatOf u j m) (by have := (List.getElem?_eq_some_iff.1 hf).1; rw [hs]; simp only; omega)
  have g3 : n.a = m.a := g3
  obtain ⟨rfl, rfl, rfl⟩ := W.seat_step g1.symm g2.symm g3.symm hm g4 hb g5 (by rw [g3]; exact g6) g7
  obtain ⟨o, x', kk⟩ := m
  obtain ⟨o', x'', kk'⟩ := m'
  cases hk; cases h4
  obtain ⟨is, v', g9, g10⟩ := g8
  obtain ⟨v, h5⟩ := h5
  obtain ⟨r0, -, hr0, -⟩ := Run.own_pos h
  obtain ⟨_, _, _, _, _, R, -⟩ := W.mark_rec u hm hr0 (Run.here h)
  obtain rfl : i0 = is := (Run.own_one u hr0 (by rw [R]; rfl) h g9).1
  exact ⟨s, ⟨ho, .inl ⟨⟨i0, ha, by simp [Exec.issueOf, g10]⟩, by simp [Exec.obj, Exec.acc?, g10, Access.signal, Op.obj, Upd.obj]⟩⟩, k4.trans (Run.path h5 h' (.inl h1) (.inl (by simp [tcgen05, h5])) c')⟩
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Run.waited
#print axioms Lachesis.MegaMhc.Run.fence_on
#print axioms Lachesis.MegaMhc.Ways.Begun.committed
#print axioms Lachesis.MegaMhc.Ways.Begun.copied
