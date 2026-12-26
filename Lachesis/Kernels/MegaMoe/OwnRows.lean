import Kernels.MegaMoe.OwnPull
import Kernels.MegaMoe.OwnOver

/-! # The first use of the warps' places for rows is safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- An access of a copy in the asynchronous proxy, at one block's shared bytes. -/
structure InSmem (W : World k d C) (c : Nat) (e e0 : W.E) (b : Access Loc W.E .unit) : Prop where
  ev : W.H.ev e = .unit e0 b
  issue : ∃ (t : Thread k) (r : Thread k × Nat) (j : Nat) (y : AsyncOp), W.H.ev e0 = .own t r j (.issue y) ∧ y.asyncProxy = true ∧ y.tcgen05 = false
  op : b.op.operand? = none ∨ b.op.operand? = some .src
  obj : b.op.obj = false
  fp : ∀ l ∈ b.fp, ∃ o, l = sm c o
  ne : b.fp ≠ []

namespace InSmem
variable {c : Nat} {e e' e0 e0' : W.E} {b b' : Access Loc W.E .unit}
theorem proxy (h : InSmem W c e e0 b) : W.H.proxy e = .async := by
  obtain ⟨t, r, j, y, h1, h2, -⟩ := h.issue
  have h6 : b.fp.all (W.H.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by
    obtain ⟨o, rfl⟩ := h.fp l hl
    rw [(home_sm W c o).2.1]; rfl
  unfold Exec.proxy
  rw [h.ev]
  rcases h.op with h5 | h5 <;>
    simp only [h5, h.obj, Exec.asyncOp, h1, Option.any_some, h2, h6, Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
theorem cta (h : InSmem W c e e0 b) : W.H.ctaOf e = c := by
  obtain ⟨t, r, j, y, h1, -⟩ := h.issue
  obtain ⟨l, ls, hf⟩ := List.exists_cons_of_ne_nil h.ne
  obtain ⟨o, rfl⟩ := h.fp l (by rw [hf]; exact .head _)
  exact cta_unit h.ev h1 hf
/-- **Two such accesses of one block are ordered by a way from the first to the second's issue.** -/
theorem cause (h : InSmem W c e e0 b) (h' : InSmem W c e' e0' b') (hne : e ≠ e') (hc : W.H.BaseCause e e0') : W.H.Cause e e' := by
  refine .inl ⟨hne, .inl ⟨hc.path (IssueEdge.base ⟨?_, ?_⟩), h.proxy.trans h'.proxy.symm, h.cta.trans h'.cta.symm, ?_⟩⟩
  · simp [Exec.obj, Exec.acc?, h'.ev, h'.obj]
  · simp [Exec.issueOf, h'.ev]
  · unfold Exec.address; rw [h.ev, h'.ev]; rfl
theorem plain (h : InSmem W c e e0 b) : W.H.tcgen05 e0 = false := by
  obtain ⟨t, r, j, y, h1, -, h2⟩ := h.issue
  unfold Exec.tcgen05; rw [h1]; exact h2
end InSmem

/-- A use of place `o` of block `c`'s rows by a warp of the first four: a copy in, or a copy out. -/
structure RowUse (W : World k d C) (c o : Nat) (wr : Bool) (e e0 : W.E) (t : Thread k) (i δ : Nat) (b : Access Loc W.E .unit) : Prop where
  mem : InSmem W c e e0 b
  cta : t.1.val = c
  lt : i < (W.runs t).length
  past : W.Past t i
  low : rowAt (wp t) δ ≤ o
  high : o < rowAt (wp t) δ + 2048
  four : wp t < 4
  half : δ = 0 ∨ δ = 2048
  how : if wr then (W.pc t i, δ) ∈ pullIn ∧ W.H.ev e0 = .own t (t, i) 0 (.issue .bulkMb) ∧ ∃ r, b.op = .copy r ∧ ∃ n, W.H.rv r = .num n else (W.pc t i, δ) ∈ pullOut ∧ W.H.ev e0 = .own t (t, i) 0 (.issue .bulkGroup) ∧ ∃ v, b.op = .read .weak (.feed .src) v

namespace World
theorem c5430 : domOk 5430 [(5431, 5873)] = true := by decide +kernel

theorem of_unit {e e0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i i' : Nat} {t' : Thread k} {j : Nat} {y : Ev Loc} (he : W.H.ev e = .unit e0 b) (h0 : W.H.ev e0 = .own t (t, i) j y) (ho : W.Of e t' i') : t' = t ∧ i' = i := by
  obtain ⟨i0, j', y', h1, h2 | h2⟩ := ho
  · rw [← h2, he] at h1; cases h1
  · simp only [Exec.issueOf, he, Option.some.injEq] at h2; subst h2
    rw [h0] at h1; cases h1; exact ⟨rfl, rfl⟩

/-- **Who uses the places for rows before the block's last barrier but one.** -/
theorem row_use {N : Nat → Nat} (TN : Totals W N) {e : W.E} {c o : Nat} (hold : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (h1 : 1024 ≤ o) (h2 : o < 17408) :
    ∃ wr e0 t i δ b, RowUse W c o wr e e0 t i δ b := by
  obtain ⟨t1, i1, ho, h0⟩ := hold
  have hi : ¬W.H.IsInit e := by
    rintro ⟨_, _, h⟩
    obtain ⟨i0, j', y', h3, h4 | h4⟩ := ho
    · rw [← h4, h] at h3; cases h3
    · simp [Exec.issueOf, h] at h4
  have inl : ∀ {fp : List Loc}, W.H.fp e = fp → sm c o ∈ fp := fun h => h ▸ hl
  have copyIn : ∀ {t : Thread k} {i δ j : Nat} {e0 : W.E} {y : Ev Loc}, (W.pc t i, δ) ∈ pullIn → W.H.ev e0 = .own t (t, i) j y → W.H.issueOf e = some e0 ∨ e0 = e → ∃ wr e0 t i δ b, RowUse W c o wr e e0 t i δ b := fun {t i δ j e0 y} hx he0 hroot => by
    obtain ⟨rfl, rfl, -, ls, ld, r, w, u0, u1, g1, g2, g3, g4, g5, g6, -⟩ := in_events TN hx he0
    have hw := pull_warp (ev_lt he0) (past_of he0) (by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega)
    have hδ : δ = 0 ∨ δ = 2048 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
    rcases hroot with h3 | rfl
    swap
    · unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · obtain ⟨o', -, -, h4⟩ := g3 _ (inl (by unfold Exec.fp; rw [g1]))
      obtain ⟨_, _, _, _, _, h5⟩ := allocLoc_byte h4
      rw [sm_def] at h5; cases h5
    · obtain ⟨o', h4, h5, h6⟩ := g4 _ (inl (by unfold Exec.fp; rw [g2]))
      obtain ⟨rfl, rfl⟩ := sm_inj h4
      refine ⟨true, e0, t, i, δ, _, ⟨⟨g2, ⟨_, _, _, _, he0, rfl, rfl⟩, .inl rfl, rfl, fun l hl => let ⟨o', h, _⟩ := g4 l hl; ⟨o', h⟩, List.ne_nil_of_mem (g5 _ h5 h6)⟩, rfl, ev_lt he0, past_of he0, h5, h6, hw, hδ, ⟨hx, he0, r, rfl, ?_⟩⟩⟩
      exact head_read W (by simp [Exec.Reads, Exec.acc?, g1, Op.reads]) fun l hl => by
        obtain ⟨o', h7, h8, h9⟩ := g3 l (by unfold Exec.In Exec.fp at hl; rw [g1] at hl; exact hl)
        exact ⟨o', h8, h9⟩
    · obtain ⟨-, h5, -⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hb]; rfl))
      omega
  have copyOut : ∀ {t : Thread k} {i δ j : Nat} {e0 : W.E} {y : Ev Loc}, (W.pc t i, δ) ∈ pullOut → W.H.ev e0 = .own t (t, i) j y → W.H.issueOf e = some e0 ∨ e0 = e → ∃ wr e0 t i δ b, RowUse W c o wr e e0 t i δ b := fun {t i δ j e0 y} hx he0 hroot => by
    obtain ⟨rfl, rfl, -, ls, ld, r, w, u0, vd, g1, g2, g3, g4, g5, -, g7⟩ := out_events TN hx he0
    have hw := pull_warp (ev_lt he0) (past_of he0) (by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega)
    have hδ : δ = 0 ∨ δ = 2048 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
    rcases hroot with h3 | rfl
    swap
    · unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g5 hb with rfl | rfl
    · obtain ⟨o', h4, h5, h6⟩ := g3 _ (inl (by unfold Exec.fp; rw [g1]))
      obtain ⟨rfl, rfl⟩ := sm_inj h4
      exact ⟨false, e0, t, i, δ, _, ⟨⟨g1, ⟨_, _, _, _, he0, rfl, rfl⟩, .inr rfl, rfl, fun l hl => let ⟨o', h, _⟩ := g3 l hl; ⟨o', h⟩, List.ne_nil_of_mem (g4 _ h5 h6)⟩, rfl, ev_lt he0, past_of he0, h5, h6, hw, hδ, ⟨hx, he0, u0, rfl⟩⟩⟩
    · obtain ⟨j1, -, h4⟩ := (mem_run g7).1 (inl (by unfold Exec.fp; rw [g2]))
      exact (W.set.global_ne t h4).elim
  rcases shut TN shutsR (by decide) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  · rcases List.mem_append.1 hpc with hpc | hpc
    · have hroot := hroot.symm
      simp only [rowUse, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with h | h | h | h | h | h
      · exact copyIn (δ := 0) (by rw [h]; decide) he0 hroot
      · exact copyIn (δ := 0) (by rw [h]; decide) he0 hroot
      · exact copyIn (δ := 2048) (by rw [h]; decide) he0 hroot
      · exact copyOut (δ := 0) (by rw [h]; decide) he0 hroot
      · exact copyOut (δ := 0) (by rw [h]; decide) he0 hroot
      · exact copyOut (δ := 2048) (by rw [h]; decide) he0 hroot
    · exfalso
      have h3 : t1 = t ∧ i1 = i := by
        rcases hroot with rfl | hroot
        · obtain ⟨i0, j', y', h3, h4 | h4⟩ := ho
          · rw [← h4, he0] at h3; cases h3; exact ⟨rfl, rfl⟩
          · simp [Exec.issueOf, he0] at h4
        · obtain ⟨b, hb⟩ := issue_unit hroot
          exact of_unit hb he0 ho
      obtain ⟨rfl, rfl⟩ := h3
      have := (W.way t1).dom c5430 hil.le (by have := (by decide : ∀ p ∈ lastUse, within [(5431, 5873)] p = true) _ hpc; exact this) ((W.way t1).pc_lt hil)
      omega
  · obtain ⟨t, i, y, g1, g2, g3, g4, g5 | g5⟩ := feeds TN hev hbw (inl (by unfold Exec.fp; rw [hev]))
    · have hroot : W.H.issueOf e = some i0 ∨ i0 = e := .inl (by simp [Exec.issueOf, hev])
      simp only [rowOuts, List.mem_cons, List.not_mem_nil, or_false] at g5
      rcases g5 with h | h | h
      · exact copyOut (δ := 0) (by rw [h]; decide) g1 hroot
      · exact copyOut (δ := 0) (by rw [h]; decide) g1 hroot
      · exact copyOut (δ := 2048) (by rw [h]; decide) g1 hroot
    · omega
end World
end Lachesis.MegaMoe
