import Kernels.MegaMoeEightGpus.OwnOver
import Kernels.MegaMoeEightGpus.OwnFull
import Proofs.Kit.Matrix.Data

/-! # The first use of the warps' places for rows -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- An access of a copy in the asynchronous proxy, at one block's shared bytes. -/
structure InSmem (W : World k C) (c : Nat) (e e0 : W.E) (b : Access Loc W.E .unit) : Prop where
  ev : W.H.ev e = .unit e0 b
  issue : ∃ (t : Thread k) (r : k.Th × Nat) (j : Nat) (y : AsyncOp), W.H.ev e0 = .own t r j (.issue y) ∧ y.asyncProxy = true ∧ y.tcgen05 = false
  op : b.op.operand? = none ∨ b.op.operand? = some .src
  obj : b.op.obj = false
  fp : ∀ l ∈ b.fp, ∃ o, l = sm k c o
  ne : b.fp ≠ []

namespace InSmem
variable {c : Nat} {e e' e0 e0' : W.E} {b b' : Access Loc W.E .unit}
theorem proxy (h : InSmem W c e e0 b) : W.H.proxy e = .async := by
  obtain ⟨t, r, j, y, h1, h2, -⟩ := h.issue
  have h6 : b.fp.all (W.H.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by
    obtain ⟨o, rfl⟩ := h.fp l hl
    rw [(home_sm W c o).2]; rfl
  unfold Exec.proxy
  rw [h.ev]
  rcases h.op with h5 | h5 <;>
    simp only [h5, h.obj, Exec.asyncOp, h1, Option.any_some, h2, h6, Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
theorem cta (h : InSmem W c e e0 b) : W.H.ctaOf e = (k.κ.val, c) := by
  obtain ⟨t, r, j, y, h1, -⟩ := h.issue
  obtain ⟨l, ls, hf⟩ := List.exists_cons_of_ne_nil h.ne
  obtain ⟨o, rfl⟩ := h.fp l (by rw [hf]; exact .head _)
  exact cta_unit h.ev h1 hf
theorem address (h : InSmem W c e e0 b) : W.H.address e = some 0 := by
  obtain ⟨l, ls, hf⟩ := List.exists_cons_of_ne_nil h.ne
  obtain ⟨o, rfl⟩ := h.fp l (by rw [hf]; exact .head _)
  unfold Exec.address; rw [h.ev]
  change (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address b.fp = some 0
  rw [hf, sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _
/-- It is at a byte of shared memory where it names it. -/
theorem mem (h : InSmem W c e e0 b) {l : Loc} (hl : W.H.In e l) : ∃ o, l = sm k c o := by
  have : l ∈ b.fp.map k.byte := by rw [← World.fp_unit h.ev]; exact hl
  obtain ⟨l', h1, rfl⟩ := List.mem_map.1 this
  obtain ⟨o, rfl⟩ := h.fp l' h1
  exact ⟨o, by rw [sm_def]; exact byteOf_own (S := k.S) (o := some k.κ.val) (l := .byte smem (some (c, none)) o) (by intro _ _ h; cases h)⟩
/-- **Two such accesses of one block are ordered by a way from the first to the second's issue.** -/
theorem cause (h : InSmem W c e e0 b) (h' : InSmem W c e' e0' b') (hne : e ≠ e') (hc : W.H.BaseCause e e0') : W.H.Cause e e' := by
  refine .inl ⟨hne, .inl ⟨hc.path (IssueEdge.base ⟨?_, ?_⟩), h.proxy.trans h'.proxy.symm, h.cta.trans h'.cta.symm, h.address.trans h'.address.symm⟩⟩
  · simp [Exec.obj, Exec.acc?, h'.ev, h'.obj]
  · simp [Exec.issueOf, h'.ev]
theorem plain (h : InSmem W c e e0 b) : W.H.tcgen05 e0 = false := by
  obtain ⟨t, r, j, y, h1, -, h2⟩ := h.issue
  unfold Exec.tcgen05; rw [h1]; exact h2
end InSmem

/-- A use of place `o` of block `c`'s rows by a warp of the first four: a copy in, or a copy out. -/
structure RowUse (W : World k C) (c o : Nat) (wr : Bool) (e e0 : W.E) (t : Thread k) (i : Nat) (b : Access Loc W.E .unit) : Prop where
  mem : InSmem W c e e0 b
  cta : t.1.val = c
  lt : i < (W.runs t).length
  past : W.Past t i
  low : rowAt (wp t) ≤ o
  high : o < rowAt (wp t) + 7168
  four : wp t < 4
  how : if wr then W.pc t i = 680 ∧ W.H.ev e0 = .own t (t, i) 0 (.issue .bulkMb) ∧ ∃ r, b.op = .copy r ∧ ∃ n, W.H.rv r = .num n else W.pc t i = 757 ∧ W.H.ev e0 = .own t (t, i) 0 (.issue .bulkGroup) ∧ ∃ v, b.op = .read .weak (.feed .src) v

namespace World
theorem c5803 : domOk 5803 [(5804, 6483)] = true := by decide +kernel
theorem lastUse_in : ∀ p ∈ lastUse, 5804 ≤ p ∧ p < 6483 := by decide +kernel

theorem of_unit {e e0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i i' : Nat} {t' : Thread k} {j : Nat} {y : Ev Loc} (he : W.H.ev e = .unit e0 b) (h0 : W.H.ev e0 = .own t (t, i) j y) (ho : W.Of e t' i') : t' = t ∧ i' = i := by
  obtain ⟨i0, j', y', h1, h2 | h2⟩ := ho
  · rw [← h2, he] at h1; cases h1
  · simp only [Exec.issueOf, he, Option.some.injEq] at h2; subst h2
    rw [h0] at h1
    injection h1 with h1 h2
    exact ⟨(k.th_inj h1).symm, (Prod.mk.inj h2).2.symm⟩
theorem of_root {e e0 : W.E} {t t' : Thread k} {i i' j : Nat} {y : Ev Loc} (h0 : W.H.ev e0 = .own t (t, i) j y) (hroot : e0 = e ∨ W.H.issueOf e = some e0) (ho : W.Of e t' i') : t' = t ∧ i' = i := by
  rcases hroot with rfl | hroot
  · obtain ⟨i0, j', y', h3, h4 | h4⟩ := ho
    · rw [← h4, h0] at h3
      injection h3 with h1 h2
      exact ⟨(k.th_inj h1).symm, (Prod.mk.inj h2).2.symm⟩
    · simp [Exec.issueOf, h0] at h4
  · obtain ⟨b, hb⟩ := issue_unit hroot
    exact of_unit hb h0 ho
theorem of_not_init {e : W.E} {t : Thread k} {i : Nat} (h : W.Of e t i) : ¬W.H.IsInit e := by
  rintro ⟨_, _, h'⟩
  obtain ⟨i0, j', y', h3, h4 | h4⟩ := h
  · rw [← h4, h'] at h3; cases h3
  · simp [Exec.issueOf, h'] at h4

/-- What the copies fetch is a number. -/
theorem fetched_num (F : Fetched W) {t : Thread k} {q o n : Nat} (hq : q < 8) {r e0 : W.E} {i j : Nat} {y : Ev Loc} {v : Val} (h0 : W.H.ev e0 = .own t (t, i) j y) (hr : W.H.ev r = .unit e0 ⟨bufRun k q o n, .read .weak (.feed .src) v⟩) (ho : ∀ b < n, At.token ≤ o + b ∧ o + b < At.sharedInner ∨ 1965103872 ≤ o + b ∧ o + b < At.size) : ∃ n, W.H.rv r = .num n := by
  refine F ⟨t, by unfold Exec.thOf; rw [hr]; simp only [h0]⟩ (by simp [Exec.Reads, Exec.acc?, hr, Op.reads]) (by simp [Exec.Writes, Exec.acc?, hr, Op.writes]) (by simp [Exec.obj, Exec.acc?, hr, Op.obj]) fun l hl => ?_
  rw [fp_unit hr] at hl
  obtain ⟨l', h1, rfl⟩ := List.mem_map.1 hl
  obtain ⟨b, h2, h3⟩ := bufRun_byte W.set hq l' h1
  exact ⟨q, hq, o + b, h3, ho b h2⟩

/-- **Who uses the places for rows before the block's last barrier but one**, and that nobody uses what lies between them and the experts' counters. -/
theorem row_use (TN : ToldAll W) (F : Fetched W) {e : W.E} {c o : Nat} (hold : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm k c o)) (h1 : 1536 ≤ o) (h2 : o < 30720) :
    ∃ wr e0 t i b, RowUse W c o wr e e0 t i b := by
  obtain ⟨t1, i1, ho, h0⟩ := hold
  have hi := of_not_init ho
  have copyIn : ∀ {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc}, W.pc t i = 680 → W.H.ev e0 = .own t (t, i) j y → e0 = e ∨ W.H.issueOf e = some e0 → ∃ wr e0 t i b, RowUse W c o wr e e0 t i b := fun {t i j e0 y} hx he0 hroot => by
    obtain ⟨rfl, rfl, -, q, oq, ld, r, w, u0, u1, hq, o1, o2, g1, g2, g4, g5, g6, -⟩ := in_events TN hx he0
    have hw := pull_warp (ev_lt he0) (past_of he0) (by omega)
    rcases hroot with rfl | h3
    · unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · exact (bufRun_sm ((in_unit g1).1 hl)).elim
    · obtain ⟨o', h4, h5, h6⟩ := g4 _ ((in_unit g2).1 hl)
      obtain ⟨rfl, rfl⟩ := sm_inj h4
      refine ⟨true, e0, t, i, _, ⟨⟨g2, ⟨_, _, _, _, he0, rfl, rfl⟩, .inl rfl, rfl, fun l hl => let ⟨o', h, _⟩ := g4 l hl; ⟨o', h⟩, List.ne_nil_of_mem (g5 _ h5 h6)⟩, rfl, ev_lt he0, past_of he0, h5, h6, hw, ⟨hx, he0, r, rfl, ?_⟩⟩⟩
      have hs : At.scale = 289312512 := rfl
      have hs' : At.sharedInner = 325393152 := rfl
      exact fetched_num F hq he0 g1 fun b hb => .inl (by omega)
    · obtain ⟨-, h5, -⟩ := mem_mb.1 ((in_unit hb).1 hl)
      unfold rowMb at h5; omega
  have copyOut : ∀ {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc}, W.pc t i = 757 → W.H.ev e0 = .own t (t, i) j y → e0 = e ∨ W.H.issueOf e = some e0 → ∃ wr e0 t i b, RowUse W c o wr e e0 t i b := fun {t i j e0 y} hx he0 hroot => by
    obtain ⟨rfl, rfl, -, ls, r, w, u0, g1, g2, g3, g4, g5⟩ := out_events TN hx he0
    have hw := pull_warp (ev_lt he0) (past_of he0) (by omega)
    rcases hroot with rfl | h3
    · unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g5 hb with rfl | rfl
    · obtain ⟨o', h4, h5, h6⟩ := g3 _ ((in_unit g1).1 hl)
      obtain ⟨rfl, rfl⟩ := sm_inj h4
      exact ⟨false, e0, t, i, _, ⟨⟨g1, ⟨_, _, _, _, he0, rfl, rfl⟩, .inr rfl, rfl, fun l hl => let ⟨o', h, _⟩ := g3 l hl; ⟨o', h⟩, List.ne_nil_of_mem (g4 _ h5 h6)⟩, rfl, ev_lt he0, past_of he0, h5, h6, hw, ⟨hx, he0, u0, rfl⟩⟩⟩
    · exact (bufRun_sm ((in_unit g2).1 hl)).elim
  rcases shut TN shutsR (by decide) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  · rcases List.mem_append.1 hpc with hpc | hpc
    · simp only [rowUse, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with h | h
      · exact copyIn h he0 hroot
      · exact copyOut h he0 hroot
    · exfalso
      obtain ⟨rfl, rfl⟩ := of_root he0 hroot ho
      have h3 := lastUse_in _ hpc
      have := (W.way t1).dom c5803 hil.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h3) (by change W.pc t1 i1 < tlen; unfold tlen; omega)
      omega
  · obtain ⟨t, i, y, g1, g2, g3, g4, g5 | g5⟩ := feeds TN hev hbw ((in_unit hev).1 hl)
    · exact copyOut g5 g1 (.inr (by simp [Exec.issueOf, hev]))
    · omega
end World
end Lachesis.MegaMoeEightGpus
