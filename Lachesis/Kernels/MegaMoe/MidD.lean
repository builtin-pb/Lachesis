import Kernels.MegaMoe.MidC
import Kernels.MegaMoe.EpiZ2

/-! # The copies' accesses of the device's memory, and what makes a byte of it safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- An access of a copy in the asynchronous proxy, all in the device's memory. -/
structure InDev (W : World k d C) (e : W.E) (t : Thread k) (i : Nat) (b : Access Loc W.E .unit) : Prop where
  ev : ∃ i0, W.H.ev e = .unit i0 b ∧ ∃ y : AsyncOp, W.H.ev i0 = .own t (t, i) 0 (.issue y) ∧ y.asyncProxy = true ∧ y.tcgen05 = false
  op : (∃ v, b.op = .read .weak (.feed .src) v) ∨ ∃ q, b.op = .copy q
  fp : ∀ l ∈ b.fp, ∃ a x, l = .heap a x

theorem space_heap (W : World k d C) (a x : Nat) : W.H.space (.heap a x) = .global := by rw [W.he.space]; rfl

namespace InDev
variable {e : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit}
theorem obj (h : InDev W e t i b) : W.H.obj e = false := by
  obtain ⟨i0, h1, -⟩ := h.ev
  rcases h.op with ⟨v, h2⟩ | ⟨q, h2⟩ <;> simp [Exec.obj, Exec.acc?, h1, h2, Op.obj]
theorem proxy (h : InDev W e t i b) : W.H.proxy e = .async := by
  obtain ⟨i0, h1, y, h2, h3, -⟩ := h.ev
  have h6 : b.fp.all (W.H.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by
    obtain ⟨a, x, rfl⟩ := h.fp l hl
    rw [space_heap]; rfl
  unfold Exec.proxy
  rw [h1]
  rcases h.op with ⟨v, h4⟩ | ⟨q, h4⟩ <;> simp [h4, Op.obj, Op.operand?, Exec.asyncOp, h2, h3, h6]
theorem cta (h : InDev W e t i b) : W.H.ctaOf e = t.1.val := by
  obtain ⟨i0, h1, y, h2, -⟩ := h.ev
  have ht : W.H.thOf e = some t := by unfold Exec.thOf; rw [h1]; simp only [h2]
  have hf : b.fp.find? (W.H.space · = .shared) = none := List.find?_eq_none.2 fun l hl => by
    obtain ⟨a, x, rfl⟩ := h.fp l hl
    rw [space_heap]; simp
  unfold Exec.ctaOf
  rw [h1, ht]
  simp only [hf, Option.map_none, Option.getD_none]
  have := W.he.own_cta h2
  unfold Exec.ctaOf Exec.thOf at this
  rwa [h2] at this
theorem of (h : InDev W e t i b) : W.Of e t i := by
  obtain ⟨i0, h1, y, h2, -⟩ := h.ev
  exact ⟨i0, _, _, h2, .inr (by simp [Exec.issueOf, h1])⟩
theorem data (h : InDev W e t i b) : W.H.Data e := by
  obtain ⟨i0, h1, y, h2, -⟩ := h.ev
  rcases h.op with ⟨v, h4⟩ | ⟨q, h4⟩
  · simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h1, h4, Op.obj, Op.scope?, Exec.Reads, Exec.rv, Op.rv?, Op.reads, Op.defined]
    rintro n rfl; rfl
  · simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h1, h4, Op.obj, Op.scope?, Op.defined]
/-- **A way through the thread's own proxy fence for the device's memory** brings a write done elsewhere to a copy issued behind the fence. -/
theorem behind (h : InDev W e t i b) {x f0 f i0 : W.E} {m : Nat} (hne : x ≠ e) (h1 : W.H.BaseCause x f0) (h2 : W.H.Surfaces x f0) (h3 : W.H.BasePath f0 f) (hf : W.H.ev f = .own t (t, m) 0 (.fence (.proxy (.sp .global)))) (h0 : W.H.issueOf e = some i0) (h4 : W.H.BasePath f i0) : W.H.Cause x e := by
  refine .inl ⟨hne, .inr ⟨f0, h1, h2, .inr ⟨f, f, ⟨?_, ?_⟩, .inl ⟨by simp, h3.along x⟩, .refl, (show W.H.BasePath f e from h4.trans (IssueEdge.base ⟨h.obj, h0⟩)).along x⟩⟩⟩
  · rw [h.cta, cta_own hf]; exact .head _
  · rw [hf]
    obtain ⟨j0, g1, -⟩ := h.ev
    refine ⟨rfl, h.proxy, fun l hl => ?_⟩
    obtain ⟨a, y, rfl⟩ := h.fp l (by simpa [Exec.In, Exec.fp, g1] using hl)
    exact ⟨space_heap W a y, fun h => by cases h⟩
end InDev

/-- **A byte of the buffer is safe** if its uses are plain, store numbers, and each store is ordered with any other use, or stores the same. -/
theorem safe_dev {o : Nat} {l : Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) (hsz : o < Arr.size k .buffer) (T : W.E → Prop)
    (classify : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e l → T e) (data : ∀ {e}, T e → W.H.Data e) (num : ∀ {e}, T e → W.H.In e l → W.H.Writes e → ∃ n, W.H.wv e = .num n)
    (order : ∀ {e x}, T e → T x → W.H.In e l → W.H.In x l → W.H.Writes e → e ≠ x → (W.H.SameUnit e x → (W.H.operand? x).any (· != .acc)) → W.H.Cause e x ∨ W.H.Cause x e ∨ W.H.SameWrite e x) : Safe W l := by
  have hl : l = .heap 0 o := by
    have := W.set.arr_loc .buffer hsz
    rw [show Arr.addr k .buffer = bufA k from rfl, ho] at this
    exact Option.some.inj this
  subst hl
  have hs := space_heap W 0 o
  have all : ∀ {w}, W.H.Writes w → W.H.In w (.heap 0 o) → ∃ n, W.H.wv w = .num n := fun {w} hw hl => by
    by_cases hi : W.H.IsInit w
    · obtain ⟨l', v, h⟩ := hi
      obtain rfl : Loc.heap 0 o = l' := by simpa [Exec.In, Exec.fp, h] using hl
      rw [show W.H.wv w = v by simp [Exec.wv, h], W.he.initial_value h]
      exact W.set.arr_num (x := .buffer) (by decide) hsz
    · exact num (classify hi (.inr hw) hl) hl hw
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inr (order (classify hi (.inr hw) hl) (classify hi' hm hl') hl hl' hw hne hu), fun {r w} _ _ _ _ hw hl => .inl (all hw hl), fun hf {e} hi hm hl op hop => ?_, fun {a b} hc _ ho hw hi' hl hl' => ?_, fun _ {e} hi hm hl _ => ?_, fun _ {e} h => ?_, fun _ _ {a} hw _ hl _ => ?_⟩
  · obtain ⟨ho, _, hd⟩ := data (classify hi hm hl)
    exact hd op hop fun hr => hf.value W.ha hr ho
  · obtain ⟨_, hv⟩ := all (W.ha.wf.co_wf _ _ hc).1 hl
    rw [hv] at ho; cases ho
  · rw [hs]; decide
  · obtain ⟨-, -, h, -⟩ := h
    rw [hs] at h; rcases h with h | h <;> cases h
  · obtain ⟨_, hv⟩ := all hw hl
    rw [hv]; rfl
end Lachesis.MegaMoe
