import Kernels.GemmListener.TmemGrant

/-! # The address of Tensor Memory: put once, and loaded behind a meeting -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c p : Nat} {x x' : Entry} {y : Ev Loc} {e a b q : E} {v v' : Val}

/-- The block's first lane puts the address. -/
def Put (W : World k d E) (c : Nat) (a : E) : Prop := ∃ t i n, W.Do t i grantAt (if rk k c % 2 = 0 then 6 else 3) (.acc ⟨by_ c ptrAt 4, .write .weak n⟩) a ∧ t.1.val = c ∧ wp t = 0 ∧ ln t = 0

theorem Put.one (R : W.Right) (h : W.Put c a) (h' : W.Put c b) : a = b := by
  obtain ⟨t, i, n, D, h1, h2, h3⟩ := h
  obtain ⟨t', i', n', D', h1', h2', h3'⟩ := h'
  obtain rfl := thread_ext (h1.trans h1'.symm) (h2.trans h2'.symm) (h3.trans h3'.symm)
  exact alloc_one R D D' (by split <;> decide) by_meet

theorem ptr_at (R : W.Right) (hp : 384 ≤ p ∧ p < 512) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) : p < 388 ∧ (W.Put c e ∨ ∃ t i x v, W.Do t i x 0 (.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩) e ∧ x.act = .ptr ∧ t.1.val = c) := by
  have h2 : ∀ c' r q, sm c p ≠ .cell c' r q := fun _ _ _ h => by unfold sm at h; cases h
  have h3 : ∀ c' n, sm c p ≠ .alloc c' n := fun _ _ h => by unfold sm at h; cases h
  have h4 : ∀ c', sm c p ≠ .hand c' := fun _ h => by unfold sm at h; cases h
  obtain ⟨t, i, x, j, b, D, hT, hl⟩ := word_at R hi hl (.inr (.inr (.inr ⟨_, _, rfl, hp⟩))) h2
  have by' {c' : Nat} (h : sm c p ∈ by_ c' ptrAt 4) : c' = c ∧ p < 388 := by
    obtain ⟨p', h, h5, h6⟩ := mem_by.1 h
    unfold sm at h; cases h; exact ⟨rfl, h6⟩
  generalize hx : x.act = a at hT
  cases hT
  case ptrE h0 hr =>
    obtain ⟨hw, rfl⟩ := alloc_at R D hx
    obtain ⟨rfl, h⟩ := by' hl
    exact ⟨h, .inl ⟨t, i, _, by rw [ite_eq_left hr]; exact D, rfl, hw, h0⟩⟩
  case ptrO h0 hr =>
    obtain ⟨hw, rfl⟩ := alloc_at R D hx
    obtain ⟨rfl, h⟩ := by' hl
    exact ⟨h, .inl ⟨t, i, _, by rw [ite_eq_right (by omega)]; exact D, rfl, hw, h0⟩⟩
  case ptr => obtain ⟨rfl, h⟩ := by' hl; exact ⟨h, .inr ⟨t, i, x, _, D, hx, rfl⟩⟩
  case cells => exact ((List.mem_append.1 hl).elim (not_cells h2) (not_cells h2)).elim
  case freeCells => exact (not_cells h2 hl).elim
  all_goals first | exact (h3 _ _ (List.mem_singleton.1 hl)).elim | exact (h4 _ (List.mem_singleton.1 hl)).elim

/-- **Who loads the address comes after it was put.** -/
theorem put_first (R : W.Right) (D : W.Do t i x 0 (.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩) e) (hx : x.act = .ptr) (hc : t.1.val = c) : ∃ a, W.Put c a ∧ W.H.BasePath a e := by
  -- before what the first lane does behind the allocation
  have put {u : Thread k} {i j : Nat} {x : Entry} {b : Access Loc Empty .thread} {a : E} (A : W.Do u i x j (.acc b) a) (hu : u.1.val = c) (hw : wp u = 0) (h0 : ln u = 0) (hlt : grantAt.lt x) (hb : tcEv (.acc b) = false) : ∃ a', W.Put c a' ∧ W.H.BasePath a' a := by
    obtain ⟨i1, q, _, ⟨n, rfl⟩, Q⟩ := A.earlier R (x' := grantAt) (j' := if rk k u.1 % 2 = 0 then 6 else 3) (S := fun y => ∃ n, y = .acc ⟨by_ u.1 ptrAt 4, .write .weak n⟩) (in_before (by unfold before; rw [ite_eq_left hw, hw]; exact .head _)) (fun h => by cases h) hlt fun hp hf h => by
      change Did k d u.1 (wp u) (ln u) 818 (m0 0) .alloc _ _ _ _ at h
      cases h with
      | allocLane hl => exact (hl h0).elim
      | allocEven _ hc => rw [ite_eq_left hc]; exact ⟨0, _, rfl, _, rfl⟩
      | allocOdd _ hc => rw [ite_eq_right (by omega)]; exact ⟨0, _, rfl, _, rfl⟩
      | bad => simp [StepOut.fails] at hf
      | loose hp' => exact (hp' hp).elim
    rw [hu] at Q
    exact ⟨q, ⟨u, i1, n, Q, hu, hw, h0⟩, do_path R Q A (.inl hlt) rfl hb⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := W.set.thread (c := c) (w := 0) (l := 0) (by rw [← hc]; exact t.1.isLt) (by decide) (by decide)
  rcases at_ptr (R.mem D).1 hx with ⟨hw, hx'⟩ | ⟨hw, hx'⟩
  · obtain ⟨i1, q, vq, Q, h⟩ := met_ R D hw (by rw [hx', hw]; exact lt_line rfl rfl (by decide))
    obtain ⟨n, m, a, b, A, hb, hp⟩ := h g (Fin.ext (hg1.trans hc.symm)) hg2
    obtain ⟨a', h1, h2⟩ := put A hg1 hg2 hg3 (lt_line rfl rfl (by decide)) hb
    exact ⟨a', h1, (h2.trans hp).trans (do_path R Q D (.inl (by rw [hx', hw]; exact lt_line rfl rfl (by decide))))⟩
  · have hlt : (op 1094 (m0 (wp t)) (.barSync 6 160)).lt x := by rw [hx']; exact lt_line rfl rfl (Nat.lt_succ_self _)
    obtain ⟨i1, q, b, Q, hb, n, m, a, b', A, hb', hp⟩ := six R D hw hlt (hg1.trans hc.symm) ⟨hg2, hg3⟩
    obtain ⟨a', h1, h2⟩ := put A hg1 hg2 hg3 (lt_line rfl rfl (by decide)) hb'
    exact ⟨a', h1, (h2.trans hp).trans (do_path R Q D (.inl hlt) hb)⟩

/-- A put is a write of a number, and data. -/
theorem Put.kind (h : W.Put c a) : W.H.Data a ∧ W.H.Writes a ∧ ¬W.H.Reads a ∧ (∃ n, W.H.wv a = .num n) ∧ W.H.proxy a = .generic ∧ ¬W.H.IsInit a ∧ ∀ p, 384 ≤ p ∧ p < 388 → W.H.In a (sm c p) := by
  obtain ⟨t, i, n, D, -⟩ := h
  exact ⟨.write D.ev, by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp [Exec.Reads, acc?, D.ev, Op.reads, Op.rv?], ⟨n, by simp [Exec.wv, acc?, D.ev]⟩, proxy_own D.ev, not_init_own D.ev, fun p hp => by
    simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, hp.1, hp.2⟩⟩
end World

/-- Of the bytes 384 to 512 the first four hold the address; the others are nobody's. -/
theorem held_ptr {E : Type} {W : World k d E} {c p : Nat} (R : W.Right) (hp : 384 ≤ p ∧ p < 512) : Held W.H (sm c p) W.Done := by
  have at_ {e : E} (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) := World.ptr_at R hp hi hl
  have num {a : E} (hw : W.H.Writes a) (hi : ¬W.H.IsInit a) (hl : W.H.In a (sm c p)) : W.Put c a := by
    rcases (at_ hi hl).2 with h | ⟨_, _, _, _, D, -⟩
    · exact h
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
  have data {a : E} (hi : ¬W.H.IsInit a) (hl : W.H.In a (sm c p)) : W.H.Data a := by
    rcases (at_ hi hl).2 with h | ⟨_, _, _, _, D, -⟩
    · exact h.kind.1
    · exact .read D.ev
  have get {e : E} (hr : W.H.Reads e) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) : ∃ a, W.Put c a ∧ W.H.Cause a e := by
    rcases (at_ hi hl).2 with h | ⟨t, i, x, v, D, hx, hc'⟩
    · exact (h.kind.2.2.1 hr).elim
    · obtain ⟨a, h1, h2⟩ := World.put_first R D hx hc'
      exact ⟨a, h1, W.ha.base_cause h2 h1.kind.2.2.2.2.1 (proxy_own D.ev)⟩
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' _ => ?_, fun {r w} hr hi _ hl hw hl' => ?_, fun hf e hi hm hl op hop => ?_, fun {a b} hco _ ho hw hi hl hl' => ?_, fun _ e hi _ hl hs => ((data hi hl).2.1 hs).elim, fun _ _ {a} hw hi hl _ => ?_⟩
  · have ha := num hw hi hl
    have hr : W.H.Reads b := by
      rcases hm with h | h
      · exact h
      · exact (hne (ha.one R (num h hi' hl'))).elim
    obtain ⟨a', h1, h2⟩ := get hr hi' hl'
    obtain rfl := ha.one R h1
    exact .inr (.inl h2)
  · obtain ⟨a, h1, h2⟩ := get hr hi hl
    by_cases h : W.H.IsInit w
    · obtain ⟨-, h3, h4, -, -, h5, h6⟩ := h1.kind
      have h6 := h6 p ⟨hp.1, (at_ hi hl).1⟩
      exact .inr (.inr ⟨a, h3, h6, W.ha.wf.co_init _ _ h h3 ⟨_, hl', h6⟩ (by rintro rfl; exact h5 h), by rintro rfl; exact h4 hr, h2⟩)
    · exact .inl (num hw h hl').kind.2.2.2.1
  · obtain ⟨ho, _, hd⟩ := data hi hl
    exact hd op hop fun hr => hf.value W.ha hr ho
  · by_cases h : W.H.IsInit a
    · rw [W.init_val h hl, sm_eq] at ho; cases ho
    · obtain ⟨n, hn⟩ := (num (W.ha.wf.co_wf _ _ hco).1 h hl).kind.2.2.2.1
      rw [hn] at ho; cases ho
  · obtain ⟨n, hn⟩ := (num hw hi hl).kind.2.2.2.1
    rw [hn]; rfl
end Lachesis.GemmListener
