import Kernels.MegaMoeEightGpus.Hpsp
import Kernels.MegaMoeEightGpus.Heap

/-!
# Which line of a kernel touches a byte of global memory

Whatever its threads were told, an event of the launch at a byte of a memory is a load's, a store's, an update's or a poll's, at the operand of its line (`Lands`), or a bulk copy's, of the bytes that it names (`Copies`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Address `n` is byte `b` of memory `m`, for the launch's threads. -/
def Addr (k : Job) (n m b : Nat) : Prop := ∃ a A, k.ℓ.allocs[a]? = some A ∧ k.g.memory a = m ∧ n = A.base + b ∧ b < A.size

theorem Addr.of {n a x : Nat} (h : k.ℓ.allocLoc 1 n = some (.heap a x)) : Addr k n (k.g.memory a) x := by
  obtain ⟨a', A, h1, h2, h3, h4⟩ := allocLoc_byte h
  cases h4
  exact ⟨a, A, h1, rfl, by omega, by omega⟩

/-- **In a rank's buffer**: rank `q`'s begins at `C.buffer k.r q`. -/
theorem Addr.buffer (h : Setup k C) {n q o : Nat} (hq : q < 8) (ha : Addr k n q o) : n = C.buffer k.r q + o ∧ o < At.size := by
  obtain ⟨a, A, h1, h2, h3, h4⟩ := ha
  have ht := congrArg (·[a]?) h.host.tensors
  simp only [List.getElem?_map, h1, Option.map_some] at ht
  have ha : a < 17 := by
    have := (List.getElem?_eq_some_iff.1 ht.symm).1
    simpa [arrs] using this
  have hm : k.g.memory a = _ := h.host.memories a ha
  rw [h2] at hm
  split at hm
  · rename_i h8
    subst hm
    have hb := h.host.buffers q hq
    unfold base at hb
    rw [show k.g.ℓ.allocs[q]? = some A from h1] at hb
    rw [List.getElem?_append_left (by simpa using h8), List.getElem?_replicate, ite_eq_left h8] at ht
    exact ⟨by rw [h3, ← hb]; rfl, by rw [← Option.some.inj ht]; exact h4⟩
  · unfold MegaMoeEightGpus.own at hm; omega

/-- **An access at an operand**: `e` is of record `i` of thread `t`, and byte `b` of memory `m` lies at an operand of its line. -/
structure Lands (W : World k C) (e : W.E) (m b : Nat) (t : Thread k) (i j : Nat) (a : Access Loc Empty .thread) : Prop where
  ev : W.H.ev e = .own t (t, i) j (.acc a)
  past : W.Past t i
  lt : i < (W.runs t).length
  /-- What the record has. -/
  has : ∃ rc, (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ ∃ st ∈ rc.own, Ev.acc a ∈ st
  writes : W.H.Writes e → gwr (line (W.pc t i)).2 = true
  at_ : ∃ y ∈ gtaps (line (W.pc t i)).2, ∃ v j', (W.st t i).val (env k t) y.1 = some v ∧ j' < y.2 ∧ Addr k (v + j') m b

/-- **A bulk copy's access**: of a map that lies in memory, or of the bytes that the copy writes or reads. -/
structure Copies (W : World k C) (e : W.E) (m b : Nat) (t : Thread k) (i : Nat) : Prop where
  past : W.Past t i
  lt : i < (W.runs t).length
  ev : ∃ i0 a x, W.H.ev e = .unit i0 a ∧ W.H.ev i0 = .own t (t, i) 0 x
  at_ : ∃ dw sw dst src sz mb, line (W.pc t i) = (none, .cpBulk dw sw dst src sz mb none false) ∧ ∃ vd vs, (W.st t i).val (env k t) dst = some vd ∧ (W.st t i).val (env k t) src = some vs ∧
    ((env k t).tmap (if sw = .sp .global then vs else vd) = none ∧ ¬W.H.Writes e ∧ (∃ j < 128, Addr k ((if sw = .sp .global then vs else vd) + j) m b) ∨
      ∃ M ps, (env k t).copies (W.st t i) dw sw vd vs M sz = some ps ∧ (M = (env k t).tmap (if sw = .sp .global then vs else vd) ∨ (env k t).tmap (if sw = .sp .global then vs else vd) = none ∧ ∃ l, (env k t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some l) ∧
        (W.H.Writes e ∧ glob dw = true ∧ ((∃ p ∈ ps, Addr k p.2 m b) ∨ mb ≠ none) ∨ ¬W.H.Writes e ∧ glob sw = true ∧ ∃ p ∈ ps, ∃ q, p.1 = some q ∧ Addr k q m b))

theorem copy_none : ((List.range len).all fun p => match line p with | (g, .cpBulk ..) => g.isNone | _ => true) = true := by decide +kernel

/-- A byte of a memory, as the launch names it. -/
theorem named_heap {l : Loc} {m b : Nat} (h : byteOf k.S l = (none, .heap m b)) (hl : l.1 = some k.κ.val) : ∃ a, l = k.own (.heap a b) ∧ k.g.memory a = m := by
  obtain ⟨o, p⟩ := l
  obtain rfl : o = some k.κ.val := hl
  by_cases hp : ∃ j x, p = .heap j x
  · obtain ⟨j, x, rfl⟩ := hp
    rw [byteOf_heap] at h
    cases h; exact ⟨j, rfl, rfl⟩
  · rw [byteOf_own fun j x e => hp ⟨j, x, e⟩] at h; cases h

namespace World
/-- **Whatever touches a byte of global memory.** -/
theorem lands {e : W.E} (hm : W.Mine e) (hmo : W.H.IsMemOp e) {m b : Nat} (hl : W.H.In e (none, .heap m b)) : (∃ t i j a, Lands W e m b t i j a) ∨ ∃ t i, Copies W e m b t i := by
  obtain ⟨u, hu⟩ := hm
  cases hev : W.H.ev e with
  | init l v => simp [Exec.thOf, hev] at hu
  | own t' q j x =>
    obtain rfl : t' = k.th u := by simpa [Exec.thOf, hev] using hu
    left
    obtain ⟨i, n, rfl, hx⟩ := W.X.own_at hev
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
    obtain ⟨rc, hr, st, hs, hj⟩ := hx
    have hr : (W.runs u)[i]? = some rc := hr
    have hs := List.mem_of_getElem? hs
    have hj := List.mem_of_getElem? hj
    have hl : (none, .heap m b) ∈ x.fp.map (byteOf k.S) := by
      have : (none, .heap m b) ∈ W.H.fp e := hl
      simp only [Exec.fp, hev] at this; exact this
    obtain ⟨l0, h1, h2⟩ := List.mem_map.1 hl
    obtain ⟨a, rfl⟩ : ∃ a, x = .acc a := by
      cases x with
      | acc a => exact ⟨a, rfl⟩
      | _ =>
        rcases hmo with h | h
        · simp [Exec.Reads, Exec.acc?, hev] at h
        · unfold Exec.Writes at h; simp [Exec.acc?, hev] at h
    have N := W.nx hr
    have hv : Valid (env k u) (W.st u i) rc (W.st u (i + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at hs; rw [List.mem_singleton.1 hs] at hj; simp at hj
    have hin := (next_within (env_within k u W.set.host.multi) N.next).2 st hs a hj l0 h1
    obtain ⟨a0, rfl, ha⟩ := named_heap h2 hin.1
    have hk := List.all_eq_true.1 kindsG _ (List.mem_range.2 N.lt)
    simp only [Bool.or_eq_true] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact absurd ⟨_, _, rfl⟩ ((far_foot N hv hk).2 st hs a hj _ h1)
    · obtain ⟨-, h3⟩ := tap_heap N hv hk
      obtain ⟨h4, y, hy, v, j', h5, h6, h7⟩ := h3 st hs a hj _ _ h1
      refine ⟨u, i, j, a, hev, past_of hev, (List.getElem?_eq_some_iff.1 hr).1, ⟨rc, hr, hv, st, hs, hj⟩, fun hw => h4 ?_, y, hy, v, j', h5, h6, ha ▸ Addr.of h7⟩
      rcases a with ⟨fp, op⟩
      simp only [Exec.Writes, Exec.acc?, hev] at hw; cases op <;> simp [Op.writes, Op.mapR] at hw ⊢
    · exfalso
      obtain ⟨g, i', hl'⟩ : ∃ g i', line (W.st u i).pc = (g, i') := ⟨_, _, rfl⟩
      rw [hl'] at hk
      cases i' <;> first | (cases hk; done) | skip
      have hg := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
      rw [hl'] at hg
      obtain rfl : g = none := by cases g with | none => rfl | some _ => cases hg
      obtain ⟨told, pick, hv'⟩ := N.step_of hl' hv
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
      obtain ⟨_, -, _, -, rfl, -⟩ := hv'
      cases hs
    · exfalso
      obtain ⟨g, i', hl'⟩ : ∃ g i', line (W.st u i).pc = (g, i') := ⟨_, _, rfl⟩
      rw [hl'] at hk
      cases i' <;> first | (cases hk; done) | skip
      rename_i cm gg
      cases cm <;> cases gg <;> first | (cases hk; done) | skip
      exact (copy_heap N hv hl').1 st hs a hj
  | unit i0 a =>
    right
    obtain ⟨t', i, w, j, rc, b0, x, name, hr, hb, hi, -, hbb⟩ := W.X.unit_at hev
    obtain rfl : t' = k.th u := by simpa [Exec.thOf, hev, hi] using hu
    have hr : (W.runs u)[i]? = some rc := hr
    obtain ⟨un, h3, h4⟩ := Option.bind_eq_some_iff.1 hb
    have h3 := List.mem_of_getElem? h3
    have h4 := List.mem_of_getElem? h4
    have hf : a.fp = b0.fp := congrArg Access.fp hbb
    have hl : (none, .heap m b) ∈ a.fp.map (byteOf k.S) := by
      have : (none, .heap m b) ∈ W.H.fp e := hl
      simp only [Exec.fp, hev] at this; exact this
    obtain ⟨l0, h1, h2⟩ := List.mem_map.1 hl
    rw [hf] at h1
    have N := W.nx hr
    have hv : Valid (env k u) (W.st u i) rc (W.st u (i + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h3; cases h3
    have hin := (next_within (env_within k u W.set.host.multi) N.next).1 un h3 b0 h4 l0 h1
    obtain ⟨a0, rfl, ha⟩ := named_heap h2 hin.1
    have hw : b0.op.writes = true ↔ W.H.Writes e := by
      have h5 : (a.op.mapR name).writes = (b0.op.mapR (Name.unit (k.th u) i w)).writes := congrArg (fun z => z.op.writes) hbb
      have e1 : ∀ {R R' : Type} (f : R → R') (o : Op R .unit), (o.mapR f).writes = o.writes := fun f o => by cases o <;> rfl
      rw [e1, e1] at h5
      rw [← h5]
      simp only [Exec.Writes, Exec.acc?, hev]
      rcases a with ⟨fp, op⟩
      cases op <;> simp [Op.writes]
    have hk := List.all_eq_true.1 kindsG _ (List.mem_range.2 N.lt)
    simp only [Bool.or_eq_true] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact absurd ⟨_, _, rfl⟩ ((far_foot N hv hk).1 un h3 b0 h4 _ h1)
    · rw [(tap_heap N hv hk).1] at h3; cases h3
    · exfalso
      obtain ⟨g, i', hl'⟩ : ∃ g i', line (W.st u i).pc = (g, i') := ⟨_, _, rfl⟩
      rw [hl'] at hk
      cases i' <;> first | (cases hk; done) | skip
      have hg := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
      rw [hl'] at hg
      obtain rfl : g = none := by cases g with | none => rfl | some _ => cases hg
      obtain ⟨told, pick, hv'⟩ := N.step_of hl' hv
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
      obtain ⟨_, -, _, -, rfl, -⟩ := hv'
      cases h3
    · obtain ⟨g, i', hl'⟩ : ∃ g i', line (W.st u i).pc = (g, i') := ⟨_, _, rfl⟩
      rw [hl'] at hk
      cases i' <;> first | (cases hk; done) | skip
      rename_i dw sw dst src sz mb cm gg
      cases cm <;> cases gg <;> first | (cases hk; done) | skip
      have hg := List.all_eq_true.1 copy_none _ (List.mem_range.2 N.lt)
      rw [hl'] at hg
      obtain rfl : g = none := by cases g with | none => rfl | some _ => cases hg
      obtain ⟨vd, vs, h5, h6, h7⟩ := (copy_heap N hv hl').2 un h3 b0 h4 _ _ h1
      refine ⟨u, i, past_of hi, (List.getElem?_eq_some_iff.1 hr).1, ⟨i0, a, x, hev, hi⟩, dw, sw, dst, src, sz, mb, hl', vd, vs, h5, h6, ?_⟩
      have ad : ∀ {n}, k.ℓ.allocLoc 1 n = some (.heap a0 b) → Addr k n m b := fun h => ha ▸ Addr.of h
      rcases h7 with ⟨h7, h8, j', h9, h10⟩ | ⟨M, ps, h7, h8, h9⟩
      · exact .inl ⟨h7, by rw [← hw, h8]; simp, j', h9, ad h10⟩
      · refine .inr ⟨M, ps, h7, h8, ?_⟩
        rcases h9 with ⟨h9, h10, h11⟩ | ⟨h9, h10, p, h11, q, h12, h13⟩
        · exact .inl ⟨hw.1 h9, h10, h11.imp (fun ⟨p, h12, h13⟩ => ⟨p, h12, ad h13⟩) id⟩
        · exact .inr ⟨by rw [← hw, h9]; simp, h10, p, h11, q, h12, ad h13⟩
end World
end Lachesis.MegaMoeEightGpus
