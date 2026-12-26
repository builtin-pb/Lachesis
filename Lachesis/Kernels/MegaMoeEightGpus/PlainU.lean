import Kernels.MegaMoeEightGpus.PlainH

/-! # What a kernel's accesses of global memory are, whatever its threads were told

A thread's own load, store, update or poll at an operand, or a bulk copy's: a plain read of global bytes that go into shared memory, or the write of bytes out of the block's own shared memory. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem taps_tap : ((List.range len).all fun p => (gtaps (line p).2).isEmpty || tapG (line p).2) = true := by decide +kernel

theorem Kind.mark {l : Loc} (h : Kind k l) : l.1 = some k.κ.val := by
  rcases h with (⟨c, -, o, -, rfl⟩ | ⟨_, -, _, -, _, -, rfl⟩ | ⟨_, -, rfl | rfl⟩) | ⟨_, -, _, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, rfl, -⟩
  · rw [sm_def]
  all_goals rfl
theorem Kind.byte {l : Loc} (h : Kind k l) {m b : Nat} (hb : k.byte l = (none, .heap m b)) : Hp k l := by
  obtain ⟨a, h1, -⟩ := named_heap (k := k) (l := l) hb h.mark; exact ⟨a, b, h1⟩
theorem Hp.byte {l : Loc} (h : Hp k l) : ∃ m b, k.byte l = (none, .heap m b) := by
  obtain ⟨i, b, rfl⟩ := h; exact ⟨_, _, k.byte_heap i b⟩

/-- The places `fp` are those that a copy into shared memory reads. -/
def LoadFrom (ev : Env Nat Loc) (s : State) (dst src : Src Nat) (sz : Span Nat) (fp : List Loc) : Prop := ∃ vd vs ps, s.val ev dst = some vd ∧ s.val ev src = some vs ∧ ev.copies s .cluster (.sp .global) vd vs (ev.tmap vs) sz = some ps ∧ ∀ l ∈ fp, ∃ p ∈ ps, ∃ q, p.1 = some q ∧ ev.locate (.sp .global) 1 q = some l
/-- **The accesses of a copy that touch global memory**, of a line that copies into shared memory or out of it. -/
theorem copy_shape (h : Setup k C) {ρ : Valuation} {s z : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line s.pc = (none, .cpBulk dw sw dst src sz mb none false)) :
    ∃ c un, r.own = [[.issue c]] ∧ c.tcgen05 = false ∧ r.unit = [un] ∧ ∀ j b, un[j]? = some b → (∃ l ∈ b.fp, Hp k l) → (∀ l ∈ b.fp, Hp k l) ∧
      (sw = .sp .global ∧ dw = .cluster ∧ (∃ v, b.op = .read .weak (.feed .src) v) ∧ LoadFrom (env k t) s dst src sz b.fp ∨ sw = .sp .shared ∧ dw = .sp .global ∧ j = 1 ∧ b.op = .copy 0) := by
  obtain ⟨vd, vs, vm, ps, ls, ld, lf, sg, u0, u1, hvd, hvs, hvm, hps, h1, h2, h3, hsg, h4⟩ := bulk_rec h N hv hl
  have hb := List.all_eq_true.1 bulks_ok _ (List.mem_range.2 N.lt)
  rw [hl] at hb
  have glo : ∀ {al n l}, (env k t).locate (.sp .global) al n = some l → Hp k l := fun {al n l} h5 => by
    rw [h.global] at h5
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h5
    obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hp; exact ⟨_, _, rfl⟩
  have clu : ∀ {al n l}, (env k t).locate .cluster al n = some l → ¬Hp k l := fun {al n l} h5 ⟨i, b, e⟩ => by
    obtain ⟨c, o, -, -, -, -, rfl⟩ := h.both_inv t h5; rw [sm_def] at e; cases e
  have own_ : ∀ {al n l}, (env k t).locate (.sp .shared) al n = some l → ¬Hp k l := fun {al n l} h5 ⟨i, b, e⟩ => by
    obtain ⟨o, -, -, rfl⟩ := h.own_inv t h5; rw [sm_def] at e; cases e
  refine ⟨_, _, by rw [h4], by split <;> rfl, by rw [h4], fun j b hj hm => ?_⟩
  obtain ⟨l0, hl0, hp0⟩ := hm
  have hun := List.mem_of_getElem? hj
  obtain ⟨rfl, rfl, hmb⟩ | ⟨rfl, rfl, rfl⟩ : dw = .cluster ∧ sw = .sp .global ∧ True ∨ dw = .sp .global ∧ sw = .sp .shared ∧ mb = none := by
    rcases dw with _ | d1 | _ <;> rcases sw with _ | d2 | _ <;> (try cases d1) <;> (try cases d2) <;> cases mb <;> first | (cases hb; done) | exact .inl ⟨rfl, rfl, trivial⟩ | exact .inr ⟨rfl, rfl, rfl⟩
  · -- into shared memory: only the read touches global bytes
    rcases List.mem_append.1 hun with hun | hun
    swap
    · split at hun
      · cases hun
      · rw [List.mem_singleton] at hun; subst hun
        obtain ⟨p, -, h5⟩ := mapM_mem h3 _ hl0; exact absurd hp0 (clu h5)
    rcases List.mem_append.1 hun with hun | hun
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hun
      rcases hun with rfl | rfl
      · exact ⟨fun l hl => by obtain ⟨p, -, h5⟩ := mapM_mem h1 _ hl; exact glo h5, .inl ⟨rfl, rfl, ⟨_, rfl⟩, vd, vs, ps, hvd, hvs, hps, fun l hl => by
          obtain ⟨q, h6, h5⟩ := mapM_mem h1 _ hl
          obtain ⟨p, h7, h8⟩ := List.mem_filterMap.1 h6
          exact ⟨p, (List.mem_filter.1 h7).1, q, h8, h5⟩⟩⟩
      · obtain ⟨p, -, h5⟩ := mapM_mem h2 _ hl0; exact absurd hp0 (clu h5)
    · exfalso
      rw [Option.mem_toList] at hun; obtain rfl := hun
      cases vm with
      | none => simp at hsg
      | some m =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hsg
        obtain ⟨l, h5, rfl⟩ := hsg
        obtain ⟨_, -, h6⟩ := mem_bytes h5 hl0
        exact clu h6 hp0
  · -- out of it: all that is written is copied
    cases hvm
    have hsg : sg = none := by simpa using hsg.symm
    subst hsg
    have hall : ∀ p ∈ ps, p.1.isSome := by
      cases sz with
      | bytes n =>
        simp only [Env.copies] at hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        cases hps
        intro p hp; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp; rfl
      | tile bs =>
        simp only [Env.copies] at hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        rw [ite_eq_right (by decide)] at hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := bind_iff.1 hps
        cases hps
        intro p hp
        obtain ⟨⟨g, a⟩, -, h5⟩ := List.mem_filterMap.1 hp
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h5; rfl
      | im2col cs os =>
        have hT := List.all_eq_true.1 tile_copies_ok _ (List.mem_range.2 N.lt)
        rw [hl] at hT; cases hT
    have hlf : lf = [] := by
      rw [List.filter_eq_nil_iff.2 fun p hp => by rw [hall p hp]; simp] at h3
      cases h3; rfl
    subst hlf
    simp only [Option.toList_none, List.append_nil, List.isEmpty_nil, ite_true] at hj
    rcases j with _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
      obtain ⟨p, -, h5⟩ := mapM_mem h1 _ hl0; exact absurd hp0 (own_ h5)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, zero_add] at hj; subst hj
      exact ⟨fun l hl => by obtain ⟨p, -, h5⟩ := mapM_mem h2 _ hl; exact glo h5, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · simp at hj

namespace World
/-- **An access of global memory, as its record has it.** -/
inductive Reaches (W : World k C) (e : W.E) : Prop
  /-- a thread's own, at an operand; -/
  | own (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec) (st : List (Ev Loc)) (ev : W.H.ev e = .own t (t, i) j (.acc b)) (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hp : W.Past t i) (hst : st ∈ rc.own) (hb : Ev.acc b ∈ st)
      (tap : tapG (line (W.pc t i)).2 = true) (shape : Tapped b.op) (all : ∀ l ∈ b.fp, Hp k l) (fp : W.H.fp e = b.fp.map k.byte)
  /-- the read of a copy into shared memory; -/
  | load (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp) (dst src : Src Nat) (sz : Span Nat) (mb : Option (Src Nat)) (ev : W.H.ev e = .unit i0 b) (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (hc : c.tcgen05 = false) (lt : i < (W.runs t).length) (hp : W.Past t i)
      (ln : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false)) (shape : ∃ v, b.op = .read .weak (.feed .src) v) (src_ : LoadFrom (env k t) (W.st t i) dst src sz b.fp) (all : ∀ l ∈ b.fp, Hp k l) (fp : W.H.fp e = b.fp.map k.byte)
  /-- the write of a copy out of it. -/
  | store (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp) (q : W.E) (un : List (Access Loc Nat .unit)) (rc : Rec) (dst src : Src Nat) (sz : Span Nat) (ev : W.H.ev e = .unit i0 b) (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (hc : c.tcgen05 = false) (hr : (W.runs t)[i]? = some rc) (hu : rc.unit = [un]) (hp : W.Past t i)
      (one : ∀ j b', un[j]? = some b' → (∃ l ∈ b'.fp, Hp k l) → j = 1)
      (ln : line (W.pc t i) = (none, .cpBulk (.sp .global) (.sp .shared) dst src sz none none false)) (shape : b.op = .copy q) (all : ∀ l ∈ b.fp, Hp k l) (fp : W.H.fp e = b.fp.map k.byte)

theorem reaches {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) {m b : Nat} (hl : W.H.In e (none, .heap m b)) : W.Reaches e := by
  obtain ⟨t, ⟨i, j, x, hev⟩ | ⟨i0, a, n, x, hev, h0⟩⟩ := hM.cases
  · obtain ⟨t', i', rc, hr, hv, hp, ⟨j', b', hev', ⟨st, h1, h2⟩, hf⟩ | ⟨_, _, _, _, hev', -⟩⟩ := hM.access hmo
    swap; · rw [hev] at hev'; cases hev'
    have N := W.nx hr
    unfold Exec.In at hl
    rw [hf] at hl
    obtain ⟨l0, h3, h4⟩ := List.mem_map.1 hl
    have hK := (Lie.foot (kinds_shut W.set t') hv).2 st h1 b' h2 l0 h3
    have hp0 := hK.byte h4
    have hk := List.all_eq_true.1 kindsG _ (List.mem_range.2 N.lt)
    simp only [Bool.or_eq_true] at hk
    have ht : tapG (line (W.st t' i').pc).2 = true := by
      rcases hk with ((hk | hk) | hk) | hk
      · exact absurd hp0 ((far_foot N hv hk).2 st h1 b' h2 _ h3)
      · exact hk
      · exfalso
        obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.st t' i').pc = (g, i1) := ⟨_, _, rfl⟩
        rw [hln] at hk
        cases i1 <;> first | (cases hk; done) | skip
        obtain rfl := bare N hv hln h1
        obtain ⟨told, pick, hv'⟩ := N.step_of hln hv
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
        obtain ⟨_, -, _, -, rfl, -⟩ := hv'
        cases h1
      · exfalso
        obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.st t' i').pc = (g, i1) := ⟨_, _, rfl⟩
        rw [hln] at hk
        cases i1 <;> first | (cases hk; done) | skip
        rename_i dw sw dst src sz mb cm gg
        cases cm <;> cases gg <;> first | (cases hk; done) | skip
        exact (copy_heap N hv hln).1 st h1 b' h2
    obtain ⟨h5, h6⟩ := tap_shape W.set N hv ht h1 h2
    exact .own t' i' j' b' rc st hev' hr hv hp h1 h2 ht h5 (h6 ⟨l0, h3, hp0⟩) hf
  · obtain ⟨t', n', u, j, rc, b0, x', hr, h1, h2, hx, h4, h5, h6, h7, h8, h9⟩ := unit_pos hev (.inr ⟨t, _, _, _, h0⟩)
    obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h1
    have N := W.nx hr
    have hv : Valid (env k t') (W.st t' n') rc (W.st t' (n' + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at g1; simp at g1
    have g1' := List.mem_of_getElem? g1
    have g2' := List.mem_of_getElem? g2
    have hf := fp_unit hev
    unfold Exec.In at hl
    rw [hf] at hl
    obtain ⟨l0, h3, h3'⟩ := List.mem_map.1 hl
    have hK := (Lie.foot (kinds_shut W.set t') hv).1 un g1' b0 g2' l0 (by rw [← h4]; exact h3)
    have hp0 := hK.byte h3'
    have hk := List.all_eq_true.1 kindsG _ (List.mem_range.2 N.lt)
    simp only [Bool.or_eq_true] at hk
    obtain ⟨dw, sw, dst, src, sz, mb, hln⟩ : ∃ dw sw dst src sz mb, line (W.st t' n').pc = (none, .cpBulk dw sw dst src sz mb none false) := by
      rcases hk with ((hk | hk) | hk) | hk
      · exact absurd hp0 ((far_foot N hv hk).1 un g1' b0 g2' _ (by rw [← h4]; exact h3))
      · rw [(tap_heap N hv hk).1] at g1'; cases g1'
      · exfalso
        obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.st t' n').pc = (g, i1) := ⟨_, _, rfl⟩
        rw [hln] at hk
        cases i1 <;> first | (cases hk; done) | skip
        have hg := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
        rw [hln] at hg
        obtain rfl : g = none := by cases g with | none => rfl | some _ => cases hg
        obtain ⟨told, pick, hv'⟩ := N.step_of hln hv
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
        obtain ⟨_, -, _, -, rfl, -⟩ := hv'
        cases g1'
      · obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.st t' n').pc = (g, i1) := ⟨_, _, rfl⟩
        rw [hln] at hk
        cases i1 <;> first | (cases hk; done) | skip
        rename_i dw sw dst src sz mb cm gg
        cases cm <;> cases gg <;> first | (cases hk; done) | skip
        have hg := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
        rw [hln] at hg
        obtain rfl : g = none := by cases g with | none => rfl | some _ => cases hg
        exact ⟨_, _, _, _, _, _, hln⟩
    obtain ⟨c, un', c1, c2, c3, c4⟩ := copy_shape W.set N hv hln
    have hx' : x' = .issue c ∧ u = 0 := by
      rw [c3] at g1
      rcases u with _ | u
      · rw [c1] at hx; simp at hx; exact ⟨hx.symm, rfl⟩
      · simp at g1
    obtain ⟨rfl, rfl⟩ := hx'
    obtain rfl : un = un' := by rw [c3] at g1; simpa using g1.symm
    obtain ⟨c5, c6⟩ := c4 j b0 g2 ⟨l0, by rw [← h4]; exact h3, hp0⟩
    rw [← h4] at c5
    rcases c6 with ⟨rfl, rfl, ⟨v, c6⟩, c8⟩ | ⟨rfl, rfl, c6, c7⟩
    · exact .load t' n' i0 a c dst src sz mb hev h2 c2 (List.getElem?_eq_some_iff.1 hr).1 (past_of h2) hln ⟨v, (h8 _ _ _).1 c6⟩ (by rw [h4]; exact c8) c5 hf
    · have hmb : mb = none := by
        have hb := List.all_eq_true.1 bulks_ok _ (List.mem_range.2 N.lt)
        rw [hln] at hb; cases mb with | none => rfl | some _ => cases hb
      subst hmb
      obtain ⟨q, hq⟩ : ∃ q, a.op = .copy q := by
        obtain ⟨fa, oa⟩ := a
        cases oa with
        | copy q => exact ⟨q, rfl⟩
        | read s o v => have := (h8 s o v).2 rfl; rw [c7] at this; cases this
        | write s v => have := (h9 s v).2 rfl; rw [c7] at this; cases this
        | rmw s q w v => have := h6 s q w v rfl; rw [c7] at this; cases this
      exact .store t' n' i0 a c q un rc dst src sz hev h2 c2 hr c3 (past_of h2) (fun j' b' e1 e2 => ((c4 j' b' e1 e2).2.resolve_left fun e3 => by cases e3.1).2.2.1) hln hq c5 hf

/-- **No line of the tensor cores' touches global memory, nothing reads a map there, and what touches it touches nothing else.** -/
theorem use_plain {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) {m b : Nat} (hl : W.H.In e (none, .heap m b)) : W.H.Plain e ∧ W.H.proxy e ≠ .tensormap ∧ ∀ l, W.H.In e l → ∃ m b, l = (none, .heap m b) := by
  have hall : ∀ {fp : List Loc}, W.H.fp e = fp.map k.byte → (∀ l ∈ fp, Hp k l) → ∀ l, W.H.In e l → ∃ m b, l = (none, .heap m b) := fun h1 h2 l h3 => by
    unfold Exec.In at h3
    rw [h1] at h3
    obtain ⟨l0, h4, rfl⟩ := List.mem_map.1 h3
    exact (h2 l0 h4).byte
  rcases W.reaches hM hmo hl with ⟨t, i, j, b, rc, st, ev, -, -, -, -, -, -, shape, all, fp⟩ | ⟨t, i, i0, b, c, dst, src, sz, mb, ev, ev0, hc, -, -, -, ⟨v, shape⟩, -, all, fp⟩ | ⟨t, i, i0, b, c, q, un, rc, dst, src, sz, ev, ev0, hc, -, -, -, -, -, shape, all, fp⟩
  · refine ⟨⟨?_, fun i hi => by simp [Exec.issueOf, ev] at hi⟩, ?_, hall fp all⟩
    all_goals
      obtain ⟨f, op⟩ := b
      rcases shape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, rfl | rfl, -, -⟩ <;> simp [Exec.tcgen05, Exec.proxy, ev]
  · obtain ⟨f, op⟩ := b
    simp only at shape; subst shape
    refine ⟨⟨by simp [Exec.tcgen05, ev], fun i' hi => ?_⟩, ?_, hall fp all⟩
    · simp only [Exec.issueOf, ev, Option.some.injEq] at hi; subst hi
      exact ⟨by simp only [Exec.tcgen05, ev0]; exact hc, by simp [Exec.obj, Exec.acc?, ev, Op.obj]⟩
    · simp only [Exec.proxy, ev, Op.operand?]
      change (if _ then Proxy.async else Proxy.generic) ≠ Proxy.tensormap; split <;> simp
  · obtain ⟨f, op⟩ := b
    simp only at shape; subst shape
    refine ⟨⟨by simp [Exec.tcgen05, ev], fun i' hi => ?_⟩, ?_, hall fp all⟩
    · simp only [Exec.issueOf, ev, Option.some.injEq] at hi; subst hi
      exact ⟨by simp only [Exec.tcgen05, ev0]; exact hc, by simp [Exec.obj, Exec.acc?, ev, Op.obj]⟩
    · simp only [Exec.proxy, ev, Op.operand?]
      change (if _ then Proxy.async else Proxy.generic) ≠ Proxy.tensormap; split <;> simp

/-- **No copy goes from global memory to global memory**, and none writes a byte of it twice. -/
theorem use_apart {a b : W.E} (hM : W.Mine a) (hne : a ≠ b) (hw : W.H.Writes a) (hb : W.H.IsMemOp b) {m o : Nat} (ha : W.H.In a (none, .heap m o)) (hlb : W.H.In b (none, .heap m o)) : ¬W.H.SameUnit a b := by
  rintro ⟨i0, h1, h2⟩
  have ib : ∃ b', W.H.ev b = .unit i0 b' := by
    cases h : W.H.ev b with
    | unit i b' => simp only [Exec.issueOf, h, Option.some.injEq] at h2; subst h2; exact ⟨_, rfl⟩
    | _ => simp [Exec.issueOf, h] at h2
  obtain ⟨b', eb⟩ := ib
  rcases W.reaches hM (.inr hw) ha with ⟨_, _, _, _, _, _, ev, _⟩ | ⟨t, i, i1, b1, c, _, _, _, _, ev, _, _, _, _, _, ⟨v, shape⟩, _, _⟩ | ⟨t, i, i1, b1, c, q, un, rc, _, _, _, ev, ev0, hc, hr, hu, -, one, ln, shape, all, fp⟩
  · simp [Exec.issueOf, ev] at h1
  · obtain ⟨f, op⟩ := b1
    simp only at shape; subst shape
    simp [Exec.Writes, Exec.acc?, ev, Op.writes] at hw
  · simp only [Exec.issueOf, ev, Option.some.injEq] at h1; subst h1
    have hMb : W.Mine b := ⟨t, by simp [Exec.thOf, eb, ev0]⟩
    rcases W.reaches hMb hb hlb with ⟨_, _, _, _, _, _, ev', _⟩ | ⟨t', i', i1', b1', c', _, _, _, _, ev', ev0', _, _, _, ln', _, _, _, _⟩ | ⟨t', i', i1', b1', c', q', un', rc', _, _, _, ev', ev0', _, hr', _, _, _, _, shape', all', _⟩
    · rw [eb] at ev'; cases ev'
    · rw [eb] at ev'; cases ev'
      rw [ev0] at ev0'
      injection ev0' with e1 e2
      obtain rfl := k.th_inj e1
      cases e2
      rw [ln] at ln'; cases ln'
    · rw [eb] at ev'; cases ev'
      have hx := ev0
      rw [ev0'] at hx
      injection hx with e1 e2
      obtain rfl := k.th_inj e1
      cases e2
      refine hne (unit_one ev eb ev0 ev0 hr fun {u j u' j' x x'} g1 g2 g3 g4 _ _ => ?_)
      obtain ⟨u1, g5, g6⟩ := Option.bind_eq_some_iff.1 g1
      obtain ⟨u2, g7, g8⟩ := Option.bind_eq_some_iff.1 g2
      rw [hu] at g5 g7
      have z : ∀ {u : Nat} {y : List (Access Loc Nat .unit)}, ([un] : List _)[u]? = some y → u = 0 ∧ y = un := fun {u y} h => by
        rcases u with _ | u
        · exact ⟨rfl, by simpa using h.symm⟩
        · simp at h
      obtain ⟨rfl, rfl⟩ := z g5
      obtain ⟨rfl, rfl⟩ := z g7
      have ex : ∀ {e : W.E} {b1 : Access Loc W.E .unit}, W.H.ev e = .unit i1 b1 → W.H.In e (none, .heap m o) → (∀ l ∈ b1.fp, Hp k l) → ∃ l ∈ b1.fp, Hp k l := fun h3 h4 h5 => by
        unfold Exec.In at h4
        rw [fp_unit h3] at h4
        obtain ⟨l, h6, -⟩ := List.mem_map.1 h4
        exact ⟨l, h6, h5 l h6⟩
      exact ⟨rfl, (one j x g6 (by rw [g3]; exact ex ev ha all)).trans (one j' x' g8 (by rw [g4]; exact ex eb hlb all')).symm⟩

/-- **What touches global memory is an access of data**; and but for a copy, it is defined if it reads a number, and leaves one. -/
theorem use_data {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) {m b : Nat} (hl : W.H.In e (none, .heap m b)) (hc : W.H.Writes e → ¬∃ i b, W.H.ev e = .unit i b) : Plainly W e := by
  rcases W.reaches hM hmo hl with ⟨t, i, j, b, rc, st, ev, -, -, -, -, -, -, shape, all, fp⟩ | ⟨t, i, i0, b, c, dst, src, sz, mb, ev, ev0, -, -, -, -, ⟨v, shape⟩, -, all, fp⟩ | ⟨t, i, i0, b, c, q, un, rc, dst, src, sz, ev, ev0, -, -, -, -, -, -, shape, all, fp⟩
  · obtain ⟨f, op⟩ := b
    rcases shape with ⟨sm, v, rfl⟩ | ⟨sm, n, rfl⟩ | ⟨sm, a, xs, n, w, v, rfl, -⟩ | ⟨sm, c, v, rfl | rfl, ho, hd⟩
    · exact ⟨by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj], fun op hop hr => (by
        obtain ⟨n, hn⟩ := hr (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])
        simp [Exec.rv, Exec.acc?, ev, Op.mapR, Op.rv?] at hn; subst hn
        simp [Exec.acc?, ev, Op.mapR] at hop; subst hop; rfl), fun hw => (by simp [Exec.Writes, Exec.acc?, ev, Op.mapR, Op.writes] at hw)⟩
    · exact ⟨by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj], fun op hop _ => (by simp [Exec.acc?, ev, Op.mapR] at hop; subst hop; rfl), fun _ _ => ⟨n, by simp [Exec.wv, Exec.acc?, ev, Op.mapR]⟩⟩
    · have hr : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads]
      have hrv : W.H.rv e = v := by simp [Exec.rv, Exec.acc?, ev, Op.mapR, Op.rv?]
      refine ⟨by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj, Upd.obj], fun op hop h => ?_, fun _ h => ?_⟩
      · obtain ⟨n', hn⟩ := h hr
        rw [hrv] at hn; subst hn
        simp [Exec.acc?, ev, Op.mapR] at hop; subst hop
        simp [Op.defined, Upd.eval]
      · obtain ⟨n', hn⟩ := h hr
        rw [hrv] at hn; subst hn
        exact ⟨_, by simp only [Exec.wv, Exec.acc?, ev, Op.mapR, Option.map_some, Upd.eval, Option.getD_some]; rfl⟩
    · exact ⟨by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj, ho], fun op hop hr => (by
        obtain ⟨n, hn⟩ := hr (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])
        simp [Exec.rv, Exec.acc?, ev, Op.mapR, Op.rv?] at hn; subst hn
        simp [Exec.acc?, ev, Op.mapR] at hop; subst hop; exact hd n), fun hw => (by simp [Exec.Writes, Exec.acc?, ev, Op.mapR, Op.writes] at hw)⟩
    · exact ⟨by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj, ho], fun op hop hr => (by
        obtain ⟨n, hn⟩ := hr (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])
        simp [Exec.rv, Exec.acc?, ev, Op.mapR, Op.rv?] at hn; subst hn
        simp [Exec.acc?, ev, Op.mapR] at hop; subst hop; exact hd n), fun hw => (by simp [Exec.Writes, Exec.acc?, ev, Op.mapR, Op.writes] at hw)⟩
  · obtain ⟨f, op⟩ := b
    simp only at shape; subst shape
    obtain ⟨h1, -, h3⟩ : W.H.Data e := .unit_read ev
    exact ⟨h1, h3, fun hw => by simp [Exec.Writes, Exec.acc?, ev, Op.writes] at hw⟩
  · obtain ⟨f, op⟩ := b
    simp only at shape; subst shape
    exact absurd ⟨_, _, ev⟩ (hc (by simp [Exec.Writes, Exec.acc?, ev, Op.writes]))
end World
end Lachesis.MegaMoeEightGpus
