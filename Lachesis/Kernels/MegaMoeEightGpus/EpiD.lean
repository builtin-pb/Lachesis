import Kernels.MegaMoeEightGpus.UseE
import Kernels.MegaMoeEightGpus.Turn
import Kernels.MegaMoeEightGpus.Parts

/-! # The bulk copies' accesses of global memory

They are in the asynchronous proxy of the copying thread's block; those in the rank's own buffer have its one address; and a write done elsewhere is before a copy's read behind a proxy fence for global memory. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **The rank's own buffer has one address in the launch.** -/
theorem buffer_name (h : Setup k C) {n a x : Nat} (hl : k.ℓ.allocLoc 1 n = some (.heap a x)) (hm : k.g.memory a = k.r) (fp : List Loc) : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address (k.own (.heap a x) :: fp) = some (C.buffer k.r k.r) := by
  obtain ⟨a', A, h1, h2, h3, h4⟩ := allocLoc_byte hl
  cases h4
  have ht := congrArg (·[a]?) h.host.tensors
  simp only [List.getElem?_map, h1, Option.map_some] at ht
  have ha : a < 17 := by
    have := (List.getElem?_eq_some_iff.1 ht.symm).1
    simpa [arrs] using this
  have hm' : k.g.memory a = _ := h.host.memories a ha
  have hr := h.gpu
  obtain rfl : a = k.r := by
    rw [hm] at hm'
    split at hm'
    · exact hm'.symm
    · unfold MegaMoeEightGpus.own at hm'; omega
  have hb := h.host.buffers k.r hr
  refine (Launches.address_heap (S := k.S) (κ := k.κ.val) (g := k.g) (List.getElem?_eq_getElem k.κ.isLt) h.host.multi fp).trans ?_
  rw [← hb, base, h1]; rfl

/-- **An access of a bulk copy, in global memory**: the read of its source there, or the write. -/
structure Dev (W : World k C) (e : W.E) (t : Thread k) (i : Nat) (b : Access Loc W.E .unit) : Prop where
  ev : ∃ i0, W.H.ev e = .unit i0 b ∧ ∃ c : AsyncOp, W.H.ev i0 = .own t (t, i) 0 (.issue c) ∧ (c = .bulkMb ∨ c = .bulkGroup)
  op : (∃ v, b.op = .read .weak (.feed .src) v) ∨ ∃ q, b.op = .copy q
  fp : ∀ l ∈ b.fp, Hp k l

theorem space_heap (W : World k C) (a x : Nat) : W.H.space (k.own (.heap a x)) = .global := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  rw [hsp]
  show ((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
theorem space_none (W : World k C) (m x : Nat) : W.H.space (none, .heap m x) = .global := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  rw [hsp]; rfl

/-- Which operation a copy's record issues. -/
theorem copy_issue {e i0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i : Nat} {c : AsyncOp} (h : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line (W.pc t i) = (none, .cpBulk dw sw dst src sz mb none false)) : c = .bulkMb ∨ c = .bulkGroup := by
  obtain ⟨t', n, u, j, rc, b0, x, h1, h2, h3, h4, -⟩ := unit_pos h (.inr ⟨_, _, _, _, h0⟩)
  rw [h0] at h3
  injection h3 with e1 e2 _ e3
  obtain rfl := k.th_inj e1
  cases e2; subst e3
  have N := W.nx h1
  rcases N.next with hv | hf
  · obtain ⟨_, _, vm, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := bulk_rec W.set N hv hl
    cases u with
    | succ u => simp at h4
    | zero =>
      simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.issue.injEq] at h4
      rw [← h4]; cases vm.isSome <;> simp
  · rw [(N.fails rfl hf).1] at h2; simp at h2

namespace Dev
variable {e : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit}
theorem obj (h : Dev W e t i b) : W.H.obj e = false := by
  obtain ⟨i0, h1, -⟩ := h.ev
  rcases h.op with ⟨v, h2⟩ | ⟨q, h2⟩ <;> simp [Exec.obj, Exec.acc?, h1, h2, Op.obj]
theorem proxy (h : Dev W e t i b) : W.H.proxy e = .async := by
  have h5 : b.fp.all (W.H.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by
    obtain ⟨a, x, rfl⟩ := h.fp l hl
    rw [space_heap]; rfl
  obtain ⟨i0, h1, c, h2, h3⟩ := h.ev
  have h6 : (W.H.asyncOp i0).any AsyncOp.asyncProxy = true := by
    simp only [Exec.asyncOp, h2]; rcases h3 with rfl | rfl <;> decide
  unfold Exec.proxy
  rw [h1]
  dsimp only
  rw [h5, h6]
  rcases h.op with ⟨v, h4⟩ | ⟨q, h4⟩ <;> simp [h4, Op.obj, Op.operand?]
theorem cta (h : Dev W e t i b) : W.H.ctaOf e = (k.κ.val, t.1.val) := by
  obtain ⟨i0, h1, y, h2, -⟩ := h.ev
  have ht : W.H.thOf e = some (k.th t) := by unfold Exec.thOf; rw [h1]; simp only [h2]
  have hf : b.fp.find? (W.H.space · = .shared) = none := List.find?_eq_none.2 fun l hl => by
    obtain ⟨a, x, rfl⟩ := h.fp l hl
    rw [space_heap]; simp
  unfold Exec.ctaOf
  rw [h1, ht]
  simp only [hf, Option.map_none, Option.getD_none]
  have := cta_own (W := W) h2
  unfold Exec.ctaOf Exec.thOf at this
  rwa [h2] at this
theorem of (h : Dev W e t i b) : W.Of e t i := by
  obtain ⟨i0, h1, y, h2, -⟩ := h.ev
  exact ⟨i0, _, _, h2, .inr (by simp [Exec.issueOf, h1])⟩
theorem data (h : Dev W e t i b) : W.H.Data e := by
  obtain ⟨i0, h1, y, h2, -⟩ := h.ev
  rcases h.op with ⟨v, h4⟩ | ⟨q, h4⟩
  · simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h1, h4, Op.obj, Op.scope?, Exec.Reads, Exec.rv, Op.rv?, Op.reads, Op.defined]
    rintro n rfl; rfl
  · simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h1, h4, Op.obj, Op.scope?, Op.defined]
/-- **A way through the thread's own proxy fence for global memory** brings a write done elsewhere, of the same address, to a copy issued behind the fence. -/
theorem behind (h : Dev W e t i b) {x f0 f i0 : W.E} {m : Nat} (hne : x ≠ e) (h1 : W.H.BaseCause x f0) (h2 : W.H.Surfaces x f0) (h3 : W.H.BasePath f0 f) (hf : W.H.ev f = .own t (t, m) 0 (.fence (.proxy (.sp .global)))) (h0 : W.H.issueOf e = some i0) (h4 : W.H.BasePath f i0) (had : W.H.address x = W.H.address e) : W.H.Cause x e := by
  refine .inl ⟨hne, .inr ⟨f0, h1, h2, .inr ⟨f, f, ⟨?_, ?_⟩, .inl ⟨had, h3.along x⟩, .refl, (show W.H.BasePath f e from h4.trans (IssueEdge.base ⟨h.obj, h0⟩)).along x⟩⟩⟩
  · rw [h.cta, cta_own hf]; exact .head _
  · rw [hf]
    obtain ⟨j0, g1, -⟩ := h.ev
    refine ⟨rfl, h.proxy, fun l hl => ?_⟩
    have hl : l ∈ b.fp.map k.byte := by rw [← World.fp_unit g1]; exact hl
    obtain ⟨l0, h5, rfl⟩ := List.mem_map.1 hl
    obtain ⟨a, y, rfl⟩ := h.fp l0 h5
    rw [k.byte_heap]
    exact ⟨space_none W _ _, fun h => by cases h⟩
/-- A copy's access all in the rank's own buffer. -/
theorem address (h : Dev W e t i b) (hb : ∀ l ∈ b.fp, ∃ n a x, l = k.own (.heap a x) ∧ k.ℓ.allocLoc 1 n = some (.heap a x) ∧ k.g.memory a = k.r) (hne : b.fp ≠ []) : W.H.address e = some (C.buffer k.r k.r) := by
  obtain ⟨i0, h1, -⟩ := h.ev
  unfold Exec.address; rw [h1]
  obtain ⟨fp, op⟩ := b
  cases fp with
  | nil => exact absurd rfl hne
  | cons l fp => obtain ⟨n, a, x, rfl, h2, h3⟩ := hb _ (.head _); exact buffer_name W.set h2 h3 fp
end Dev

/-- **A map is of the rank's own buffer, or of a matrix.** -/
theorem placed_side (h : Setup k C) {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g)) :
    (C.buffer k.r k.r ≤ m.base ∧ m.base + m.extent ≤ C.buffer k.r k.r + At.size) ∨ ∃ x : Arr, m.base = x.addr k.g ∧ m.extent ≤ x.size k.rows := by
  have line : ∀ {off w l s x : Nat}, m = lineMap (C.buffer k.r k.r + off) w l s x → 0 < w → 0 < l → off + w * l ≤ At.size → C.buffer k.r k.r ≤ m.base ∧ m.base + m.extent ≤ C.buffer k.r k.r + At.size := by
    rintro off w l s x rfl h3 h4 h5
    rw [line_extent h3 h4]
    change C.buffer k.r k.r ≤ C.buffer k.r k.r + off ∧ C.buffer k.r k.r + off + w * l ≤ _; omega
  have rs : ∀ {off l c z : Nat}, m = scaleMap (C.buffer k.r k.r + off) l c z → 0 < l → 0 < c → off + 4 * l * c ≤ At.size → C.buffer k.r k.r ≤ m.base ∧ m.base + m.extent ≤ C.buffer k.r k.r + At.size := by
    rintro off l c z rfl h3 h4 h5
    rw [scale_extent h3 h4]
    change C.buffer k.r k.r ≤ C.buffer k.r k.r + off ∧ C.buffer k.r k.r + off + 4 * l * c ≤ _; omega
  have se : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (sharedMap b n m).extent = n * m := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (sharedMap 0 _ _).extent = _; decide +kernel)
  have ee : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (expertMap b n m).extent = 48 * n * m / 2 := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (expertMap 0 _ _).extent = _; decide +kernel)
  have sc : ∀ {x : Arr} {l c z : Nat}, m = scaleMap (x.addr k.g) l c z → 0 < l → 0 < c → 4 * l * c ≤ x.size k.rows → ∃ x : Arr, m.base = x.addr k.g ∧ m.extent ≤ x.size k.rows := fun {x l c z} e h3 h4 h5 => ⟨x, by rw [e]; rfl, by rw [e, scale_extent h3 h4]; exact h5⟩
  unfold placed at hm
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 h
    have h4 : m' = m := (Prod.mk.inj h4).2
    subst h4
    have h3 := List.fst_mem_of_mem_zipIdx h3
    simp only [eighteen, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact .inl (line e (by decide) (by decide) (by decide))
    · exact .inl (rs e (by decide) (by decide) (by decide))
    · exact .inr ⟨.first, by rw [e]; rfl, by rw [e, ee _ _ _ (.inl ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · exact .inr (sc (x := .firstScale) e (by decide) (by decide) (by change _ ≤ 48 * 6144 * 7168 / 32; decide))
    · exact .inl (line e (by decide) (by decide) (by decide))
    · exact .inl (line e (by decide) (by decide) (by decide))
    · exact .inl (rs e (by decide) (by decide) (by decide))
    · exact .inr ⟨.second, by rw [e]; rfl, by rw [e, ee _ _ _ (.inr ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · exact .inr (sc (x := .secondScale) e (by decide) (by decide) (by change _ ≤ 48 * 7168 * 3072 / 32; decide))
    · exact .inl (line e (by decide) (by decide) (by decide))
    · exact .inl (rs e (by decide) (by decide) (by decide))
    · exact .inr ⟨.sharedFirst, by rw [e]; rfl, by rw [e, se _ _ _ (.inl ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · exact .inr (sc (x := .sharedFirstScale) e (by decide) (by decide) (by change _ ≤ 6144 * 7168 / 32; decide))
    · exact .inl (line e (by decide) (by decide) (by decide))
    · exact .inl (line e (by decide) (by decide) (by decide))
    · exact .inl (rs e (by decide) (by decide) (by decide))
    · exact .inr ⟨.sharedSecond, by rw [e]; rfl, by rw [e, se _ _ _ (.inr ⟨rfl, rfl⟩)]; exact le_rfl⟩
    · exact .inr (sc (x := .sharedSecondScale) e (by decide) (by decide) (by change _ ≤ 7168 * 3072 / 32; decide))
  · obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 h
    have h4 : m' = m := (Prod.mk.inj h4).2
    subst h4
    unfold low at h3
    obtain ⟨⟨⟨off, w, l⟩, i⟩, h5, h6⟩ := List.mem_flatMap.1 h3
    obtain ⟨q, -, h7⟩ := List.mem_map.1 h6
    have e : m' = _ := (Prod.mk.inj h7).2.symm
    have h5 := List.fst_mem_of_mem_zipIdx h5
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h5
    rcases h5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact .inl (line e (by decide) (by decide) (by decide))
/-- **What a loader reads through a map, if a byte of it is the rank's buffer's, is all there.** -/
theorem load_side (W : World k C) {t : Thread k} {i o : Nat} {dst src : Src Nat} {bs : List (List (Src Nat))} {fp : List Loc} (h : LoadFrom (env k t) (W.st t i) dst src (.tile bs) fp) (hl : (none, .heap k.r o) ∈ fp.map k.byte) : ∀ l ∈ fp, ∃ n a x, l = k.own (.heap a x) ∧ k.ℓ.allocLoc 1 n = some (.heap a x) ∧ k.g.memory a = k.r := by
  obtain ⟨vd, vs, ps, -, hvs, hps, hf⟩ := h
  obtain ⟨m, hm, h1⟩ := copies_tile hps
  have at_ : ∀ {l}, l ∈ fp → ∃ n a x, l = k.own (.heap a x) ∧ k.ℓ.allocLoc 1 n = some (.heap a x) ∧ m.base ≤ n ∧ n < m.base + m.extent := fun {l} hl => by
    obtain ⟨p, h2, n, h3, h4⟩ := hf l hl
    have h5 := h4
    rw [W.set.global] at h5
    obtain ⟨p', h6, rfl⟩ := Option.map_eq_some_iff.1 h5
    obtain ⟨a, A, -, -, -, rfl⟩ := allocLoc_byte h6
    exact ⟨n, _, _, rfl, h6, h1 p h2 n h3⟩
  obtain ⟨l0, h2, h3⟩ := List.mem_map.1 hl
  obtain ⟨n0, a0, x0, rfl, h4, h5, h6⟩ := at_ h2
  rw [k.byte_heap] at h3
  have h3 := (Front.Loc.heap.inj (Prod.mk.inj h3).2).1
  intro l hl
  obtain ⟨n, a, x, rfl, h7, h8, h9⟩ := at_ hl
  refine ⟨n, a, x, rfl, h7, ?_⟩
  have ha := Addr.of h7
  have ha0 := Addr.of h4
  rw [h3] at ha0
  rcases placed_side W.set (tmap_placed W.set hm) with ⟨h10, h11⟩ | ⟨x', h10, h11⟩
  · exact (ha.same W.set W.set.gpu (z := n - C.buffer k.r k.r) (by omega) (by omega)).1
  · exfalso
    obtain ⟨A, hA, h12, h13⟩ := tensor_alloc W.set x'
    have h14 := (ha0.alloc W.set hA (by omega) (by omega)).1
    exact tensor_ne (k := k) (x := x') W.set.gpu ((tensor_mem W.set x').symm.trans h14.symm)
end Lachesis.MegaMoeEightGpus
