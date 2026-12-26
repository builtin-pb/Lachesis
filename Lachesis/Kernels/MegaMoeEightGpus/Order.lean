import Kernels.MegaMoeEightGpus.OrderRun

/-!
# The order of a rank's launches

A rank launches a writer and a kernel a call. All that it did in one call is over, and seen by everything of its later calls, wherever that names it (`Run.ended`, `Run.cause`, `Run.before`); and the writer of a call is over and seen past the `griddepcontrol.wait` of that call's kernel (`Run.waited`, `Run.seen`). Another rank sees either only by hearing of it: what an earlier call did, by any way of synchronization (`Run.preserved_on`), as a start crosses addresses and proxies; what this call's writer did, by a way past a `fence.proxy.alias` (`Run.handed`), as the wait alone makes it visible to the waiting launch and to none other. For the bytes that only one rank writes, `Opening` names the write that a call finds. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- Launch `n` is of the same rank as `m` and of an earlier call. -/
def Earlier (n m : Nat) : Prop := callOf n < callOf m ∧ rankOf n = rankOf m

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {n m j r : Nat} {a b c g w f u v : X.E} {t t' : Threads S}

theorem Of.unique (h : X.Of n a) (h' : X.Of m a) : n = m := by
  obtain ⟨t, h1, rfl⟩ := h
  obtain ⟨t', h2, rfl⟩ := h'
  cases h1.symm.trans h2; rfl

theorem ne_of (h : X.Of n a) (h' : X.Of m b) (hne : n ≠ m) : a ≠ b := by rintro rfl; exact hne (h.unique h')
theorem ne_earlier (h : X.Of n a) (h' : X.Of m b) (e : Earlier n m) : a ≠ b := ne_of h h' (by rintro rfl; exact absurd e.1 (Nat.lt_irrefl _))
theorem Of.not_init (h : X.Of n a) : ¬X.H.IsInit a := by
  rintro ⟨l, v, e⟩; obtain ⟨t, h, -⟩ := h; simp [thOf, e] at h

/-- **An earlier call has ended**: once a launch has any event, its start among them, every thread of its rank's launches of earlier calls has exited. (`Run.all_there`: then all that the thread issued is there.) -/
theorem ended (hb : X.Of m b) : Earlier t.1.val m → ∃ e n k, X.H.ev e = .own t (t, n) k .exit := by
  suffices key : ∀ c {m} {b : X.E}, callOf m = c → X.Of m b → Earlier t.1.val m → ∃ e n k, X.H.ev e = .own t (t, n) k .exit from key _ rfl hb
  intro c
  induction c with
  | zero => intro m b hc _ h; have := h.1; omega
  | succ c ih =>
    intro m b hc hb h
    obtain ⟨w, u, hw, -, rfl, -⟩ := X.start_of hb (by omega)
    by_cases e : callOf t.1.val = c
    · exact X.exit_of (X.waits_start hw (by omega) h.2)
    · have hlt := u.1.isLt
      have hw8 : writer c (rankOf u.1.val) < S.launches.length := by unfold writer callOf rankOf at *; omega
      obtain ⟨q⟩ := X.a_thread ⟨_, hw8⟩
      have h1 := writer_call (j := c) (r := rankOf u.1.val) (Nat.mod_lt _ (by decide))
      obtain ⟨x, _, _, hx⟩ := X.exit_of (X.waits_start (t' := ⟨⟨_, hw8⟩, q⟩) hw (by rw [h1.1]; omega) h1.2)
      exact ih h1.1 (.own hx) ⟨by have := h.1; rw [h1.1]; omega, h.2.trans h1.2.symm⟩

/-- A start itself accesses nothing. -/
theorem past_start (hb : X.Of m b) (hc : 0 < callOf m) (ns : ¬X.H.IsStart b) : ∃ w, ∃ t : Threads S, X.H.ev w = .own t (t, 0) 0 (.asyncWait .start) ∧ t.1.val = m ∧ X.H.Later w b := by
  obtain ⟨w, t, hw, -, h, rfl | l⟩ := X.start_of hb hc
  · exact (ns ⟨_, _, _, hw⟩).elim
  · exact ⟨w, t, hw, h, l⟩

/-- **What a rank did in an earlier call precedes all that it does in this one**, a thread's or a copy's, at every address and through every proxy but the tensor maps', and the tensor cores' own accesses apart, which are of no buffer. -/
theorem preserved (ha : X.Of n a) (hb : X.Of m b) (h : Earlier n m) (ns : ¬X.H.IsStart b) (pb : X.H.Plain b) (nt : X.H.proxy b ≠ .tensormap) : X.H.ProxyPreserved a b := by
  obtain ⟨w, t, hw, rfl, l⟩ := past_start hb (by have := h.1; omega) ns
  exact (X.come ha _ rfl hw h.1 h.2).1.later l pb nt (ne_earlier ha hb h)

theorem cause (ha : X.Of n a) (hb : X.Of m b) (h : Earlier n m) (ns : ¬X.H.IsStart b) (pb : X.H.Plain b) (nt : X.H.proxy b ≠ .tensormap) : X.H.Cause a b :=
  .inl (preserved ha hb h ns pb nt)

theorem reaches (ha : X.Of n a) (hb : X.Of m b) (h : Earlier n m) (ns : ¬X.H.IsStart b) (pb : X.H.Plain b) : X.H.BaseCause a b := by
  obtain ⟨w, t, hw, rfl, l⟩ := past_start hb (by have := h.1; omega) ns
  exact (X.come ha _ rfl hw h.1 h.2).1.reach (l.path (IsStart.awaits ⟨_, _, _, hw⟩).plain pb).to_reflTransGen

/-- In time as well, where the later event does something: a write, a step of an object, an issue or its work, an exit. -/
theorem before (ha : X.Of n a) (hb : X.Of m b) (h : Earlier n m) (ns : ¬X.H.IsStart b) (he : X.H.Effect b ∨ ∃ i, X.H.issueOf b = some i) : X.H.Before a b := by
  obtain ⟨w, t, hw, rfl, l⟩ := past_start hb (by have := h.1; omega) ns
  obtain ⟨hC, y, hy⟩ := X.come ha _ rfl hw h.1 h.2
  exact hC.before hy l he

/-- **And whoever hears of the later call hears of the earlier one**: from any event `c` of the later launch on by synchronization, whatever the ranks and their addresses, to a generic access -/
theorem preserved_on (ha : X.Of n a) (hc : X.Of m c) (h : Earlier n m) (pc : X.H.Plain c) (p : Relation.ReflTransGen X.H.BaseEdge c b) (gb : X.H.proxy b = .generic) (ne : a ≠ b) : X.H.ProxyPreserved a b := by
  obtain ⟨w, t, hw, -, rfl, l⟩ := X.start_of hc (by have := h.1; omega)
  refine (X.come ha _ rfl hw h.1 h.2).1.generic (.trans ?_ p) ne gb
  rcases l with rfl | l
  exacts [.refl, (l.path (IsStart.awaits ⟨_, _, _, hw⟩).plain pc).to_reflTransGen]

/-- or to one past a proxy fence of its own. -/
theorem preserved_fenced (ha : X.Of n a) (hc : X.Of m c) (h : Earlier n m) (pc : X.H.Plain c) (p : Relation.ReflTransGen X.H.BaseEdge c g) (hg : X.H.ProxyFence g g b) (q : Relation.ReflTransGen X.H.BaseEdge g b) (ne : a ≠ b) : X.H.ProxyPreserved a b := by
  obtain ⟨w, t, hw, -, rfl, l⟩ := X.start_of hc (by have := h.1; omega)
  refine (X.come ha _ rfl hw h.1 h.2).1.fenced (.trans ?_ p) hg q ne
  rcases l with rfl | l
  exacts [.refl, (l.path (IsStart.awaits ⟨_, _, _, hw⟩).plain pc).to_reflTransGen]

/-! ## The kernel's `griddepcontrol.wait` for its own call's writer -/

/-- What the wait waits for: every thread of the writer. -/
theorem waits_grid {q k} (hw : X.H.ev w = .own t q k (.asyncWait .grid)) (ht : t.1.val = kernel j r) (ht' : t'.1.val = writer j r) (hr : r < 8) : X.H.WaitsFor w t' := by
  refine ⟨t, by simp [thOf, hw], .inr ⟨⟨t, _, _, hw⟩, ?_⟩⟩
  show X.H.launchOf t' ∈ S.host.inFlight (X.H.launchOf t)
  rw [X.launch, X.launch]
  have : S.host.inFlight t.1.val = S.launches[t.1].inFlight := by
    show ((S.launches[t.1.val]?).elim [] (·.inFlight)) = _
    rw [List.getElem?_eq_getElem t.1.isLt]; rfl
  have hj := kernel_call (j := j) hr
  rw [this]
  obtain ⟨-, -, ⟨e, -⟩ | ⟨-, _, h⟩⟩ := X.launches t.1
  · rw [ht, hj.1, hj.2] at e; unfold writer kernel at e; omega
  · rw [h.order.2, ht, hj.1, hj.2, ht']; exact .head _

/-- **Past the wait the writer has ended**: each of its threads has exited (and by `Run.all_there` all its events are there); -/
theorem waited {q k} (hw : X.H.ev w = .own t q k (.asyncWait .grid)) (ht : t.1.val = kernel j r) (ht' : t'.1.val = writer j r) (hr : r < 8) : ∃ e n k, X.H.ev e = .own t' (t', n) k .exit :=
  X.exit_of (waits_grid hw ht ht' hr)

theorem after_grid {q k} (hw : X.H.ev w = .own t q k (.asyncWait .grid)) (ht : t.1.val = kernel j r) (hr : r < 8) (ha : X.Of (writer j r) a) : X.H.AfterGrid a w := by
  obtain ⟨t', h, h'⟩ := ha
  exact ⟨t', h, waits_grid hw ht h' hr⟩

/-- **what it stored is seen by all that follows the wait in its kernel**, in its thread or by synchronization, at any address, but by reads of tensor maps and `ld.global.nc`s; -/
theorem seen {q k} (hw : X.H.ev w = .own t q k (.asyncWait .grid)) (ht : t.1.val = kernel j r) (hr : r < 8) (ha : X.Of (writer j r) a) (p : Relation.ReflTransGen X.H.BaseEdge w b) (hl : X.H.launchAt b = kernel j r)
    (np : X.H.proxy b ≠ .tensormap ∧ X.H.proxy b ≠ .texture) : X.H.Cause a b := by
  refine (after_grid hw ht hr ha).visible p ?_ np
  rw [hl, ← ht, ← X.launch t]
  simp [launchAt, cluOf, ctaOf_own hw, launchOf]

/-- The way from the wait to what its thread does after it. -/
theorem past_wait {q k d} (hw : X.H.ev w = .own t q k (.asyncWait d)) (hd : d = .start ∨ d = .grid) (l : X.H.Later w b) (pb : X.H.Plain b) : Relation.ReflTransGen X.H.BaseEdge w b :=
  (l.path (Awaits.plain ⟨_, _, _, _, hw, hd⟩) pb).to_reflTransGen

/-- A thread's event is on its launch; and so is a copy's work on global memory. -/
theorem launchAt_own {q k x} (h : X.H.ev b = .own t q k x) : X.H.launchAt b = t.1.val := by
  rw [← X.launch t]; simp [launchAt, cluOf, ctaOf_own h, launchOf]
theorem launchAt_unit (h : X.Of n b) (no : ∀ l, X.H.In b l → ∃ m o, l = (none, .heap m o)) : X.H.launchAt b = n := by
  obtain ⟨t, rfl, ht, ⟨i, k, x, hb⟩ | ⟨i, u, m, x, hb, hi⟩⟩ := h.cases
  · exact launchAt_own hb
  · have hs : X.H.space = S.prog.space := by obtain ⟨_, -, -, -, -, -, -, h, -⟩ := X.he; exact h
    have : u.fp.find? (X.H.space · = .shared) = none := by
      rw [List.find?_eq_none]
      intro l hl
      obtain ⟨o, l⟩ := l
      have := no (S.host.mapped.elim (o, l) (· (o, l) |>.1)) (by
        show _ ∈ X.H.fp b
        simp only [fp, hb]
        exact List.mem_map_of_mem (f := fun l => ((S.host.mapped.get rfl) l).1) hl)
      rw [hs]
      cases l with
      | heap j b' => simp only [Launches.prog]; cases (o.bind (S.launches[·]?)) <;> simp [Vars.spaceOf]
      | _ => obtain ⟨_, _, h⟩ := this; cases h
    rw [← X.launch t]
    simp [launchAt, cluOf, ctaOf, hb, ht, this, launchOf]

/-- **Another rank sees what the writer stored** if it hears of it by a way that leads past the wait and then past a `fence.proxy.alias`: a generic read, -/
theorem handed {q k q' k' t₁} (hw : X.H.ev w = .own t q k (.asyncWait .grid)) (ht : t.1.val = kernel j r) (hr : r < 8) (ha : X.Of (writer j r) a) (ga : X.H.proxy a = .generic)
    (p : Relation.ReflTransGen X.H.BaseEdge w f) (hf : X.H.ev f = .own t₁ q' k' (.fence .aliased)) (o : Relation.ReflTransGen X.H.BaseEdge f b) (gb : X.H.proxy b = .generic) (ne : a ≠ b) : X.H.ProxyPreserved a b :=
  (after_grid hw ht hr ha).handed ga p hf o gb ne

end Run
end Lachesis.MegaMoeEightGpus
