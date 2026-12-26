import Kernels.TopkMask.History
import Kernels.TopkMask.RangeBase

/-! # Whole stores and the byte specification

A vector store issues a separate event for each word. Once the global
writers have been identified, every writer of any byte of that word
is a writer of the very same word. Thus output values and the last
reset can both be established at the granularity of PTX writes. -/

namespace Lachesis.TopkMask
open Front Exec

/-- PTX steps by vectors. The row and its column number the same
word in the host tensors, including each vector's fourth element. -/
theorem vector_offset (l : KLaunch) (r c u n b : Nat) :
    offset l r (c * chunk l + cursor 4 u n + b) =
      4 * (r * vocab l + c * chunk l + cursor 4 u n) + b * 4 := by
  unfold offset
  rw [Nat.mul_comm (vocab l) r]
  omega

theorem offset_inj {l : KLaunch} {r r' x x' : Nat} (hx : x < vocab l) (hx' : x' < vocab l)
    (he : offset l r x = offset l r' x') : r = r' ∧ x = x' := by
  apply index_inj hx hx'
  unfold offset at he
  rw [Nat.mul_comm r, Nat.mul_comm r']
  omega

namespace History
variable {S : Launches} (H : History S)

structure Word (e : H.E) (t : S.Thread) (a o : Nat) : Prop where
  writes : H.X.Writes e
  thread : H.X.thOf e = some t
  footprint : H.X.fp e =
    (List.range 4).map fun b => (none, .heap (memory t.1.val a) (o + b))

theorem word_of_own {e : H.E} {t : S.Thread} {a o q s op}
    (he : H.X.ev e = .own t q s (.acc ⟨(List.range 4).map fun b =>
      (some t.1.val, .heap a (o + b)), op⟩)) (hw : H.X.Writes e) : H.Word e t a o := by
  refine ⟨hw, by simp [thOf, he], ?_⟩
  obtain ⟨_, h⟩ := H.call t.1
  rw [fp_own he]
  simp only [Ev.fp, List.map_map]
  exact List.map_congr_left fun b _ => h.byte a (o + b)

theorem word_of_write {e : H.E} {t : S.Thread} {a o q s w v}
    (he : H.X.ev e = .own t q s (.acc ⟨(List.range 4).map fun b =>
      (some t.1.val, .heap a (o + b)), .write w v⟩)) : H.Word e t a o ∧ H.X.wv e = .num v := by
  exact ⟨H.word_of_own he (by rw [Writes, acc?, he]; rfl), by rw [wv, acc?, he]; rfl⟩

/-- Aligned words in the group's record, including polls and atomics. -/
def StateAccess (e : H.E) (t : S.Thread) : Prop :=
  ∃ o, o % 4 = 0 ∧ o + 4 ≤ 2 ^ 20 ∧ o / 3104 = t.2.1.val / 3 ∧ H.X.thOf e = some t ∧
    H.X.fp e = (List.range 4).map fun b => (none, .heap 0 (o + b))

def StateWrite (e : H.E) (t : S.Thread) : Prop :=
  ∃ o, o % 4 = 0 ∧ o + 4 ≤ 2 ^ 20 ∧ H.Word e t 0 o

theorem StateAccess.write {H : History S} {e : H.E} {t : S.Thread}
    (a : H.StateAccess e t) (hw : H.X.Writes e) : H.StateWrite e t := by
  obtain ⟨o,hal,ho,_,ht,hf⟩ := a
  exact ⟨o,hal,ho,hw,ht,hf⟩

theorem StateAccess.group {H : History S} {e : H.E} {t : S.Thread} {b : Nat}
    (a : H.StateAccess e t) (hl : H.X.In e (none,.heap 0 b)) : b / 3104 = t.2.1.val / 3 := by
  obtain ⟨o,hal,_,hg,_,hf⟩ := a
  rw [In,hf] at hl
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hi
  have := (Loc.heap.inj (Prod.mk.inj eq).2).2
  omega

/-- A write in the state region or in this launch's output tensor. -/
def Allowed (e : H.E) (t : S.Thread) : Prop :=
  H.StateWrite e t ∨
  (∃ r < rows S.launches[t.1].ℓ, ∃ x < vocab S.launches[t.1].ℓ,
    H.Word e t 3 (offset S.launches[t.1].ℓ r x))

/-- Classification of the global writes of a prefix. -/
def Layout : Prop :=
  ∀ e l, H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → H.X.space l = .global →
    ∃ t : S.Thread, H.Allowed e t

theorem heap_global (m b : Nat) : H.X.space (none, .heap m b) = .global := by
  rw [H.graph.space]; rfl

variable {H} {e : H.E} {t : S.Thread} {a o b : Nat} {κ : Fin S.launches.length}

theorem Word.mem (hw : H.Word e t a o) (l : Option Nat × Loc) :
    H.X.In e l ↔ ∃ b < 4, (none, Loc.heap (memory t.1.val a) (o + b)) = l := by
  simp only [In, hw.footprint, List.mem_map, List.mem_range]

theorem Word.store (hw : H.Word e t a o) (hk : t.1 = κ) (hb : b < 4) :
    Store H.X κ.val e (none, .heap (memory κ.val a) (o + b)) := by
  subst κ
  exact ⟨hw.writes, (hw.mem _).mpr ⟨b, hb, rfl⟩, t, hw.thread, H.launch t⟩

theorem Layout.confined (h : H.Layout) : Confined H.X S := by
  intro e l hw hi hl hg
  obtain ⟨t, ht⟩ := h e l hw hi hl hg
  refine ⟨_, S.launches[t.1], List.getElem?_eq_getElem t.1.isLt, ?_⟩
  rcases ht with ⟨o, _, ho, he⟩ | ⟨r, hr, x, hx, he⟩
  · obtain ⟨b, hb, rfl⟩ := (he.mem l).mp hl
    exact ⟨he.store rfl hb, .inr ⟨o + b, by omega, rfl⟩⟩
  · obtain ⟨b, hb, rfl⟩ := (he.mem l).mp hl
    obtain ⟨_, hc⟩ := H.call t.1
    have ho := (hc.word_bounds hr hx).2.2
    exact ⟨he.store rfl hb, .inl ⟨offset S.launches[t.1].ℓ r x + b, by unfold offset; omega, rfl⟩⟩

private theorem aligned {u v i j : Nat} (hu : u % 4 = 0) (hv : v % 4 = 0)
    (hi : i < 4) (hj : j < 4) (h : u + i = v + j) : u = v ∧ i = j := by omega

/-- Aligned four-byte writes cannot partially overlap. -/
private theorem Word.same {a' o' : Nat} (hw : H.Word e t a o)
    (ha : a < 4) (ho : o % 4 = 0) (ha' : a' < 4) (ho' : o' % 4 = 0) (hb : b < 4)
    (hs : Store H.X κ.val e (none, .heap (memory κ.val a') (o' + b))) :
    t.1 = κ ∧ H.Word e t a' o' := by
  obtain ⟨_, hl, u, hu, hk⟩ := hs
  obtain rfl : u = t := Option.some.inj (hu.symm.trans hw.thread)
  rw [H.launch] at hk
  obtain ⟨i, hi, eq⟩ := (hw.mem _).mp hl
  obtain ⟨hm, he⟩ := Loc.heap.inj (Prod.mk.inj eq).2
  obtain rfl := ((memory_eq ha ha').mp hm).1
  obtain rfl := (aligned ho ho' hi hb he).1
  exact ⟨Fin.ext hk, hw⟩

theorem Layout.word (h : H.Layout) (ha : a < 4) (ho : o % 4 = 0) (hb : b < 4)
    (hs : Store H.X κ.val e (none, .heap (memory κ.val a) (o + b))) :
    ∃ t : S.Thread, t.1 = κ ∧ H.Word e t a o := by
  have ni : ¬H.X.IsInit e := by
    obtain ⟨_, _, _, hu, _⟩ := hs
    rintro ⟨l, v, hi⟩
    simp [thOf, hi] at hu
  obtain ⟨t, ht⟩ := h e _ hs.1 ni hs.2.1 (H.heap_global _ _)
  refine ⟨t, ?_⟩
  rcases ht with ⟨o', ho', _, hw⟩ | ⟨r, _, x, _, hw⟩
  · exact hw.same (by decide) ho' ha ho hb hs
  · exact hw.same (by decide) (by simp [offset]) ha ho hb hs

theorem Word.index {i : Nat} (hw : H.Word e t a o)
    (hi : (H.X.fp e)[i]? = some (none, .heap (memory κ.val a) (o + b))) : i = b := by
  rw [hw.footprint] at hi
  obtain ⟨_, heq⟩ := List.getElem?_eq_some_iff.mp hi
  simp only [List.getElem_map, List.getElem_range] at heq
  exact Nat.add_left_cancel (Loc.heap.inj (Prod.mk.inj heq).2).2

/-- One writer and a value for every writer of each result word suffice. -/
theorem Layout.output (h : H.Layout) {v : Nat} (ho : o % 4 = 0)
    (covers : ∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.Word e t 3 o)
    (value : ∀ (t : S.Thread) e, t.1 = κ → H.Word e t 3 o → H.X.wv e = .num v) :
    Output H.X κ.val o v := by
  intro b hb
  obtain ⟨t, ht, e, hw⟩ := covers
  refine ⟨⟨e, hw.store ht hb⟩, ?_⟩
  intro w hs i hi
  obtain ⟨u, hu, hw'⟩ := h.word (a := 3) (by decide) ho hb hs
  rw [hw'.index hi, value u w hu hw']
  rfl

theorem Layout.row (h : H.Layout) {r p : Nat} :
    let l := S.launches[κ].ℓ
    (k l r = vocab l ∨ Kth (vocab l) (logit l r) (k l r) p) →
    (∀ x < vocab l, ∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.Word e t 3 (offset l r x)) →
    (∀ x < vocab l, ∀ (t : S.Thread) e, t.1 = κ → H.Word e t 3 (offset l r x) →
      H.X.wv e = .num (if k l r = vocab l then logit l r x else mask (logit l r x) p)) →
    Row H.X κ.val l r := by
  intro l hp covers value
  have out (x : Nat) (hx : x < vocab l) :=
    h.output (by simp [offset]) (covers x hx) (value x hx)
  unfold Row
  by_cases hk : k l r = vocab l
  · simp only [hk, ↓reduceIte] at out ⊢
    exact out
  · simp only [hk, ↓reduceIte] at out ⊢
    exact ⟨p, hp.resolve_left hk, out⟩

/-- For every touched word of the state this launch ends with a zero
in coherence order. Untouched bytes require no reset event. -/
theorem Layout.ready (h : H.Layout)
    (reset : ∀ o, o % 4 = 0 → o + 4 ≤ 2 ^ 20 →
      (∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.Word e t 0 o) →
      ∃ u : S.Thread, u.1 = κ ∧ ∃ z, H.Word z u 0 o ∧ H.X.wv z = .num 0 ∧
        ∀ (t : S.Thread) w, t.1 = κ → H.Word w t 0 o → w = z ∨ H.X.co w z) :
    Ready H.X κ.val := by
  intro b hb
  let o := b / 4 * 4
  let i := b % 4
  have ho : o % 4 = 0 := by simp [o]
  have hi : i < 4 := Nat.mod_lt _ (by decide)
  have eq : b = o + i := by unfold o i; omega
  rw [eq]
  have word {w : H.E} (hs : Store H.X κ.val w (none, .heap 0 (o + i))) :=
    h.word (a := 0) (by decide) ho hi hs
  by_cases touched : ∃ e, Store H.X κ.val e (none, .heap 0 (o + i))
  · obtain ⟨w, hw⟩ := touched
    obtain ⟨t, ht, he⟩ := word hw
    obtain ⟨u, hu, z, hz, hv, last⟩ := reset o ho (by omega) ⟨t, ht, w, he⟩
    refine .inr ⟨z, hz.store hu hi, ?_, ?_⟩
    · intro v hs
      obtain ⟨t', ht', he'⟩ := word hs
      exact last t' v ht' he'
    · intro j hj
      rw [hz.index (κ := κ) hj, hv]
      simp [Val.part, bits]
  · exact .inl touched

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Layout.confined
#print axioms Lachesis.TopkMask.History.Layout.row
#print axioms Lachesis.TopkMask.History.Layout.ready
