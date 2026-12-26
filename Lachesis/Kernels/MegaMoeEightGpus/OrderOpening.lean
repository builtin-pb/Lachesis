import Kernels.MegaMoeEightGpus.Order

/-!
# What a call finds in the bytes that only its own rank writes

`Opening X j r l v z`: write `z` is the last of byte `l` before rank `r`'s call `j`, and leaves `v` there. It is had for the first call from the initial value (`Opening.first`), and for each next from the last write of the call before (`Opening.after`), or as it was if that call does not write there (`Opening.keep`). All that the launches of the call do past their starts comes after `z` (`Opening.seen`), and what they read there is `z`'s or their own call's (`Opening.read`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- Write `z` leaves the number `v` at byte `l`. -/
def LeavesAt {S : Launches} {C : Calls} (X : Run S C) (z : X.E) (l : Loc) (v : Nat) : Prop := X.H.Writes z ∧ X.H.In z l ∧ ∀ i, (X.H.fp z)[i]? = some l → (X.H.wv z).part 8 i = some v

/-- **The write that call `j` of rank `r` finds at byte `l`**: `z`, with `v` there. It is the initial value or one of an earlier call of the rank's; and every other write of the byte comes before it, or is of the rank's call `j` or a later one. -/
structure Opening {S : Launches} {C : Calls} (X : Run S C) (j r : Nat) (l : Loc) (v : Nat) (z : X.E) : Prop where
  leaves : LeavesAt X z l v
  old : X.H.IsInit z ∨ ∃ n, X.Of n z ∧ rankOf n = r ∧ callOf n < j
  last : ∀ w, X.H.Writes w → X.H.In w l → w = z ∨ X.H.co w z ∨ ∃ n, X.Of n w ∧ rankOf n = r ∧ j ≤ callOf n

variable {S : Launches} {C : Calls} {X : Run S C} {j r v v' n m : Nat} {l : Loc} {z z' b w : X.E}

theorem no_start (hm : X.H.In b l) : ¬X.H.IsStart b := by
  rintro ⟨t, q, k, e⟩
  simp [Exec.In, fp_own e, Ev.fp] at hm

/-- A place has one initial value. -/
theorem init_unique {u u' : Val} (h : X.H.ev z = .init l u) (h' : X.H.ev w = .init l u') : z = w := by
  obtain ⟨name, inj, -, hn, -⟩ := X.he
  have key : ∀ {e : X.E} {u}, X.H.ev e = .init l u → name e = .init l := fun {e u} h => by
    have hn := hn e
    rw [h] at hn
    cases hne : name e with
    | init => rw [hne] at hn; cases hn; rfl
    | own => rw [hne] at hn; simp [Prog.evAt, Event.mapE, Option.map_eq_some_iff] at hn
    | unit => rw [hne] at hn; simp [Prog.evAt, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
  exact inj ((key h).trans (key h').symm)

/-- Two writes of one byte, one causally before the other, are so in coherence. -/
theorem co_of (h : X.H.Cause z w) (hz : X.H.Writes z) (hw : X.H.Writes w) (h1 : X.H.In z l) (h2 : X.H.In w l) (ne : z ≠ w) : X.H.co z w :=
  X.ha.co_of_cause hz hw ⟨l, h1, h2⟩ ne h

namespace Opening
variable (h : Opening X j r l v z)
include h

/-- **All accesses of the rank's calls from `j` on come after it**, unless it is the initial value, which comes before all that is written in coherence and races with nothing. -/
theorem seen (hb : X.Of m b) (hr : rankOf m = r) (hj : j ≤ callOf m) (ns : ¬X.H.IsStart b) (pb : X.H.Plain b) (nt : X.H.proxy b ≠ .tensormap) : X.H.IsInit z ∨ X.H.Cause z b :=
  h.old.imp_right fun ⟨_, h1, h2, h3⟩ => Run.cause h1 hb ⟨by omega, h2.trans hr.symm⟩ ns pb nt

/-- The later writes follow it. -/
theorem next (hb : X.Of m b) (hr : rankOf m = r) (hj : j ≤ callOf m) (hw : X.H.Writes b) (hl : X.H.In b l) (pb : X.H.Plain b) : X.H.co z b := by
  obtain ⟨h1, h2, -⟩ := h.leaves
  rcases h.old with i | ⟨n, a, c, d⟩
  · exact X.ha.wf.co_init z b i hw ⟨l, h2, hl⟩ fun e => hb.not_init (e ▸ i)
  · have lt : Earlier n m := ⟨by omega, c.trans hr.symm⟩
    exact co_of (Run.cause a hb lt (no_start hl) pb hw.proxy_ne) h1 hw h2 hl (Run.ne_earlier a hb lt)

/-- Whoever comes after it reads it, or a write of the rank's call `j` or of a later one: another rank's threads too, that have heard of the call. -/
theorem read_after (hf : X.H.rf w l b) (ne : b ≠ z) (hz : X.H.IsInit z ∨ X.H.Cause z b) : w = z ∨ ∃ n, X.Of n w ∧ rankOf n = r ∧ j ≤ callOf n := by
  obtain ⟨h1, h2, -⟩ := h.leaves
  obtain ⟨g1, g2, g3, g4⟩ := X.ha.wf.rf_wf w l b hf
  rcases h.last w g1 g3 with e | e | e
  · exact .inl e
  · exfalso
    rcases hz with i | hz
    · by_cases ne : z = w
      · subst ne; exact X.ha.wf.co_irrefl _ e
      · exact X.ha.wf.co_irrefl _ (X.ha.wf.co_trans _ _ _ e (X.ha.wf.co_init z w i g1 ⟨l, h2, g3⟩ ne) ⟨l, g3, g3⟩)
    · exact X.ha.cohCause b z (.inr (.inr ⟨w, l, hf, h2, ne, e⟩)) hz
  · exact .inr e

/-- **What a launch of call `j` reads there** is `z`'s, or of its own call. -/
theorem read (hb : X.Of m b) (hr : rankOf m = r) (hj : callOf m = j) (pb : X.H.Plain b) (nt : X.H.proxy b ≠ .tensormap) (pw : ∀ w, X.H.Writes w → X.H.In w l → X.H.Plain w) (hf : X.H.rf w l b) : w = z ∨ ∃ n, X.Of n w ∧ rankOf n = r ∧ callOf n = j := by
  obtain ⟨g1, g2, g3, g4⟩ := X.ha.wf.rf_wf w l b hf
  have ne : b ≠ z := by
    rintro rfl
    rcases h.old with i | ⟨n, a, -, d⟩
    · exact hb.not_init i
    · have := hb.unique a; subst this; omega
  refine (h.read_after hf ne (h.seen hb hr (by omega) (no_start g4) pb nt)).imp_right fun ⟨n, a, c, d⟩ => ⟨n, a, c, ?_⟩
  by_contra ne
  exact X.ha.cohCause w b (.inl ⟨l, hf⟩) (Run.cause hb a ⟨by omega, hr.trans c.symm⟩ (no_start g3) (pw w g1 g3) g1.proxy_ne)

/-- If call `j` writes nothing there, the next call finds the same. -/
theorem keep (no : ∀ w n, X.H.Writes w → X.H.In w l → X.Of n w → rankOf n = r → callOf n ≠ j) : Opening X (j + 1) r l v z where
  leaves := h.leaves
  old := h.old.imp_right fun ⟨n, a, c, d⟩ => ⟨n, a, c, by omega⟩
  last w h1 h2 := (h.last w h1 h2).imp_right (·.imp_right fun ⟨n, a, c, d⟩ => ⟨n, a, c, by have := no w n h1 h2 a c; omega⟩)

/-- **The next call finds the last write of this one.** -/
theorem after (hz : LeavesAt X z' l v') (hn : X.Of n z') (hr : rankOf n = r) (hj : callOf n = j) (pz : X.H.Plain z')
    (top : ∀ w m, X.H.Writes w → X.H.In w l → X.Of m w → rankOf m = r → callOf m = j → w = z' ∨ X.H.co w z') : Opening X (j + 1) r l v' z' where
  leaves := hz
  old := .inr ⟨n, hn, hr, by omega⟩
  last w h1 h2 := by
    have over := h.next hn hr (by omega) hz.1 hz.2.1 pz
    rcases h.last w h1 h2 with rfl | e | ⟨m, a, c, d⟩
    · exact .inr (.inl over)
    · exact .inr (.inl (X.ha.wf.co_trans _ _ _ e over ⟨l, h2, hz.2.1⟩))
    · rcases Nat.lt_or_ge j (callOf m) with lt | ge
      · exact .inr (.inr ⟨m, a, c, by omega⟩)
      · exact (top w m h1 h2 a c (by omega)).imp_right .inl
end Opening

/-- **The first call finds the initial value**, if only the rank's own launches write the byte. -/
theorem Opening.first {o : Nat} (hv : (S.init r o).map Fin.val = some v) (mine : ∀ w, X.H.Writes w → X.H.In w (none, .heap r o) → X.H.IsInit w ∨ ∃ n, X.Of n w ∧ rankOf n = r) :
    ∃ z, X.H.ev z = .init (none, .heap r o) (.num v) ∧ Opening X 0 r (none, .heap r o) v z := by
  obtain ⟨z, hz⟩ := X.inits (none, .heap r o)
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
  have e : S.prog.init (none, .heap r o) = .num u.val := by
    show (match S.init r o with | some n => Val.num n.val | none => .leftover) = _
    rw [hu]
  rw [e] at hz
  have hf : X.H.fp z = [(none, .heap r o)] := by simp [Exec.fp, hz]
  refine ⟨z, hz, ⟨by simp [Exec.Writes, hz], by simp [Exec.In, hf], fun i hi => ?_⟩, .inl ⟨_, _, hz⟩, fun w h1 h2 => ?_⟩
  · rw [hf] at hi
    rcases i with _ | i <;> simp at hi
    have : X.H.wv z = .num u.val := by simp [Exec.wv, hz]
    rw [this, part_eight, pow_zero, Nat.div_one, Nat.mod_eq_of_lt u.isLt]
  · rcases mine w h1 h2 with ⟨l', v', hw⟩ | ⟨n, a, c⟩
    · have : l' = (none, .heap r o) := by simpa [Exec.In, Exec.fp, hw, eq_comm] using h2
      subst this
      exact .inl (init_unique hw hz)
    · exact .inr (.inr ⟨n, a, c, Nat.zero_le _⟩)

/-- A read of a number has what the write leaves there. -/
theorem LeavesAt.read (h : LeavesAt X z l v) (hs : (X.H.space l).bits = 8) (hf : X.H.rf z l b) {x i : Nat} (hx : X.H.rv b = .num x) (hi : (X.H.fp b)[i]? = some l) : x / 256 ^ i % 256 = v := by
  obtain ⟨g1, g2, g3, g4⟩ := X.ha.wf.rf_wf z l b hf
  obtain ⟨h1, h2, h3⟩ := h
  rcases X.ha.wf.rv_wf b g2 with ⟨ho, -⟩ | ⟨-, hb⟩
  · rw [hx] at ho; cases ho
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 g3
    have := (hb z l hf).2 i k v hi hk (by rw [hs]; exact h3 k hk)
    rw [hs, hx, part_eight] at this
    exact Option.some.inj this

/-- Global memory's places hold bytes. -/
theorem space_global (o : Front.Loc) : X.H.space (none, o) = .global := by
  obtain ⟨_, -, -, -, -, -, -, h, -⟩ := X.he
  rw [h]; rfl

end Lachesis.MegaMoeEightGpus
