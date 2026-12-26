import Kernels.MegaMoeEightGpus.PlacesS
import Kernels.MegaMoeEightGpus.FarewellRun
import Kernels.MegaMoeEightGpus.Told14

/-!
# The reads and the clears of the counts and the slots, in every run

The clauses `seen`, `cleared` and `used` of `Run.Posted` for `counts` and for `slots`, from what each launch shows of itself (`count_seen`, `slot_seen`, `counts_cleared`, `slots_cleared`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {S : Launches} {C : Calls} {X : Run S C}

namespace Run
variable (U : X.Each Uses) (O : X.Each Opened) (T : X.Each Sums)
include U O T
theorem counts_seen {w : Fin 8 × Fin 48 × Fin 8} {j : Nat} {z : X.E} (hz : (X.letters (counts C)).clear w j z) :
    (∃ r, (X.letters (counts C)).read w j r ∧ X.H.rv r ≠ .num 0) ∧ ∀ r, (X.letters (counts C)).read w j r → X.H.ComesTo r z := by
  obtain ⟨d, e, q⟩ := w
  obtain ⟨κ, hs, b, rfl, h⟩ := at_call (r := d) hz.1
  subst h
  exact count_seen (W := X.at (k := ⟨S, κ⟩) hs) (experts U) (T κ hs b) (O κ hs b) hz
omit T in
theorem counts_cleared {w : Fin 8 × Fin 48 × Fin 8} {j : Nat} {d : Fin 8} {a : X.E} (h : X.ranks.leave j w.1 d a) :
    (∃ z, (X.letters (counts C)).clear w j z) ∧ ∀ z, (X.letters (counts C)).clear w j z → X.H.Ahead z a := by
  obtain ⟨r, e, q⟩ := w
  obtain ⟨κ, hs, b, rfl, h'⟩ := at_call (r := r) h.1
  subst h'
  exact World.counts_cleared (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b).begins h

variable (L : X.Lone) (V : X.Posted (counts C))
include L V
theorem slots_seen (N : MegaMoeEightGpus.Counted X) {w : Fin 8 × Fin 48 × Fin 8 × Fin 17280} {j : Nat} {z : X.E} (hz : (X.letters (slots C)).clear w j z) :
    (∃ r, (X.letters (slots C)).read w j r ∧ X.H.rv r ≠ .num 0) ∧ ∀ r, (X.letters (slots C)).read w j r → X.H.ComesTo r z := by
  obtain ⟨d, e, q, s⟩ := w
  obtain ⟨κ, hs, b, rfl, h⟩ := at_call (r := d) hz.1
  subst h
  exact slot_seen (W := X.at (k := ⟨S, κ⟩) hs) L V N (T κ hs b) (O κ hs b) hz
omit U in
/-- Reads and clears of slots stay below the count. -/
theorem slots_low {w : Fin 8 × Fin 48 × Fin 8 × Fin 17280} {j : Nat} {x : X.E} (h : (X.letters (slots C)).read w j x ∨ (X.letters (slots C)).clear w j x) : (slots C).used w j := by
  obtain ⟨d, e, q, s⟩ := w
  rcases h with h | h
  · obtain ⟨κ, hs, b, rfl, h'⟩ := at_call (r := d) h.1
    subst h'
    exact slot_read_low (W := X.at (k := ⟨S, κ⟩) hs) L V (T κ hs b) (O κ hs b) h
  · obtain ⟨κ, hs, b, rfl, h'⟩ := at_call (r := d) h.1
    subst h'
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := slot_clear_is (W := X.at (k := ⟨S, κ⟩) hs) L V h
    exact h
omit T in
theorem slots_cleared {w : Fin 8 × Fin 48 × Fin 8 × Fin 17280} {j : Nat} {d : Fin 8} {a : X.E} (hu : (slots C).used w j) (h : X.ranks.leave j w.1 d a) :
    (∃ z, (X.letters (slots C)).clear w j z) ∧ ∀ z, (X.letters (slots C)).clear w j z → X.H.Ahead z a := by
  obtain ⟨r, e, q, s⟩ := w
  obtain ⟨κ, hs, b, rfl, h'⟩ := at_call (r := r) h.1
  subst h'
  exact World.slots_cleared (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b).begins L V hu h
omit U O T L V

/-- A store at a rank's posted words is a rank's kernel's, in its world. -/
theorem kernel_at (U : X.Each Uses) {n o d : Nat} {x : X.E} (hn : X.Of n x) (hw : X.H.Writes x) (hl : X.H.In x (bufOf d o)) (ho : ¬(At.token ≤ o ∧ o < At.sharedInner)) :
    ∃ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Begun (X.at (k := ⟨S, κ⟩) h) ∧ (X.at (k := ⟨S, κ⟩) h).Mine x ∧ n = kernel (⟨S, κ⟩ : Job).j (X.at (k := ⟨S, κ⟩) h).me := by
  obtain ⟨-, -, j, r, rfl | rfl⟩ := of_cases hn
  · exact absurd (writer_region r.isLt hn hw hl).2 ho
  · obtain ⟨κ, hκ⟩ := hn.fin
    have hs := X.ksetup hκ r.isLt
    have hm := (mine_iff (h := hs)).2 (hκ ▸ hn)
    obtain ⟨h1, h2⟩ := job_kernel hκ r.isLt
    exact ⟨κ, hs, ⟨x, hm⟩, hm, by rw [h1, show (X.at (k := ⟨S, κ⟩) hs).me = r from Fin.ext h2]⟩

/-- **The ranks' counts are posted, read and cleared as `Posted` asks**, in every run. -/
theorem posted_counts (U : X.Each Uses) (O : X.Each Opened) (T : X.Each Sums) : X.Posted (counts C) where
  sites {n x w l} hn hw hl hin := by
    obtain ⟨d, e, q⟩ := w
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have hb : b < 8 := hb
    have he := e.isLt; have hq := q.isLt
    obtain ⟨κ, hs, b0, hm, rfl⟩ := kernel_at U hn hw hin (by change ¬(At.token ≤ At.count e q + b ∧ At.count e q + b < _); unfold At.token At.sharedInner At.count; omega)
    refine ⟨_, _, rfl, ?_⟩
    rcases count_site (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b0).begins (experts U) hm hw hb hin with ⟨h1, P⟩ | ⟨h1, h2, -, t, i, j, y, h3, h4⟩
    · exact .inl ⟨h1.symm, P⟩
    · obtain ⟨-, rfl⟩ := rec_one h3 (List.getElem?_eq_getElem (ev_len h3)) (by rw [at1041 (ev_len h3) (past_of h3) h4])
      subst h1
      exact .inr ⟨rfl, act_of h3 (by simp [Exec.tcgen05, h3]), _, _, _, _, h3, h2⟩
  once {w j a a'} h h' := by
    obtain ⟨d, e, q⟩ := w
    obtain ⟨κ, hs, b, rfl, hq⟩ := at_call (r := q) h.1
    subst hq
    exact count_once (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b).begins (experts U) h h'
  used _ := trivial
  cleared _ h := counts_cleared U O h
  seen := counts_seen U O T

/-- **And their slots**, once the counts are. -/
theorem posted_slots (U : X.Each Uses) (O : X.Each Opened) (T : X.Each Sums) (N : MegaMoeEightGpus.Counted X) (L : X.Lone) (V : X.Posted (counts C)) : X.Posted (slots C) where
  sites {n x w l} hn hw hl hin := by
    obtain ⟨d, e, q, s⟩ := w
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have hb : b < 4 := hb
    have he := e.isLt; have hq := q.isLt; have hs' := s.isLt
    have ho : At.slot e q s = 21140224 + 4 * (138240 * e + 17280 * q + s) := rfl
    obtain ⟨κ, hs, b0, hm, rfl⟩ := kernel_at U hn hw hin (by change ¬(At.token ≤ At.slot e q s + b ∧ At.slot e q s + b < _); unfold At.token At.sharedInner; omega)
    refine ⟨_, _, rfl, ?_⟩
    rcases slot_site_ (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b0).begins (experts U) hm hw hb hin with ⟨h1, P⟩ | ⟨h1, t, i, j, y, h3, h4⟩
    · exact .inl ⟨h1.symm, P⟩
    · obtain ⟨⟨p, v, o⟩, h5, h6⟩ := List.mem_map.1 h4
      obtain rfl : p = _ := h6
      obtain ⟨s', a1, a2, a3, a4, hr⟩ := at_row (ev_len h3) (past_of h3) h5
      obtain ⟨-, rfl⟩ := rec_one h3 (List.getElem?_eq_getElem (ev_len h3)) (by rw [hr])
      have h7 := fp_word (W := X.at (k := ⟨S, κ⟩) hs) (X.at (k := ⟨S, κ⟩) hs).set.gpu h3
      have h8 := hin
      unfold Exec.In at h8
      rw [show X.H.fp x = _ from h7] at h8
      obtain ⟨b', hb', h9⟩ := mem_word.1 h8
      have h10 : At.slot e q s + b = 21140224 + 4 * (17280 * listOf t + s') + b' := (Front.Loc.heap.inj (Prod.mk.inj h9).2).2
      subst h1
      refine .inr ⟨rfl, act_of h3 (by simp [Exec.tcgen05, h3]), _, _, _, _, h3, h7.trans ?_⟩
      rw [show 21140224 + 4 * (17280 * listOf t + s') = At.slot e q s by omega]; rfl
  once {w j a a'} h h' := by
    obtain ⟨d, e, q, s⟩ := w
    obtain ⟨κ, hs, b, rfl, hq⟩ := at_call (r := q) h.1
    subst hq
    exact slot_once (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b).begins (experts U) h h'
  used {w j x} h := by
    rcases h with h | h
    · obtain ⟨d, e, q, s⟩ := w
      obtain ⟨κ, hs, b, rfl, hq⟩ := at_call (r := q) h.1
      subst hq
      exact slot_used (W := X.at (k := ⟨S, κ⟩) hs) U (O κ hs b).begins (experts U) h
    · exact slots_low O T L V h
  cleared h h' := slots_cleared U O L V h h'
  seen := slots_seen U O T L V N
end Run
end Lachesis.MegaMoeEightGpus
