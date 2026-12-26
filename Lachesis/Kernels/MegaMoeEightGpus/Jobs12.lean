import Kernels.MegaMoeEightGpus.Jobs11

/-!
# What was drawn is told

If the lanes have come to where the scheduler has told the end, all tickets of tasks have been drawn, each has been told, and that to both blocks of its pair. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The visit of a number. -/
theorem visit_nth {st : Nat → State} {K n : Nat} : ∀ {i}, n < cnt st K i → ∃ j < i, (st j).pc = K ∧ cnt st K j = n
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : n < cnt st K i
    · obtain ⟨j, h2, h3⟩ := visit_nth h1; exact ⟨j, by omega, h3⟩
    · simp only [cnt] at h
      by_cases h2 : (st i).pc = K
      · rw [ite_eq_left h2] at h; exact ⟨i, by omega, h2, by omega⟩
      · rw [ite_eq_right h2] at h; omega
theorem loop_row : ∀ m < 3, ∃ x ∈ ends_, x.1 = m := by decide

namespace World
/-- A task told, from where it was told. -/
theorem Tells1.tasked {u : Thread k} {iu n c : Nat} {T : List Term} {kd b s : Nat} (h : W.Tells1 u iu T kd b s) (hT : (W.pc u iu, T) ∈ taskT8) (hi : iu < (W.runs u).length) (hp : W.Past u iu) (h7 : wp u = 7) (hc : ld u.1 + ln u = c) (hl : u.1.val = ld c) (hn : W.tn u iu = n) : W.Tasked c n kd b s := by
  have hw : ∀ x < 8, W.Posted c n x (W.wordsAt u iu T x) := fun x hx => by
    obtain ⟨tm, htm⟩ : ∃ tm, T[x]? = some tm := ⟨_, List.getElem?_eq_getElem (by rw [row_len hT]; exact hx)⟩
    exact ⟨u, iu, hi, hp, hc, hl, h7, hn, T, tm, hT, htm, by rw [wordsAt, htm]; rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have := hw 0 (by decide); rwa [h.words.kind] at this
  · have := hw 4 (by decide); rwa [h.words.tile] at this
  · have := hw 3 (by decide); rwa [h.words.slice] at this

/-- **The good ticket `p` of a loop was told**, if the loop has ended so many turns: to both blocks, in one turn. -/
theorem good_told (S : Sums W) {t : Thread k} (h7 : wp t = 7) (h0 : rk t = 0) {I : Nat} (hI : I ≤ (W.runs t).length) (hp : W.Past t I) {m : Nat} (hm : m < 3) {p : Nat} (h : p < cnt (W.st t) (turnEnd m) I) :
    ∃ n, n < W.tn t I ∧ ∀ c, ld c = t.1.val → ∃ kd b s x a, loopOf kd = m ∧ W.Tasked c n kd b s ∧ kd ≠ 0 ∧ (goods (blksOf k C m) (W.tickets t m I))[p]? = some (twoOf kd, x, a) ∧ b = a / wide_ (twoOf kd) ∧ s = sliceOf (twoOf kd) x a := by
  obtain ⟨j, j1, j2, j3⟩ := visit_nth h
  have j2 : W.pc t j = turnEnd m := j2
  have hj : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono j1
  refine ⟨W.tn t j, ?_, fun c hc => ?_⟩
  · have h1 := turns_mono (st := W.st t) (fl := schedTurns) (show j + 1 ≤ I from j1)
    have h2 : turns (W.st t) schedTurns (j + 1) = turns (W.st t) schedTurns j + 1 := by
      rw [turns_succ, show (W.st t j).pc = turnEnd m from j2]
      interval_cases m <;> rfl
    unfold World.tn; omega
  obtain ⟨x, hx, rfl⟩ := loop_row m hm
  have hc2 : c % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨u, iu, u1, u2, u3, u4, u5, u6, u7⟩ := both_told hx hj hpj j2 hc2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨T, hT, hTp⟩, -⟩ := ends_text _ hx
  have hTT : (W.pc u iu, T.2) ∈ taskT8 := by rw [u5, ← hTp]; exact hT
  have hc1 : c = ld c + c % 2 := by unfold ld; omega
  have hct : ld u.1 = u.1.val := by rw [u1.1]; unfold rk at h0; unfold ld; omega
  have tell : x.2.1 = 1199 ∧ x.1 = 0 ∨ x.2.1 = 3107 ∧ x.1 = 1 ∨ x.2.1 = 3203 ∧ x.1 = 2 := by
    simp only [ends_, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp
  rcases stands_at S u3 u4 hTT with ⟨hE, -⟩ | ⟨kd, b, s, hK⟩
  · have := hE.at_; omega
  have hlk : loopOf kd = x.1 := by
    rcases hK.at_ with ⟨rfl, h⟩ | ⟨h1, h⟩ | ⟨rfl, h⟩
    · have e : loopOf 3 = 0 := rfl
      omega
    · have e : loopOf kd = 1 := by rcases h1 with rfl | rfl <;> rfl
      omega
    · have e : loopOf 4 = 2 := rfl
      omega
  obtain ⟨l, y, a, k1, k2, k3, k4, k5⟩ := hK.ticket
  refine ⟨kd, b, s, y, a, hlk, hK.tasked hTT u3 u4 (u1.2.trans h7) (by rw [hct, u2, u1.1, ← hc]; exact hc1.symm) (by rw [u1.1]; exact hc.symm) (tn_counts u7), by have := hK.is_.kinds; omega, ?_, k3, k4⟩
  -- the lane has heard it at the same place of its list
  have h1 : W.tickets u x.1 iu <+: W.tickets t x.1 I := (tickets_order u1 u3.le hj.le u4 (hpj.mono (Nat.le_succ j)) u6).trans (tickets_pre j1.le)
  have h2 := goods_pre (B := blksOf k C x.1) h1
  rw [hlk] at k1 k5
  rw [k1] at h2
  have hp' : l.length = p := by
    rw [k5, u7 (turnEnd x.1) (by have : x.1 < 3 := hm; interval_cases x.1 <;> simp [turnEnd]), j3]
  obtain ⟨r, hr⟩ := h2
  rw [← hr, List.append_assoc, List.getElem?_append_right (by omega), hp', Nat.sub_self]; rfl

/-! ## All tickets are drawn -/

/-- The lane that draws for a pair has heard, behind the loops, a ticket past the last of its home's. -/
theorem past_last (S : Sums W) {t : Thread k} {I : Nat} (hI : I ≤ (W.runs t).length) (hp : W.Past t I) (h : 3215 ≤ W.pc t I ∧ W.pc t I < 3245) :
    (∃ a, 12 * sharedBlks k ≤ a ∧ (false, home t, a) ∈ W.tickets t 0 I) ∧ (∃ a, 14 * expertBlks k C ≤ a ∧ (true, home t, a) ∈ W.tickets t 1 I) ∧ ∃ a, 14 * sharedBlks k ≤ a ∧ (true, home t, a) ∈ W.tickets t 2 I := by
  obtain ⟨o0, -⟩ := after0 hI hp (by omega)
  obtain ⟨o1, -⟩ := after1 S hI hp (by omega)
  obtain ⟨o2, -⟩ := after2 hI hp (by omega)
  exact ⟨o0.done, o1.last (b := expertBlks k C) le_rfl (fun c h => by cases h), o2.done⟩

/-- A ticket heard is a draw's: fewer than there are draws. -/
theorem heard_below (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {t : Thread k} {m : Nat} {I : Nat} (hI : I ≤ (W.runs t).length) (hp : W.Past t I) {two : Bool} {q a : Nat} (h : (two, q, a) ∈ W.tickets t m I) : a < (W.drawsOf m two q).card := by
  have key : ∀ F ≤ I, (two, q, a) ∈ W.tickets t m F → ∃ i < F, (two, q, a) ∈ W.heardT t m i := fun F => by
    induction F with
    | zero => intro _ h; cases h
    | succ F ih =>
      intro hF h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨i, h1, h2⟩ := ih (by omega) h; exact ⟨i, by omega, h2⟩
      · exact ⟨F, Nat.lt_succ_self F, h⟩
  obtain ⟨i, h1, h2⟩ := key I le_rfl h
  have hi : i < (W.runs t).length := by omega
  have hpi := hp.mono (show i + 1 ≤ I from h1)
  obtain ⟨d, hd, hpc, rfl, hy⟩ := heard_is hi (hpi.mono (Nat.le_succ i)) h2
  simp only [Prod.mk.injEq] at hy
  obtain ⟨rfl, rfl, hy⟩ := hy
  obtain ⟨w, j, e, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := heard_draw U O hd hi hpi hpc
  have hh : home w = home t := by unfold home; rw [g1.1]
  rw [hh] at g8 g9
  have he := draw_ev hd g8 g6
  rw [hh] at he
  have := rank_lt he
  rw [hy, g9, Nat.mod_mod]
  exact (Nat.mod_le _ _).trans_lt this
end World
end Lachesis.MegaMoeEightGpus
