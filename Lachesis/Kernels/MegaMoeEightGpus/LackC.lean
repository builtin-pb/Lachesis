import Kernels.MegaMoeEightGpus.LackR
import Kernels.MegaMoeEightGpus.LackJ
import Kernels.MegaMoeEightGpus.Jobs7

/-! # Whom a wait among the matrix work lacks

A warp's arrivals are its elected lane's. If one of step `g` is missing, a lane of that warp rests before the end of the step (`made`): who has left the loop has heard the end's letter, which comes behind every task's. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n g : Nat} {a : Access Loc Empty .thread}

/-- That line `b` sends all lanes but the one elected at `K` to line `z`. -/
def electBr (x : Nat × Nat × Nat) : Bool := let (K, b, z) := x
  (match line K, line (K + 1) with
  | (none, .elect x c _), (some (c', true), .alu .mov a [.imm 1]) => !Nat.beq x c && Nat.beq c c' && ((rd (bankAt (K + 1)) (.reg a)).any fun t => sameT (strip t) (.lit 0))
  | _, _ => false) && (match line b with
  | (some (q, true), .bra z') => Nat.beq z z' && (look (bankAt b) q).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans (K + 1) 0)) (.lit 0))
  | _ => false) && Nat.ble (headOf b) K && Nat.blt (K + 1) b && Nat.blt b len && !Nat.beq z (b + 1)

namespace World
/-- Each warp has the lane that it elects. -/
theorem first_there (W : World k C) (t : Thread k) : ∃ u, Mate t u ∧ First u := by
  obtain ⟨u, h1, h2, h3⟩ := W.thread t.1.val (wp t) (Epi.chosen t) (W.set.cta t) (W.wp_lt t) (Epi.chosen_lt W.set t)
  have hm : Mate t u := ⟨Fin.ext h1.symm, h2.symm⟩
  exact ⟨u, hm, chosen_first W (by rw [← Epi.chosen_same W hm]; exact h3.symm)⟩
/-- **The elected lane does the work of its warp**: it is not sent away. -/
theorem shun_first (hu : First u) {L : List (Nat × Nat × Nat)} (hL : ∀ x ∈ L, electBr x = true) : W.Shuns u (L.map (·.2)) := by
  rintro ⟨b, z⟩ hx
  obtain ⟨⟨K, _, _⟩, hx, h⟩ := List.mem_map.1 hx
  cases h
  have ok := hL _ hx
  unfold electBr at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq, beq_dec, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := ok
  split at o1
  swap
  · cases o1
  rename_i x c m c' a hK hK1
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at o1
  obtain ⟨⟨h1, rfl⟩, t0, h3, h4⟩ := o1
  split at o2
  swap
  · cases o2
  rename_i q z' hB
  simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at o2
  obtain ⟨rfl, tq, h8, h9⟩ := o2
  have h9 := sameT_eq h9; subst h9
  refine shun_br hB h8 (fun i hi hp hpc => ?_) o6
  have T := W.way u
  have h6 : b < len := o5
  have o3 : headOf b ≤ K := o3
  have o4 : K + 1 < b := o4
  have hpc : W.pc u i = b := hpc
  obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := K) hi.le hpc h6 o3 (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := T.at_ (q := K + 1) hi.le hpc h6 (by omega) (by omega)
  have e1 : i - (b - (K + 1)) = i - (b - K) + 1 := by omega
  rw [e1] at f2 f3 f4
  have h11 := T.still' (q := K + 2) (t := .var (ans (K + 1) 0)) hi.le hpc h6 (by omega) (by omega) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  rw [show i - (b - (K + 2)) = i - (b - K) + 1 + 1 by omega] at h11
  change W.ρ u i (ans (K + 1) 0) = W.ρ u (i - (b - K) + 1 + 1) (ans (K + 1) 0) at h11
  obtain ⟨l, -, ⟨q0, h21, h22⟩, -, h18⟩ := mark (j := i - (b - K)) (by omega) g2 f2 (W.clean (hp.mono (by omega))) hK hK1 h1 h3 h4
  obtain ⟨q1, h23, h24⟩ := hu
  rw [h23] at h21; cases h21
  rw [ite_eq_left (h22.symm.trans h24)] at h18
  simp only [Term.eval, h11, h18]; decide

/-! ## Who rests in a warp's loop -/
/-- Of the four warps of the matrix work: its roles, its waits for stages, the meetings behind its steps' work, and the table of the ones against the others. -/
def _root_.Lachesis.MegaMoeEightGpus.metOf (w r : Nat) : Nat × List Nat × List (Nat × Nat × Int) := bif Nat.beq w 4 then (768, [1419], laMet) else bif Nat.beq w 5 then (3072, [1757, 1818, 1879, 1940], lbMet) else bif Nat.beq r 0 then (4096, [2268, 2365], mmMet) else (8192, [2534, 2561, 2588, 2615], reMet)
theorem _root_.Lachesis.MegaMoeEightGpus.metOf_ok {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : tabX (metOf w r).1 [] (metOf w r).2.2 (vs (metOf w r).2.1 (stLs w r)) = true ∧ (metOf w r).1.testBit (2 * w + r) = true ∧ (metOf w r).2.1.Nodup ∧ (stLs w r).Nodup ∧ (∀ K ∈ (metOf w r).2.1, together K = true ∧ 24 ≤ K ∧ K < 6503) ∧
    tab (metOf w r).2.2 (byeOf w r).b = some 0 ∧ standAt (walkOf w r).T (byeOf w r).b = some (.at_ 0) ∧ standAt (walkOf w r).T (lpOf w r).K = some .over ∧
    ∀ q ∈ standLs, (roleAt q).testBit (2 * w + r) = true → q = (lpOf w r).K ∨ within (byeOf w r).D q = true → tab (metOf w r).2.2 q = some 0 :=
  of_loops (P := fun w r => tabX (metOf w r).1 [] (metOf w r).2.2 (vs (metOf w r).2.1 (stLs w r)) = true ∧ (metOf w r).1.testBit (2 * w + r) = true ∧ (metOf w r).2.1.Nodup ∧ (stLs w r).Nodup ∧ (∀ K ∈ (metOf w r).2.1, together K = true ∧ 24 ≤ K ∧ K < 6503) ∧
    tab (metOf w r).2.2 (byeOf w r).b = some 0 ∧ standAt (walkOf w r).T (byeOf w r).b = some (.at_ 0) ∧ standAt (walkOf w r).T (lpOf w r).K = some .over ∧
    ∀ q ∈ standLs, (roleAt q).testBit (2 * w + r) = true → q = (lpOf w r).K ∨ within (byeOf w r).D q = true → tab (metOf w r).2.2 q = some 0)
    ⟨⟨laMet_ok, by decide, by decide, by decide, by decide +kernel, by decide, by rfl, by rfl, by decide +kernel⟩, ⟨laMet_ok, by decide, by decide, by decide, by decide +kernel, by decide, by rfl, by rfl, by decide +kernel⟩, ⟨lbMet_ok, by decide, by decide, by decide, by decide +kernel, by decide, by rfl, by rfl, by decide +kernel⟩, ⟨lbMet_ok, by decide, by decide, by decide, by decide +kernel, by decide, by rfl, by rfl, by decide +kernel⟩, ⟨mmMet_ok, by decide, by decide, by decide, by decide +kernel, by decide, by rfl, by rfl, by decide +kernel⟩, ⟨reMet_ok, by decide, by decide, by decide, by decide +kernel, by decide, by rfl, by rfl, by decide +kernel⟩⟩ hw hr

/-- Thread `t` halts at record `i`, at one of the tasks' waits, not at its warp's meeting. -/
def Real (W : World k C) (t : Thread k) (i : Nat) : Prop := W.pc t i ∈ taskLs ∧ W.Rests t i
/-- The thread waits for a letter, or in its loop. -/
def InLoop (W : World k C) (t : Thread k) (i : Nat) : Prop := W.pc t i = (lp t).K ∨ within (byeOf (wp t) (rk t)).D (W.pc t i) = true

theorem lap_met (hw : 4 ≤ wp v ∧ wp v ≤ 6) (hi : i ≤ (W.runs v).length) (hp : W.Past v i) {x : Int} (h : tab (metOf (wp v) (rk v)).2.2 (W.pc v i) = some x) (hl : W.pc v i < 6503) : (cntL (metOf (wp v) (rk v)).2.1 (W.st v) i : Int) - stp W v i = x := by
  obtain ⟨h1, h2, h3, h4, -⟩ := metOf_ok hw (rk_lt v)
  exact vs_at h1 h3 h4 h2 shuns_nil hi hp h hl
/-- **Who stands behind its loop has been through all rounds that had a task.** -/
theorem gone_far (S : W.Stuck) (hc : Con v) (hs : W.Stands v i) (h : within (byeOf (wp v) (rk v)).S (W.pc v i) = true) {c n y : Nat} (hcc : ld c = ld v.1) (hn : W.Posted c n 0 y) (hy : y ≠ 0) :
    ∃ j m, j < i ∧ W.pc v j = (byeOf (wp v) (rk v)).b ∧ rnd W v j = m + 1 ∧ n < m := by
  obtain ⟨j, m, h1, h2, h3, h4, -⟩ := heard_end hc hs.lt hs.past h
  exact ⟨j, m, h1, h2, h3, end_after S.tot.toSums hn hy h4 hcc⟩
/-- **Of a warp that has met behind its steps no more often than `g`**, in a round that has a task, whoever stands rests in the loop, before the end of step `g`. -/
theorem slow (S : W.Stuck) (hw : 4 ≤ wp v ∧ wp v ≤ 6) (hs : W.Stands v i) {c n y : Nat} (hcc : ld c = ld v.1) (hn : W.Posted c n 0 y) (hy : y ≠ 0) (hg : g < begins W v.1 (n + 1)) (hB : cntL (metOf (wp v) (rk v)).2.1 (W.st v) i ≤ g) :
    W.Real v i ∧ W.InLoop v i ∧ stp W v i ≤ g := by
  have hc : Con v := ⟨hw.1, by omega⟩
  obtain ⟨-, -, -, -, -, k1, k2, -, k3⟩ := metOf_ok hw (rk_lt v)
  have in_ : W.InLoop v i → stp W v i ≤ g := fun h => by
    have := lap_met hw hs.lt.le hs.past (k3 _ (stands_in hs) (role hs.lt hs.past (stand_lt hs)) h) (stand_lt hs).2
    omega
  rcases con_where S hc hs with ⟨h1, h2⟩ | h1 | ⟨h1, h2, h3⟩
  · refine ⟨⟨?_, h2⟩, .inl h1, in_ (.inl h1)⟩
    rw [h1]; exact of_loops (P := fun w r => (lpOf w r).K ∈ taskLs) (by decide) hw (rk_lt v)
  · exfalso
    obtain ⟨j, m, h2, h3, h4, h5⟩ := gone_far S hc hs h1 hcc hn hy
    have hj : j ≤ (W.runs v).length := by have := hs.lt; omega
    have hpj := hs.past.mono h2.le
    have hl : W.pc v j < 6503 := by rw [h3]; exact of_loops (P := fun w r => (byeOf w r).b < 6503) (by decide) hw (rk_lt v)
    have h6 := lap_met hw hj hpj (by rw [h3]; exact k1) hl
    obtain ⟨m', h7, h8⟩ := stands hw hj hpj hl (by rw [h3]; exact k2)
    obtain rfl : m' = m := by omega
    have h9 := cntL_mono (L := (metOf (wp v) (rk v)).2.1) (st := W.st v) h2.le
    have h10 : begins W v.1 (n + 1) ≤ begins W v.1 m' := steps_mono (by omega)
    have h8 : stp W v j = begins W v.1 m' + 0 := h8
    omega
  · exact ⟨⟨h2, h3⟩, .inr h1, in_ (.inr h1)⟩

/-- **A warp's work of step `g`**, in a round that has a task: its elected lane has made the arrivals at the lines `Ls`, or a lane of the warp rests before the end of the step. -/
theorem made (S : W.Stuck) (hw : 4 ≤ wp u ∧ wp u ≤ 6) {X : List (Nat × Nat)} {Ls : List Nat} {l : List (Nat × Nat × Int)} (ok : tabX (metOf (wp u) (rk u)).1 X l (vs Ls (metOf (wp u) (rk u)).2.1) = true ∧ overOk (metOf (wp u) (rk u)).1 0 l = true) (nL : Ls.Nodup)
    (at_ : ∀ p ∈ Ls, tab l p = some 0 ∧ tab (metOf (wp u) (rk u)).2.2 p = some (-1) ∧ p < 6503) (hX : W.Shuns u X) {c n y : Nat} (hcc : ld c = ld u.1) (hn : W.Posted c n 0 y) (hy : y ≠ 0) (hg : g < begins W u.1 (n + 1)) :
    (∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ Ls ∧ stp W u i = g + 1) ∨ ∃ v i, Mate u v ∧ W.Real v i ∧ W.InLoop v i ∧ stp W v i ≤ g := by
  obtain ⟨-, k1, k2, -, k3, -⟩ := metOf_ok hw (rk_lt u)
  rcases lacks S.toStopped ok nL k2 k3 k1 hX g with ⟨i, h1, h2, h3, h4⟩ | ⟨v, i, hm, h1, h2⟩
  · obtain ⟨a1, a2, a3⟩ := at_ _ h3
    have h5 := vs_at ok.1 nL k2 k1 hX h1.le (h2.mono (Nat.le_succ i)) a1 a3
    have h6 := lap_met hw h1.le (h2.mono (Nat.le_succ i)) a2 a3
    exact .inl ⟨i, h1, h2, h3, by omega⟩
  · have e1 : wp v = wp u := hm.2.symm
    have e2 : rk v = rk u := by unfold rk; rw [hm.1]
    obtain ⟨g1, g2, g3⟩ := slow S (by rw [e1]; exact hw) h1 (by rw [← hm.1]; exact hcc) hn hy (by rw [← hm.1]; exact hg) (by rw [e1, e2]; exact h2)
    exact .inr ⟨v, i, hm, g1, g2, g3⟩
end World
end Lachesis.MegaMoeEightGpus
