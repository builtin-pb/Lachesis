import Kernels.MegaMoe.Num2
import Kernels.MegaMoe.Num4
import Kernels.MegaMoe.Num5

/-! # The results are the second product, rounded once -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

/-- **Who writes a byte of the results** is a store of a row, in its task. -/
theorem out_writer (TN : Totals W N) {w : W.E} {l : Loc} {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (h1 : 300532992 ≤ o) (h2 : o < 371311872) (hw : W.H.Writes w) (hi : ¬W.H.IsInit w) (hl : W.H.In w l) : ∃ t i n b s x z g, PutsOut W l o w t i n b s x z g := by
  have hR : Midway o := ⟨by omega, h2⟩
  obtain ⟨a, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  rcases mid_use TN hi hl ho hR with ⟨t, i, hil, hp, hm, P⟩ | ⟨i0, c, he⟩
  · have hOf := P.facts.2.2.2.2.2.2.1
    rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, c, hx⟩
    · exfalso
      obtain ⟨n, b, s, y, -, -, a1, a2, a3, a4, a5, -, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
      obtain ⟨z, z1, z2⟩ := a6 l hl
      have := at_ z2
      have h3 := W.wp_lt t
      have := (scaB_room (y := y) a1 a2 (rk_lt t) (by have := (MegaMoe.sca_row hx hx).1; dsimp only at this; omega) z1).2
      omega
    · obtain ⟨n, b, s, b1, b2, b3, b4, b5, -, b6, b7⟩ := Epi.out_is TN hOf hx rfl hl
      have hA := out_row_is TN hil hp hx rfl b1 b2 b5 b7
      obtain ⟨z, z1, z2⟩ := b6 l hl
      have h17 := (row_place hA hA).2
      rw [Nat.min_eq_left (by omega)] at z2
      exact ⟨t, i, n, b, s, _, z, _, hil, hp, rfl, hx, P, b5, b1, b2, b4, hA, z1, at_ z2⟩
  · exfalso
    subst hla
    obtain ⟨t, i, y, g1, hil, hp, g⟩ := mid_copy TN he hl ho hR
    have hop : c.op.writes = true := by simpa [Exec.Writes, Exec.acc?, he] using hw
    rcases g with ⟨-, g3, -⟩ | ⟨g2, -⟩
    · obtain ⟨n, b, s, -, -, a3, a4, -, a6⟩ := Epi.mid_is TN (x := w) (u := t) ⟨i0, 0, y, g1, .inr (by simp [Exec.issueOf, he])⟩ hw g3
      obtain ⟨y, z, b1, b2, b3, b4⟩ := (a6 _).1 hl
      have := at_ b4
      have := (cp_row g3 g3).1
      have := W.wp_lt t; have := rk_lt t
      unfold Epi.midB at *; omega
    · rw [hop] at g2; cases g2

theorem half_byte (X : Nat) {e β : Nat} (he : e < 2) (hβ : β < 2) : bits (X % 2 ^ (8 * 4)) (8 * (2 * e + β)) 8 = bits (bits X (16 * e) 16) (8 * β) 8 := by
  unfold bits
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;> norm_num <;> omega
theorem place_num {px s r R h β : Nat} (hs : s = h / 256) (hr : r = h / 128 % 2) (hR : R = h % 128) (hh : h < 2048) (hp : px < 17280) (hβ : β < 2) : 300532992 + 4096 * px + 2 * h + β = outB px s r (16 * (R / 8)) + (2 * (R % 8) + β) ∧ 300532992 ≤ outB px s r (16 * (R / 8)) + (2 * (R % 8) + β) ∧ outB px s r (16 * (R / 8)) + (2 * (R % 8) + β) < 371311872 := by
  unfold outB; omega

theorem split_num {B O q m R β : Nat} (hq : q < 4) (hm : m < 4) (hβ : β < 2) (h : B + O + q * 4 + m = B + (O + (2 * (R % 8) + β))) : q = R % 8 / 2 ∧ m = 2 * (R % 2) + β := by omega
theorem stored_reg {g : Tail} (hg : g ∈ tails) (hi : i < (W.runs t).length) (hpc : W.pc t i = g.st) {a : Src Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .st .weak (.sp .global) 4 a xs)) {ys : List Nat} (h : xs.mapM ((W.st t i).val (env k d t)) = some ys) {q : Nat} (hq : q < 4) : ys.getD q 0 = W.ρ t i (ans g.sld q) := by
  obtain ⟨a', xs', r1, r2⟩ := (Tail.all hg).st
  rw [hpc, r1] at hl
  cases hl
  rw [regs_vals r2 hi hpc] at h
  obtain rfl := Option.some.inj h
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with h | h | h | h <;> rw [h] <;> rfl

/-- **The second product's numbers stand among the results, rounded once**, for a run that ends. -/
theorem sum_numbers (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {p px : Nat} (A : W.At p px) {sum : Nat → Option Nat} (S : Shows W 2 p sum) : ∀ h < 2048, ∀ v, sum h = some v →
    ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (MegaMoe.buf (300532992 + 4096 * px + 2 * h + b)) (bits a (8 * b) 8) := by
  intro h hh val hval
  have TN := told_all_right W
  obtain ⟨y, hy⟩ : ∃ y, y = p % 240 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = h / 256 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = h / 128 % 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = h % 128 := ⟨_, rfl⟩
  have hy' : y < 240 := by omega
  have hr' : r < 2 := by omega
  obtain ⟨g, hg, hK, ⟨p0, br, H0, vr, c0'⟩, hxo, hx1, hx2⟩ := tail_at (y % 120 / 8) (by omega)
  dsimp only at hx1 hx2
  subst hx1
  have O := Tail.all hg
  have hord := O.ord
  -- the task, and the row's lane in it
  obtain ⟨c0, n, J⟩ := (made hx hc _ (at_block A)).2 s (by omega)
  have hb := job_low J (by decide)
  obtain ⟨r5, h5⟩ := told_all J.1 (by decide) (x := 5) (by decide)
  have hR5 := at_fits A J (by decide) h5
  rw [← hy] at hR5
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = 8 + 4 * (y / 120) + y % 8 / 2 := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = 16 * (y % 2) + R / 8 := ⟨_, rfl⟩
  have e4 : w0 % 4 = y % 8 / 2 := by omega
  have e5 : (w0 - 8) / 4 = y / 120 := by omega
  have e6 : l0 % 16 = R / 8 := by omega
  have e7 : l0 / 16 = y % 2 := by omega
  obtain ⟨t, v1, v2, v3, v4⟩ := seat_of h5 (r := r) (w := w0) (l := l0) hr' (by omega) (by omega)
  obtain ⟨i, i1, i2, i3, i4⟩ := storer TN hx hc J (by omega) v4 h5 hg (by rw [v2, v3, e4, e5, e7, hK]; omega)
  have hpi : W.Past t i := i2.mono (Nat.le_succ i)
  have htab := out_tab _ hxo
  have hdev : W.pc t i ∈ devL := by rw [i3]; exact htab.2.2.2.2.2.1
  have hT : tk W t i = n := by have := (rnd_line i1 hpi hdev).1; omega
  have Hh : Here W (ld c0 + r) w0 l0 n t i := ⟨v1, v2, v3, i1, hpi, hT⟩
  have hpath : within path1 (W.pc t i) = false ∧ within path2 (W.pc t i) = true := by
    rw [i3]; exact (by decide : ∀ x ∈ outG, within path1 x.1 = false ∧ within path2 x.1 = true) _ hxo
  obtain ⟨n', a1, a2, -⟩ := epi_job TN i1 hpi (.inr hpath.2)
  obtain rfl : n' = n := by omega
  rw [hpath.1, ite_eq_right (by decide)] at a2
  have f1 := post_pair a2.2.1 J.2.1 v4
  have f2 := post_pair a2.2.2 J.2.2 v4
  rw [f1, f2] at a2
  have hrk : rk t = r := by change t.1.val % 2 = r; rw [v1]; unfold ld; omega
  -- its place among the results
  obtain ⟨a, xs, l1, l2, l3, l4⟩ := Epi.out_at TN i1 hpi hxo i3
  have hrow := out_row_is TN i1 hpi hxo i3 i4 a2 (by omega) l4
  rw [v2, v3, e4, e5, e7, hx2, show 240 * (p / 240) + (2 * (y % 8 / 2) + y % 2 + 120 * (y / 120) + 8 * (y % 120 / 8)) = p by omega] at hrow
  have hpx := hrow.one A
  rw [hpx, f2, hrk, v3, e6, Nat.min_eq_left (by have := A.low; omega)] at l3
  have hlow := A.low
  have hbuf : ∀ {o}, o < 371311872 → k.allocLoc 1 (bufA k + o) = some (MegaMoe.buf o) := fun h => W.set.arr_loc .buffer h
  refine ⟨bits (W.ρ t i (ans g.sld (R % 8 / 2))) (16 * (R % 2)) 16, Nat.mod_lt _ (by decide), ?_, fun β hβ => ?_⟩
  · refine result_value TN hx hg Hh i3 S (by rw [← v1]; exact a2) A (by omega) (by omega) (by rw [e4, e5, e7, hK]; omega) ?_
    rw [hrk, e6, ← hval]; congr 1; omega
  · obtain ⟨eo, eo1, eo'⟩ := place_num hs hr hR hh hlow.2.1 hβ
    rw [eo]
    have hrc := List.getElem?_eq_getElem i1
    have hd : W.Done t i := i2 i (Nat.lt_succ_self i)
    have hv := good_valid hrc (fine_all TN hrc hd)
    obtain ⟨g1, g2⟩ := gst_use hrc hv l1 l3
    obtain ⟨w, w1, w2⟩ := g2 hd (2 * (R % 8) + β) (by rw [l2]; omega) (MegaMoe.buf (outB px s r (16 * (R / 8)) + (2 * (R % 8) + β))) (by rw [Nat.add_assoc]; exact hbuf eo')
    have w3 := (g1 w _ w1 w2).2.1
    have wP : ∀ {w' : W.E}, W.H.Writes w' → ¬W.H.IsInit w' → W.H.In w' (MegaMoe.buf (outB px s r (16 * (R / 8)) + (2 * (R % 8) + β))) → _ := fun h1 h2 h3 => out_writer TN (hbuf eo') eo1 eo' h1 h2 h3
    refine ⟨⟨w, w3, of_not_init w1, w2⟩, fun w' m h1 h2 h3 => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, P⟩ := wP w3 (of_not_init w1) w2
    obtain ⟨_, _, _, _, _, _, _, _, P'⟩ := wP h1 h2 (List.mem_of_getElem? h3)
    obtain rfl := P.eq P' w2
    obtain ⟨q, ys, q1, q2, q3, q4, q5⟩ := gst_value (by decide) w1 w3 l1 l3 h3
    refine ⟨_, q5, ?_⟩
    rw [l2] at q1
    obtain ⟨q7, q8⟩ := split_num q1 q2 hβ (KLaunch.allocLoc_inj q3 (hbuf eo'))
    rw [stored_reg hg i1 i3 l1 q4 q1, ← q7, q8]
    exact half_byte _ (Nat.mod_lt _ (by decide)) hβ
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.sum_numbers
