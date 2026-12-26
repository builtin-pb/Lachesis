import Kernels.MegaMoeEightGpus.OwnTold
import Kernels.MegaMoeEightGpus.EpiK
import Kernels.MegaMoeEightGpus.UseE

/-! # The scales between the two products keep out of the ring of rows -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The address of such a store, in numbers. -/
theorem adrM_from {ρ : Valuation} {B c z m : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hB : ρ 1036 = B) (hz : ρ 144800 = z) (hz' : z ≤ 1870732032) (hc : ρ 144801 * ρ 27676 = m) (hm : m ≤ 983040 * 27) (hs : ρ 27676 ≤ 27) (hu : ρ (ans c 0) ≤ 164607) :
    ∃ y, (adrM c).eval ρ = B + y ∧ z ≤ y ∧ y ≤ z + 4 * (m + ρ (ans c 0)) + 2 := by
  have hr := rankM_le ρ
  have h1 := half_slice (ρ 27676) hs _ hr
  rw [adrM, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_mov, op_add, op_or, h1, op_cvt, op_shl _ _ _ (show 2 ≤ 64 by decide) (show 2 < 2 ^ 32 by decide), op_shl _ _ _ (show 1 ≤ 64 by decide) (show 1 < 2 ^ 32 by decide), op_mul, hB, hz]
  generalize rankM.eval ρ = r at *
  generalize ρ (ans c 0) = u' at *
  rw [show ρ 27676 % 2 ^ 32 % 2 ^ 64 = ρ 27676 by omega, hc]
  have h4 : ((m % 2 ^ 64 + u' % 2 ^ 32 % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 = 4 * (m + u') := by omega
  have h5 : r * 2 ^ 1 % 2 ^ 64 = 2 * r := by omega
  rw [h4, h5]
  have h6 : 4 * (m + u') ||| 2 * r ≤ 4 * (m + u') + 2 * r := Nat.or_le_add
  generalize 4 * (m + u') ||| 2 * r = o at *
  exact ⟨z + o, by omega, by omega, by omega⟩

/-- Three stores of the scales between the products, of the shared expert's or of the experts'. -/
theorem inner_far (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ [4055, 4589, 5141]) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) (hj : j < y.2) (ho : v + j = C.buffer k.r k.r + o) : 378477312 ≤ o ∧ o < 391748352 ∨ 1870732032 ≤ o := by
  obtain ⟨u, hm⟩ : ∃ u, (W.pc t i, u) ∈ midL := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with h | h | h <;> rw [h] <;> [exact ⟨4047, by decide⟩; exact ⟨4581, by decide⟩; exact ⟨5133, by decide⟩]
  have ok := List.all_eq_true.1 scalesM_ok _ hm
  unfold midOk at ok
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a1, -⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := ok
  obtain ⟨a7, a8⟩ := a1 y hy
  obtain ⟨tm, b1, b2⟩ := (Option.any_eq_true _ _).1 a8
  obtain rfl := sameT_eq b2
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv' := rd_ok N.win N.lt32 N.on.2 b1
  rw [hv] at hv'
  have hv' := Option.some.inj hv'
  split at a2
  swap
  · cases a2
  rename_i tl lo htm
  simp only [Bool.and_eq_true] at a2
  obtain ⟨⟨c1, c2⟩, c3⟩ := a2
  obtain rfl := sameT_eq c1
  obtain ⟨g1, g2⟩ := last_unit i hi.le hp
  have hu := (W.way t).gave_raw (q := u) hi.le rfl (by change W.pc t i < len; unfold len; omega) a3 a4 htm (by
    simp only [Term.avoids, c3, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, tileM]
    unfold ans
    simp only [midL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    omega)
  obtain ⟨r, d1, d2⟩ := (Option.any_eq_true _ _).1 c2
  have hlo := (inIv_zero (starts_ok W t) (le_ok ((known (T := []) hi hp (by omega) (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small (by simp)).at_ (starts_ok W t) (by simp) d1) d2) rfl).2.1
  have ht := tileM_low (ρ := W.ρ t i) (g2 (by omega))
  simp only [Term.eval, op_add, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)] at hu
  change lo.eval (W.ρ t i) ≤ 1023 at hlo
  have hu : W.ρ t i (ans u 0) = _ := hu
  have hb : W.ρ t i 1036 = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  have h64 : C.buffer k.r k.r + 3699186432 ≤ 2 ^ 64 := (buf_room W W.set.gpu).2.1
  have hw : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (by omega), W.wp_lt t⟩
  have hpath : within Epi.path1 (W.pc t i) = true := by revert hpc; generalize W.pc t i = p; revert p; decide
  rcases Epi.base_kind hi.le hp ⟨a5, a6⟩ with ⟨e1, e2, e3, -⟩ | ⟨-, e2, e3, -⟩
  · left
    obtain ⟨n, -, -, f1, f2, -⟩ := Epi.first_task TN hi hp hw hpath
    have f1 : W.ρ t i 27604 = 3 ∧ W.ρ t i 27612 < 11 := by
      rcases f1 with f1 | f1
      · rw [f1] at e1; exact absurd e1 (by decide)
      · exact f1
    have ht : tileM.eval (W.ρ t i) = W.ρ t i 27612 := by
      simp only [tileM, Term.eval, op_sel, op_lt, f1.1]; rfl
    obtain ⟨o', g3, g4, g5⟩ := adrM_from (c := u) (ρ := W.ρ t i) h64 hb e2 (by decide) (by rw [e3]) (by omega) g1 (by rw [hu]; omega)
    rw [hu, ht] at g5
    rw [hv', g3] at ho; rw [a7] at hj; omega
  · right
    have hm := Nat.mul_le_mul (le_of_eq e3) g1
    obtain ⟨o', g3, g4, g5⟩ := adrM_from (c := u) (ρ := W.ρ t i) h64 hb e2 le_rfl rfl hm g1 (by rw [hu]; omega)
    rw [hv', g3] at ho; omega

/-- **A line's operand in a rank's buffer lies between the offsets that the table has for the line.** -/
theorem at_site (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j q o : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) (hj : j < y.2) (ha : Addr k (v + j) q o) (hq : q < 8) : At_ k allL (W.pc t i) q o := by
  have hg : tapG (line (W.pc t i)).2 = true := by
    have := List.all_eq_true.1 taps_tap _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem hi)).lt)
    rw [Bool.or_eq_true] at this
    exact this.resolve_left fun h => by rw [List.isEmpty_iff] at h; rw [show line (W.pc t i) = line (W.st t i).pc from rfl, h] at hy; cases hy
  rcases tap_where hi hp (TN t i hi hp) hg hy hv with ⟨x, hx, h1, h2, q', hq', h3, z, rfl, h4, h5⟩ | ⟨h1, h2, n, hn, rfl⟩
  · obtain ⟨rfl, rfl⟩ := ha.same W.set hq' (Nat.add_assoc ..) (by omega)
    exact ⟨x, hx, h1, h3, by omega, by omega⟩
  · obtain ⟨B, hB, h3, h4, -⟩ := out_alloc W
    have h5 := (ha.alloc W.set hB (by omega) (by omega)).1
    rw [W.set.host.memories 8 (by decide), ite_eq_right (by decide)] at h5
    unfold MegaMoeEightGpus.own at h5; omega
/-- The lines that store the output have no place in a buffer; a row's word lies in the lists. -/
theorem far_sites : allL.all (fun x => !([6376, 6383, 6390, 6398, 6406, 6414, 6422, 6430, 6438, 6446, 6454, 6462, 6470, 6478].any (Nat.beq x.1)) && (!Nat.beq x.1 623 || Nat.ble 21140224 x.2.2.1 && Nat.ble x.2.2.2 47682304)) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
