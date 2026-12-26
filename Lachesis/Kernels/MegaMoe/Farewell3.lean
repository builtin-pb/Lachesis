import Kernels.MegaMoe.Parts

/-! # Who writes the buffer's first 28 bytes

No line that clears comes so low, whatever a thread was told: the words of the blocks' two meetings, the launches' count and its two signals each have one line. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def clearOk (p : Nat) : Bool := !zeroSt p || handL.any (Nat.beq p) || deadW p || inTab p 28 371311872
theorem lows_ok : ((List.range len).all clearOk) = true := by decide +kernel
/-- The lines that write there, each with its bytes. -/
def headL : List (Nat × Nat × Nat) := [(1132, 0, 4), (1155, 20, 28), (1163, 16, 20), (5411, 4, 8)]
theorem puts_low : ∀ x ∈ putL, x.2.1 < 28 → x ∈ headL := by decide +kernel
theorem low_num {B w o v n : Nat} (h : v = ((B + w) % 2 ^ 64 + o) % 2 ^ 64) (hw : w < 2 ^ 40) (ho : 28 ≤ o) (ho' : o < 2 ^ 40) (hb : B ≤ v) (hv : v + n ≤ B + 22246144) (h64 : B + 371311872 ≤ 2 ^ 64) : B + 28 ≤ v := by omega
theorem row_forms : ∀ p ∈ rowLs, (p = 1124 ∧ rowT p = cntA) ∨ ∃ t', rowT p = rowA t' := by
  intro p hp
  simp only [rowLs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, rfl⟩
theorem wide4 (x : Nat) : x % 2 ^ 32 * (4 % 2 ^ 32) < 2 ^ 34 := by omega

namespace World
/-- The clearing loops' addresses lie past byte 28. -/
theorem low608 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i = 608) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) : bufA k + 28 ≤ v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, h64, h16⟩ := buf_room W
  have h := List.all_eq_true.1 (by decide +kernel : ((gtaps (line 608).2).all fun x => (rd (bankAt 608) x.1).any fun t => sameT (strip t) (.disp (.var 108960) 64 0)) = true) y (hc ▸ hy)
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨h3, h4⟩ := loop608 hi.le hp hc
  have e := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) y.1 = some tm from (congrArg (fun p => rd (bankAt p) y.1) hc).trans h1)
  rw [hv, ← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at e
  simp only [Term.eval, h4, Option.some.injEq] at e
  omega
theorem low_rows {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ rowLs) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) : bufA k + 28 ≤ v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb := buf hi.le hp ((by decide : ∀ p ∈ rowLs, 118 ≤ p) _ hc) N.lt
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨a, g1, g2⟩ := rows_in hi hp hc hy
  rw [hv] at g1; cases g1
  have h := List.all_eq_true.1 (List.all_eq_true.1 _root_.Lachesis.MegaMoe.rows_ok _ hc) y hy
  rw [Bool.and_eq_true] at h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  have e := rd_ok N.win N.lt32 N.on.2 h1
  rw [hv, ← strip_eval, sameT_eq h2] at e
  have e := Option.some.inj e
  rcases row_forms _ hc with ⟨h0, h⟩ | ⟨t', h⟩
  · obtain ⟨m, st⟩ := at_head W (q := 1121) hi.le h0 (by decide) (by decide +kernel) (by decide)
    have hA := head1121 (i := i - (1124 - 1121)) (by omega) (hp.mono (Nat.sub_le ..)) m
    rw [← st 3 (.inr (by decide)), ← st 284 (.inr (by decide))] at hA
    rw [h, cntA_eval hb h64 (exp_eval hA) (by omega)] at e
    omega
  · rw [h, rowA, show (21140224 : Int) = ((21140224 : Nat) : Int) from rfl, disp_eval] at e
    simp only [Term.eval, op_add, op_wide32, hb] at e
    exact low_num e ((wide4 _).trans (by decide)) (by decide) (by decide) g2.1 g2.2.1 h64
theorem low_clears {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ clears.map (·.1)) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) : bufA k + 28 ≤ v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb := buf hi.le hp ((by decide : ∀ p ∈ clears.map (·.1), 118 ≤ p) _ hc) N.lt
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨⟨p', v', c, o', two⟩, h3, h4⟩ := List.mem_map.1 hc
  have h3 : (W.pc t i, v', c, o', two) ∈ clears := h4 ▸ h3
  obtain ⟨a, g1, g2⟩ := clears_in hi hp h3 hy
  rw [hv] at g1; cases g1
  have h := List.all_eq_true.1 clears_ok _ h3
  simp only [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 y hy
  rw [Bool.and_eq_true] at h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  have ho : 28 ≤ o' ∧ o' < 2 ^ 40 := (by decide : ∀ q ∈ clears, 28 ≤ q.2.2.2.1 ∧ q.2.2.2.1 < 2 ^ 40) _ h3
  have e := rd_ok N.win N.lt32 N.on.2 h1
  rw [hv, ← strip_eval, sameT_eq h2, adrT, disp_eval] at e
  have e := Option.some.inj e
  have h9 := wide4 ((idxT v' c).eval (W.ρ t i))
  cases two with
  | true =>
    simp only [Bool.cond_true, Term.eval, op_add, op_wide32, hb] at e
    generalize (idxT v' c).eval (W.ρ t i) % 2 ^ 32 * (4 % 2 ^ 32) = w at *
    exact low_num (w := w + w) (by rw [e]; omega) (by omega) ho.1 ho.2 g2.1 g2.2.1 h64
  | false =>
    simp only [Bool.cond_false, Term.eval, op_add, op_wide32, hb] at e
    exact low_num e (h9.trans (by decide)) ho.1 ho.2 g2.1 g2.2.1 h64
theorem hand_low {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ handL) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) : bufA k + 28 ≤ v := by
  unfold handL at hc
  rcases List.mem_cons.1 hc with hc | hc
  · exact low608 hi hp hc hy hv
  · exact (List.mem_append.1 hc).elim (low_rows hi hp · hy hv) (low_clears hi hp · hy hv)
/-- What a thread's plain numbers are at its line. -/
theorem known_plain {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h118 : 118 ≤ W.pc t i) : Known (starts k t) (allAt facts (plainR ++ plainG) (W.pc t i)) (W.pc t i) (W.ρ t i) := by
  have hW := wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W i hi.le hp)
  exact known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h118)).1.small fun x hx => (List.mem_append.1 hx).elim (hW.2 ((W.way t).pc_lt hi) x) (hW.1 x)
theorem not_dead {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : deadW (W.pc t i) = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  unfold deadW at hc
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hc
  obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 hc.2
  rw [blt_dec, decide_eq_true_eq] at h4
  obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
  have hK := known_plain hi hp hc.1
  have := hK.cons (starts_ok W t) (pos := false) (by simp [hK.past c0 h5]) c h6
  have h7 := this.1.trans this.2
  omega
/-- The bytes that a line's table gives. -/
theorem table_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {lo hi' : Nat} (hc : inTab (W.pc t i) lo hi' = true) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (h : v + j = bufA k + o) : lo ≤ o ∧ o < hi' := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  unfold inTab at hc
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hc
  have h2 := List.all_eq_true.1 hc.2 y hy
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h2.2
  obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
  obtain ⟨z, z1, z2, z3, -⟩ := le_ok ((known_plain hi hp hc.1).at_ (starts_ok W t) (by simp) g3) g4
  have hv' := rd_ok N.win N.lt32 N.on.2 g1
  rw [hv, z1, starts_one] at hv'
  have := Option.some.inj hv'
  have z2 : lo ≤ z := z2
  have z3 : z ≤ hi' - y.2 := z3
  have := h2.1
  omega

/-- **Who may have written one of the buffer's first 28 bytes.** -/
theorem put_low {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : gwr (line (W.pc t i)).2 = true) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (h : v + j = bufA k + o) (ho : o < 28) :
    ∃ x ∈ headL, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2 := by
  rcases put_by hi hp hg hy hv hj h (by omega) with ⟨hz, -⟩ | ⟨x, h1, h2, h3, h4⟩ | ⟨-, h1, -⟩
  · exfalso
    have hok := List.all_eq_true.1 lows_ok _ (List.mem_range.2 ((W.way t).pc_lt hi))
    change clearOk (W.pc t i) = true at hok
    unfold clearOk at hok
    rw [hz, not_dead hi hp] at hok
    simp only [Bool.not_true, Bool.false_or, Bool.or_false, Bool.or_eq_true] at hok
    rcases hok with hc | hc
    · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
      rw [Nat.beq_eq] at h2
      have := hand_low hi hp (show W.pc t i ∈ handL by rw [show W.pc t i = p from h2]; exact h1) hy hv
      omega
    · have := (table_at hi hp hc hy hv hj h).1
      omega
  · exact ⟨x, puts_low x h1 (by omega), h2, h3, h4⟩
  · omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.put_low
