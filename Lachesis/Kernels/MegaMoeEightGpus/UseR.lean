import Kernels.MegaMoeEightGpus.UseT
import Kernels.MegaMoeEightGpus.UseM
import Kernels.MegaMoeEightGpus.PutA

/-! # Which bytes of global memory a kernel touches, reads too, if its threads were told right

A load or a poll lies between the offsets of `useL`, a store between those of `siteL`; 623 reads a list of rows, 5857 a word of a rank that has stored (`fetch_site`). A copy reads a peer's row of tokens, a tile of a map (`InMap`), or a half row of results. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The last part waits at 5857 for the word of one of the eight ranks (`OutAddr`: `World.fetch_at`, where the experts' numbers are read right). -/
def Fetches (W : World k C) : Prop := ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i = 5857 → ∃ r < 8, (W.st t i).val (env k t) (.disp 5204 64 0) = some (C.buffer k.r k.r + 128 + 8 * r)
/-- Its copies take a half row of one of the seven copies of a result (`OutAddr`: `World.tail_src`). -/
def Tails (W : World k C) : Prop := ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → ∀ {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)}, W.pc t i = 5892 ∨ W.pc t i = 6047 → line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false) →
    (∃ n, sz = .bytes n ∧ (W.st t i).val (env k t) n = some 7168) ∧ ∃ p ≤ 6, ∃ h < 2 * k.rows, (W.st t i).val (env k t) src = some (C.buffer k.r k.r + 1965103872 + 247726080 * p + 7168 * h)

/-- Line `p` has byte `o` of rank `q`'s buffer between its offsets, in a table that says 1 for the rank's own. -/
def At_ (k : Job) (L : List (Nat × Nat × Nat × Nat)) (p q o : Nat) : Prop := ∃ x ∈ L, x.1 = p ∧ (x.2.1 = 1 → q = k.r) ∧ x.2.2.1 ≤ o ∧ o < x.2.2.2
/-- One by hand. -/
def handU : List (Nat × Nat × Nat × Nat) := [(623, 1, 21140224, 47682304)]
/-- **Every line that touches a buffer at an operand**, with its offsets. -/
def allL : List (Nat × Nat × Nat × Nat) := siteL ++ useL ++ handU

theorem wide16 : (handL.all fun p => outLs.any (Nat.beq p) || (gtaps (line p).2).all fun x => !Nat.beq x.2 16) = true := by decide +kernel
theorem use_room : ((useL ++ handU).all fun x => Nat.ble x.2.2.2 At.size) = true := by decide +kernel
/-- Line 623's address: of expert `a106400`, of the rank and the row that were found. -/
theorem slot623 : line 623 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 471 (.disp 470 64 0) [(.setp .eq 32 false, 472, [.reg 471, .imm 0])] 472 true) ∧
    ((rd (bankAt 623) (.disp 470 64 0)).any fun t => sameT t (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) rankT) (.lit 17280) rowT) (.lit 4))) (.lit 21140224)) 64 0)) = true ∧
    ((rngAt (knownAt facts (ranges ++ owed) 623) 623 [] (.var 106400)).any (·.le ⟨0, 0, 47, 1, 0⟩)) = true := by decide +kernel
theorem slot_num {B e q s : Nat} (hB : B + 3699186432 ≤ 2 ^ 64) (he : e ≤ 47) (hq : q ≤ 7) (hs : s ≤ 17279) :
    (((B + (((e * 2 ^ 3 % 2 ^ 32 + q) % 2 ^ 32 * 17280 + s) % 2 ^ 32 % 2 ^ 32) * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64 = B + (21140224 + 4 * (17280 * (8 * e + q) + s)) := by
  have h1 : 17280 * (8 * e + q) + s < 6635520 := by omega
  omega

/-- The polls and loads by hand and by the table. -/
theorem reads_tap : ((List.range len).all fun p => !tapG (line p).2 || gwr (line p).2 || reader (line p).2 && Nat.blt p 6503) = true := by decide +kernel
theorem fetch_tap : gtaps (line 5857).2 = [(.disp 5204 64 0, 8)] := by decide +kernel

theorem hand_size : 47682304 ≤ At.size := by decide
theorem slot_place {e q s : Nat} (he : e ≤ 47) (hq : q ≤ 7) (hs : s ≤ 17279) : 21140224 ≤ 21140224 + 4 * (17280 * (8 * e + q) + s) ∧ 21140224 + 4 * (17280 * (8 * e + q) + s) + 4 ≤ 47682304 := by omega
/-- The address of 623, evaluated. -/
theorem slot_term {ρ : Valuation} {B : Nat} (hb : ρ 1036 = B) (hB : B + 3699186432 ≤ 2 ^ 64) (he : ρ 106400 ≤ 47) (hq : rankT.eval ρ ≤ 7) (hs : rowT.eval ρ ≤ 17279) :
    (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) rankT) (.lit 17280) rowT) (.lit 4))) (.lit 21140224)) 64 0).eval ρ = B + (21140224 + 4 * (17280 * (8 * ρ 106400 + rankT.eval ρ) + rowT.eval ρ)) := by
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl]
  simp only [Term.eval, ofInt_add]
  generalize rankT.eval ρ = q at *
  generalize rowT.eval ρ = s at *
  generalize ρ 106400 = e at *
  rw [hb]
  simp only [op_add, op_mad, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide)]
  exact slot_num hB he hq hs
theorem small_in {t : Thread k} {v n : Nat} (h : InIv (starts k C t) v ⟨0, 0, n, 1, 0⟩) : v ≤ n := by
  obtain ⟨s, z, a1, a2, -, a4, -⟩ := h
  have a1 : s = 0 := a1
  have a4 : z ≤ n := a4
  rw [show wrap (Iv.mk 0 0 n 1 0).b = 0 from (wrap_off (b := 0) (by decide) (by decide) : wrap 0 = 0), Nat.modEq_zero_iff] at a2; omega

namespace World
theorem slot_site {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) (h1 : W.pc t i = 623) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C 1 21140224 47682304 v y.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨l1, l2, l3⟩ := slot623
  rw [h1, l1] at hy
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨tm, h2, h3⟩ := (Option.any_eq_true _ _).1 l2
  have h4 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 623 from h1]; exact h2)
  rw [show (W.st t i).val (env k t) (.disp 470 64 0) = some v from hv, sameT_eq h3] at h4
  have he : W.ρ t i 106400 ≤ 47 := by
    obtain ⟨r, h5, h6⟩ := (Option.any_eq_true _ _).1 l3
    have K := known_at hi hp T.owed ⟨by omega, by omega⟩
    rw [h1] at K
    exact small_in (le_ok (K.at_ (starts_ok W t) (by simp) h5) h6)
  have h7 := T.rank (.inl h1)
  have h8 := T.row h1
  have hb : W.ρ t i 1036 = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by unfold tlen; omega)
  rw [slot_term hb (buf_room W W.set.gpu).2.1 he h7 h8] at h4
  obtain ⟨h9, h10⟩ := slot_place he h7 h8
  exact ⟨k.r, W.set.gpu, fun _ => rfl, _, Option.some.inj h4, h9, h10⟩
theorem fetch_site (K : Fetches W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i = 5857) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C 1 128 192 v y.2 := by
  rw [h1, fetch_tap] at hy
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨r, hr, h2⟩ := K hi hp h1
  rw [hv] at h2
  exact ⟨k.r, W.set.gpu, fun _ => rfl, 128 + 8 * r, by rw [Option.some.inj h2, Nat.add_assoc], by omega, by change 128 + 8 * r + 8 ≤ 192; omega⟩
/-- **Where an operand in global memory lies**: in a buffer as the table says, or in the output. -/
theorem tap_where {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) (hg : tapG (line (W.pc t i)).2 = true) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) :
    (∃ x ∈ allL, x.1 = W.pc t i ∧ x.2.2.2 ≤ At.size ∧ Site_ k C x.2.1 x.2.2.1 x.2.2.2 v y.2) ∨ W.pc t i ∈ outLs ∧ y.2 = 16 ∧ ∃ m < 896 * k.rows, v = Arr.output.addr k.g + 16 * m := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr := List.all_eq_true.1 reads_tap _ (List.mem_range.2 N.lt)
  rw [show (W.st t i).pc = W.pc t i from rfl, hg] at hr
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hr
  have sz : ∀ x ∈ siteL, x.2.2.2 ≤ At.size := fun x hx => by have := List.all_eq_true.1 sites_room x hx; rwa [ble_dec, decide_eq_true_eq] at this
  have uz : ∀ x ∈ useL ++ handU, x.2.2.2 ≤ At.size := fun x hx => by have := List.all_eq_true.1 use_room x hx; rwa [ble_dec, decide_eq_true_eq] at this
  rcases hr with hw | ⟨hr, hlt⟩
  · rcases site_any hi hp hw hy hv with ⟨x, hx, h1, h2⟩ | ⟨h16, m, hm, h2⟩
    · exact .inl ⟨x, List.mem_append_left _ (List.mem_append_left _ hx), h1, sz x hx, h2⟩
    · by_cases ho : W.pc t i ∈ outLs
      · exact .inr ⟨ho, h16, m, hm, h2⟩
      left
      have h3 := List.all_eq_true.1 writers_all _ (List.mem_range.2 N.lt)
      rw [show (W.st t i).pc = W.pc t i from rfl, hw] at h3
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · obtain ⟨x, hx, h4⟩ := List.any_eq_true.1 h3
        have h4 := Nat.eq_of_beq_eq_true h4
        have hx' : x ∈ siteL := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
        exact ⟨x, List.mem_append_left _ (List.mem_append_left _ hx'), h4, sz x hx', put_at hi hp hx h4.symm hy hv⟩
      · exfalso
        obtain ⟨p, h5, h6⟩ := List.any_eq_true.1 h3
        obtain rfl := Nat.eq_of_beq_eq_true h6
        have h7 := List.all_eq_true.1 wide16 _ h5
        rw [Bool.or_eq_true] at h7
        rcases h7 with h7 | h7
        · obtain ⟨p', h8, h9⟩ := List.any_eq_true.1 h7
          rw [Nat.eq_of_beq_eq_true h9] at ho; exact ho h8
        · have := List.all_eq_true.1 h7 y hy
          rw [h16] at this; cases this
  · left
    have h1 := List.all_eq_true.1 use_all _ (List.mem_range.2 N.lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, hr] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact ⟨_, List.mem_append_right _ (.head _), h1.symm, hand_size, slot_site hi hp T h1 hy hv⟩
    · obtain ⟨x, hx, h2⟩ := List.any_eq_true.1 h1
      have h2 := Nat.eq_of_beq_eq_true h2
      have ok := List.all_eq_true.1 use_ok x hx
      unfold useOk at ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, beq_dec, decide_eq_true_eq, List.all_eq_true] at ok
      obtain ⟨⟨h118, hb⟩, h3⟩ := ok
      obtain ⟨h4, h5⟩ := h3 y (by rw [h2]; exact hy)
      obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
      obtain ⟨r, h8, h9⟩ := (Option.any_eq_true _ _).1 h7
      have e1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.1 from h2.symm]; exact h6)
      rw [hv] at e1
      have K := known_at hi hp T.owed ⟨by omega, hlt⟩
      rw [← h2] at K
      rw [Option.some.inj e1]
      exact ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), h2, uz x (List.mem_append_left _ hx), site_of h4 hb W.set (le_ok (K.at_ (starts_ok W t) (by simp) h8) h9)⟩
end World
end Lachesis.MegaMoeEightGpus
