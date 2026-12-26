import Kernels.FA4Causal.KeepRec
import Kernels.FA4Causal.KeepFwd

/-! # What each line's record is, of a thread as the table has it -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s z : State} {r : Rec} {n pt : Nat}

/-! ## The lines that touch nothing -/

/-- What every step of the line's instruction shows, from the registers known or from more, holds of the line's record. -/
theorem clear_of (h : Setup k d q) (hcl : ∀ (s' : State) told pick r z, (∀ d n, s.regs d = some n → s'.regs d = some n) → Instr.step (env k d t) s' told pick (line s.pc).2 = some (r, z) → Clear t.1 r) (hn : Next (env k d t) s r z) : Clear t.1 r := by
  have valid {s' : State} {r : Rec} {z : State} (e : s'.pc = s.pc) (hs : ∀ d n, s.regs d = some n → s'.regs d = some n) (hv : Valid (env k d t) s' r z) : Clear t.1 r := by
    obtain ⟨g, i, hc, -⟩ := Warp.stepFacts hv
    obtain ⟨-, hl⟩ := line_at h hc
    unfold Valid at hv; rw [hc] at hv
    rcases post_of_step hv with ⟨-, told, pick, hs'⟩ | ⟨-, rfl, rfl⟩
    · exact hcl s' told pick _ _ hs (by rw [← e, hl]; exact hs')
    · exact .nil
  rcases hn with hv | hf
  · exact valid rfl (fun _ _ e => e) hv
  cases hf with
  | error => exact Clear.nil.fail
  | @unset _ _ r b full _ _ _ fill does _ => exact (valid (s' := { s with regs := full }) (z := b) rfl fill does).fail

theorem next_easy (h : Setup k d q) (hi : easy (line s.pc).2 = true) (hn : Next (env k d t) s r z) : Clear t.1 r :=
  clear_of h (fun _ _ _ _ _ _ hs => easy_clear h hi hs) hn
theorem next_clear (h : Setup k d q) (hK : Keep t n pt s) (hs : s.pc ∉ special) (hn : Next (env k d t) s r z) : Clear t.1 r := by
  obtain ⟨v, hv, hk⟩ := hK.rows
  exact clear_of h (fun s' _ _ _ _ hf hs' => clear_step (p := s.pc) h hv (fun e he hl => hf _ _ (hk e he hl)) hK.zone (lines_clear (next_goes h hn).1 hs) hs') hn

/-! ## The letters -/

/-- All of its accesses are to the scheduler's words. -/
def Words (c : Nat) (r : Rec) : Prop := (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, ∃ p, 2336 ≤ p ∧ p < 2368 ∧ l = sm c p) ∧ ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, ∃ p, 2336 ≤ p ∧ p < 2368 ∧ l = sm c p
theorem by_words {c o m : Nat} (h1 : 2336 ≤ o) (h2 : o + m ≤ 2368) : ∀ l ∈ by_ c o m, ∃ p, 2336 ≤ p ∧ p < 2368 ∧ l = sm c p := fun l hl => by
  obtain ⟨p, rfl, h3, h4⟩ := mem_by.1 hl; exact ⟨p, by omega, by omega, rfl⟩

theorem here (hK : Keep t n pt s) {p a lo hi nn plo phi : Nat} {lane : Bool} (e : s.pc = p) (hz : zone p = ⟨a, lo, hi, lane, nn⟩) (hp : (part_ p).2 = (plo, phi)) : lo ≤ wp t ∧ wp t < hi ∧ (lane = true → ln t = 0) ∧ plo ≤ pt ∧ pt ≤ phi := by
  have h1 := hK.zone
  have h2 := hK.part
  rw [e] at h1 h2
  rw [hz] at h1
  rw [hp] at h2
  simp only [Zone.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, Bool.not_eq_true', nbeq] at h1
  exact ⟨h1.1.1, h1.1.2, fun h => by rcases h1.2 with h3 | h3; exacts [(by rw [h] at h3; cases h3), h3], h2⟩
theorem fixed (h : Setup k d q) (hK : Keep t n pt s) {p y : Nat} {a : Src Reg} (e : s.pc = p) (hr : rowS Row.fixed p 0 0 a = some y) : s.val (env k d t) a = some y := by
  obtain ⟨v, -, hk⟩ := hK.rows
  subst e; exact rowS_known h hk (ok_fixed _ v) hr
theorem parity_at (hK : Keep t n pt s) {p a j : Nat} (e : s.pc = p) (hj : (a, j) ∈ parAt p) : s.val (env k d t) (.reg a) = some ((n + j) % 2) := by subst e; exact hK.pars _ hj

section
variable {p x y a : Nat}
theorem wait_ans (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (e : s.pc = p) (hl : line p = (none, .waitLoop .acquire .cta x (.disp 119 32 0) .parity (.reg a) [] x false (some (.imm 10000000))))
    (ha : rowS Row.fixed p 0 0 (.disp 119 32 0) = some (adr answered)) (hj : (a, 0) ∈ parAt p) (hq : if wp t = 14 then 1 ≤ pt ∧ pt ≤ 3 else pt = 0) : Letter t.1 (wp t) (ln t) n pt r n 4 ∧ Words t.1 r := by
  obtain ⟨v, u, rfl⟩ := wait_rec h (m := n + 1) (next_goes h hn).1 (by rw [e]; exact hl) (fixed h hK e ha) (parity_at hK e hj) rfl (by decide) (by omega) hn
  exact ⟨.wait hq, by simpa [waitRec] using by_words (c := t.1) (o := answered) (m := 8) (by decide) (by decide), by simp [waitRec]⟩
theorem wait_noted (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (e : s.pc = p) (hl : line p = (none, .waitLoop .acquire .cta x (.disp 129 32 0) .parity (.reg a) [] x false (some (.imm 10000000))))
    (ha : rowS Row.fixed p 0 0 (.disp 129 32 0) = some (adr noted)) (hj : (a, 1) ∈ parAt p) (hw : wp t = 14) (hq : pt = 0) : Letter t.1 (wp t) (ln t) n pt r n 1 ∧ Words t.1 r := by
  obtain ⟨v, u, rfl⟩ := wait_rec h (m := n) (next_goes h hn).1 (by rw [e]; exact hl) (fixed h hK e ha) (parity_at hK e hj) rfl (by decide) rfl hn
  subst hq
  exact ⟨.ready hw, by simpa [waitRec] using by_words (c := t.1) (o := noted) (m := 8) (by decide) (by decide), by simp [waitRec]⟩
theorem told_line (h : Setup k d q) (hK : Keep t n 4 s) (hn : Next (env k d t) s r z) (e : s.pc = p) (hl : line p = (none, .ld .weak (.sp .shared) 8 [x, y] (.disp 136 32 0)))
    (ha : rowS Row.fixed p 0 0 (.disp 136 32 0) = some (adr answerAt)) : Letter t.1 (wp t) (ln t) n 4 r n 4 ∧ Words t.1 r := by
  obtain ⟨v, u, rfl⟩ := told_rec h (next_goes h hn).1 (by rw [e]; exact hl) (fixed h hK e ha) hn
  refine ⟨.told, fun st hst b hb => ?_, by simp [toldRec]⟩
  obtain rfl := List.mem_singleton.1 hst
  simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at hb
  rcases hb with rfl | rfl
  · exact by_words (by decide) (by decide)
  · exact by_words (by decide) (by decide)
theorem fence_line (h : Setup k d q) (hn : Next (env k d t) s r z) (e : s.pc = p) (hl : line p = (none, .fence (.proxy (.sp .shared)))) : Letter t.1 (wp t) (ln t) n 4 r n 5 ∧ Words t.1 r := by
  obtain rfl := fence_rec h (next_goes h hn).1 (by rw [e]; exact hl) hn
  exact ⟨.fence, by simp, by simp⟩
theorem note_line (h : Setup k d q) (hK : Keep t n 5 s) (hn : Next (env k d t) s r z) (e : s.pc = p) {b c : Nat} (hl : line p = (none, .arrive (.strong (.relaxed, .release) .cta) .cluster x (.disp b 32 0) (.reg c) (.imm 0)))
    (ha : rowS Row.fixed p 0 0 (.disp b 32 0) = some (adr noted)) (hc : rowS Row.fixed p 0 0 (.reg c) = some 1) : Letter t.1 (wp t) (ln t) n 5 r (n + 1) 0 ∧ Words t.1 r := by
  obtain ⟨v, rfl⟩ := arrive_rec h (tx := 0) (next_goes h hn).1 (by rw [e]; exact hl) (.inr rfl) (fixed h hK e ha) (fixed h hK e hc) rfl (by decide) (by decide) hn
  exact ⟨.note, by simpa [arriveRec] using by_words (c := t.1) (o := noted) (m := 8) (by decide) (by decide), by simp [arriveRec]⟩
theorem pledge_line (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (e : s.pc = p) {b c : Nat} (hl : line p = (none, .arrive (.strong (.relaxed, .release) .cta) .cluster x (.disp b 32 0) (.imm 1) (.reg c)))
    (ha : rowS Row.fixed p 0 0 (.disp b 32 0) = some (adr answered)) (hc : rowS Row.fixed p 0 0 (.reg c) = some 16) (hw : wp t = 14) (h0 : ln t = 0) (hq : pt = 1) : Letter t.1 (wp t) (ln t) n pt r n 2 ∧ Words t.1 r := by
  obtain ⟨v, rfl⟩ := arrive_rec h (tx := 16) (next_goes h hn).1 (by rw [e]; exact hl) (.inr rfl) (fixed h hK e ha) rfl (fixed h hK e hc) (by decide) (by decide) hn
  subst hq
  exact ⟨.pledge hw h0, by simpa [arriveRec] using by_words (c := t.1) (o := answered) (m := 8) (by decide) (by decide), by simp [arriveRec]⟩
theorem ask_line (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (e : s.pc = p) (hl : line p = (none, .tryCancel (.disp 136 32 0) (.disp 119 32 0) true))
    (ha : rowS Row.fixed p 0 0 (.disp 136 32 0) = some (adr answerAt)) (hc : rowS Row.fixed p 0 0 (.disp 119 32 0) = some (adr answered)) (hw : wp t = 14) (hq : pt = 1 ∨ pt = 2) : Letter t.1 (wp t) (ln t) n pt r n 3 ∧ Words t.1 r := by
  obtain ⟨v, u, rfl⟩ := ask_rec h (next_goes h hn).1 (by rw [e]; exact hl) (fixed h hK e ha) (fixed h hK e hc) hn
  refine ⟨.ask hw hq, by simp [askRec], fun us hu b hb => ?_⟩
  obtain rfl := List.mem_singleton.1 hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact by_words (by decide) (by decide)
  · exact by_words (by decide) (by decide)
end

/-- The lines of the letters. -/
def lets : List Nat := [265, 266, 282, 314, 324, 325, 328, 331, 647, 651, 655, 657, 658, 674, 708, 711, 1329, 1330, 1346, 1369, 4377, 4378, 4394, 4417, 5782, 5783, 5799, 5833]
theorem next_eq {p : Nat} (hp : p ∉ lets) (n pt : Nat) : next_ p pt = pt ∧ noted_ p n = n := by
  constructor
  · unfold next_; split <;> first | rfl | exact (hp (by decide)).elim
  · unfold noted_; rw [ite_eq_right]; rw [any_nbeq]; exact fun h => hp ((by decide : ∀ p ∈ noteLines, p ∈ lets) p h)
theorem letter_line (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (hs : s.pc ∈ lets) : Letter t.1 (wp t) (ln t) n pt r (noted_ s.pc n) (next_ s.pc pt) ∧ Words t.1 r := by
  simp only [lets, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · rw [e]; have H := here hK e (show zone 265 = ⟨234, 13, 14, false, 0⟩ from rfl) (show (part_ 265).2 = (0, 0) from rfl); exact wait_ans h hK hn e rfl (by decide +kernel) (by decide +kernel) (by split <;> omega)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact told_line h hK hn e rfl (by decide +kernel)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact fence_line h hn e rfl
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 5 ≤ pt ∧ pt ≤ 5 := H; obtain rfl : pt = 5 := by omega
    exact note_line h hK hn e rfl (by decide +kernel) (by decide +kernel)
  · rw [e]; have H := here hK e (show zone 324 = ⟨324, 15, 16, false, 0⟩ from rfl) (show (part_ 324).2 = (0, 0) from rfl); exact wait_ans h hK hn e rfl (by decide +kernel) (by decide +kernel) (by split <;> omega)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact told_line h hK hn e rfl (by decide +kernel)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact fence_line h hn e rfl
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 5 ≤ pt ∧ pt ≤ 5 := H; obtain rfl : pt = 5 := by omega
    exact note_line h hK hn e rfl (by decide +kernel) (by decide +kernel)
  · rw [e]; have H := here hK e (show zone 647 = ⟨398, 14, 15, false, 0⟩ from rfl) (show (part_ 647).2 = (0, 0) from rfl); exact wait_noted h hK hn e rfl (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · rw [e]; have H := here hK e (show zone 651 = ⟨649, 14, 15, true, 0⟩ from rfl) (show (part_ 651).2 = (1, 1) from rfl); exact pledge_line h hK hn e rfl (by decide +kernel) (by decide +kernel) (by omega) (H.2.2.1 rfl) (by omega)
  · rw [e]; have H := here hK e (show zone 655 = ⟨652, 14, 15, false, 0⟩ from rfl) (show (part_ 655).2 = (1, 2) from rfl); exact ask_line h hK hn e rfl (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · rw [e]; have H := here hK e (show zone 657 = ⟨652, 14, 15, false, 0⟩ from rfl) (show (part_ 657).2 = (1, 3) from rfl); exact wait_ans h hK hn e rfl (by decide +kernel) (by decide +kernel) (by split <;> omega)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact told_line h hK hn e rfl (by decide +kernel)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact fence_line h hn e rfl
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 5 ≤ pt ∧ pt ≤ 5 := H; obtain rfl : pt = 5 := by omega
    exact note_line h hK hn e rfl (by decide +kernel) (by decide +kernel)
  · rw [e]; have H := here hK e (show zone 711 = ⟨652, 14, 15, false, 0⟩ from rfl) (show (part_ 711).2 = (0, 0) from rfl); exact wait_noted h hK hn e rfl (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · rw [e]; have H := here hK e (show zone 1329 = ⟨816, 12, 13, false, 0⟩ from rfl) (show (part_ 1329).2 = (0, 0) from rfl); exact wait_ans h hK hn e rfl (by decide +kernel) (by decide +kernel) (by split <;> omega)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact told_line h hK hn e rfl (by decide +kernel)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact fence_line h hn e rfl
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 5 ≤ pt ∧ pt ≤ 5 := H; obtain rfl : pt = 5 := by omega
    exact note_line h hK hn e rfl (by decide +kernel) (by decide +kernel)
  · rw [e]; have H := here hK e (show zone 4377 = ⟨1432, 0, 8, false, 0⟩ from rfl) (show (part_ 4377).2 = (0, 0) from rfl); exact wait_ans h hK hn e rfl (by decide +kernel) (by decide +kernel) (by split <;> omega)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact told_line h hK hn e rfl (by decide +kernel)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact fence_line h hn e rfl
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 5 ≤ pt ∧ pt ≤ 5 := H; obtain rfl : pt = 5 := by omega
    exact note_line h hK hn e rfl (by decide +kernel) (by decide +kernel)
  · rw [e]; have H := here hK e (show zone 5782 = ⟨4547, 8, 12, false, 0⟩ from rfl) (show (part_ 5782).2 = (0, 0) from rfl); exact wait_ans h hK hn e rfl (by decide +kernel) (by decide +kernel) (by split <;> omega)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact told_line h hK hn e rfl (by decide +kernel)
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 4 ≤ pt ∧ pt ≤ 4 := H; obtain rfl : pt = 4 := by omega
    exact fence_line h hn e rfl
  · rw [e]; have H := hK.part; rw [e] at H; obtain ⟨H1, H2⟩ : 5 ≤ pt ∧ pt ≤ 5 := H; obtain rfl : pt = 5 := by omega
    exact note_line h hK hn e rfl (by decide +kernel) (by decide +kernel)

/-! ## All lines -/

/-- **What a line's record is.** -/
theorem what (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) :
    (Clear t.1 r ∧ s.pc ∉ lets ∧ (s.pc = 154 ∨ s.pc = 174 → z.pc = 5840)) ∨ (s.pc ∈ lets ∧ Letter t.1 (wp t) (ln t) n pt r (noted_ s.pc n) (next_ s.pc pt) ∧ Words t.1 r) ∨
      ((s.pc = 163 ∨ s.pc = 171) ∧ ∃ n : MbCount, (n.1 = 1 ∧ r = ⟨[[.acc ⟨mb t.1 answered, .fresh n⟩]], []⟩) ∨ (n.1 = 512 ∧ r = ⟨[[.acc ⟨mb t.1 noted, .fresh n⟩]], []⟩)) ∨
      (s.pc = 746 ∧ Allocs t.1 r) ∨ ((s.pc = 154 ∨ s.pc = 174) ∧ Cross t.1 0 0 512 true r) ∨
      (s.pc ∈ [747, 1375, 1384, 4426, 4435, 5837] ∧ wp t < 13 ∧ ∃ w, Cross t.1 2 416 416 w r ∧ (w = false → (s.pc = 4426 ∧ wp t < 8) ∨ s.pc = 5837)) := by
  have hp := (next_goes h hn).1
  by_cases hl : s.pc ∈ lets
  · exact .inr (.inl ⟨hl, letter_line h hK hn hl⟩)
  by_cases hs : s.pc ∈ special
  swap
  · exact .inl ⟨next_clear h hK hs hn, hl, fun e => (hs (by rcases e with e | e <;> rw [e] <;> decide)).elim⟩
  have hs : s.pc = 154 ∨ s.pc = 174 ∨ s.pc = 163 ∨ s.pc = 171 ∨ s.pc = 746 ∨ s.pc = 747 ∨ s.pc = 1375 ∨ s.pc = 1384 ∨ s.pc = 4426 ∨ s.pc = 4435 ∨ s.pc = 5837 := by
    simp only [special, lets, List.mem_cons, List.not_mem_nil, or_false] at hs hl; omega
  have two {p a lo hi nn plo phi : Nat} {lane : Bool} {f : BarForm Reg} {w : Bool} (e : s.pc = p) (hc : line p = (none, .bar (.imm 2) (.imm 416) f)) (hz : zone p = ⟨a, lo, hi, lane, nn⟩) (hh : hi ≤ 13) (hP : (part_ p).2 = (plo, phi))
      (hf : (f = .sync ∧ w = true) ∨ (f = .arrive ∧ w = false ∧ 416 ≠ 0)) (h2 : p ≠ 154 ∧ p ≠ 174) (hm : p ∈ [747, 1375, 1384, 4426, 4435, 5837]) (h3 : w = false → (p = 4426 ∧ hi = 8) ∨ p = 5837) : (Clear t.1 r ∧ s.pc ∉ lets ∧ (s.pc = 154 ∨ s.pc = 174 → z.pc = 5840)) ∨
      (s.pc ∈ [747, 1375, 1384, 4426, 4435, 5837] ∧ wp t < 13 ∧ ∃ w, Cross t.1 2 416 416 w r ∧ (w = false → (s.pc = 4426 ∧ wp t < 8) ∨ s.pc = 5837)) := by
    have H := here hK e hz hP
    rcases bar_rec (i := 2) h hp (by rw [e]; exact hc) (.inr rfl) hf hn with h1 | h1
    · refine .inr ⟨by rw [e]; exact hm, by omega, w, h1, fun h4 => ?_⟩
      rcases h3 h4 with ⟨rfl, rfl⟩ | rfl
      · exact .inl ⟨e, H.2.1⟩
      · exact .inr e
    · exact .inl ⟨h1.1, hl, by omega⟩
  have zero {p : Nat} (e : s.pc = p) (hc : line p = (none, .bar (.imm 0) (.imm 0) .sync)) (hm : p = 154 ∨ p = 174) : (Clear t.1 r ∧ s.pc ∉ lets ∧ (s.pc = 154 ∨ s.pc = 174 → z.pc = 5840)) ∨ ((s.pc = 154 ∨ s.pc = 174) ∧ Cross t.1 0 0 512 true r) := by
    rcases bar_rec (i := 0) (w := true) h hp (by rw [e]; exact hc) (.inl rfl) (.inl ⟨rfl, rfl⟩) hn with h1 | h1
    · exact .inr ⟨by rw [e]; exact hm, h1⟩
    · exact .inl ⟨h1.1, hl, fun _ => h1.2 rfl⟩
  have fin2 {A B C D E F : Prop} (h : A ∨ F) : A ∨ B ∨ C ∨ D ∨ E ∨ F := by tauto
  have fin0 {A B C D E F : Prop} (h : A ∨ E) : A ∨ B ∨ C ∨ D ∨ E ∨ F := by tauto
  rcases hs with e | e | e | e | e | e | e | e | e | e | e
  · exact fin0 (zero e rfl (.inl rfl))
  · exact fin0 (zero e rfl (.inr rfl))
  · obtain ⟨m, h1, h2⟩ := init_rec h (o := answered) (cnt := 1) (a := .disp 119 32 0) (c := .reg 127) hp (by rw [e]; rfl) (fixed h hK e (by decide +kernel)) (fixed h hK e (by decide +kernel)) (by decide) (by decide) hn
    exact .inr (.inr (.inl ⟨.inl e, m, .inl ⟨h1, h2⟩⟩))
  · obtain ⟨m, h1, h2⟩ := init_rec h (o := noted) (cnt := 512) (a := .disp 129 32 0) (c := .reg 133) hp (by rw [e]; rfl) (fixed h hK e (by decide +kernel)) (fixed h hK e (by decide +kernel)) (by decide) (by decide) hn
    exact .inr (.inr (.inl ⟨.inr e, m, .inr ⟨h1, h2⟩⟩))
  · rcases alloc_rec h (a := .disp 30 32 280) (a' := .reg 626) hp (by rw [e]; rfl) (fixed h hK e (by decide +kernel)) (fixed h hK e (by decide +kernel)) hn with h1 | h1
    · exact .inr (.inr (.inr (.inl ⟨e, h1⟩)))
    · exact .inl ⟨h1, hl, by omega⟩
  · exact fin2 (two e rfl (show zone 747 = ⟨742, 12, 13, false, 1⟩ from rfl) (by decide) (show (part_ 747).2 = (0, 5) from rfl) (.inl ⟨rfl, rfl⟩) (by decide) (by decide) nofun)
  · exact fin2 (two e rfl (show zone 1375 = ⟨816, 12, 13, false, 0⟩ from rfl) (by decide) (show (part_ 1375).2 = (0, 5) from rfl) (.inl ⟨rfl, rfl⟩) (by decide) (by decide) nofun)
  · exact fin2 (two e rfl (show zone 1384 = ⟨1380, 0, 8, false, 1⟩ from rfl) (by decide) (show (part_ 1384).2 = (0, 5) from rfl) (.inl ⟨rfl, rfl⟩) (by decide) (by decide) nofun)
  · exact fin2 (two e rfl (show zone 4426 = ⟨1432, 0, 8, false, 0⟩ from rfl) (by decide) (show (part_ 4426).2 = (0, 5) from rfl) (.inr ⟨rfl, rfl, by decide⟩) (by decide) (by decide) fun _ => .inl ⟨rfl, rfl⟩)
  · exact fin2 (two e rfl (show zone 4435 = ⟨4430, 8, 12, false, 1⟩ from rfl) (by decide) (show (part_ 4435).2 = (0, 5) from rfl) (.inl ⟨rfl, rfl⟩) (by decide) (by decide) nofun)
  · exact fin2 (two e rfl (show zone 5837 = ⟨4547, 8, 12, false, 0⟩ from rfl) (by decide) (show (part_ 5837).2 = (0, 5) from rfl) (.inr ⟨rfl, rfl, by decide⟩) (by decide) (by decide) fun _ => .inr rfl)
end Lachesis.FA4Causal
