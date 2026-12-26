import Kernels.MegaMoe.TailP
import Kernels.MegaMoe.Fill
import Kernels.MegaMoe.OutM

/-! # The ballot of the last loop: whether the warp's row has an expert -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem fold_even : ∀ (l : List (Fin 32)) (a : Nat), (∀ q ∈ l, q ≠ 0) → l.foldl (fun a k => a + 2 ^ k.val) a % 2 = a % 2
  | [], _, _ => rfl
  | q :: l, a, h => by
    have hq : q.val ≠ 0 := fun h0 => h q (List.mem_cons_self ..) (Fin.ext h0)
    rw [List.foldl_cons, fold_even l _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq
    rw [hm, Nat.pow_succ]; omega
/-- A ballot's lowest bit is lane 0's. -/
theorem ballot_low (ins : Offers) : voteOf .ballot ins % 2 = if (ins 0).any (·.arg != 0) then 1 else 0 := by
  have h0 : List.finRange 32 = 0 :: (List.finRange 31).map Fin.succ := List.finRange_succ
  have h1 : ∀ q ∈ ((List.finRange 31).map Fin.succ).filter fun k => (ins k).any (·.arg != 0), q ≠ 0 := fun q hq => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hq).1; exact Fin.succ_ne_zero x
  unfold voteOf
  simp only [h0, List.filter_cons]
  split
  · rw [List.foldl_cons, fold_even _ _ h1]; rfl
  · rw [fold_even _ _ h1]
theorem says_row : (∀ e < 16, AluOp.apply (.setp .gt 32 true) [e, 4294967295] ≠ 0) ∧ AluOp.apply (.setp .gt 32 true) [(2 ^ 64 - 1) % 2 ^ 32, 4294967295] = 0 := by decide +kernel
theorem vote_dom : domOk 5463 [(5464, 5514)] = true ∧ domOk 5454 [(5455, 5872)] = true ∧ together 5454 = true ∧ headOf 5463 = 5460 := by decide +kernel

theorem says_all {x : Nat} (hx : x < 16 ∨ x = 2 ^ 64 - 1) : (if (AluOp.apply (.setp .gt 32 true) [x % 2 ^ 32, 4294967295] != 0) = true then 1 else 0) = if x < 16 then 1 else 0 := by
  rcases hx with hx | rfl
  · rw [ite_eq_left hx, Nat.mod_eq_of_lt (by omega), ite_eq_left (by simpa using says_row.1 _ hx)]
  · rw [says_row.2]; norm_num
namespace World
/-- **Which row a lane is at**, anywhere in a round. -/
theorem row_is {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 5454 < W.pc t i ∧ W.pc t i < 5872) : 8 ≤ wp t ∧ W.ρ t i 160416 + 1184 = 148 * (wp t - 8) + t.1 + 1184 * cnt (W.st t) 5454 i := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom vote_dom.2.1 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
  have no : ∀ m, j < m → m ≤ i → W.pc t m ≠ 5454 := fun m h4 h5 h6 => by have := h3 m h4 h5; rw [show (W.st t m).pc = 5454 from h6] at this; cases this
  have e1 : W.ρ t i 160416 = W.ρ t j 160416 := T.hold (H := 5454) (v := 160416) (fun q hq ho => by
      have := List.all_eq_true.1 own5454 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi.le no
  have h7 : cnt (W.st t) 5454 (j + 1) = cnt (W.st t) 5454 j + 1 := by simp only [cnt, show (W.st t j).pc = 5454 from h2, ite_true]
  have h8 : cnt (W.st t) 5454 i = cnt (W.st t) 5454 (j + 1) := cnt_same (by omega) fun m h8 h9 => no m (by omega) h9.le
  obtain ⟨g1, g2⟩ := out_row (by omega) (hp.mono h1.le) h2
  exact ⟨g1, by omega⟩

/-- **The word that lane 0 loads** is its row's expert, cut to 32 bits. -/
theorem expert_low {u : Thread k} {m : Nat} (hml : m < (W.runs u).length) (hpm : W.Past u (m + 1)) (m3 : W.pc u m = 5459) : W.ρ u (m + 1) 43772 = C.expert (W.ρ u m 160416) % 2 ^ 32 := by
  obtain ⟨l1, l2, -⟩ := lines_last
  have hr0 := (out_room W).2.2.2
  have hrow := row_out (i := m) hml.le (hpm.mono (Nat.le_succ m)) (by rw [m3]; decide)
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hr1 := hrow.trans_le hr0
  have Nm := W.nx (List.getElem?_eq_getElem hml)
  have hva := rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .disp 4972 64 192106752) (by rw [show (W.st u m).pc = 5459 from m3]; exact l2)
  have hb := buf hml.le (hpm.mono (Nat.le_succ m)) (by rw [m3]; decide) (by rw [m3]; decide)
  have e : (Term.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.var 160416) (.lit 8))) 64 192106752).eval (W.ρ u m) = bufA k + 192106752 + 8 * W.ρ u m 160416 := by
    rw [show (192106752 : Int) = ((192106752 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_mov, op_wide32, hb]
    exact exp_num h64 hr1
  rw [e] at hva
  obtain ⟨ev, x, x1, x2⟩ := ld_head hml hpm (by rw [m3]; exact l1) hva (exp_room h16 hr1).1 (exp_room h16 hr1).2.1 (exp_room h16 hr1).2.2 (by decide)
  obtain ⟨f1, f2, f3⟩ := read_facts x1
  have x3 := expert_word (row := W.ρ u m 160416) W hrow (show 4 ≤ 8 by decide) f1 f2 f3
  rw [ans_is W hml (by decide) (by rw [m3]; decide), m3, l1]
  change ((W.st u (m + 1)).regs 4970).getD 0 = _
  rw [x2, Option.getD_some, show 8 * 4 = 32 by rfl]
  rwa [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num] at x3

/-- **The ballot is 1 where the row has an expert**, and nought where it has none. -/
theorem vote_is {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 5463) : W.ρ t (i + 1) 43804 = if C.expert (W.ρ t i 160416) < 16 then 1 else 0 := by
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨ins, g1, g2⟩ := vote_all hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact late_vote.1) (by rw [hpc]; exact late_vote.2)
  have e0 : W.ρ t (i + 1) 43804 = voteOf .ballot ins := by
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, late_vote.1]
    change ((W.st t (i + 1)).regs 4976).getD 0 = _
    rw [g1, Option.getD_some]
  have h1 := late_ballot (i + 1) hi hp
  have h2 := ballot_low ins
  rw [← e0, Nat.mod_eq_of_lt (by omega)] at h2
  rw [h2]
  obtain ⟨n, ⟨u, i', d1, d2, d3, d4, d5, d6, d7, d8⟩, d9⟩ := g2 0
  rw [d9]
  have d7 := d7.trans hpc
  -- the same row
  obtain ⟨-, M⟩ := at_meet (W := W) ⟨d1.symm, d2.symm⟩ hi d4 hpi d5 (by rw [hpc]; decide) (by rw [d7]; decide) d6.symm
  obtain ⟨-, r1⟩ := row_is hi hpi (by omega)
  obtain ⟨-, r2⟩ := row_is d4 d5 (by omega)
  have hrow : W.ρ u i' 160416 = W.ρ t i 160416 := by
    have := M.cnt 5454 vote_dom.2.2.1
    rw [← this, d1, d2] at r2; omega
  -- lane 0 has loaded the word
  obtain ⟨m, m1, m2, m3⟩ := block_from d4.le d7 (by decide) vote_dom.2.2.2 (by decide) (by decide) (by decide +kernel)
  obtain ⟨a1, -, a3, a4, -⟩ := late_edges
  rw [a1] at m3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m3
  have hml : m < (W.runs u).length := by omega
  have m5 : W.pc u (m + 1) = 5460 := m2 0 (by omega)
  have m3 : W.pc u m = 5459 := m3.resolve_left fun h => by
    have := (took_br hml h a3 a4).1 (by rw [m5]; decide)
    simp only [Term.eval, op_mov, op_ne, ln_num hml.le, d3] at this
    rw [ite_eq_right (by simp)] at this; exact this rfl
  have hpm := d5.mono (show m + 1 ≤ i' by omega)
  obtain ⟨-, -, l3, -⟩ := lines_last
  have hrw := row_out d4.le d5 (by rw [d7]; decide)
  have e2 : W.ρ u i' 160416 = W.ρ u m 160416 := by
    have h3 := (at_head W d4.le d7 (by decide) vote_dom.2.2.2 (by decide)).2 160416 (.inl (by decide))
    rw [show i' - (5463 - 5460) = m + 1 by omega] at h3
    rw [h3]; by_contra hc
    have := head_change W hml (by decide) own5454 hc
    rw [m5] at this; cases this
  have e3 : W.ρ u i' 160672 = W.ρ u (m + 1) 43772 := by
    have h3 := (at_head W d4.le d7 (by decide) vote_dom.2.2.2 (by decide)).2 160672 (.inl (by decide))
    rw [show i' - (5463 - 5460) = m + 1 by omega] at h3
    rw [h3, (W.way u).enters' hml m3 m5 rfl l3, ans_is W hml (by decide) (by rw [m3]; decide), m3]; rfl
  have e4 := expert_low hml hpm m3
  rw [← e2, hrow] at e4
  rw [d8]
  simp only [Term.eval, e3, e4]
  have hx := (W.set.host.experts (W.ρ t i 160416) (by omega)).1
  obtain ⟨x, hxx⟩ : ∃ x, C.expert (W.ρ t i 160416) = x := ⟨_, rfl⟩
  rw [hxx] at hx ⊢
  exact says_all hx
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.vote_is
