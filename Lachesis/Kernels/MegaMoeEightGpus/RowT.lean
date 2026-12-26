import Kernels.MegaMoeEightGpus.RowR
import Kernels.MegaMoeEightGpus.ArithRow

/-! # Which row a lane pulls: a rank's, and in its list, whatever the counts say

A lane below 8 holds how many rows that rank has left of the expert, and all lanes how many of each rank are behind them (the loop 595–6491). What a lane has left and what is behind never exceeds the count that it read (`World.left_low`); the row that a lane takes stands before the least that anybody has left (`World.row_least`), and its rank is a lane that has some (`World.rank_in`). So the row word is one of the table, and what was read there is a row's (`World.near`). It rests on `Counted` alone. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## A poll reads a number -/
namespace World
/-- What a poll of a word records, once it is over: the last read is of a number that ends the loop, and the thread goes on with it. -/
theorem poll_over {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {sm : Strength Rd} {w u x v : Nat} {a : Src Nat} {body : LoopBody Nat} {l : List Loc} (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w u a body x true)) (hx : x ∈ u :: body.map (·.2.1))
    (ha : (W.st t i).val (env k t) a = some v) (hb : (env k t).bytes (.sp .global) w w v = some l) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ (e : W.E) (n : Nat) (c : Cond), W.H.ev e = .own t (t, i) 1 (.acc ⟨l, .read sm (.wait c) (.num n)⟩) ∧ (iter (env k t) (W.st t i) u body n).bind (·.regs x) = some 0 ∧ (W.st t (i + 1)).regs = ((iter (env k t) (W.st t i) u body (n % 2 ^ (8 * w))).getD (W.st t i)).regs := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l', g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.X.all t i 1 0 = some (.acc ⟨l, .read sm (.wait c) (told.own 1)⟩))
  have hc : c.eval (told.own 1) = some true := by simpa [Op.answers] using W.ha.blocks_answers hev rfl
  obtain ⟨n, hn⟩ : ∃ n, told.own 1 = .num n := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  refine ⟨e, n, c, by rw [hev, hn], ?_, ?_⟩
  · rw [hn, Cond.loop_iter g3 hx n] at hc
    obtain ⟨m, h7, h8⟩ := Option.map_eq_some_iff.1 hc
    rw [h7]
    simpa using h8
  · rw [← h6, hn]; rfl
end World

/-! ## The counts -/

theorem line588 : rd (bankAt 588) (.disp 436 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) (.unary .mov (.var 2))) (.lit 8))) (.lit 17152)) 64 0) ∧
    line 582 = (some (425, true), .bra 590) ∧ look (bankAt 582) 425 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 7)) ∧ headOf 588 = 570 ∧ headOf 589 = 570 ∧
    line 571 = (some (423, true), .bra 782) ∧ look (bankAt 571) 423 = some (.binary (.setp .gt 32 false) (.var 106400) (.lit 47)) := by decide +kernel
theorem adr588 {B e l : Nat} (hB : B + At.size ≤ 2 ^ 64) (he : e % 2 ^ 32 ≤ 47) (hl : l ≤ 7) : ((B + (e * 2 ^ 3 % 2 ^ 32 + l) % 2 ^ 32 % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 17152) % 2 ^ 64 = B + At.count (e % 2 ^ 32) l := by unfold At.size at hB; unfold At.count; omega
/-- **What a lane waits for at 588**: its own rank's count for the expert at hand, and the answer is what its last read has found. -/
theorem World.heard588 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 588) : ln t < 8 ∧ W.ρ t i 106400 % 2 ^ 32 ≤ 47 ∧ ∃ (e : W.E) (n : Nat) (c : Cond),
    W.H.ev e = .own t (t, i) 1 (.acc ⟨bytesOf k k.r (At.count (W.ρ t i 106400 % 2 ^ 32) (ln t)) 8, .read (.strong .relaxed .sys) (.wait c) (.num n)⟩) ∧ AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [n, 18446744069414584320], 4294967296] = 0 ∧ W.ρ t (i + 1) (ans 588 0) = n % 2 ^ 64 := by
  have hp0 := hp.mono (Nat.le_succ i)
  obtain ⟨o588, l582, r582, h588, -, l571, r571⟩ := line588
  have h1 := (W.way t).passed1 (i := i) (p := 588) (q := 582) (r := 425) (u := 590) hi.le hpc (by decide) (by rw [h588]; decide) (by decide) l582 r582 (by decide)
  simp only [Term.eval, op_mov, op_gt, ln_num hi.le] at h1
  have hln : ln t < 8 := by
    have h2 := ln_lt t
    by_contra h3
    rw [ite_eq_left (by omega)] at h1; cases h1
  have he := (W.way t).passed1 (i := i) (p := 588) (q := 571) (r := 423) (u := 782) hi.le hpc (by decide) (by rw [h588]; decide) (by decide) l571 r571 (by decide)
  simp only [Term.eval, op_gt] at he
  have he : W.ρ t i 106400 % 2 ^ 32 ≤ 47 := by
    by_contra h3
    rw [ite_eq_left (by omega)] at he; cases he
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hB := (W.set.buf_low W.set.gpu)
  have ha := rd_ok Nx.win Nx.lt32 Nx.on.2 (by rw [show (W.st t i).pc = 588 from hpc]; exact o588)
  simp only [Term.eval, op_mov, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), ln_num hi.le, buf_at hi.le hp0 (by omega) (by unfold tlen; omega)] at ha
  rw [adr588 hB.1 he (by omega), show (0 : Int) = ((0 : Nat) : Int) from rfl, ofInt_add, Nat.add_zero, Nat.mod_eq_of_lt (by unfold At.count; unfold At.size at hB; omega)] at ha
  have hby := W.set.bytes_buf t (q := k.r) (o := At.count (W.ρ t i 106400 % 2 ^ 32) (ln t)) (w := 8) W.set.gpu (by unfold At.count At.size; omega) (by decide) (by decide) (by unfold At.count; omega)
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans l588
  have hv := poll_valid hi hp0 (by omega) hl ⟨_, ha, k.r, W.set.gpu, by omega, by unfold At.count At.size; omega, by have := hB.2; unfold At.count; omega, by decide⟩
  obtain ⟨e, n, c, h2, h4, h3⟩ := poll_over hi hp hl (by simp) ha hby hv
  refine ⟨hln, he, e, n, c, h2, by simpa [iter, runBody, TState.val, TState.set, AluOp.arity, AluOp.unspec, guard] using h4, ?_⟩
  rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, l588]
  change ((W.st t (i + 1)).regs 437).getD 0 = _
  rw [h3]
  simp [iter, runBody, TState.val, TState.set, AluOp.arity, AluOp.unspec, guard]
/-- **Its low half is at most 12,543**, whatever is known of the order. -/
theorem World.count588 (N : Counted W.X) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 588) : ln t < 8 ∧ W.ρ t (i + 1) (ans 588 0) % 2 ^ 32 ≤ 12543 := by
  obtain ⟨hln, he, e, n, c, h2, -, h5⟩ := heard588 hi hp hpc
  have h4 := count_half N (d := k.r) (e := W.ρ t i 106400 % 2 ^ 32) (q := ln t) (n := n) W.set.gpu (by omega) hln (by simp [Exec.Reads, Exec.acc?, h2, Op.reads, Op.mapR]) (fp_word W.set.gpu h2) (by simp [Exec.rv, Exec.acc?, h2, Op.rv?, Op.mapR])
  exact ⟨hln, by rw [h5]; omega⟩

/-! ## What is left and what is behind -/

/-- Number `v` becomes one of these terms on going from `p` to `q`, none of which speaks of what `p` gives. -/
def becomes (p q v : Nat) (ts : List Term) : Bool := (edge p q).any fun x => Nat.beq x.1 v && match x.2 with | some t => t.avoids (ans p 0) (ans p 8) && ts.any (sameT (strip t)) | none => false
theorem World.becomes_ok {t : Thread k} {j p q v : Nat} {ts : List Term} (h : becomes p q v ts = true) (hj : j < (W.runs t).length) (hp : W.pc t j = p) (hq : W.pc t (j + 1) = q) : ∃ u ∈ ts, W.ρ t (j + 1) v = u.eval (W.ρ t j) := by
  obtain ⟨⟨v', o⟩, h1, h2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.beq_eq] at h2
  obtain ⟨rfl, h2⟩ := h2
  split at h2
  · rename_i u heq
    simp only at heq; subst heq
    rw [Bool.and_eq_true] at h2
    obtain ⟨x, h3, h4⟩ := List.any_eq_true.1 h2.2
    exact ⟨x, h3, by rw [edge_far W hj hp hq rfl h1 h2.1, ← strip_eval, sameT_eq h4]⟩
  · cases h2

def onlyAt (v q : Nat) : Bool := (List.range len).all fun p => !ownBy p v || Nat.beq p q
theorem seek_vars : ∀ x ∈ [(105894, 544), (106656, 590), (106913, 591), (107168, 595), (107169, 595)], onlyAt x.1 x.2 = true := by decide +kernel
theorem seek_edges : predT 544 = [543, 781] ∧ predT 590 = [582, 589] ∧ predT 591 = [573, 590] ∧ predT 595 = [594, 6491] ∧ ([544, 590, 591, 595].all fun q => (cutOf q).isSome) = true ∧
    becomes 543 544 105894 [.lit 0] = true ∧ becomes 781 544 105894 [.var 106913] = true ∧ becomes 582 590 106656 [.lit 0] = true ∧ becomes 573 591 106913 [.var 105894] = true ∧ becomes 590 591 106913 [.var 106656] = true ∧
    becomes 594 595 107169 [.var 106913] = true ∧ becomes 594 595 107168 [.lit 0] = true ∧ becomes 6491 595 107168 [.binary (.add 32) (.var 4908) (.var 107168)] = true ∧
    becomes 6491 595 107169 [.binary (.sub 32) (.binary (.max 32 false) (.var 107169) (.var 4908)) (.var 4908)] = true ∧ (106656, some (.unary (.cvt 32 64 false) (.var 4804))) ∈ edge 589 590 := by decide +kernel
theorem op_sub_low (x y : Nat) (h : y % 2 ^ 32 ≤ x) : AluOp.apply (.sub 32) [x, y] = (x - y % 2 ^ 32) % 2 ^ 32 := by
  change ofInt 32 ((x : Int) - y) = _
  unfold ofInt; omega
theorem step_num {l p a : Nat} (hl : l = 0 ∨ p + l ≤ 12543) (hz : l < 2 ^ 32) : (max (l % 2 ^ 32) (a % 2 ^ 32) - a % 2 ^ 32) % 2 ^ 32 = 0 ∨ (a + p) % 2 ^ 32 + (max (l % 2 ^ 32) (a % 2 ^ 32) - a % 2 ^ 32) % 2 ^ 32 ≤ 12543 ∧ (max (l % 2 ^ 32) (a % 2 ^ 32) - a % 2 ^ 32) % 2 ^ 32 ≤ l := by omega

/-- A lane's count: none for a lane above 7, and small. -/
def LowOf (l n : Nat) : Prop := n ≤ 12543 ∧ (8 ≤ l → n = 0)
/-- **What a lane has left of its rank's rows, with those behind, is at most what it read.** -/
theorem World.left_low (N : Counted W.X) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i →
    (∀ v ∈ [105894, 106656, 106913, 107169], LowOf (ln t) (W.ρ t i v)) ∧ (W.ρ t i 107169 = 0 ∨ W.ρ t i 107168 + W.ρ t i 107169 ≤ 12543) := by
  have z : ∀ l, LowOf l 0 := fun l => ⟨by decide, fun _ => rfl⟩
  intro i
  induction i with
  | zero =>
    intro _ _
    refine ⟨fun v hv => ?_, .inl (zero_at W t (by decide))⟩
    rw [zero_at W t (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)]; exact z _
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    obtain ⟨i1, i2⟩ := ih hj.le hpj
    obtain ⟨p1, p2, p3, p4, cut, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := seek_edges
    have cutOk : ∀ q ∈ [544, 590, 591, 595], (cutOf q).isSome = true := List.all_eq_true.1 cut
    have kept : ∀ {v q : Nat}, (v, q) ∈ [(105894, 544), (106656, 590), (106913, 591), (107168, 595), (107169, 595)] → 100000 ≤ v → W.pc t (j + 1) ≠ q → W.ρ t (j + 1) v = W.ρ t j v := fun {v q} h1 h2 h3 => by_contra fun h => h3 (head_change W hj h2 (show onlyAt v q = true from seek_vars (v, q) h1) h)
    have one : ∀ {p q v : Nat} {u : Term}, becomes p q v [u] = true → W.pc t j = p → W.pc t (j + 1) = q → W.ρ t (j + 1) v = u.eval (W.ρ t j) := fun h1 h2 h3 => by
      obtain ⟨u, hu, h4⟩ := becomes_ok h1 hj h2 h3
      rw [List.mem_singleton.1 hu] at h4; exact h4
    have s1 : LowOf (ln t) (W.ρ t (j + 1) 105894) := by
      by_cases hq : W.pc t (j + 1) = 544
      · have h := came_from W hj hq (by decide) (by decide) (cutOk _ (by simp))
        rw [p1] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rw [one b1 h hq]; exact z _
        · rw [one b2 h hq]; exact i1 _ (by simp)
      · rw [kept (by simp) (by decide) hq]; exact i1 _ (by simp)
    have s2 : LowOf (ln t) (W.ρ t (j + 1) 106656) := by
      by_cases hq : W.pc t (j + 1) = 590
      · have h := came_from W hj hq (by decide) (by decide) (cutOk _ (by simp))
        rw [p2] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rw [one b3 h hq]; exact z _
        · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hj h (q := 588) (by rw [line588.2.2.2.2.1]; decide) (by decide)
          have m5 : j - (589 - 588) + 1 = j := by omega
          obtain ⟨c1, c2⟩ := count588 N m1 (by rw [m5]; exact hpj) m3
          rw [m5] at c2
          rw [edge_far W hj h hq rfl b10 (by decide)]
          simp only [Term.eval, op_cvt]
          exact ⟨by rw [Nat.mod_mod_of_dvd _ (by decide)]; exact c2, fun h => by omega⟩
      · rw [kept (by simp) (by decide) hq]; exact i1 _ (by simp)
    have s3 : LowOf (ln t) (W.ρ t (j + 1) 106913) := by
      by_cases hq : W.pc t (j + 1) = 591
      · have h := came_from W hj hq (by decide) (by decide) (cutOk _ (by simp))
        rw [p3] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rw [one b4 h hq]; exact i1 _ (by simp)
        · rw [one b5 h hq]; exact i1 _ (by simp)
      · rw [kept (by simp) (by decide) hq]; exact i1 _ (by simp)
    have s4 : LowOf (ln t) (W.ρ t (j + 1) 107169) ∧ (W.ρ t (j + 1) 107169 = 0 ∨ W.ρ t (j + 1) 107168 + W.ρ t (j + 1) 107169 ≤ 12543) := by
      by_cases hq : W.pc t (j + 1) = 595
      · have h := came_from W hj hq (by decide) (by decide) (cutOk _ (by simp))
        rw [p4] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rw [one b6 h hq, one b7 h hq]
          simp only [Term.eval, op_mov, Nat.zero_add]
          exact ⟨i1 _ (by simp), .inr (i1 _ (by simp)).1⟩
        · rw [one b8 h hq, one b9 h hq]
          simp only [Term.eval, op_max, op_add]
          rw [op_sub_low _ _ (Nat.le_max_right ..)]
          have g := i1 107169 (by simp)
          have h3 := step_num (l := W.ρ t j 107169) (p := W.ρ t j 107168) (a := W.ρ t j 4908) i2 (by have := g.1; omega)
          rcases h3 with h3 | ⟨h3, h4⟩
          · rw [h3]; exact ⟨z _, .inl rfl⟩
          · exact ⟨⟨h4.trans g.1, fun h5 => by have := g.2 h5; omega⟩, .inr h3⟩
      · rw [kept (v := 107169) (by simp) (by decide) hq, kept (v := 107168) (by simp) (by decide) hq]; exact ⟨i1 _ (by simp), i2⟩
    refine ⟨fun v hv => ?_, s4.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact s1
    · exact s2
    · exact s3
    · exact s4.1
end Lachesis.MegaMoeEightGpus
