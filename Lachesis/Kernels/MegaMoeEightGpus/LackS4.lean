import Kernels.MegaMoeEightGpus.LackB
import Kernels.MegaMoeEightGpus.LackH
import Kernels.MegaMoeEightGpus.LackS1

/-! # What an epilogue's first warp makes of a round of the first kinds: the mark, or the count, of its slice

In each round the elected lane of warp 8 comes to one of three lines, and behind them its warp meets; so it has marked the round's slice, or a lane of the warp rests before the round's end (`slice_made`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n : Nat}

/-- How many more visits the elected lane of warp 8 has made to the lines 5183, 5176 and 5189 than to the meetings behind them. -/
def mkArr : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 4045, 0), (4056, 4577, 0), (4591, 5129, 0), (5143, 5177, 0), (5177, 5178, 1), (5178, 5184, 0), (5184, 5188, 1), (5188, 5190, 0), (5190, 5766, 1), (5766, 6483, 0), (6486, 6487, 0), (6492, 6497, 0), (6497, 6502, 1)]
/-- How many more of these meetings than waits for a letter a lane of warp 8 has made. -/
def mkMet : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3437, 0), (3437, 4045, -1), (4056, 4577, -1), (4591, 5129, -1), (5143, 5188, -1), (5188, 5189, 0), (5189, 5766, -1), (5766, 5767, 0), (5767, 6483, -1), (6486, 6487, -1), (6492, 6502, -1)]
theorem mkArr_ok : tabX 196608 [(5161, 5187), (5169, 5187)] mkArr (vs [5183, 5176, 5189] [5187, 5765]) = true ∧ overOk 196608 0 mkArr = true := by decide +kernel
theorem mkMet_ok : tabX 196608 [] mkMet (vs [5187, 5765] [3436]) = true := by decide +kernel
theorem mk_at : (∀ p ∈ [5183, 5176, 5189], tab mkArr p = some 0 ∧ tab mkMet p = some (-1)) ∧ tab mkMet 3436 = some 0 ∧ tab mkMet 3441 = some (-1) ∧ (∀ p ∈ 3458 :: 3487 :: Epi.barsE, tab mkMet p = some (-1) ∧ p ≠ 3436) ∧ ∀ K ∈ [5187, 5765], together K = true ∧ 24 ≤ K ∧ K < 6503 := by decide +kernel
theorem mk_elect : electBr (5165, 5169, 5187) = true ∧ line 5161 = (some (4587, true), .bra 5187) ∧ look (bankAt 5161) 4587 = some (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 0)) := by decide +kernel

namespace World
/-- **Warp 8's work of a round that has a task of a first kind**: its elected lane has come to its line for the slice, or a lane of the warp rests before the round's end. -/
theorem slice_made (S : W.Stuck) (h8 : wp v = 8) {kd : Nat} (hn : W.Posted v.1 n 0 kd) (hk : kd = 1 ∨ kd = 3) :
    (∃ u i, Mate v u ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ (W.pc u i = 5183 ∨ W.pc u i = 5176) ∧ W.rnd u i = n + 1) ∨
    ∃ u i, Mate v u ∧ W.Real u i ∧ W.InLoop u i ∧ (W.rnd u i ≤ n ∨ W.rnd u i = n + 1 ∧ W.pc u i ≠ 3436) := by
  have T : Sums W := S.tot.toSums
  obtain ⟨u, hm, hu⟩ := first_there W v
  obtain ⟨m1, m2, m3, m4, m5⟩ := mk_at
  obtain ⟨e1, e2, e3⟩ := mk_elect
  have bit : ∀ {x : Thread k}, wp x = 8 → (196608 : Nat).testBit (2 * wp x + rk x) = true := fun h => by rw [h]; exact mask8 _ (rk_lt _)
  have hu8 : wp u = 8 := hm.2 ▸ h8
  have shun : W.Shuns u [(5161, 5187), (5169, 5187)] := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact shun_br e2 e3 (fun i h1 h2 h3 => by
        have h4 : W.ρ u i 284 = wp u := (wp_num h1.le h2 (by omega)).1
        simp only [Term.eval, op_add, op_ne, h4, hu8]; decide) (by decide)
    · exact shun_first hu (L := [(5165, 5169, 5187)]) (fun y hy => by rw [List.mem_singleton.1 hy]; exact e1) x (by simpa using hx)
  have met : ∀ {x : Thread k} {i : Nat} {z : Int}, wp x = 8 → i ≤ (W.runs x).length → W.Past x i → tab mkMet (W.pc x i) = some z → W.pc x i < 6503 → (cntL [5187, 5765] (W.st x) i : Int) - W.rnd x i = z := fun {x i z} h a b c d => by
    have := vs_at mkMet_ok (by decide) (by decide) (bit h) shuns_nil a b c d
    rw [cntL_one] at this; rw [Epi.rnd_is (by omega) i]; exact this
  rcases lacks S.toStopped mkArr_ok (by decide) (by decide) m5 (bit hu8) shun n with ⟨i, h1, h2, h3, h4⟩ | ⟨x, i, hx, h1, h2⟩
  · left
    obtain ⟨a1, a2⟩ := m1 _ h3
    have hpi := h2.mono (Nat.le_succ i)
    have hl : W.pc u i < 6503 := (by decide : ∀ p ∈ [5183, 5176, 5189], p < 6503) _ h3
    have h5 := vs_at mkArr_ok.1 (by decide) (by decide) (bit hu8) shun h1.le hpi a1 hl
    have h6 := met hu8 h1.le hpi a2 hl
    have hr : W.rnd u i = n + 1 := by omega
    refine ⟨u, i, hm, h1, h2, ?_, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with h3 | h3 | h3
    · exact .inl h3
    · exact .inr h3
    · exfalso
      obtain ⟨n', κ, g1, g2, g3⟩ := Epi.kind_way h1 hpi (.inr (by omega))
      obtain rfl : n' = n := by omega
      obtain rfl := post_pair T g2 hn (by rw [hm.1])
      have := g3.1 (by rcases hk with rfl | rfl <;> decide)
      omega
  · right
    have hx8 : wp x = 8 := hx.2 ▸ hu8
    have hc : Con x := ⟨by omega, by omega⟩
    have hv : Mate v x := ⟨hm.1.trans hx.1, hm.2.trans hx.2⟩
    have hl := (stand_lt h1).2
    have hK : (lp x).K = 3436 := epi_lp (by omega)
    obtain ⟨b1, b2⟩ := Epi.epi_bye _ (W.wp_lt x) _ (rk_lt x) (by omega)
    rcases con_where S hc h1 with ⟨h3, h4⟩ | h3 | ⟨h3, h4, h5⟩
    · have h3' : W.pc x i = 3436 := h3.trans hK
      have := met hx8 h1.lt.le h1.past (by rw [h3']; exact m2) hl
      exact ⟨x, i, hv, ⟨by rw [h3']; decide, h4⟩, .inl h3, .inl (by omega)⟩
    · exfalso
      obtain ⟨j, m, j1, j2, j3, j4⟩ := gone_far S hc h1 h3 (c := v.1) (by rw [hv.1]) hn (by omega)
      have := met hx8 (j1.le.trans h1.lt.le) (h1.past.mono j1.le) (by rw [j2, b1]; exact m3) (by rw [j2, b1]; decide)
      have := cntL_mono (L := [5187, 5765]) (st := W.st x) j1.le
      omega
    · obtain ⟨g1, g2⟩ := m4 (W.pc x i) (by
        rcases b2 _ h4 h3 (role h1.lt h1.past (stand_lt h1)) with h | h | h
        · rw [h]; exact .head _
        · rw [h]; exact .tail _ (.head _)
        · exact .tail _ (.tail _ h))
      have := met hx8 h1.lt.le h1.past g1 hl
      exact ⟨x, i, hv, ⟨h4, h5⟩, .inr h3, by
        rcases Nat.lt_or_ge n (W.rnd x i) with h | h
        · exact .inr ⟨by omega, g2⟩
        · exact .inl h⟩

/-- A mark, or a count, whose record is done is there. -/
theorem mark_there (S : Sums W) (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hpc : W.pc u i = 5183 ∨ W.pc u i = 5176) :
    (W.pc u i = 5183 → ∃ b s w, W.MarkAt b s w u i) ∧ (W.pc u i = 5176 → ∃ b s w, W.CountAt b s w u i) := by
  have hpi := hp.mono (Nat.le_succ i)
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨n, h1, h2, h3, -, h4⟩ := epi_task hi hpi (by omega)
  have hkd := kinds_at hi hpi hpc
  have hT : W.Tasked u.1 n (W.ρ u i 27604) (W.ρ u i 27612) (W.ρ u i 27676) := ⟨h2, h3, h4⟩
  have hb := tile_low S hT (by rcases hpc with h | h; exacts [by rw [hkd.1 h]; decide, by rw [hkd.2 h]; decide])
  have hB := buf_at hi.le hpi (by omega) (show W.pc u i < tlen by unfold tlen; omega)
  constructor <;> intro hpc
  · have hs : W.ρ u i 27676 < 28 := by rcases tasked_low hT with h | h | h | h | h <;> omega
    obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line5183.2.1
    have ha : (W.st u i).val (env k u) (.disp 4603 64 0) = some (C.buffer k.r k.r + (8426240 + 8 * W.ρ u i 27612)) := by
      rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 4603 64 0) (by rw [show (W.st u i).pc = 5183 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, markA_eval rfl hb hB (buf_room W W.set.gpu).2.1]
    have hx : (W.st u i).val (env k u) (.reg 4605) = some (2 ^ (2 * W.ρ u i 27676 + rk u)) := by
      rw [rd_ok N.win N.lt32 N.on.2 (a := .reg 4605) (by rw [show (W.st u i).pc = 5183 from hpc]; exact line5183.2.2), mark_eval rfl (show W.ρ u i 0 = rk u from (fit hi.le hpi (by omega)).1.base 0 rfl) hs (rk_lt u)]
    obtain ⟨v, hrec⟩ := N.rec_red1 ((congrArg line hpc).trans line5183.1) (by decide) ha (in_buffer W u (by unfold At.size; omega) (by decide) (by decide) (by omega)) hx
    obtain ⟨e, he⟩ := there hi hd hrec
    obtain ⟨b, s, -, hM⟩ := mark_is S he hpc
    exact ⟨b, s, e, hM⟩
  · obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line5176.2.1
    have ha : (W.st u i).val (env k u) (.disp 4599 64 0) = some (C.buffer k.r k.r + (21009152 + 4 * W.ρ u i 27612)) := by
      rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 4599 64 0) (by rw [show (W.st u i).pc = 5176 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, countA_eval rfl hb hB (buf_room W W.set.gpu).2.1]
    obtain ⟨v, hrec⟩ := N.rec_red1 ((congrArg line hpc).trans line5176.1) (by decide) ha (in_buffer W u (by unfold At.size; omega) (by decide) (by decide) (by omega)) (rd_ok N.win N.lt32 N.on.2 (a := .reg 4600) (by rw [show (W.st u i).pc = 5176 from hpc]; exact line5176.2.2))
    obtain ⟨e, he⟩ := there hi hd hrec
    obtain ⟨b, s, -, hM⟩ := count_is S he hpc
    exact ⟨b, s, e, hM⟩

/-- **A slice's task that a pair has been told**: each block has marked it, or counted it, or a lane of its epilogue rests before the round's end. -/
theorem told_made (S : W.Stuck) {t0 : Thread k} (h0 : rk t0 = 0) {kd b s : Nat} (hk : kd = 1 ∨ kd = 3) (h : ∀ c, ld c = t0.1.val → W.Tasked c n kd b s) {r : Nat} (hr : r < 2) :
    (∃ w u m, rk u = r ∧ (kd = 1 → W.MarkAt b s w u m) ∧ (kd = 3 → W.CountAt b s w u m)) ∨
    ∃ u i, W.Real u i ∧ W.InLoop u i ∧ 8 ≤ wp u ∧ W.Tasked u.1 n kd b s ∧ (W.rnd u i ≤ n ∨ W.rnd u i = n + 1 ∧ W.pc u i ≠ 3436) := by
  have T : Sums W := S.tot.toSums
  have hc := W.set.cta t0
  obtain ⟨v, hv, hw, -⟩ := W.thread (t0.1.val + r) 8 0 (by unfold rk at h0; omega) (by decide) (by decide)
  have hlv : ld v.1 = t0.1.val := by rw [hv]; unfold rk at h0; unfold ld; omega
  have hT := h v.1 hlv
  rcases slice_made S hw hT.1 hk with ⟨u, i, hm, h1, h2, h3, h4⟩ | ⟨u, i, hm, h1, h2, h3⟩
  · left
    have hTu : W.Tasked u.1 n kd b s := by rw [← hm.1]; exact hT
    have hru : rk u = r := by unfold rk at h0 ⊢; rw [← hm.1, hv]; omega
    obtain ⟨g1, g2⟩ := mark_there T h1 h2 h3
    rcases h3 with h3 | h3
    · obtain ⟨b', s', w, hM⟩ := g1 h3
      obtain ⟨n', e1, e2⟩ := hM.2.2.2.1
      obtain rfl : n' = n := by omega
      obtain rfl := post_pair T e2.1 hTu.1 rfl
      obtain rfl := post_pair T e2.2.1 hTu.2.1 rfl
      obtain rfl := post_pair T e2.2.2 hTu.2.2 rfl
      exact ⟨w, u, i, hru, fun _ => hM, fun h => by cases h⟩
    · obtain ⟨b', s', w, hM⟩ := g2 h3
      obtain ⟨n', e1, e2⟩ := hM.2.2.2.1
      obtain rfl : n' = n := by omega
      obtain rfl := post_pair T e2.1 hTu.1 rfl
      obtain rfl := post_pair T e2.2.1 hTu.2.1 rfl
      obtain rfl := post_pair T e2.2.2 hTu.2.2 rfl
      exact ⟨w, u, i, hru, fun h => (by cases h), fun _ => hM⟩
  · exact .inr ⟨u, i, h1, h2, by rw [← hm.2]; omega, by rw [← hm.1]; exact hT, h3⟩
end World
end Lachesis.MegaMoeEightGpus
