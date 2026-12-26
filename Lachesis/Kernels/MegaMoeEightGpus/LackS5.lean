import Kernels.MegaMoeEightGpus.LackS4
import Kernels.MegaMoeEightGpus.OthersQ
import Kernels.MegaMoeEightGpus.PlacesT
import Kernels.MegaMoeEightGpus.PoolR
import Kernels.MegaMoeEightGpus.EpiZ

/-! # Two waits of the tasks that lack nothing: for a tile's rows, and for a tile to be free

All rows were put in place before the first letter; and a tile's second word is raised only by second products, which have heard the tile's marks, one of them of the very round that waits. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n : Nat}

/-- The word that a second product raises when it has stored its results. -/
def storedT : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (tile640 27612) (.lit 4))) (.lit 16814848)) 64 0
theorem storedT_eval {ρ : Valuation} {b B : Nat} (hv : ρ 27612 = b) (hb : b < 640) (hB : ρ 1036 = B) (h : B + 3699186432 ≤ 2 ^ 64) : storedT.eval ρ = B + (16814848 + 4 * b) := by
  rw [storedT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, tile640_eval hv hb, hB, op_add, op_wide32]
  omega
theorem stored_text : (rd (bankAt 5205) (.disp 4618 64 0)).any (fun t => sameT (strip t) (strip storedT)) = true ∧ line 5205 = (none, .red (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 4618 64 0) [.reg 4619]) ∧
    line 5190 = (some (4608, true), .bra 5207) ∧ look (bankAt 5190) 4608 = some (.binary (.setp .gt 32 false) (.var 27604) (.lit 2)) ∧ headOf 5205 ≤ 5190 ∧
    line 3484 = (some (2776, true), .bra 3488) ∧ look (bankAt 3484) 2776 = some (.binary (.setp .gt 32 false) (.var 27604) (.lit 2)) ∧ headOf 3487 ≤ 3484 := by decide +kernel

theorem free_text : (rd (bankAt 3487) (.disp 2782 64 0)).any (fun t => sameT (strip t) (strip storedT)) = true := by decide +kernel

namespace World
/-- **The two kinds that go the epilogue's two ways** where the third and fourth are sent on. -/
theorem epi_kind (S : Sums W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3487 ∨ W.pc t i = 5205) :
    ∃ n b s, W.rnd t i = n + 1 ∧ W.ρ t i 27612 = b ∧ b < 640 ∧ W.Tasked t.1 n (if W.pc t i = 3487 then 1 else 2) b s := by
  obtain ⟨-, -, a1, a2, a3, b1, b2, b3⟩ := stored_text
  have hc : Con t := ⟨by have := epi_warp hi hp (by omega); omega, by have := epi_warp hi hp (by omega); omega⟩
  obtain ⟨n, h1, h2, h3, -, h4⟩ := epi_task hi hp (by omega)
  obtain ⟨n0, κ, g1, g2, g3⟩ := Epi.kind_way hi hp (by omega)
  obtain ⟨n1, y, k1, k2, k3⟩ := heard_task hc hi hp ((by decide +kernel : ∀ w < 16, ∀ r < 2, 8 ≤ w → within (byeOf w r).D 3487 = true ∧ within (byeOf w r).D 5205 = true) _ (W.wp_lt t) _ (rk_lt t) (epi_warp hi hp (by omega)) |> fun h => by rcases hpc with e | e <;> rw [e]; exacts [h.1, h.2])
  obtain rfl : n0 = n := by omega
  obtain rfl : n1 = n0 := by omega
  obtain rfl := post_pair S g2 h2 rfl
  obtain rfl := post_pair S k3 h2 rfl
  have hT : W.Tasked t.1 n1 (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) := ⟨h2, h3, h4⟩
  have hk := (job_is S hT k2).kinds
  have low : W.ρ t i 27604 ≤ 2 := by
    have e : AluOp.apply (.setp .gt 32 false) [W.ρ t i 27604, 2] = 0 := by
      rcases hpc with e | e
      · exact (W.way t).passed1 hi.le (show (W.st t i).pc = 3487 from e) (by decide) b3 (by decide) b1 b2 (by decide)
      · exact (W.way t).passed1 hi.le (show (W.st t i).pc = 5205 from e) (by decide) a3 (by decide) a1 a2 (by decide)
    rcases hk with h | h | h | h <;> rw [h] at e ⊢ <;> first | omega | exact absurd e (by decide)
  refine ⟨n1, _, W.ρ t i 27676, h1, rfl, tile_low S hT k2, ?_⟩
  have e : W.ρ t i 27604 = if W.pc t i = 3487 then 1 else 2 := by
    rcases hpc with e | e
    · rw [ite_eq_left e]
      have := g3.2 (by omega)
      rcases (show W.ρ t i 27604 = 1 ∨ W.ρ t i 27604 = 2 by omega) with h | h
      · exact h
      · rw [h] at this; exact absurd this (by decide)
    · rw [ite_eq_right (by omega)]
      rcases (show W.ρ t i 27604 = 1 ∨ W.ρ t i 27604 = 2 by omega) with h | h
      · have := g3.1 (by rw [h]; decide); omega
      · exact h
  rw [← e]; exact hT

/-- **An epilogue in a task of an expert's second product comes behind the tile's marks**, each of them. -/
theorem second_marks (S : Sums W) (TN : ToldAll W) (O : Opened W) {e : W.E} {y : Ev Loc} {j' b s : Nat} (he : W.H.ev e = .own t (t, i) j' y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 3459 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) (hn : W.rnd t i = n + 1) (hT : W.Tasked t.1 n 2 b s)
    {s1 r : Nat} (hs : s1 < 24) (hr2 : r < 2) : ∃ (n' : Nat) (u : Thread k) (iu : Nat), W.Tasked u.1 n' 1 b s1 ∧ rk u = r ∧ wp u = 8 ∧ W.rnd u iu = n' + 1 ∧ W.pc u iu = 5183 ∧ iu < (W.runs u).length ∧ W.Past u iu := by
  obtain ⟨v, iv, a', y', g1, g2, g3, g4, g5, g6, -⟩ := products_heard S TN he c hw hr hn
  have hiv := ev_len g5
  have hpv := past_of g5
  have hw4 : 4 ≤ wp v ∧ wp v ≤ 6 := by omega
  have hkv : ∀ {q : Nat} {s : Stand}, (∀ r < 2, standAt (walkOf 4 r).T q = some s) → standAt (walkOf (wp v) (rk v)).T q = some s := fun h => by rw [g3]; exact h _ (rk_lt v)
  -- its loader has waited for the slice's stage, in the loop
  have h1 : W.stp v iv = begins W v.1 (n + 1) := by
    have := World.stands hw4 hiv.le hpv (show W.pc v iv < tlen by rw [g2]; decide) (s := .over) (hkv fun r hr => by rw [g2]; interval_cases r <;> rfl)
    rw [← g4]; exact this
  have h2 : begins W v.1 (n + 1) = begins W v.1 n + lenAt W v.1 n := rfl
  have h3 := len_two W v.1 n
  obtain ⟨jq, q1, q2, q3⟩ := cntL_nth (L := stLs (wp v) (rk v)) (st := W.st v) (i := iv) (n := begins W v.1 n + s1) (by change _ < W.stp v iv; omega)
  have hjl : jq < (W.runs v).length := by omega
  have hpj := hpv.mono q1.le
  have q3 : W.stp v jq = begins W v.1 n + s1 := q3
  have q2 : W.pc v jq ∈ stLs (wp v) (rk v) := q2
  obtain ⟨-, k1, -, k2⟩ := st_where hw4 (rk_lt v) _ q2
  have hcv : Con v := ⟨by omega, by omega⟩
  have k2 : within (byeOf (wp v) (rk v)).D (W.pc v jq) = true := by
    rcases k2 with h | ⟨-, h, -⟩
    · exact h
    · exfalso
      obtain ⟨-, m, -, -, -, f1, f2⟩ := heard_end hcv hjl hpj h
      have f3 := end_after S hT.1 (by decide) f1 (by rw [g1])
      have f4 : W.rnd v jq ≤ W.rnd v iv := (W.way v).cnt_mono q1.le
      omega
  have k3 : W.pc v jq = 1395 := by
    have : ∀ r < 2, ∀ q ∈ stLs 4 r, within (byeOf 4 r).D q = true → q = 1395 := by decide
    rw [g3] at q2 k2
    exact this _ (rk_lt v) _ q2 k2
  obtain ⟨m, x, f1, f2, f3, f4⟩ := World.stands hw4 hjl.le hpj (show W.pc v jq < tlen by rw [k3]; decide) (s := .by_ [119969] (ups 1 1) 0) (hkv fun r hr => by rw [k3]; interval_cases r <;> rfl)
  have f4 : W.stp v jq = begins W v.1 m + (x + 0) := f4
  have f5 : x + 1 ≤ lenAt W v.1 m := by
    obtain ⟨y, y1, rfl⟩ := List.mem_map.1 f2
    rw [List.mem_range] at y1
    have := len_two W v.1 m; omega
  have f6 : begins W v.1 (m + 1) = begins W v.1 m + lenAt W v.1 m := rfl
  obtain rfl : m = n := by
    rcases Nat.lt_trichotomy m n with h | h | h
    · have : begins W v.1 (m + 1) ≤ begins W v.1 n := steps_mono h; omega
    · exact h
    · have : begins W v.1 (n + 1) ≤ begins W v.1 m := steps_mono h; omega
  have f7 : W.ρ v jq 119969 = s1 := by rw [f3 119969 (by simp)]; omega
  obtain ⟨n', u, iu, a, g, m', yu, e1, -, e2, e3, e4, e5, e6, -⟩ := slice_known S TN O g5 g6 q1.le (by omega) f1 (by rw [g1]; exact hT) hr2
  exact ⟨n', u, iu, by rw [← f7]; exact e1, e2, e3, e4, e5, ev_len e6, past_of e6⟩

/-- **No epilogue halts at the wait for its tile to be free.** -/
theorem no_3487 (S : W.Stuck) (h : W.Rests t i) : W.pc t i ≠ 3487 := fun hpc => by
  classical
  have T : Sums W := S.tot.toSums
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  obtain ⟨_, _, hh, -⟩ := id h
  have hw := epi_warp hi hp (by omega)
  obtain ⟨n, b, s, h1, h2, hb, hT⟩ := epi_kind T hi hp (.inl hpc)
  rw [ite_eq_left hpc] at hT
  have hs : s < 24 := by rcases tasked_low hT with h | h | h | h | h <;> omega
  -- its poll
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hbk : bankAt (W.st t i).pc = bankAt 3487 := congrArg bankAt hpc
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 free_text
  have hB := buf_room W W.set.gpu
  have ha : (W.st t i).val (env k t) (.disp 2782 64 0) = some (C.buffer k.r k.r + (16814848 + 4 * b)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 2782 64 0) (by rw [show (W.st t i).pc = 3487 from hpc]; exact g1), ← strip_eval, sameT_eq g2, strip_eval, storedT_eval h2 hb (buf_at hi.le hp (by omega) (show W.pc t i < tlen by unfold tlen; omega)) hB.2.1]
  have r1 : (W.st t i).regs 2783 = some 0 := by
    rw [N.on.2 (x := 2783) (t := _) (hbk ▸ line3487.2.1)]
    simp only [Term.eval]
    rw [show W.ρ t i 27612 = b from h2, over640 b hb]; rfl
  have r2 := N.on.2 (x := 9) (t := _) (hbk ▸ line3487.2.2)
  obtain ⟨c, u0, u1, hrec, hev⟩ : ∃ c u0 u1, (W.runs t)[i]? = some ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (16814848 + 4 * b) 4, .read (.strong .acquire .gpu) (.test c) u0⟩], [.acc ⟨MegaMoeEightGpus.bytesOf k k.r (16814848 + 4 * b) 4, .read (.strong .acquire .gpu) (.wait c) u1⟩]], []⟩ ∧ ∀ z, c.eval (.num z) = some (AluOp.apply (.setp .ne 32 false) [z, 0] == 0) := by
    obtain ⟨c, u0, u1, pk, h1, h2, -⟩ := poll_at hi hv ((congrArg line hpc).trans l3487) ha (by unfold At.size; omega) (by decide) (by decide) (by omega) (by simp) (f := fun z => AluOp.apply (.setp .ne 32 false) [z, 0]) (fun z => by round [r1, r2]) (fun z => rfl)
    exact ⟨c, u0, u1, h1, h2⟩
  obtain ⟨-, v, hv', hne⟩ := hh.poll hrec
  rw [byte_words W W.set.gpu] at hv'
  have hW : (16814848, 16817408, 4, 5205, 3487) ∈ wordsT := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨A, z, hA, rfl, hz⟩ := word_end S h (fun hz ha ht => poll_late S hW (by omega) (by omega) (by omega) hh hrec hz ha ht) hW (b0 := 16814848 + 4 * b) (by omega) (by omega) (by omega) hv' (Q := fun B z => B = ∅ → z = 0) (fun _ => rfl) (fun _ _ _ _ h => absurd h (Finset.insert_nonempty _ _).ne_empty)
  have hAe : A = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 hne
    obtain ⟨u, m, w, op, nn, vv, u1', u2⟩ := (hA x).1 hx
    have ul := ev_len u2
    have up := past_of u2
    obtain ⟨n2, b2, s2, e1, e2, e3, e4⟩ := epi_kind T ul up (.inr u1')
    rw [ite_eq_right (by omega)] at e4
    -- it is this tile's
    obtain rfl : b2 = b := by
      have Nu := W.nx (List.getElem?_eq_getElem ul)
      obtain ⟨t1, t2, -⟩ := stored_text
      obtain ⟨tm, f1, f2⟩ := (Option.any_eq_true _ _).1 t1
      have hau : (W.st u m).val (env k u) (.disp 4618 64 0) = some (C.buffer k.r k.r + (16814848 + 4 * b2)) := by
        rw [rd_ok Nu.win Nu.lt32 Nu.on.2 (a := .disp 4618 64 0) (by rw [show (W.st u m).pc = 5205 from u1']; exact f1), ← strip_eval, sameT_eq f2, strip_eval, storedT_eval e2 e3 (buf_at ul.le up (by omega) (show W.pc u m < tlen by unfold tlen; omega)) hB.2.1]
      have hx1 : (W.st u m).val (env k u) (.reg 4619) = some 1 := rd_ok Nu.win Nu.lt32 Nu.on.2 (a := .reg 4619) (t := .lit 1) (by rw [show (W.st u m).pc = 5205 from u1']; decide +kernel)
      obtain ⟨v, hru⟩ := Nu.rec_red1 ((congrArg line u1').trans t2) (by decide) hau (in_buffer W u (by unfold At.size; omega) (by decide) (by decide) (by omega)) hx1
      obtain ⟨-, hf⟩ := sole_acc u2 (List.getElem?_eq_getElem ul) hru
      have hf : MegaMoeEightGpus.bytesOf k k.r (16814848 + 4 * b) 4 = MegaMoeEightGpus.bytesOf k k.r (16814848 + 4 * b2) 4 := congrArg Access.fp hf
      have h1 : wordAt k.r (16814848 + 4 * b) 4 = wordAt k.r (16814848 + 4 * b2) 4 := by rw [← byte_words W W.set.gpu, hf, byte_words W W.set.gpu]
      obtain ⟨-, h2⟩ := word_get (m := k.r) (off := 16814848 + 4 * b2) (n := 4) (i := 0) (l := (none, .heap k.r (16814848 + 4 * b + 0))) (by rw [← h1]; rfl)
      simp only [Prod.mk.injEq, Front.Loc.heap.injEq, true_and] at h2
      omega
    -- so this round's slice is marked, though its epilogue has not come to the round's last barrier
    obtain ⟨n', u', iu', m1, m2, m3, m4, m5, m6, m7⟩ := second_marks T S.told S.opened u2 (by simp [Exec.tcgen05, u2]) (epi_warp ul up (by omega)) (by omega) e1 e4 hs (rk_lt t)
    obtain ⟨m8, m9⟩ := job_once S.uses T S.opened hT m1 (by decide)
    have hc : u'.1.val = t.1.val := by unfold rk at m2; unfold ld at m8; omega
    have a1 := Epi.no_ahead h (by rw [hpc]; decide) hc ⟨hw, W.wp_lt t⟩ ⟨by omega, W.wp_lt u'⟩ m6.le m7
    have a2 := Epi.rnd_mark m6.le (by omega) (.inl (by omega : 5161 ≤ W.pc u' iu' ∧ W.pc u' iu' < 5189))
    have a3 : W.rnd t i = Epi.tk W t i + 1 := (Epi.rnd_is hw i).trans (Epi.task_no hi.le (by omega))
    omega
  exact hne (by rw [hz hAe, hev]; rfl)

/-- Whoever has come to a named barrier has arrived there. -/
theorem bar_arrive {b : Fin 16} (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i ∈ barLs b) (h2 : wp t ∈ barW b) (h3 : W.Done t i ∨ W.Rests t i) : ∃ e x, W.H.ev e = .own t (t, i) 2 (bArr k t.1 b x) := by
  rcases h3 with hd | ⟨j, a, h, hno⟩
  · have hr := List.getElem?_eq_getElem hi
    obtain ⟨-, hb, -⟩ := line_bar h1
    have hm : (line (W.pc t i)).2.mask.isSome := by generalize (line (W.pc t i)).2 = l at hb; cases l <;> first | rfl | cases hb
    have hf := W.all_good hr hm hd hp
    have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases (W.nx hr).next with h1 | h1
      · exact h1
      · rw [h1.fail] at hf; cases hf
    obtain ⟨x, y, g1, -⟩ := bar_at hi hp h1 h2 hv hf
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [g1]; rfl) : ownAt W.X.all t i 2 0 = some (bArr k t.1 b x))
    exact ⟨e, x, he⟩
  · obtain ⟨e, x, y, h4, -⟩ := h.bar hno h1 h2
    exact ⟨e, x, h4⟩

/-- **No loader halts at the wait for its tile's rows**: they are all put in place. -/
theorem no_1342 (S : W.Stuck) (h : W.Rests t i) : W.pc t i ≠ 1342 := fun hpc => by
  have T : Sums W := S.tot.toSums
  have O := S.opened
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  obtain ⟨_, _, hh, -⟩ := id h
  have hw := la_warp hi hp (by omega)
  -- its task is of an expert's first product
  obtain ⟨n, a1, a2, a3, a4, -⟩ := la_words hi hp (by omega)
  have hk : W.ρ t i 9884 = 1 := by
    obtain ⟨q1, q2, q3⟩ := line1337
    have e := (W.way t).passed1 hi.le (show (W.st t i).pc = 1342 from hpc) (by decide) q3 (by decide) q1 q2 (by decide)
    simp only [Term.eval, op_ne] at e
    have e := ite01 e
    have := (by decide : ∀ x ∈ sorts, x < 2 ^ 32) _ a3
    omega
  rw [hk] at a2
  obtain ⟨e, c1⟩ := word_all a2 (x' := 1) (by decide)
  obtain ⟨q, c2⟩ := word_all a2 (x' := 2) (by decide)
  obtain ⟨r, c5⟩ := word_all a2 (x' := 5) (by decide)
  obtain ⟨g1, g2, g3, -⟩ := post_words T a2 (.inl rfl) c1 c2 a4 c5
  have hb : W.ρ t i 9892 < 640 := by
    obtain ⟨s, c3⟩ := word_all a2 (x' := 3) (by decide)
    exact tile_low T ⟨a2, a4, c3⟩ (by decide)
  -- its poll
  have N := W.nx (List.getElem?_eq_getElem hi)
  have ha := wait_val hi hp hpc hb
  have r1 : (W.st t i).regs 1013 = some 192 := by
    have v2 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1013) (by rw [show (W.st t i).pc = 1342 from hpc]; exact line1342b)
    have e2 : (Term.ternary (.madLo 32) tileQuoT (.lit 192) (.lit 192)).eval (W.ρ t i) = 192 := by simp only [Term.eval]; rw [over_eval hb]; rfl
    rw [e2] at v2; exact v2
  obtain ⟨c, u0, u1, hrec, hev⟩ : ∃ c u0 u1, (W.runs t)[i]? = some ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (37632 + 4 * W.ρ t i 9892) 4, .read (.strong .acquire .gpu) (.test c) u0⟩], [.acc ⟨MegaMoeEightGpus.bytesOf k k.r (37632 + 4 * W.ρ t i 9892) 4, .read (.strong .acquire .gpu) (.wait c) u1⟩]], []⟩ ∧ ∀ z, c.eval (.num z) = some (AluOp.apply (.setp .ne 32 false) [z, 192] == 0) := by
    obtain ⟨c, u0, u1, pk, h1, h2, -⟩ := poll_at hi hv ((congrArg line hpc).trans l1342) ha (by unfold At.size; omega) (by decide) (by decide) (by omega) (by simp) (f := fun z => AluOp.apply (.setp .ne 32 false) [z, 192]) (fun z => by round [r1]) (fun z => rfl)
    exact ⟨c, u0, u1, h1, h2⟩
  obtain ⟨-, v, hv', hne⟩ := hh.poll hrec
  rw [byte_words W W.set.gpu] at hv'
  have early : ∀ {e : W.E} {u : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i) j y → ¬W.Aft u i := fun he => none_aft S (by omega) (hh.undone hrec) (fore_la hi hp (by omega)) he
  have F : ∀ t : Thread k, wp t < 4 → ∃ (e : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.H.tcgen05 e = false ∧ 782 ≤ W.pc t i ∧ W.pc t i < 1088 := fun u hu => by
    obtain ⟨m, h1, h2, h3, -, h5⟩ := come_577 S hu
    obtain ⟨e, x, h6⟩ := bar_arrive (b := 1) h1 h2 (by rw [h3]; decide) (in1.2 (.inl hu)) h5
    exact ⟨e, m, 2, _, h6, by simp [Exec.tcgen05, h6, bArr], by omega, by omega⟩
  obtain ⟨w, w1, w2, w3⟩ := rows_last T O early F (fun ho hl ha wa la => last_mine S.uses h ho hl ha wa la) g1 g2
  have g3 : W.ρ t i 9892 = Arith.off (rowsFor k C) e + q := g3
  rw [← g3] at w1 w3
  have := holding_num S.toStopped hv' (fun l hl => Run.space_word l hl) (word_ne (by decide)) w1 w2 (by rw [word_length]; decide) fun w' l hl hw => w3 w' l hl hw
  exact hne (by rw [this, hev]; rfl)
end World
end Lachesis.MegaMoeEightGpus
