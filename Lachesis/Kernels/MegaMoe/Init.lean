import Kernels.MegaMoe.Sole
import Kernels.MegaMoe.Start
import Kernels.MegaMoe.Tm
import Kernels.MegaMoe.Once

/-! # One lane of a block sets up its barriers, before any thread of the pair is past the opening -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The barriers that one lane sets up: the line, the place, and how many arrive in the leader and in the other block. -/
def inits : List (Nat × Nat × Nat × Nat) := [(168, 205664, 3, 2), (170, 205704, 1, 2), (172, 205672, 3, 2), (174, 205712, 1, 2), (176, 205680, 3, 2), (178, 205720, 1, 2), (180, 205688, 3, 2), (182, 205728, 1, 2), (184, 205696, 3, 2), (186, 205736, 1, 2),
  (189, 205744, 2, 2), (192, 205760, 512, 512), (194, 205752, 2, 2), (196, 205768, 512, 512)] ++ ((List.range 16).map fun i => (199 + 2 * i, 205776 + 8 * i, 1, 1)) ++ [(231, 205904, 1, 1), (234, 205920, 704, 704), (236, 205912, 1, 1), (238, 205928, 704, 704)]

theorem inits_ok : (inits.all fun (p, o, n0, n1) => soleOk 158 p && Nat.blt p 239 && Nat.blt 162 p && Nat.beq (o % 8) 0 && Nat.ble (o + 8) smBytes && Nat.blt 0 n0 && Nat.blt n0 1000 && Nat.blt 0 n1 && Nat.blt n1 1000 && match line p with
    | (none, .mbInit a n) => isAt p a [] (fun _ r _ _ => sa r o) && isAt p n [] (fun _ r _ _ => bif Nat.beq r 0 then n0 else n1)
    | _ => false) = true := by decide +kernel

theorem v158 : ∀ j ∈ [4, 5], ∀ q < len, potR (tab [(0, 27, 0), (117, 122, 0), (138, 140, 0), (155, 159, 0), (159, 241, 1)]) [(158, 1)] j q = true := tabR_ok (by decide +kernel)

/-- From the election on, no branch but the one that sends the others away. -/
def straightOk (K p : Nat) : Bool := (List.range (p - K)).all fun j => match line (K + j) with
  | (some (q, true), .bra _) => (look (bankAt (K + j)) q).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans (K + 1) 0)) (.lit 0))
  | (g, i) => decide (Warp.succs (K + j) g i = [K + j + 1])
theorem inits_straight : (inits.all fun (p, _) => straightOk 158 p) = true := by decide +kernel

theorem init_facts {p o n0 n1 : Nat} (hx : (p, o, n0, n1) ∈ inits) : soleOk 158 p = true ∧ straightOk 158 p = true ∧ p < 239 ∧ 162 < p ∧ o % 8 = 0 ∧ o + 8 ≤ smBytes ∧ (0 < n0 ∧ n0 < 1000) ∧ (0 < n1 ∧ n1 < 1000) ∧
    ∃ a n, line p = (none, .mbInit a n) ∧ isAt p a [] (fun _ r _ _ => sa r o) = true ∧ isAt p n [] (fun _ r _ _ => bif Nat.beq r 0 then n0 else n1) = true := by
  have hin := List.all_eq_true.1 inits_ok _ hx
  have hst := List.all_eq_true.1 inits_straight _ hx
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, Nat.beq_eq] at hin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hp1⟩, hp2⟩, ho1⟩, ho2⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hl⟩ := hin
  refine ⟨hs, hst, hp1, hp2, ho1, ho2, ⟨hn1, hn2⟩, ⟨hn3, hn4⟩, ?_⟩
  split at hl
  · rename_i a n h
    rw [Bool.and_eq_true] at hl
    exact ⟨a, n, h, hl⟩
  · cases hl
theorem inits_role : (inits.all fun (p, _) => Nat.beq (roleAt p) 48) = true := by decide +kernel

namespace World

theorem po {e e' : W.E} {t : Thread k} {i i' j j' : Nat} {y y' : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) (h' : W.H.ev e' = .own t (t, i') j' y') (hlt : i < i' ∨ i = i' ∧ j < j') : W.H.po e e' := by
  obtain ⟨_, _, _, _, hro, -⟩ := id W.he
  exact Prog.po_own hro h h' hlt

/-- What an ordinary event does before another of its thread. -/
theorem path {e e' : W.E} {t : Thread k} {i i' j j' : Nat} {y y' : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) (h' : W.H.ev e' = .own t (t, i') j' y') (hlt : i < i' ∨ i = i' ∧ j < j') (a : W.H.tcgen05 e = false) (b : W.H.tcgen05 e' = false) : W.H.BasePath e e' :=
  (CausalPo.ordinary (po h h' hlt) a b).base

theorem thread (W : World k d C) (c w l : Nat) (hc : c < 148) (hw : w < 16) (hl : l < 32) : ∃ u : Thread k, u.1.val = c ∧ wp u = w ∧ ln u = l :=
  ⟨(⟨c, by rw [W.set.nctas]; exact hc⟩, ⟨32 * w + l, by rw [W.set.nthreads]; omega⟩), rfl, by change (32 * w + l) / 32 = w; omega, by change (32 * w + l) % 32 = l; omega⟩

/-- **The lane elected goes straight on.** -/
theorem goes_on {t : Thread k} {j K p I : Nat} (ok : soleOk K p = true) (hs : straightOk K p = true) (hI : I < (W.runs t).length) (hpI : p ≤ W.pc t I) (hj : W.pc t j = K) (hjI : j ≤ I) (hc : W.Clean t (j + 1)) (hl : W.ρ t (j + 1) (ans K 0) = ln t) (hKp : K + 1 < p) : ∀ m ≤ p - K, j + m ≤ I ∧ W.pc t (j + m) = K + m := by
  have T := W.way t
  unfold soleOk at ok
  split at ok
  · rename_i x c m0 c' a hK hK1
    simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, t0, h3, h4⟩, h5⟩, h6⟩, h7⟩ := ok
    obtain rfl := Nat.beq_eq.symm ▸ h2
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    match m, ih, hm with
    | 0, _, _ => exact ⟨hjI, hj⟩
    | m + 1, ih, hm =>
      obtain ⟨i1, i2⟩ := ih m (by omega) (by omega)
      have hne : j + m ≠ I := by rintro rfl; rw [i2] at hpI; omega
      refine ⟨by omega, ?_⟩
      have hs := List.all_eq_true.1 hs m (List.mem_range.2 (by omega))
      have hlen : W.pc t (j + m + 1) ≠ len := by
        intro h
        exact absurd h (Nat.ne_of_lt (T.pc_lt (i := j + m + 1) (by omega)))
      change W.pc t (j + m + 1) = K + (m + 1)
      split at hs
      · rename_i q u hB
        rw [Option.any_eq_true] at hs
        obtain ⟨tq, h8, h9⟩ := hs
        have h9 := sameT_eq h9
        subst h9
        have hm2 : 2 ≤ m := by
          by_contra h
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl
          · rw [Nat.add_zero, hK] at hB; cases hB
          · rw [hK1] at hB; cases hB
        obtain ⟨h10, h11⟩ := mark (j := j) (by omega) hj (ih 1 (by omega) (by omega)).2 hc hK hK1 (by rintro rfl; rw [Nat.beq_refl] at h1; cases h1) h3 h4
        rw [← h10, hl, ite_eq_left rfl] at h11
        have h12 := T.hold_ans (K := K + 1) (k := 0) (i := j + 1 + 1) (j := j + m) (by decide) (by omega) (by omega) (by omega) (fun q h13 h14 => by
          have := (ih (q - j) (by omega) (by omega)).2
          rw [show j + (q - j) = q by omega] at this
          change W.pc t q ≠ K + 1; rw [this]; omega)
        rw [h11] at h12
        have N := T.nx (i := j + m) (by omega)
        obtain ⟨v, h13, h14, -⟩ := N.branch ((congrArg line i2).trans hB)
        have h15 := N.on.2 (by rw [show (W.st t (j + m)).pc = K + m from i2]; exact h8)
        rw [h13] at h15
        have h16 : v = 0 := by
          rw [Option.some.inj h15]
          simp only [Term.eval, op_eq, h12]
          decide
        rw [h16] at h14
        change (W.st t (j + m + 1)).pc = _
        rw [h14, ite_eq_right (by simp), show (W.st t (j + m)).pc = K + m from i2]; rfl
      · rename_i heq
        rw [decide_eq_true_eq] at hs
        rcases T.goes (i := j + m) (by omega) with h8 | ⟨h8, -⟩
        · exact absurd h8 hlen
        · rw [show (W.st t (j + m)).pc = K + m from i2, heq, hs, List.mem_singleton] at h8
          exact h8
  · cases ok

/-- Where a thread of warp 2 elects: its fourth meeting. -/
theorem elect_level {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = 158) (hw : wp t = 2) : W.Clean t (j + 1) ∧ Early t (W.st t j).meets ∧ (W.st t j).meets = 3 := by
  have hb := before242 (i := j) hj.le (by rw [hpc]; decide)
  have h1 : W.Clean t (j + 1) := (dawn_good (i := j + 1) (by omega) hp (fun m hm => hb m (by omega))).1
  have h2 := (dawn_good (i := j) hj.le (hp.mono (by omega)) (fun m hm => hb m (by omega))).2
  have h3 := potR_at (first_level W) (i := j) hj.le (hp.mono (by omega)) (a := 3) (by rw [hpc]; decide) (by rw [hw, hpc]; decide)
  have h4 : (W.st t j).meets = 3 := by rw [h3] at h2; omega
  exact ⟨h1, by unfold Early; rw [h4, hw]; decide, h4⟩

/-- What a line that sets up a barrier leaves. -/
theorem init_at {u : Thread k} {i p o n0 n1 : Nat} (hx : (p, o, n0, n1) ∈ inits) (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = p) :
    wp u = 2 ∧ ∃ n : MbCount, n.1 = (if u.1.val % 2 = 0 then n0 else n1) ∧ (W.runs u)[i] = ⟨[[.acc ⟨mb u.1 o, .fresh n⟩]], []⟩ := by
  have hro := List.all_eq_true.1 inits_role _ hx
  rw [Nat.beq_eq] at hro
  obtain ⟨hs, hst, hp1, hp2, ho1, ho2, ⟨hn1, hn2⟩, ⟨hn3, hn4⟩, a', n', hlp, hl⟩ := init_facts hx
  clear hx
  have N := W.nx (List.getElem?_eq_getElem hi)
  refine ⟨?_, ?_⟩
  · have h := role hi hp (by omega)
    rw [hpc, hro] at h
    have h1 := rk_lt u; have h2 := W.wp_lt u
    have : ∀ w < 16, ∀ r < 2, (48 : Nat).testBit (2 * w + r) = true → w = 2 := by decide
    exact this _ h2 _ h1 h
  have hl' : line (W.st u i).pc = (none, .mbInit a' n') := (congrArg line hpc).trans hlp
  have v1 := val hi hp hpc (by omega) _ _ hl.1 (fun _ => rfl)
  have v2 := val hi hp hpc (by omega) _ _ hl.2 (fun _ => rfl)
  have hmb := mb_own W.set u (o := o) ho2 ho1
  obtain ⟨cnt0, hcnt, hcn⟩ : ∃ n : MbCount, mbCount ((bif Nat.beq (rk u) 0 then n0 else n1) % 2 ^ 32) = some n ∧ n.1 = if u.1.val % 2 = 0 then n0 else n1 := by
    have : (bif Nat.beq (rk u) 0 then n0 else n1) = if u.1.val % 2 = 0 then n0 else n1 := by
      rcases (show rk u = 0 ∨ rk u = 1 by unfold rk; omega) with h | h <;> rw [h] <;> unfold rk at h <;> rw [h] <;> rfl
    rw [this, Nat.mod_eq_of_lt (by split <;> omega)]
    refine ⟨⟨if u.1.val % 2 = 0 then n0 else n1, by split <;> omega⟩, ?_, rfl⟩
    unfold mbCount; rw [dite_eq_left (by split <;> omega)]
  have hstep : ∀ told pick, (Instr.mbInit a' n' : Instr Nat).step (env k d u) (W.st u i) told pick = some (⟨[[.acc ⟨mb u.1 o, .fresh cnt0⟩]], []⟩, (W.st u i).adv) := fun told pick => by
    exact bind_eq v1 (bind_eq hmb (bind_eq v2 (bind_eq hcnt rfl)))
  have hv := N.takes (N.valid_of hl' (hstep ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h7⟩ := N.step_of hl' hv
  rw [hstep] at h7
  exact ⟨cnt0, hcn, (Prod.mk.inj (Option.some.inj h7)).1.symm⟩

/-- A block's barrier is set up once. -/
theorem init_once {u u' : Thread k} {i i' p o n0 n1 : Nat} (hx : (p, o, n0, n1) ∈ inits) (hu : u.1 = u'.1) (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = p) (hi' : i' < (W.runs u').length) (hp' : W.Past u' i') (hpc' : W.pc u' i' = p) : u = u' ∧ i = i' := by
  have hw := (init_at hx hi hp hpc).1
  have hw' := (init_at hx hi' hp' hpc').1
  obtain ⟨hs, -, hp1, hp2, -⟩ := init_facts hx
  clear hx
  have cl : ∀ {u : Thread k} {i : Nat}, i < (W.runs u).length → W.Past u i → W.pc u i = p → W.Clean u i := fun h1 h2 h3 => (dawn_good h1.le h2 fun m hm => before242 h1.le (by rw [h3]; omega) m hm.le).1
  have hc : W.Clean u i := cl hi hp hpc
  have hc' : W.Clean u' i' := cl hi' hp' hpc'
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := sole hi hpc hc hs
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := sole hi' hpc' hc' hs
  obtain ⟨-, b2, b3⟩ := elect_level (by omega) (hp.mono (by omega)) h3 hw
  obtain ⟨-, -, b3'⟩ := elect_level (by omega) (hp'.mono (by omega)) g3 hw'
  have : u = u' := same_lane W ⟨hu, hw.trans hw'.symm⟩ (sole_led hi hpc hc hs) (sole_led hi' hpc' hc' hs)
  subst this
  refine ⟨rfl, ?_⟩
  have zero : ∀ {j : Nat}, j < (W.runs u).length → W.Past u j → W.pc u j = 158 → cnt (W.st u) 158 j = 0 := fun h1 h2 h3 => by
    have h10 := potR_at (W := W) (t := u) (v158 _ (by have := rk_lt u; rw [hw]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) h1.le h2 (a := 0) (by rw [h3]; decide) (by rw [h3]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h10; omega
  have := (W.way u).visit_eq h3 g3 ((zero (by omega) (hp.mono (by omega)) h3).trans (zero (by omega) (hp'.mono (by omega)) g3).symm)
  omega

/-- **A block's barriers are set up before what follows the opening**, by its warp 2's elected lane. -/
theorem inited {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 242 ≤ W.pc t i) {c : Nat} (hc : ld c = ld t.1) {p o n0 n1 : Nat} (hx : (p, o, n0, n1) ∈ inits) :
    ∃ (u : Thread k) (iz : Nat) (z : W.E) (n : MbCount), u.1.val = c ∧ wp u = 2 ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev z = .own u (u, iz) 0 (.acc ⟨mb c o, .fresh n⟩) ∧ n.1 = (if c % 2 = 0 then n0 else n1) ∧
      ∃ (b : W.E) (ib : Nat) (v' : Val), ib < i ∧ W.pc t ib = 241 ∧ W.H.ev b = .own t (t, ib) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v'⟩) ∧ W.H.BasePath z b := by
  have hc1 : c < 148 := by have := W.set.cta t; unfold ld at hc; omega
  obtain ⟨hs, hst, hp1, hp2, ho1, ho2, ⟨hn1, hn2⟩, ⟨hn3, hn4⟩, -⟩ := init_facts hx
  -- a thread of the warp that has come to the round, and its election
  have came : ∀ l < 32, ∃ (u : Thread k) (a b : W.E) (iu it j : Nat) (v v' : Val), u.1.val = c ∧ wp u = 2 ∧ ln u = l ∧ it < i ∧ W.pc u iu = 240 ∧ W.pc t it = 241 ∧ W.H.ev a = .own u (u, iu) 2 (.acc ⟨[.cround (ld t.1) 1], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none v⟩) ∧
      W.H.ev b = .own t (t, it) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v'⟩) ∧ W.H.BasePath a b ∧ iu < (W.runs u).length ∧ W.Past u iu ∧ j < iu ∧ W.pc u j = 158 := by
    intro l hl32
    obtain ⟨u, h1, h2, h3⟩ := thread W c 2 l hc1 (by decide) hl32
    obtain ⟨a, b, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned he h (u := u) (by rw [h1]; exact hc)
    have hpa := past_of h7
    have hiu : iu < (W.runs u).length := by obtain ⟨i', n, rc, g1, g2, -⟩ := own_pos h7; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
    have h10 := potR_at (W := W) (t := u) (v158 _ (by have := rk_lt u; rw [h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hiu.le hpa (a := 1) (by rw [h5]; decide) (by rw [h5]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h10
    obtain ⟨j, h11, h12, -, -⟩ := (W.way u).last_visit (K := 158) (i := iu) (n := 0) (by omega)
    exact ⟨u, a, b, iu, it, j, v, v', h1, h2, h3, h4, h5, h6, h7, h8, h9, hiu, hpa, h11, h12⟩
  obtain ⟨u0, _, _, iu0, _, j0, _, _, a1, a2, -, -, a7, -, -, -, -, a3, a4, a5, a6⟩ := came 0 (by decide)
  obtain ⟨b1, b2, b3⟩ := elect_level (by omega) (a4.mono (by omega)) a6 a2
  have nxt : ∀ {u : Thread k} {j iu : Nat}, iu < (W.runs u).length → j < iu → W.pc u j = 158 → W.pc u (j + 1) = 159 := fun {u j iu} h1 h2 h3 => by
    rcases (W.way u).goes (i := j) (by omega) with h4 | ⟨h4, -⟩
    · exact absurd h4 (Nat.ne_of_lt ((W.way u).pc_lt (i := j + 1) (by omega)))
    · rw [show (W.st u j).pc = 158 from h3] at h4
      exact List.mem_singleton.1 (show W.pc u (j + 1) ∈ [159] from h4)
  obtain ⟨u, a, b, iu, it, j1, v, v', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := came (led k d u0) (W.led_lt u0)
  obtain ⟨d1, d2, d3⟩ := elect_level (by omega) (c11.mono (by omega)) c13 c2
  have hm : Mate u0 u := ⟨Fin.ext (a1.trans c1.symm), a2.trans c2.symm⟩
  have hj1 : j1 + 1 < iu := by
    by_contra h
    have : iu = j1 + 1 := by omega
    rw [this, nxt (this ▸ c10) c12 c13] at c5; cases c5
  obtain ⟨_, _, _, _, _, g1, g2, g3, g4, g5⟩ := sole_lines hs
  have hln : W.ρ u (j1 + 1) (ans 158 0) = ln u := by rw [(mark (by omega) c13 (nxt c10 c12 c13) d1 g1 g2 g3 g4 g5).1, ← W.led_mate hm, c3]
  obtain ⟨e1, e2⟩ := goes_on hs hst c10 (by rw [c5]; omega) c13 c12.le d1 hln (by omega) (p - 158) (le_refl _)
  rw [show 158 + (p - 158) = p by omega] at e2
  have hne : j1 + (p - 158) < iu := lt_of_le_of_ne e1 fun h => by rw [h, c5] at e2; omega
  generalize j1 + (p - 158) = iz at e2 hne
  have hiz : iz < (W.runs u).length := by omega
  have hpz : W.Past u iz := c11.mono hne.le
  obtain ⟨-, cnt0, hcn, hrc⟩ := init_at hx hiz hpz e2
  rw [c1] at hcn
  obtain ⟨z, hz⟩ := c11 iz hne ((own_of (List.getElem?_eq_getElem hiz)).2 (by rw [hrc]; rfl) : ownAt W.runs u iz 0 0 = some (.acc ⟨mb u.1 o, .fresh cnt0⟩))
  refine ⟨u, iz, z, cnt0, c1, c2, e2, hiz, hpz, by rw [hz, c1], hcn, b, it, v', c4, c6, c8, ?_⟩
  exact (path hz c7 (.inl hne) (by simp [Exec.tcgen05, hz]) (by simp [Exec.tcgen05, c7])).trans c9

end World
end Lachesis.MegaMoe
