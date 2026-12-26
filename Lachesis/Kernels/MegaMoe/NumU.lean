import Kernels.MegaMoe.NumT
import Kernels.MegaMoe.EpiB1
import Kernels.MegaMoe.LackR6

/-! # What a lane has reckoned, and what its warp has told it -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i i' : Nat}

theorem low_eval (x : Term) (ρ : Valuation) : (lowT' x).eval ρ = lowUp (x.eval ρ) := by
  unfold lowT' lowUp; simp only [Term.eval, op_shl 32 _ 16 (by decide) (by decide)]; omega
theorem high_eval (x : Term) (ρ : Valuation) : (highT' x).eval ρ = highUp (x.eval ρ) := by
  unfold highT' highUp; simp only [Term.eval, op_and]
  generalize x.eval ρ = n
  have h : n &&& 4294901760 = n / 2 ^ 16 % 2 ^ 16 * 2 ^ 16 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h : 16 ≤ j
    · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]; exact Bool.and_comm _ _
    · simp [h]
  rw [h]; omega
theorem pack_eval (x y : Term) (ρ : Valuation) : (packT x y).eval ρ = cat 32 (y.eval ρ) (x.eval ρ) := rfl

theorem inside_iff {g : Piece} {p : Nat} (h : inside g p = true) : g.lo ≤ p ∧ p < g.hi ∧ p ∉ skipL g.lo := by
  unfold inside at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, fun h1 => by rw [inB_iff.2 h1] at h; exact absurd h.2 (by decide)⟩

/-- **What a lane has at the end of a half**: the numbers between, from its own loads and the weights it heard. -/
theorem makes {g : Piece} (hg : g ∈ pieces) {h : Half} (hh : h = g.h0 ∨ h = g.h1) (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : h.byWeight < W.pc t i) (h2 : W.pc t i < g.hi) :
    Makes (W.ρ t i (ans h.ld 0)) (W.ρ t i (ans h.ld 1)) (W.ρ t i (ans h.ld 2)) (W.ρ t i (ans h.ld 3)) (W.ρ t i (ans g.w0 0)) (W.ρ t i (ans g.w1 0)) (W.ρ t i (ans h.byWeight 0)) := by
  have ok := List.all_eq_true.1 halves_ok g hg
  rw [Bool.and_eq_true] at ok
  have ok : h.ok g h.byWeight = true := by rcases hh with rfl | rfl <;> [exact ok.1; exact ok.2]
  unfold Half.ok at ok
  rw [Bool.and_eq_true] at ok
  have R := ramps g hg
  have alu : ∀ {p o ts}, (p, o, ts) ∈ h.alus g.w0 g.w1 → o.gives (ts.map (Term.eval (W.ρ t i))) (W.ρ t i (ans p 0)) = true := fun {p o ts} hm => by
    have := List.all_eq_true.1 ok.1 _ hm
    rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
    obtain ⟨a, -, c⟩ := inside_iff this.1.1
    exact said R this.1.2 a c hi hp (by omega) h2
  have apx : ∀ {p f x}, (p, f, x) ∈ h.apxs → Float.Holds f true [x.eval (W.ρ t i)] (W.ρ t i (ans p 0)) := fun {p f x} hm => by
    have := List.all_eq_true.1 ok.2 _ hm
    rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
    obtain ⟨a, -, c⟩ := inside_iff this.1.1
    exact said_apx R this.1.2 a c hi hp (by omega) h2
  have a1 := alu (.head _)
  have a2 := alu (.tail _ (.head _))
  have a3 := alu (.tail _ (.tail _ (.head _)))
  have a4 := alu (.tail _ (.tail _ (.tail _ (.head _))))
  have a5 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have a6 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have a7 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have a8 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have a9 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have b1 := apx (.head _)
  have b2 := apx (.tail _ (.head _))
  have b3 := apx (.tail _ (.tail _ (.head _)))
  have b4 := apx (.tail _ (.tail _ (.tail _ (.head _))))
  simp only [List.map_cons, List.map_nil, low_eval, high_eval, pack_eval, Term.eval] at a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5, b1, b2, a6, b3, b4, a7, a8, a9⟩

/-! ## A lane in a task -/

/-- Thread `u` at record `i` is lane `l` of warp `w` of block `c`, with `T` tasks behind its block. -/
structure Here (W : World k d C) (c w l T : Nat) (u : Thread k) (i : Nat) : Prop where
  cta : u.1.val = c
  warp : wp u = w
  lane : ln u = l
  lt : i < (W.runs u).length
  past : W.Past u i
  task : tk W u i = T
/-- **What line `p` gave there**, as its `n`-th number. -/
def Got (W : World k d C) (c w l T p n x : Nat) : Prop := ∃ u i, Here W c w l T u i ∧ W.pc u i = p ∧ x = W.ρ u (i + 1) (ans p n)

variable {c w l T : Nat}

theorem Here.got {g : Piece} (hg : g ∈ pieces) (H : Here W c w l T u i) {p : Nat} (hp : inside g p = true) (h1 : p < W.pc u i) (h2 : W.pc u i < g.hi) (n : Nat) (hn : n < 8) : Got W c w l T p n (W.ρ u i (ans p n)) := by
  obtain ⟨a, b, c'⟩ := inside_iff hp
  obtain ⟨j, g1, g2, g3⟩ := climb (ramps g hg) a c' H.lt.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hgh : g.hi ≤ 4852 := by have : ∀ g ∈ pieces, g.hi ≤ 4852 := by decide
                               exact this g hg
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := (region hj g2 g3 (by omega) m m1 m2).2
    have h4 : ∀ q ∈ barLs 2, 4852 < q := by decide
    have := h4 _ m3; change 4852 < W.pc u m at this; omega
  refine ⟨u, j, ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩, g2, ?_⟩
  exact (W.way u).hold_ans hn (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ p; omega

/-- In one task a line gives a lane one number. -/
theorem Got.one {p n x y : Nat} (hs : (tab segT p).isSome) (ho : within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false) (ht : within tailL p = false) (h : Got W c w l T p n x) (h' : Got W c w l T p n y) : x = y := by
  obtain ⟨u, i, H, h1, rfl⟩ := h
  obtain ⟨u', i', H', h1', rfl⟩ := h'
  obtain rfl : u = u' := (show Mate u u' from ⟨Fin.ext (H.cta.trans H'.cta.symm), H.warp.trans H'.warp.symm⟩).eq (H.lane.trans H'.lane.symm)
  obtain rfl := once H.lt H'.lt h1 h1' hs ho ht (H.task.trans H'.task.symm)
  rfl
theorem inside_seg {g : Piece} (hg : g ∈ pieces) {p : Nat} (hp : inside g p = true) : (tab segT p).isSome ∧ within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false ∧ within tailL p = false := by
  have h : ([(2985, 3578), (3627, 4213), (4262, 4852)].all fun (a, b) => (List.range (b - a)).all fun j => (tab segT (a + j)).isSome && !within [(3590, 3612), (4223, 4246), (4862, 4885)] (a + j) && !within tailL (a + j)) = true := by decide +kernel
  have h1 : (pieces.all fun g => [(2985, 3578), (3627, 4213), (4262, 4852)].any fun x => decide (x = (g.lo, g.hi))) = true := by decide +kernel
  obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 g hg)
  have := List.all_eq_true.1 h x h2
  rw [of_decide_eq_true h3] at this
  obtain ⟨a, b, -⟩ := inside_iff hp
  have := List.all_eq_true.1 this (p - g.lo) (List.mem_range.2 (by omega))
  rw [show g.lo + (p - g.lo) = p by omega] at this
  simpa only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] using this

open Classical in
/-- That number; 0 if the lane has not been there. -/
noncomputable def word (W : World k d C) (c w l T p n : Nat) : Nat := if h : ∃ x, Got W c w l T p n x then h.choose else 0
theorem word_of {g : Piece} (hg : g ∈ pieces) {p n x : Nat} (hp : inside g p = true) (h : Got W c w l T p n x) : word W c w l T p n = x := by
  have h1 : ∃ x, Got W c w l T p n x := ⟨x, h⟩
  unfold word; rw [dite_eq_left h1]
  obtain ⟨a, b, c'⟩ := inside_seg hg hp
  exact Got.one a b c' h1.choose_spec h

/-! ## The shuffles -/

theorem fly_src : ∀ l < 32, ∀ d ∈ [4, 8, 16], (shflSrc .bfly l d 31).1 % 32 = l ^^^ d := by decide +kernel

/-- **A butterfly shuffle** tells what the lane across has, at the same line of the same task. -/
theorem flown {p d' q : Nat} (h : flyOk p d' q = true) (hd' : d' ∈ [4, 8, 16]) (ht : together p = true) (H : Here W c w l T t i) (hpc : W.pc t i = p) (hd : W.Done t i) :
    ∃ u i', Here W c w (l ^^^ d') T u i' ∧ W.pc u i' = p ∧ W.ρ t (i + 1) (ans p 0) = W.ρ u i' (ans q 0) % 2 ^ 32 := by
  have hi := H.lt; have hp := H.past
  unfold flyOk at h
  split at h
  swap; · cases h
  rename_i x y a d0 m hl0
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨rfl, hxy⟩, h3⟩ := h
  have hxp : x ≠ y := fun h => by rw [h, Nat.beq_refl] at hxy; cases hxy
  split at h3
  swap; · cases h3
  rename_i ta hta
  have hl : line (W.pc t i) = (none, .shfl .bfly x y a (.imm d0) (.imm 31) m) := (congrArg line hpc).trans hl0
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨q0, hvb, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vc, hvc, hs⟩ := hs
  cases hvb; cases hvc
  obtain ⟨u0, h1, h2, h3'⟩ := meet_gives (by fullmask) hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k d t).lane.val < 32 := (env k d t).lane.isLt
  have hsrc : (shflSrc .bfly (env k d t).lane d0 31).1 % 32 = ln t ^^^ d0 := fly_src _ hln d0 hd'
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3' h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpu : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .shfl .bfly x y a (.imm d0) (.imm 31) m) := by rw [hpu]; exact hl
  have g10 := g9 (by rw [hlu]; rfl)
  rw [hlu] at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  obtain rfl : ta = tm := by rw [show (W.st u i').pc = p from hpu.trans hpc, hta] at h5; exact Option.some.inj h5
  have hm : Mate t u := ⟨g1.symm, g2.symm⟩
  have hsame := (((prem W).meet hm hi hiu hp g5 (W.clean hp) (W.clean g5) (by rw [hl]; rfl) (by rw [hlu]; rfl) trivial g6.symm)).1
  have hT : tk W t i = tk W u i' := by
    have h7 : ∀ K ∈ barLs 2, together K = true := by decide +kernel
    exact Nat.le_antisymm (cntL_les (by decide) fun K hK => (hsame.1.cnt K (h7 K hK)).le) (cntL_les (by decide) fun K hK => (hsame.1.cnt K (h7 K hK)).ge)
  refine ⟨u, i', ⟨(congrArg Fin.val g1).trans H.cta, g2.trans H.warp, by rw [show ln u = _ from g3.trans hsrc, H.lane], hiu, g5, hT.symm.trans H.task⟩, hpu.trans hpc, ?_⟩
  have e1 := (W.way t).gave hi (k := 0) (r := x) (by rw [show line (W.st t i).pc = _ from hl]; rfl) (by decide)
  rw [show (W.st t i).pc = p from hpc] at e1
  rw [e1, h2]
  simp only [argOf, h6, Option.map_some, Option.some.injEq] at g10
  simp only [set_regs, hxp, ite_false, ite_true, Option.getD_some]
  rw [← g10, ← strip_eval, sameT_eq h3]; rfl
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.flown
#print axioms Lachesis.MegaMoe.Num.makes
