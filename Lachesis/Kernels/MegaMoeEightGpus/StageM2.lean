import Kernels.MegaMoeEightGpus.LoadM
import Kernels.MegaMoeEightGpus.Farewell
import Kernels.MegaMoeEightGpus.PlacesA

/-! # What the rings of the matrix work bring to a block falls into its life

An arrival at the word of a pair's first block is its thread's own, and before the farewell; the matrix unit's signals to the second are waited for there: a stage's by the tokens' loader six steps on, an accumulator's by the epilogue in the round. -/

namespace Lachesis.Exec.Ring2
open Plan (Reading)

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E} {w : W} {a e z : E}

/-- As `Ring.Plan.Word.guarded`. -/
theorem Plan.Word.guarded (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) {l : I.Loc} {done : Prop} (hz : ∃ t r k fp c, G.ev z = .own t r k (.acc ⟨fp, .fresh c⟩)) (hl : G.In z l) (hn : (P.mode w 0).named = false)
    (uses : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → e = z ∨ G.Reads e ∧ G.obj e ∧ G.SameFp e z ∧
      (G.Writes e ∨ (∃ c, Acquire G e (.parity c)) ∨ ∃ t r k fp sem odd v, G.ev e = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)))
    (init : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false) (sp : G.space l ≠ .local) (life : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e) : G.Protected l done := by
  have zi : ¬G.IsInit z := by obtain ⟨_, _, _, _, _, hz⟩ := hz; exact not_init_own hz
  have arr {e} (hi : ¬G.IsInit e) (hwr : G.Writes e) (he : G.In e l) : e = z ∨ P.Arr w e := by
    rcases hw.cover e hwr ⟨l, he, hl⟩ (H.earlier h e) with ⟨h1, -⟩ | h1
    · exact (hi h1).elim
    · exact h1
  have first {b} (hb : ¬G.IsInit b) (hm : G.IsMemOp b) (hbl : G.In b l) (hne : b ≠ z) : G.Cause z b := by
    obtain ⟨h1, h2, h3, -⟩ := (uses hb hm hbl).resolve_left hne
    exact (hw.first b h1 (.inl h2) h3 hb).resolve_left zi
  refine ⟨fun {a b} hne hwr hm hi hi' ha hb _ => ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => sp, life, ?_⟩
  · by_cases ea : a = z
    · subst ea; exact .inr (.inl (first hi' hm hb (Ne.symm hne)))
    by_cases eb : b = z
    · subst eb; exact .inr (.inr (.inl (first hi (.inr hwr) ha hne)))
    obtain ⟨-, h2, h3, -⟩ := (uses hi (.inr hwr) ha).resolve_left ea
    obtain ⟨-, g2, g3, -⟩ := (uses hi' hm hb).resolve_left eb
    exact .inl (.inr ⟨h2, g2, fun l => (h3 l).trans (g3 l).symm⟩)
  · intro r _ hr hi ho hrl _ _
    rcases uses hi (.inl hr) hrl with rfl | ⟨-, h2, -⟩
    · exact (hw.fresh hr).elim
    · rw [h2] at ho; cases ho
  · intro _ e hi hm he op hop
    rcases uses hi hm he with rfl | ⟨h1, h2, h3, h4 | ⟨c, h4⟩ | ⟨_, _, _, _, _, _, _, h4⟩⟩
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [acc?, hz, Option.mem_def, Option.some.injEq] at hop
      subst hop; rfl
    · rcases arr hi h4 he with rfl | ⟨m, p, ha⟩
      · exact (hw.fresh h1).elim
      · exact ((H.good h e).arr ha).defined op hop
    · exact (h4.returns h).defined op hop
    · exact H.test_defined h hw hn h3 h4 op hop
  · intro a b hco _ ho hb hi ha hbl
    rcases uses hi (.inr hb.1) hbl with rfl | ⟨h1, -⟩
    · by_cases hai : G.IsInit a
      · rw [init hai ha] at ho; cases ho
      rcases arr hai (h.wf.co_wf _ _ hco).1 ha with rfl | h1
      · exact h.wf.co_irrefl _ hco
      · exact h.co_cycle hco (hw.init_co H h h1)
    · exact hb.2 h1
  · intro _ _ a hwr hi ha _
    rcases arr hi hwr ha with rfl | ⟨m, p, h1⟩
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [wv, hz, acc?, Option.some.injEq]; rfl
    · obtain ⟨n, T, hh⟩ := ((H.good h a).arr h1).history
      rw [hh.value]
      cases P.mode w n <;> rfl
end Lachesis.Exec.Ring2

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- The lines at which the relay arrives at the first block's words. -/
def relayF : List Nat := [2531, 2558, 2585, 2612]
def nineT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2626, 0)]
theorem nine_pot : ∀ q < tlen, potOk (tab nineT) ((barLs 9).map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)
theorem relay_text : ∀ p ∈ relayF, (120 ≤ p ∧ p < 6503) ∧ p ∉ barLs 9 ∧ tab nineT p = some 0 := by decide +kernel
def aftT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5788, 0), (5788, 6483, 1), (6492, 6502, 0)]
theorem aft_pot : ∀ q < tlen, potOk (tab aftT) [(5787, 1)] q = true := tab_ok (by decide +kernel)
def backT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5778, 0), (6492, 6502, 0)]
theorem back_pot : ∀ q < tlen, potOk (tab backT) [(5777, 1)] q = true := tab_ok (by decide +kernel)
theorem back_text : ∀ p ∈ backL, (120 ≤ p ∧ p < 6503) ∧ p ≠ 5777 ∧ tab backT p = some 0 := by decide +kernel
theorem aft_ways : ((List.range 16).all fun w => (List.range 2).all fun r => !Nat.ble 8 w || (predR (2 * w + r) 6486).all fun p => Nat.blt p tlen && !Nat.beq p 5787 && decide (tab aftT p = some 1)) = true := by decide +kernel
/-- The tokens' loader's last six waits. -/
def lateW : List Nat := [1233, 1243, 1253, 1263, 1273, 1283]
def lateT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1092, 0), (1211, 1234, 0), (1234, 1244, 1), (1244, 1254, 2), (1254, 1264, 3), (1264, 1274, 4), (1274, 1284, 5), (1284, 1288, 6), (1288, 1450, 0)]
theorem lateW_pot : ∀ q < tlen, potOk (tab lateT) (lateW.map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)
theorem la_ways : ∀ r < 2, (predR (2 * 4 + r) 6486).all (fun p => Nat.blt p tlen && !(stLs 4 0).any (Nat.beq p) && decide (tab lateT p = some 6)) = true ∧ within (byeOf 4 r).S 6486 = true ∧ (byeOf 4 r).b = 1226 := by decide +kernel
theorem end_lines : within preL 1226 = true ∧ tab lateT 1226 = some 0 ∧ tab (loadsOf 4 0).T 1226 = some 0 ∧ within (byeOf 6 0).D 2255 = true ∧ within (byeOf 6 0).D 2352 = true ∧ within (byeOf 6 0).D 2364 = true ∧ tab (loadsOf 6 0).T 2255 = some 0 ∧ tab (loadsOf 6 0).T 2352 = some 0 ∧ tab (loadsOf 6 0).T 2364 = some 0 := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

namespace World

/-- An update's thread is of the block that it acts for. -/
theorem hit_origin {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) : W.H.originCta a = (k.κ.val, t.1.val) := by
  obtain ⟨j, y, hroot⟩ := h.root
  rcases h.upd with ⟨rfl, _, _, _, h2, -⟩ | ⟨v, h2⟩
  · unfold Exec.originCta; rw [h2]; exact cta_own h2
  · unfold Exec.originCta; rw [h2]; exact cta_own hroot
/-- What issued an update, or made it. -/
theorem hit_root {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) : a = i0 ∨ W.H.issueOf a = some i0 := by
  rcases h.upd with ⟨h, -⟩ | ⟨v, h⟩
  · exact .inl h
  · exact .inr (by simp [Exec.issueOf, h])

/-- **A thread of the epilogue exits behind the farewell.** -/
theorem exit_aft {u : Thread k} (hw : 8 ≤ wp u) {m : Nat} (hm : m < (W.runs u).length) (hp : W.Past u m) (h8 : W.pc u m = 6486) : Aft W u m := by
  obtain ⟨m, rfl, h10⟩ := end_line hm hp h8
  have h11 := List.all_eq_true.1 (List.all_eq_true.1 aft_ways (wp u) (List.mem_range.2 (W.wp_lt u))) (rk u) (List.mem_range.2 (rk_lt u))
  rw [Bool.or_eq_true, Bool.not_eq_true', ble_dec, decide_eq_false_iff_not] at h11
  have h12 := List.all_eq_true.1 (h11.resolve_left fun h => h hw) _ h10
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h12
  have h13 := (W.way u).pot aft_pot (i := m) (by omega) h12.1.1 h12.2
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h13
  refine .inr ⟨hw, ?_⟩
  rw [cnt, ite_eq_right (by exact h12.1.2)]; omega

theorem relay_fore {t : Thread k} {i : Nat} (hw : wp t = 6) (hi : i < (W.runs t).length) (h : W.pc t i ∈ relayF) : Fore W t i := by
  obtain ⟨h1, h2, h3⟩ := relay_text _ h
  have h4 := (W.way t).pot nine_pot hi.le (by change W.pc t i < tlen; unfold tlen; omega) h3
  rw [← lap_weigh (by decide)] at h4
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact ⟨by omega, h2⟩
theorem back_fore {t : Thread k} {i : Nat} (hw : 8 ≤ wp t) (hi : i < (W.runs t).length) (h : W.pc t i ∈ backL) : Fore W t i := by
  obtain ⟨h1, h2, h3⟩ := back_text _ h
  have h4 := (W.way t).pot back_pot hi.le (by change W.pc t i < tlen; unfold tlen; omega) h3
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨by omega, h2⟩

/-- **What a wait of block `c` has heard falls into the block's life**, for the wait's thread exits after it. -/
theorem life_heard {t v : Thread k} {i j jq jw m qz : Nat} {y : Ev Loc} {a e0 q z : W.E} {l : List Loc} {sm : Strength Rd} {cd : Cond} {x : Val} (h0 : W.H.ev e0 = .own t (t, i) j y) (h120 : 120 ≤ W.pc t i ∧ W.pc t i < 6503) (hl : ld v.1 = ld t.1) (h : a = e0 ∨ W.H.issueOf a = some e0)
    (hq : W.H.ev q = .own v (v, jq) jw (.acc ⟨l, .read sm (.wait cd) x⟩)) (hb : W.H.Before a q) (hz : W.H.ev z = .own v (v, m) qz .exit) (hlt : jq < m) : W.H.InLifetime (k.κ.val, v.1.val) a := by
  obtain ⟨o, o1, o2, o3⟩ := born h0 h120 (W.set.cta v) hl
  refine ⟨⟨o, o1, o2, .inr ?_⟩, z, ⟨_, _, _, hz⟩, cta_own hz, .inr (hb.tail (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), po hq hz (.inl hlt), .inr ⟨.inr (.inr (.inr ⟨_, _, _, hz⟩)), .inr (.inl ?_)⟩⟩)))⟩
  · rcases h with rfl | h
    · exact o3
    · exact o3.tail (.inl (.inr (.inl h)))
  · rintro ⟨h1, -⟩; simp [Exec.Writes, Exec.acc?, hz] at h1

variable (B : Begins W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all)
include B hx ok hd

/-- **What a thread of the pair does before the farewell falls into the life of either block.** -/
theorem life_fore {t : Thread k} {i j c : Nat} {y : Ev Loc} {a : W.E} (h0 : W.H.ev a = .own t (t, i) j y) (h120 : 120 ≤ W.pc t i ∧ W.pc t i < 6503) (hl : ld c = ld t.1) (hf : Fore W t i) (tc : W.H.tcgen05 a = false) : W.H.InLifetime (k.κ.val, c) a := by
  have hc : c < 148 := by have := W.set.cta t; unfold ld at hl; omega
  obtain ⟨u, u1, u2, -⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, q, hz, h8⟩ := exits hx ok hd u
  obtain ⟨o, o1, o2, o3⟩ := born h0 h120 hc hl
  exact ⟨⟨o, o1, o2, .inr o3⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, u1], .inl (grid_cross (uses_all W) B h0 hz hf (exit_aft (by omega) (ev_lt hz) (past_of hz) h8) tc (by simp [Exec.tcgen05, hz])).reach⟩
end World
end Lachesis.MegaMoeEightGpus
