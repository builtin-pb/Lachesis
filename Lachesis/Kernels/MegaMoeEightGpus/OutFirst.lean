import Kernels.MegaMoeEightGpus.EpiZ2
import Kernels.MegaMoeEightGpus.EpiY
import Kernels.MegaMoeEightGpus.OutTake
import Kernels.MegaMoeEightGpus.FarewellAll
import Kernels.MegaMoeEightGpus.StageM2

/-! # The order of the results: heard, stored, told, read

A result is stored in the second epilogue: after its block's waits for all announcements, before the blocks' farewell. So it is before the word that says so to its owner (5799), before the rank leaves the call (1072), and before what the last part reads of the launch's own. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Of all lines that touch a buffer only the second epilogue's twelve stores come to the results; three stores of scales have a loose bound. -/
theorem result_lines : (allL.all fun x => Nat.ble x.2.2.2 1965103872 || Epi.outG.any (fun y => Nat.beq y.1 x.1) || midL.any (fun y => Nat.beq y.1 x.1)) = true := by decide +kernel
theorem result_forms : ∀ p ∈ Epi.outG.map (·.1), (5189 ≤ p ∧ p < 5763) ∧ ∃ a x0 x1 x2 x3, line p = (none, .st .weak .generic 4 a [x0, x1, x2, x3]) := by
  have h : ((Epi.outG.map (·.1)).all fun p => Nat.ble 5189 p && Nat.blt p 5763 && match line p with | (none, .st .weak .generic 4 _ [_, _, _, _]) => true | _ => false) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
  obtain ⟨h1, h2⟩ := this
  split at h2
  · rename_i a x0 x1 x2 x3 e; exact ⟨h1, a, x0, x1, x2, x3, e⟩
  · cases h2
theorem alias_line : line 5789 = (none, .fence .aliased) ∧ domOk 5789 [(5790, 5800)] = true := by decide +kernel

namespace World

/-- What a lane of the epilogue does after the blocks' farewell. -/
theorem epi_aft {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hw : 8 ≤ wp t) (h : 5788 ≤ W.pc t i ∧ W.pc t i < 6483) : Aft W t i := by
  have := (W.way t).pot aft_pot hi.le (a := 1) (by change W.pc t i < tlen; unfold tlen; omega) (by
    change tab _ (W.pc t i) = _
    simp only [aftT, tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1095 by omega, show ¬W.pc t i < 1107 by omega, show ¬W.pc t i < 3256 by omega, show ¬W.pc t i < 5788 by omega, show 5788 ≤ W.pc t i by omega, show W.pc t i < 6483 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  exact .inr ⟨hw, by omega⟩

/-- **What the second epilogue does comes after a wait for all announcements to its rank.** -/
theorem epi_polled {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) (hpc : 5189 ≤ W.pc t i ∧ W.pc t i < 5763) (c : W.H.tcgen05 e = false) :
    ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ W.H.BasePath p e := by
  have hi := in_run h
  have hw := epi_warp hi (past_of h) (.inl (by omega))
  have h1 := (W.way t).pot Epi.lastT1 hi.le (a := 1) (by change W.pc t i < tlen; unfold tlen; omega) (by
    change tab _ (W.pc t i) = _
    simp only [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1095 by omega, show ¬W.pc t i < 1107 by omega, show ¬W.pc t i < 3256 by omega, show ¬W.pc t i < 3279 by omega, show 3279 ≤ W.pc t i by omega, show W.pc t i < 5804 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  have hb : ∀ w < 16, 8 ≤ w → w ∈ barW 1 := by intro w h1 h2; interval_cases w <;> simp [barW]
  obtain ⟨p, h2, h3⟩ := polled_first h (hb _ (W.wp_lt t) hw) (n := 0) (by rw [cntL1]; omega) c 0
  exact ⟨W.me, 0, p, rfl, h2, h3.1⟩

/-- **A store of a result**: event `e` is record `i` of thread `t`, at a line of the second epilogue, in the buffer of rank `q`. -/
structure Gave (W : World k C) (e : W.E) (q : Nat) (t : Thread k) (i : Nat) : Prop where
  pc : W.pc t i ∈ Epi.outG.map (·.1)
  ev : ∃ z v, W.H.ev e = .own t (t, i) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k q z 4, .write .weak v⟩)

theorem gave (TN : ToldAll W) {e : W.E} {q o : Nat} (hM : W.Mine e) (hw : W.H.Writes e) (hq : q < 8) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) : ∃ t i, W.Gave e q t i := by
  have own8 : ∀ x : Arr, q ≠ tensorMem k x := fun x => by unfold tensorMem MegaMoeEightGpus.own; omega
  rcases W.touches W.cp_tails TN hM (.inr hw) hl with ⟨t, i, j, a, L, h8, -, x, hx, h1, h2, h3, h4⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, i0, b, c, ev, ev0, lt, hp, ln, ⟨v, hr⟩, site⟩ | ⟨i0, b, ev, hw', hm, site⟩
  · have h5 := List.all_eq_true.1 result_lines x hx
    simp only [Bool.or_eq_true, ble_dec, decide_eq_true_eq, List.any_eq_true, beq_dec] at h5
    rcases h5 with (h5 | ⟨y, hy, h5⟩) | ⟨y, hy, h5⟩
    · omega
    · have hpc : W.pc t i ∈ Epi.outG.map (·.1) := by rw [← h1, ← h5]; exact List.mem_map.2 ⟨y, hy, rfl⟩
      obtain ⟨-, _, _, _, _, _, hln⟩ := result_forms _ hpc
      obtain ⟨rfl, -, -, m, z, x', hm, -, -, -, -, -, rfl⟩ := st_word L.ev (.inr rfl) (by simp) (by decide) hln hq hl
      exact ⟨t, i, hpc, z, _, L.ev⟩
    · -- a scale between the products lies below
      exfalso
      obtain ⟨p, u⟩ := y
      have hpc : (W.pc t i, u) ∈ midL := by rw [← h1, ← h5]; exact hy
      have hqr : q = k.r := h2 ((by decide +kernel : ∀ x ∈ allL, midL.any (fun y => Nat.beq y.1 x.1) = true → x.2.1 = 1) x hx (List.any_eq_true.2 ⟨_, hy, by rw [beq_dec, decide_eq_true_eq]; exact h5⟩))
      subst hqr
      obtain ⟨t', i', n, kd, b, s, y, cp, P⟩ := Epi.mid_put TN (.scale t i j u a L hpc) hw
      have hr : 96 * ((wp t' - 8) / 4) + Epi.firstRow (W.pc t' i') + 32 ≤ 192 := by
        have := P.warp
        have h6 : ∀ p, Epi.firstRow p = 0 ∨ Epi.firstRow p = 32 ∨ Epi.firstRow p = 64 := fun p => by unfold Epi.firstRow; cases Nat.ble p 4055 <;> cases Nat.ble p 4601 <;> simp
        rcases h6 (W.pc t' i') with h | h | h <;> omega
      obtain ⟨a1, a2⟩ := Epi.mid_span P.kind P.tile P.slice (rk_lt t') (show y < 192 by have := P.row; omega)
      cases cp with
      | true => obtain ⟨-, ⟨z, hz, rfl⟩, -⟩ := P.copy rfl; have := (a1 hz).2; split at this <;> omega
      | false => obtain ⟨-, -, ⟨z, hz, rfl⟩, -⟩ := P.store rfl; have := (a2 hz).2; split at this <;> omega
  · exact absurd hm (own8 _)
  · exact absurd hw (by simp [Exec.Writes, Exec.acc?, ev, hr, Op.writes])
  · omega

namespace Gave
variable {e : W.E} {q : Nat} {t : Thread k} {i : Nat} (G : W.Gave e q t i)
include G
theorem at_ : 5189 ≤ W.pc t i ∧ W.pc t i < 5763 := (result_forms _ G.pc).1
theorem generic : W.H.proxy e = .generic ∧ W.H.tcgen05 e = false := by
  obtain ⟨z, v, h⟩ := G.ev
  exact ⟨proxy_own h (by simp), by simp [Exec.tcgen05, h]⟩
theorem address (hq : q < 8) : W.H.address e = some (C.buffer k.r q) := by
  obtain ⟨z, v, h⟩ := G.ev
  unfold Exec.address; rw [h]; exact bytes_name W.set hq (by decide)
/-- It is before whatever comes after the blocks' farewell. -/
theorem before (U : W.X.Each Uses) (B : Begins W) {a : W.E} {u : Thread k} {m j : Nat} {y : Ev Loc} (h : W.H.ev a = .own u (u, m) j y) (ha : Aft W u m) (c : W.H.tcgen05 a = false) : W.H.BasePath e a := by
  obtain ⟨z, v, h1⟩ := G.ev
  exact grid_cross U B h1 h (fore_epi (in_run h1) (past_of h1) (.inl (by have := G.at_; omega))) ha G.generic.2 c
end Gave

/-- **`Rooms.given`, but for whose row it is**: a store of a result is generic, after a wait for all announcements; before the word that tells the owner, by a fence for other names of the memory; and before the rank leaves the call. -/
theorem given_order (U : W.X.Each Uses) (B : Begins W) (TN : ToldAll W) {e : W.E} {q : Fin 8} {o : Nat} (hM : W.Mine e) (hw : W.H.Writes e) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) :
    W.H.proxy e = .generic ∧ (∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ W.H.BasePath p e) ∧
    ∀ {s : Fin 8}, s.val = k.r → (∀ {a}, W.X.ranks.done k.j s q a → ∃ f, (∃ t r n, W.H.ev f = .own t r n (.fence .aliased)) ∧ W.H.BaseCause e f ∧ W.H.BasePath f a) ∧ ∀ {d a}, W.X.ranks.leave k.j s d a → W.H.BaseCause e a := by
  obtain ⟨t, i, G⟩ := gave TN hM hw q.isLt ho hl
  obtain ⟨z, v, h1⟩ := G.ev
  refine ⟨G.generic.1, epi_polled h1 G.at_ G.generic.2, fun {s} hs => ?_⟩
  obtain rfl : s = W.me := Fin.ext hs
  refine ⟨fun {a} h => ?_, fun {d a} h => ?_⟩
  · obtain ⟨u, m, j, b, g1, -, g3, g4 | g4⟩ := back_is q.isLt W.set.gpu h.1 h.2.1
    · exact absurd g4.2.1 (by decide)
    have hm := in_run g1
    obtain ⟨m0, m1, m2, -⟩ := (W.way u).since_dom alias_line.2 hm.le (by rw [show (W.st u m).pc = _ from g4.1]; decide) (by rw [show (W.st u m).pc = _ from g4.1]; decide)
    have m2 : W.pc u m0 = 5789 := m2
    obtain ⟨f, hf⟩ := fence_there g1 m1 ((congrArg MegaMoeEightGpus.line m2).trans alias_line.1)
    have hft : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
    exact ⟨f, ⟨_, _, _, hf⟩, ⟨e, .refl, (G.before U B hf (epi_aft (by omega) (by omega) (by omega)) hft).along e⟩, Later.path (.inl (po hf g1 (.inl m1))) hft (Run.Act.plain h.1)⟩
  · obtain ⟨u, m, j, b, g1, g2, g3, g4⟩ := leave_is U B h
    obtain ⟨-, h8, -⟩ := at1072 U B (in_run g1) (past_of g1) g2
    refine ⟨e, .refl, (G.before U B g1 (.inl ⟨by rw [(low_warp h8).1]; decide, ?_⟩) (Run.Act.plain h.1).1).along e⟩
    exact (phase1 (in_run g1) (by rw [g2]; decide)).trans (by rw [g2]; rfl)

/-! ## The launch's own results -/

theorem Brings.dev {e i0 : W.E} {t : Thread k} {i : Nat} {c : AsyncOp} {fp : List Loc} {v : Val} (B : Brings W e t i i0 c fp v) : Dev W e t i ⟨fp, .read .weak (.feed .src) v⟩ := by
  have : ∃ dst src sz mb, MegaMoeEightGpus.line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false) := by rcases B.line with h | h <;> rw [h] <;> exact ⟨_, _, _, _, rfl⟩
  obtain ⟨dst, src, sz, mb, hl⟩ := this
  exact ⟨⟨i0, B.ev, c, B.root, copy_issue B.ev B.root hl⟩, .inl ⟨v, rfl⟩, fun l hl => by obtain ⟨δ, -, rfl⟩ := B.places l hl; exact ⟨_, _, rfl⟩⟩
theorem Brings.address {e i0 : W.E} {t : Thread k} {i : Nat} {c : AsyncOp} {fp : List Loc} {v : Val} (B : Brings W e t i i0 c fp v) {l : Loc} (hl : W.H.In e l) : W.H.address e = some (C.buffer k.r k.r) := by
  have h0 := B.places
  unfold Exec.In at hl
  rw [fp_unit B.ev] at hl
  unfold Exec.address; rw [B.ev]
  cases fp with
  | nil => cases hl
  | cons l0 fp =>
    obtain ⟨δ, -, rfl⟩ := h0 _ (.head _)
    obtain ⟨A, h1, h2, -⟩ := buffer_alloc W.set W.set.gpu
    refine (Launches.address_heap (S := k.S) (κ := k.κ.val) (g := k.g) (List.getElem?_eq_getElem k.κ.isLt) W.set.host.multi _).trans ?_
    rw [← W.set.host.buffers k.r W.set.gpu, base, h1]; rfl

/-- **A launch's own result is stored before its last part reads it** (`Rooms.results`, and for `Row`): the farewell lies between, and the copy's fence for global memory. -/
theorem results_first (U : W.X.Each Uses) (B : Begins W) (K : Experts W) (TN : ToldAll W) {a r : W.E} {o : Nat} (ha : W.Mine a) (hr : W.Mine r) (wa : W.H.Writes a) (rr : W.H.Reads r) (nr : ¬W.H.Writes r) (ho : 1965103872 ≤ o) (la : W.H.In a (buf k o)) (lr : W.H.In r (buf k o)) : W.H.Cause a r := by
  obtain ⟨u, m, G⟩ := gave TN ha wa W.set.gpu ho la
  obtain ⟨t, i, i0, c, fp, v, Br⟩ := brings K TN hr (.inl rr) nr W.set.gpu ho lr
  have hpc := Br.line
  have hi := Br.lt
  obtain ⟨j0, j1, j2, -⟩ := (W.way t).since_dom d5859 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by change W.pc t i < tlen; unfold tlen; omega)
  have j2 : W.pc t j0 = 5859 := j2
  obtain ⟨g, hg⟩ := fence_there Br.root j1 ((congrArg MegaMoeEightGpus.line j2).trans fence5859)
  have hgt : W.H.tcgen05 g = false := by simp [Exec.tcgen05, hg]
  have hit : W.H.tcgen05 i0 = false := by simp [Exec.tcgen05, Br.root, Br.plain.1]
  have hw := W.tail_warp hi.le Br.past (by omega)
  exact Br.dev.behind (f0 := a) (by rintro rfl; exact nr wa) ⟨a, .refl, .refl⟩ (.inl G.generic.1) (G.before U B hg (epi_aft (by omega) hw (by omega)) hgt) hg (by simp [Exec.issueOf, Br.ev])
    ((CausalPo.ordinary (po hg Br.root (.inl j1)) hgt hit).base) ((G.address W.set.gpu).trans (Br.address lr).symm)
end World
end Lachesis.MegaMoeEightGpus
