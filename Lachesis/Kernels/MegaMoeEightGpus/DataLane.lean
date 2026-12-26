import Kernels.MegaMoeEightGpus.DataPieces

/-! # What a lane has reckoned, and what its warp has told it -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' : Nat}

/-- Two mates of one lane number are one thread. -/
theorem same_lane {t u : Thread k} (h : t.1.val = u.1.val) (hw : wp t = wp u) (hl : ln t = ln u) : t = u :=
  Prod.ext (Fin.ext h) (Fin.ext (by unfold wp ln at *; omega))
theorem cntL_les {st st' : Nat → State} {i j : Nat} : ∀ {L : List Nat}, L.Nodup → (∀ K ∈ L, cnt st K i ≤ cnt st' K j) → cntL L st i ≤ cntL L st' j := by
  have cons : ∀ {K : Nat} {L : List Nat} {st : Nat → State}, K ∉ L → ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i := fun {K L st} h i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [cntL, cnt, ih, List.mem_cons]
      by_cases h1 : (st i).pc = K
      · simp [h1, h]; omega
      · by_cases h2 : (st i).pc ∈ L <;> simp [h1, h2] <;> omega
  intro L
  induction L with
  | nil => intro _ _; rw [show cntL [] st i = 0 by induction i with | zero => rfl | succ i ih => rw [cntL, ih fun _ h => by cases h]; rfl]; exact Nat.zero_le _
  | cons K L ih =>
    intro h h1
    rw [List.nodup_cons] at h
    rw [cons h.1, cons h.1]
    exact Nat.add_le_add (h1 K (.head _)) (ih h.2 fun K' h' => h1 K' (.tail _ h'))

theorem inside_iff {g : Piece} {p : Nat} (h : inside g p = true) : g.lo ≤ p ∧ p < g.hi ∧ p ∉ skipL g.lo := by
  unfold inside at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, fun h1 => by rw [amid_iff.2 h1] at h; exact absurd h.2 (by decide)⟩

/-- An instruction that is fully determined gives what it reckons. -/
theorem gives_it (n : Nat) : (n == n) = true := beq_self_eq_true n
theorem ten_mag : (flb .abs 2).gives [0x41204120] 0x41204120 = true := by decide +kernel

/-- **What a lane has at the end of a half**: the two numbers between, from its own loads and the weights it heard. -/
theorem makes {g : Piece} (hg : g ∈ pieces) {h : Half} (hh : h = g.h0 ∨ h = g.h1) (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : h.byWeight < W.pc t i) (h2 : W.pc t i < g.hi) :
    Made (W.ρ t i (ans h.ld h.off)) (W.ρ t i (ans h.ld (h.off + 1))) (W.ρ t i (ans h.ld (h.off + 2))) (W.ρ t i (ans h.ld (h.off + 3))) (W.ρ t i (ans g.w0 0)) (W.ρ t i (ans g.w1 0)) (W.ρ t i (ans h.byWeight 0)) := by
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
  have c1 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have c2 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have c3 := alu (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  have b1 := apx (.head _)
  have b2 := apx (.tail _ (.head _))
  have b3 := apx (.tail _ (.tail _ (.head _)))
  have b4 := apx (.tail _ (.tail _ (.tail _ (.head _))))
  exact .mk a1 a2 a3 a4 ten_mag a5 (gives_it _) (gives_it _) (gives_it _) (gives_it _) (gives_it _) a6 a7 (gives_it _) a8 b1 b2 (gives_it _) a9 b3 b4 (gives_it _) (gives_it _) c1 (gives_it _) (gives_it _) (gives_it _) c2 (gives_it _) c3

/-! ## A lane in a task -/

/-- Thread `u` at record `i` is lane `l` of warp `w` of block `c`, with `T` tasks behind its block. -/
structure Here (W : World k C) (c w l T : Nat) (u : Thread k) (i : Nat) : Prop where
  cta : u.1.val = c
  warp : wp u = w
  lane : ln u = l
  lt : i < (W.runs u).length
  past : W.Past u i
  task : tk W u i = T
/-- **What line `p` gave there**, as its `n`-th number. -/
def Got (W : World k C) (c w l T p n x : Nat) : Prop := ∃ u i, Here W c w l T u i ∧ W.pc u i = p ∧ x = W.ρ u (i + 1) (ans p n)

variable {c w l T : Nat}

theorem Here.got {g : Piece} (hg : g ∈ pieces) (H : Here W c w l T u i) {p : Nat} (hp : inside g p = true) (h1 : p < W.pc u i) (h2 : W.pc u i < g.hi) (n : Nat) (hn : n < 8) : Got W c w l T p n (W.ρ u i (ans p n)) := by
  obtain ⟨a, b, c'⟩ := inside_iff hp
  obtain ⟨j, g1, g2, g3⟩ := climb (ramps g hg) a c' H.lt.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hgh : g.hi ≤ 5124 := by have : ∀ g ∈ pieces, g.hi ≤ 5124 := by decide
                               exact this g hg
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := (region hj g2 g3 (by omega) m m1 m2).2
    have h4 : ∀ q ∈ barLs 2, 5124 < q := by decide
    have := h4 _ m3; change 5124 < W.pc u m at this; omega
  refine ⟨u, j, ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩, g2, ?_⟩
  exact (W.way u).hold_ans hn (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ p; omega

/-- In one task a line gives a lane one number. -/
theorem Got.one {p n x y : Nat} (hs : (tab segT p).isSome) (ht : within tailL p = false) (h : Got W c w l T p n x) (h' : Got W c w l T p n y) : x = y := by
  obtain ⟨u, i, H, h1, rfl⟩ := h
  obtain ⟨u', i', H', h1', rfl⟩ := h'
  obtain rfl : u = u' := same_lane (H.cta.trans H'.cta.symm) (H.warp.trans H'.warp.symm) (H.lane.trans H'.lane.symm)
  obtain rfl := once H.lt H'.lt h1 h1' hs ht (H.task.trans H'.task.symm)
  rfl
theorem inside_seg {g : Piece} (hg : g ∈ pieces) {p : Nat} (hp : inside g p = true) : (tab segT p).isSome ∧ within tailL p = false := by
  have h : (stretches.all fun (a, b) => (List.range (b - a)).all fun j => (tab segT (a + j)).isSome && !within tailL (a + j)) = true := by decide +kernel
  have := List.all_eq_true.1 h _ (ramp_of hg)
  obtain ⟨a, b, -⟩ := inside_iff hp
  have := List.all_eq_true.1 this (p - g.lo) (List.mem_range.2 (by omega))
  rw [show g.lo + (p - g.lo) = p by omega] at this
  simpa only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] using this

open Classical in
/-- That number; 0 if the lane has not been there. -/
noncomputable def word (W : World k C) (c w l T p n : Nat) : Nat := if h : ∃ x, Got W c w l T p n x then h.choose else 0
theorem word_of {g : Piece} (hg : g ∈ pieces) {p n x : Nat} (hp : inside g p = true) (h : Got W c w l T p n x) : word W c w l T p n = x := by
  have h1 : ∃ x, Got W c w l T p n x := ⟨x, h⟩
  unfold word; rw [dite_eq_left h1]
  obtain ⟨a, b⟩ := inside_seg hg hp
  exact Got.one a b h1.choose_spec h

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
  obtain ⟨u0, h1, h2, h3'⟩ := meet_gives hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k t).lane.val < 32 := (env k t).lane.isLt
  have hsrc : (shflSrc .bfly (env k t).lane d0 31).1 % 32 = ln t ^^^ d0 := by rw [show ln t = (env k t).lane.val from (Setup.lane t).symm]; exact fly_src _ hln d0 hd'
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait hs hf
  rw [N.whole hl rfl] at hw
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
end Lachesis.MegaMoeEightGpus.Num
