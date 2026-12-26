import Kernels.MegaMoe.Num1

/-! # The first epilogue does what the layer asks -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

theorem number_lt (S : Setup k d C) {off : Nat} (h : off + 3 < 371311872) : number k d (inBuffer k off) < 2 ^ 32 := by
  obtain ⟨a, a1, -, a2⟩ := byte_low S (off := off) (by omega)
  obtain ⟨b, b1, -, b2⟩ := byte_low S (off := off + 1) (by omega)
  obtain ⟨c, c1, -, c2⟩ := byte_low S (off := off + 2) (by omega)
  obtain ⟨e, e1, -, e2⟩ := byte_low S (off := off + 3) (by omega)
  have eq : ∀ β, inBuffer k off + β = inBuffer k (off + β) := fun β => Nat.add_assoc ..
  unfold number
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq, Nat.add_zero, a2, b2, c2, e2]
  omega

theorem offs {a b : Nat} : inBuffer k (a + b) = inBuffer k a + b := (Nat.add_assoc ..).symm

theorem gate_get {f : Nat → Option Nat} {g : List Nat} (h : (List.range 32).mapM f = some g) {j : Nat} (hj : j < 32) : f j = some (g.getD j 0) := by
  have hl := mapM_len h
  rw [List.length_range] at hl
  have h1 : g[j]? = some (g.getD j 0) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨x, h2, h3⟩ := mapM_nth h h1
  rw [List.getElem?_range hj] at h2; cases h2; exact h3
theorem piece_of (y : Nat) : ∃ g, (g, 5 * (y % 120 / 40) + y % 40 / 8) ∈ pieces.zipIdx := by
  have h : 5 * (y % 120 / 40) + y % 40 / 8 < pieces.length := by change _ < 15; omega
  exact ⟨_, List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h)⟩

/-- Of the threads that a task's pair has, one by its place. -/
theorem seat_of {c n x y : Nat} (h : Posted W c n x y) {r w l : Nat} (hr : r < 2) (hw : w < 16) (hl : l < 32) : ∃ v : Thread k, v.1.val = ld c + r ∧ wp v = w ∧ ln v = l ∧ ld v.1.val = ld c := by
  obtain ⟨u, iu, -, -, -, g4, -⟩ := h
  have h1 : ld c < 148 := by rw [← g4]; exact lt_of_lt_of_eq u.1.isLt W.set.nctas
  have h2 : ld c + r < 148 := by unfold ld at *; omega
  obtain ⟨v, a, b, e⟩ := W.thread (ld c + r) w l h2 hw hl
  exact ⟨v, a, b, e, by rw [a]; unfold ld; omega⟩

/-- **The 32 numbers of one row that share a scale**: they stand there, and are what the layer makes of its gates, values and weight. -/
theorem chunk (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {p px : Nat} (A : W.At p px) {sum : Nat → Option Nat} (S : Shows W 1 p sum) {c : Nat} (hc64 : c < 64) :
    ∃ (z : List Nat) (σ : Nat), (z.length = 32 ∧ (∀ j < 32, W.Wrote (MegaMoe.buf (246465792 + 2048 * p + (32 * c + j))) (z.getD j 0)) ∧ W.Wrote (MegaMoe.buf (scaleAt 289719552 p c)) σ) ∧
      ∀ g u : List Nat, (List.range 32).mapM (fun j => sum (gate c j)) = some g → (List.range 32).mapM (fun j => sum (gate c j + 8)) = some u → Inner g u (number k d (inBuffer k 192244992 + 4 * px)) z σ := by
  have TN := told_all_right W
  have late : OldFirst W := old_first hx TN
  obtain ⟨y, hy⟩ : ∃ y, y = p % 240 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = c / 4 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c / 2 % 2 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z2, z2 = c % 2 := ⟨_, rfl⟩
  have hy' : y < 240 := by omega
  have hs' : s < 16 := by omega
  have hr' : r < 2 := by omega
  obtain ⟨g, hgx⟩ := piece_of y
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  have L := last_at hg
  -- the task
  obtain ⟨c0, n, J⟩ := (made hx hc _ (at_block A)).1 s hs'
  have hb := job_low J (by decide)
  obtain ⟨R, h5⟩ := told_all J.1 (by decide) (x := 5) (by decide)
  have hR := at_fits A J (by decide) h5
  rw [← hy] at hR
  have hrr : y % 120 / 40 < 3 := by omega
  -- the copy
  obtain ⟨v, v1, v2, v3, v4⟩ := seat_of h5 (r := r) (w := 8 + 4 * (y / 120)) (l := 0) hr' (by omega) (by decide)
  obtain ⟨u, i, m1, m2, m3, m4, m5⟩ := copier TN hx hc J (by omega) v4 h5 hrr (by omega)
  have ok := List.all_eq_true.1 elects_ok _ (List.mem_range.2 hrr)
  dsimp only at ok
  simp only [Bool.and_eq_true, Nat.beq_eq, List.any_eq_true] at ok
  obtain ⟨⟨-, ho1⟩, _, ho2, ho3⟩ := ok
  have hcp : W.pc u i ∈ rowCp := by rw [m4, ho3]; exact ho2
  obtain ⟨w, w1, w2, w3⟩ := copy_there TN hx m2 m3 hcp
  have at_task : ∀ {t : Thread k} {i}, i < (W.runs t).length → W.Past t i → within path1 (W.pc t i) = true → World.rnd W t i = n + 1 → ld t.1.val = ld c0 → W.ρ t i 23468 = p / 240 ∧ W.ρ t i 23532 = s := fun {t i} h1 h2 h3 h4 h6 => by
    obtain ⟨n', a1, a2, -⟩ := epi_job TN h1 h2 (.inl h3)
    obtain rfl : n' = n := by omega
    exact ⟨post_pair a2.2.1 J.2.1 h6, post_pair a2.2.2 J.2.2 h6⟩
  have hbuf : ∀ {o}, o < 371311872 → k.allocLoc 1 (bufA k + o) = some (MegaMoe.buf o) := fun h => W.set.arr_loc .buffer h
  have touch : ∀ z < 64, W.H.In w (MegaMoe.buf (midB (p / 240) s r y z)) := fun z hz => by
    obtain ⟨n', b, s', a1, a2, a3, a4, a5, a6⟩ := mid_is TN w2 w1 hcp
    obtain rfl : n' = n := by omega
    have hu : ld u.1.val = ld c0 := by rw [← m1.1]; exact v4
    have e1 := post_pair a2.2.1 J.2.1 hu
    have e2 := post_pair a2.2.2 J.2.2 hu
    have e3 : rk u = r := by change u.1.val % 2 = r; rw [← m1.1, v1]; unfold ld; omega
    have e4 := (turn_low hcp).2
    rw [m4, ho1] at e4
    have e5 : wp u = 8 + 4 * (y / 120) := m1.2.symm.trans v2
    refine (a6 _).2 ⟨y, z, ?_, ?_, hz, ?_⟩
    · rw [m4, e4, e5]; omega
    · rw [m4, e4, e5]; omega
    · rw [e1, e2, e3]; exact hbuf (by unfold midB; omega)
  have lanes : ∀ (z : Nat) (hz : z < 64) (w : W.E) (m : Nat), W.H.Writes w → ¬W.H.IsInit w → (W.H.fp w)[m]? = some (MegaMoe.buf (midB (p / 240) s r y z)) → _ := fun z hz w m h1 h2 h3 => mid_lane TN late J hs' hr' hy' hz (hbuf (by unfold midB; omega)) h1 h2 h3 hgx
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = 8 + 4 * (y / 120) + 2 * z2 := ⟨_, rfl⟩
  have hw0' : w0 = 8 ∨ w0 = 10 ∨ w0 = 12 ∨ w0 = 14 := by omega
  -- each number's lane, at its store
  have seat : ∀ j < 32, Job W (ld c0 + r) n 1 (p / 240) s ∧ ∃ u i, Here W (ld c0 + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n u i ∧ W.pc u i = g.stm := fun j hj => by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (touch (32 * z2 + j) (by omega))
    obtain ⟨x, -, J', u, i, H, h1, -⟩ := lanes _ (by omega) w m w1 w3 hm
    refine ⟨J', u, i, ?_, h1⟩
    rw [show 8 + 4 * (y / 120) + (32 * z2 + j) / 16 = w0 + j / 16 by omega, show (32 * z2 + j) % 8 = j % 8 by omega] at H; exact H
  obtain ⟨val, hval⟩ : ∃ val : Nat → Nat, val = fun j => bits (word W (ld c0 + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n (g.cvt (j / 8 % 2)) 0) (8 * (y % 2)) 8 := ⟨_, rfl⟩
  have cvtin : ∀ z, inside g (g.cvt z) = true ∧ g.cvt z < g.stm := fun z => by
    have h : ∀ g ∈ pieces, (inside g g.cvt0 = true ∧ g.cvt0 < g.stm) ∧ inside g g.cvt1 = true ∧ g.cvt1 < g.stm := by decide +kernel
    unfold Piece.cvt; split <;> [exact (h g hg).1; exact (h g hg).2]
  have hsh : g.stm < g.hi := by obtain ⟨-, -, -, -, -, -, -, -, -, a, b, c, -⟩ := L.ord; omega
  have read : ∀ {j u i}, Here W (ld c0 + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n u i → W.pc u i = g.stm → bits (W.ρ u i (ans (g.cvt (j / 8 % 2)) 0)) (8 * (y % 2)) 8 = val j := fun {j u i} H h => by
    rw [hval]; dsimp only
    rw [word_of hg (cvtin _).1 (H.got hg (cvtin _).1 (by rw [h]; exact (cvtin _).2) (by rw [h]; exact hsh) 0 (by decide))]
  -- the largest of the 32
  obtain ⟨M, hM⟩ : ∃ M, Tops (num W g (ld c0 + r) w0 (y % 8 / 2) n (y % 2)) (· < 32) M := by
    obtain ⟨-, u, i, H, h1⟩ := seat 0 (by decide)
    obtain ⟨M, h2, -⟩ := made_bytes TN late hgx hw0' (v := y % 8 / 2) (by decide : 0 / 16 < 2) H (by omega) h1.ge (by rw [h1]; exact hsh) (y % 2) (by omega)
    exact ⟨M, h2⟩
  refine ⟨(List.range 32).map val, scaleOf M, ⟨by simp, fun j hj => ?_, ?_⟩, fun G U hG hU => ?_⟩
  · have e0 : ((List.range 32).map val).getD j 0 = val j := by simp [List.getD_eq_getElem?_getD, hj]
    rw [e0, show 246465792 + 2048 * p + (32 * c + j) = midB (p / 240) s r y (32 * z2 + j) by unfold midB; omega]
    refine ⟨⟨w, w1, w3, touch _ (by omega)⟩, fun w m h1 h2 h3 => ?_⟩
    obtain ⟨x, h4, -, u, i, H, h5, h6⟩ := lanes _ (by omega) w m h1 h2 h3
    refine ⟨x, h4, h6.trans ?_⟩
    rw [show (32 * z2 + j) / 8 % 2 = j / 8 % 2 by omega]
    refine read ?_ h5
    rw [show 8 + 4 * (y / 120) + (32 * z2 + j) / 16 = w0 + j / 16 by omega, show (32 * z2 + j) % 8 = j % 8 by omega] at H; exact H
  · have e0 : scaleAt 289719552 p c = scaB (p / 240) s r y z2 := by unfold scaleAt scaB MegaMoe.turn; rw [← hy]; omega
    rw [e0]
    have hlow : scaB (p / 240) s r y z2 < 371311872 := by have := (scaB_room (b := p / 240) (s := s) (r := r) (y := y) (z := z2) (by omega) (by omega) hr' hy' (by omega)).2; omega
    refine ⟨?_, fun w m h1 h2 h3 => ?_⟩
    · obtain ⟨v, v1, v2, v3, v4⟩ := seat_of h5 (r := r) (w := 9 + 4 * (y / 120)) (l := y % 40 % 32) hr' (by omega) (by omega)
      obtain ⟨i, q, H, vr, br, pre, l1, l2, l3, l4, l5, l6, l7⟩ := scaler TN hx hc J (by omega) v4 h5 hrr (by omega) (show y % 40 < 40 by omega) v3
      have h0 : (q, 40 * (y % 120 / 40), vr) ∈ scaG ∧ within path1 q = true := by
        have : ∀ x ∈ loopL.zipIdx, (x.1.1, 40 * x.2, x.1.2.2.1) ∈ scaG ∧ within path1 x.1.1 = true := by decide
        exact this (_, _) (List.mem_zipIdx_iff_getElem?.2 l2)
      obtain ⟨f1, f2⟩ := at_task l3 (l4.mono (Nat.le_succ _)) (by rw [l5]; exact h0.2) l6 v4
      have f3 : rk v = r := by change v.1.val % 2 = r; rw [v1]; unfold ld; omega
      obtain ⟨w, w1, -, w2, w3⟩ := scale_there TN l3 l4 h0.1 l5 (z := z2) (l := MegaMoe.buf (scaB (p / 240) s r y z2)) (by omega) (by
        rw [f1, f2, f3, l7, v2, show 120 * ((9 + 4 * (y / 120) - 8) / 4) + 40 * (y % 120 / 40) + y % 40 = y by omega]; exact hbuf hlow)
      exact ⟨w, w1, w2, w3⟩
    · obtain ⟨x, h4, u, i, H, h5, h6⟩ := sca_lane TN late J hs' hr' hy' (by omega : z2 < 2) (hbuf hlow) h1 h2 h3 hgx
      refine ⟨x, h4, h6.trans (congrArg scaleOf ?_)⟩
      rw [← hw0] at H
      obtain ⟨-, -, a3, a4, -, -, -, -, -, a5, a6, a7, -⟩ := L.ord
      obtain ⟨-, a8⟩ := (L.alu _ (.head _)).2
      have a9 : g.p1 < g.stm := (by decide +kernel : ∀ g ∈ pieces, g.p1 < g.stm) g hg
      have hpc : g.top (y % 2) < W.pc u i ∧ W.pc u i < g.hi := by
        have b1 : g.top (y % 2) < g.stm := by unfold Piece.top; split <;> [exact (by decide +kernel : ∀ g ∈ pieces, g.p0 < g.stm) g hg; exact a9]
        rw [h5]; split <;> omega
      exact (biggest TN late hgx hw0' (v := y % 8 / 2) (b := 0) (by decide) (by omega : y % 2 < 2) H (by omega) hpc.1 hpc.2).one hM fun _ => Iff.rfl
  · have hω : number k d (inBuffer k 192244992 + 4 * px) < 2 ^ 32 := by
      have h := A.low
      have := number_lt W.set (off := 192244992 + 4 * px) (by omega)
      rwa [offs] at this
    have HW := (seeded_all hx hc A).2.2.1
    rw [offs] at HW
    refine inner_of (a := num W g (ld c0 + r) w0 (y % 8 / 2) n (y % 2)) (fun j hj => ?_) (fun j hj => num_lt ..) hM (by simp) fun j hj => ?_
    · obtain ⟨J', u, i, H, h1⟩ := seat j hj
      have e3 : rk u = r := by change u.1.val % 2 = r; rw [H.cta]; unfold ld; omega
      have hbw : (g.half (j / 8 % 2)).byWeight < W.pc u i := by
        have h : ∀ g ∈ pieces, g.h0.byWeight < g.stm ∧ g.h1.byWeight < g.stm := by decide +kernel
        rw [h1]; unfold Piece.half; split <;> [exact (h g hg).1; exact (h g hg).2]
      refine num_active TN hx hgx hw0' (by omega) hj (by omega) H hbw (by rw [h1]; exact hsh) S J' A (by omega) hω HW ?_ ?_
      · rw [← gate_get hG hj, e3]; congr 1; unfold gate; dsimp only; omega
      · rw [← gate_get hU hj, e3]; congr 1; unfold gate; dsimp only; omega
    · have e0 : ((List.range 32).map val).getD j 0 = val j := by simp [List.getD_eq_getElem?_getD, hj]
      obtain ⟨-, u, i, H, h1⟩ := seat j hj
      obtain ⟨M', h2, -, h3⟩ := made_bytes TN late hgx hw0' (v := y % 8 / 2) (by omega : j / 16 < 2) H (by omega) h1.ge (by rw [h1]; exact hsh) (y % 2) (by omega)
      obtain rfl := h2.one hM fun _ => Iff.rfl
      obtain ⟨q, h4, h5⟩ := h3 (j / 8 % 2) (by omega)
      rw [show 16 * (j / 16) + 8 * (j / 8 % 2) + (4 * (j % 8) + y % 8 / 2) / 4 = j by omega] at h4
      rw [read H h1] at h5
      exact ⟨q, h4, by rw [e0]; exact h5⟩

/-- **What stands between the products is what the layer asks**, for a run that ends. -/
theorem mid_numbers (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {p x : Nat} (A : W.At p x) (S : Shows W 1 p (firstSum k d C (C.expert x) x)) :
    ∃ mid, Middle W p mid ∧ ∀ c < 64, ∀ g u : List Nat, (List.range 32).mapM (fun j => firstSum k d C (C.expert x) x (gate c j)) = some g → (List.range 32).mapM (fun j => firstSum k d C (C.expert x) x (gate c j + 8)) = some u →
      Inner g u (number k d (inBuffer k 192244992 + 4 * x)) (mid c).1 (mid c).2 := by
  have h := fun c (hc64 : c < 64) => chunk hx hc A S hc64
  choose z σ h using h
  refine ⟨fun c => if h : c < 64 then (z c h, σ c h) else ([], 0), fun c hc => ?_, fun c hc => ?_⟩
  · dsimp only; rw [dite_eq_left hc]; exact (h c hc).1
  · dsimp only; rw [dite_eq_left hc]; exact (h c hc).2
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.mid_numbers
