import Kernels.FA4Causal.Row
import Kernels.FA4Causal.Claim
import Kernels.FA4Causal.Close

/-!
# What a complete run leaves is close to exact attention

`Exact` says what is claimed (`Output`); `Reckon` how the two words of a row come about, step by step from the words of Q, K and V (`Reckons`), and `Close*` that words that come about so are close to the exact numbers (`close`): each rounding and each approximate operation is bounded, and the errors add up block by block.

That a complete run's words do come about so is shown from its lanes' loads and stores. `Told*` walks through the text of warps 0 to 11 once more and keeps the words: what a lane stores is reckoned from what it loaded (`Told`; `numbers0`, `numbers8`). A load takes what the one store before it left (`Turns.reads`), so the words can be followed from hand to hand: from the inputs through the copies to the products (`Feed`), through the cells of Tensor Memory (`Cast*`; `cells_flow`), from the softmax lane to the scaling lane (`Handed`), into the output's stage and out to global memory (`Stores`). Every row lies in one tile, and every tile is some block's, since each block of the grid ran or was given to one that did (`Numbers.covered`). `Row` puts a row together.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec V

variable {k : KLaunch} {d : KDecoded} {q : Call} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The pieces that a lane lays out, by the table. -/
theorem at8_word {n us : Nat} {w8 : Table8} (hu : us < 2) {i : Nat} (hi : i < 16) : words8 n w8 n (50 * us + 8 + 3 * (i / 2) + i % 2) = (List.range 4).map fun e => w8.word us (4 * i + e) := by
  unfold words8; dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by omega), show (50 * us + 8 + 3 * (i / 2) + i % 2) / 50 = us by omega, show (50 * us + 8 + 3 * (i / 2) + i % 2) % 50 = 8 + 3 * (i / 2) + i % 2 by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact List.map_congr_left fun e _ => by congr 1; omega
theorem at8_lse {n us : Nat} {w8 : Table8} : words8 n w8 n (100 + us) = [w8.lse us] := by
  unfold words8; dsimp only; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q runs runs H P Q ts F' z) {t s g : Thread k}
include W

/-- **A row's two words at the end**, and how they come about. -/
theorem row_final (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hC : (k.prog d).Complete runs) (hD : Done k d runs F' z) (h0 : ∀ t, runs t ≠ [] → wp t < 8 → ∃ Z, Words0 k q runs P ts t Z) (h8 : ∀ t, runs t ≠ [] → 8 ≤ wp t ∧ wp t < 12 → ∃ Z, Words8 k q runs P ts t Z)
    {i e1 h b : Nat} (hi : i < q.queries) (he : e1 < q.dimV) (hh : h < q.heads) (hb : b < q.batches) :
    ∃ o l, Final k H (outAt q i e1 h b) 2 o ∧ Final k H (lseAt q i h b) 4 l ∧ Reckons k d q i e1 h b o l := by
  obtain ⟨L, hLn, rfl, rfl, hi1, hi2⟩ := tile_over W.set hi hh hb
  obtain ⟨t, hne, t0, ht0, hL⟩ := W.covered hX hP hC hLn
  obtain ⟨us, r, hu, hr, rfl⟩ : ∃ us r, us < 2 ∧ r < 128 ∧ i = q.row0 L + 128 * us + r := ⟨(i - q.row0 L) / 128, (i - q.row0 L) % 128, by omega, Nat.mod_lt _ (by decide), by omega⟩
  obtain ⟨s, hs, hsw, hsl⟩ := W.set.thread (c := t.1.val) (w := 4 * us + r / 32) (l := r % 32) t rfl (by omega) (by omega)
  obtain ⟨g, hg, hgw, hgl⟩ := W.set.thread (c := t.1.val) (w := 8 + r / 32) (l := r % 32) t rfl (by omega) (by omega)
  have hs : s.1 = t.1 := Fin.ext hs
  have hg : g.1 = t.1 := Fin.ext hg
  have hgne := hD.all t g hg.symm hne
  obtain ⟨Z0, hZ0⟩ := h0 s (hD.all t s hs.symm hne) (by omega)
  obtain ⟨Z8, hZ8⟩ := h8 g hgne (by omega)
  obtain ⟨X, O, C⟩ := cells_flow W hX hP hD ht0 hne hL.symm hu hr hs hsw hsl hg hgw hgl
  have hrec := W.row_reckoned hX hP hD ht0 hne hL.symm hu hr he hi hs hsw hsl hg hgw hgl hZ0 hZ8 C
  have e1g : wld runs g = wld runs t := wd_c (congrArg Fin.val hg)
  have hFg := (hD.over g hgne).1
  have hrow : rowOf (wp g) (ln g) = r := by unfold rowOf; omega
  -- what an entry's record holds is what the table names
  have hout := W.final_out hX hP hD ht0 hne hL.symm hu hr he hi hg hgw hgl (D := (Z8 t0).word us) fun i' hi' j' hj' x i e v hp D => by
    obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hZ8.2 hFg (piece_mem (k := k) (q := q) (c := g.1) (w := wp g) (l := ln g) (W := wld runs g) (t0 := t0) (u := us) (i := i') (by omega) (by rw [e1g]; exact ht0) hu hi') rfl
    simp only [Nat.add_sub_cancel, e1g, hg] at f1
    rw [at8_word hu hi'] at f1
    obtain ⟨⟨r2, s2⟩, hev⟩ := D
    obtain ⟨rfl, rfl⟩ := W.one s2.came s1.came (by rw [hp]; simp only [Entry.place, e1g, hg])
    obtain rfl := Option.some.inj (s1.rec_.symm.trans s2.rec_)
    obtain ⟨_, r3, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [s1.rec_] at h6; cases h6
    generalize hws : ((List.range 4).map fun e => (Z8 t0).word us (4 * i' + e)) = ws at f1
    cases f1 with
    | @stv o ws hn =>
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff, Prod.exists, Ev.acc.injEq, Access.mk.injEq] at h7
    obtain ⟨a1, b1, h7, h4, h4'⟩ := h7
    obtain ⟨h5, h6⟩ := List.getElem?_zip_eq_some.1 h7
    have h8 : a1 = j1 := by have := (List.getElem?_eq_some_iff.1 h5).2; simp at this; exact this.symm
    subst h8
    rw [hrow] at h4
    have hja : a1 = j' := by
      have m1 : sm t.1 (pieceAt us r i' + 4 * a1) ∈ by_ t.1 (pieceAt us r i' + 4 * j') 4 := by rw [← h4]; exact mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
      have m2 : sm t.1 (pieceAt us r i' + 4 * j') ∈ by_ t.1 (pieceAt us r i' + 4 * a1) 4 := by rw [h4]; exact mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
      obtain ⟨p1, m1, m3, -⟩ := mem_by.1 m1
      obtain ⟨p2, m2, m4, -⟩ := mem_by.1 m2
      rw [sm_eq, sm_eq] at m1 m2; cases m1; cases m2; omega
    subst hja
    rw [← hws] at h6
    simp only [List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.some.injEq] at h6
    simp only [Op.write.injEq, true_and] at h4'
    rw [← h4', ← h6]
  have hlse := W.final_lse hX hD ht0 hne hL.symm hu hr hi hg hgw hgl (V := (Z8 t0).lse us) fun x i e v g' hp D => by
    obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hZ8.2 hFg (lse_mem (k := k) (q := q) (c := g.1) (w := wp g) (l := ln g) (W := wld runs g) (t0 := t0) (us := us) (by omega) (by rw [e1g]; exact ht0) hu (by rw [e1g, hg, hL, hrow]; omega)) rfl
    simp only [Nat.add_sub_cancel, e1g, hg] at f1
    rw [at8_lse] at f1
    obtain ⟨⟨r2, s2⟩, hev⟩ := D
    obtain ⟨rfl, rfl⟩ := W.one s2.came s1.came (by rw [hp]; simp only [Entry.place, e1g, hg])
    obtain rfl := Option.some.inj (s1.rec_.symm.trans s2.rec_)
    obtain ⟨_, r3, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [s1.rec_] at h6; cases h6
    generalize hws : [(Z8 t0).lse us] = ws at f1
    cases f1 with
    | @stl _ _ _ v2 g2 hgg =>
    rcases j1 with _ | j1 <;> simp at h7
    simp only [List.cons.injEq, and_true] at hws
    rw [← h7.2, hws]; norm_num
  refine ⟨_, _, hout, ?_, hrec⟩
  -- the word is one of 32 bits
  have hlt : (Z8 t0).lse us < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, y, g0, a, hw, _, _, _, h4, h5⟩ := hrec
    rw [h5]; split
    · exact G_lt h4
    · decide
  rwa [Nat.mod_eq_of_lt hlt] at hlse
end Play

/-- **What a launch computes**, close to exact attention wherever the numbers are moderate. -/
theorem results : ∀ d, decodeKernelText text = .ok d → ∀ k c, Contract k c → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (k.prog d).Executes runs X → X.Admitted → Output k d c X := by
  intro d hd k q hq had runs hr hC E H hX ha
  have h : Setup k d q := ⟨hq, had, Decoded.of hd⟩
  obtain ⟨P, Q, ts, F', z, W, hP, hz, hD, h0, h8⟩ := plays_told h hr hC hX ha
  have hsz : 0 < q.keys ∧ 0 < q.queries ∧ (q.dim = 120 ∨ q.dim = 128) ∧ (q.dimV = 120 ∨ q.dimV = 128) := by have := h.host.sizes; omega
  refine ⟨fun i hi e he hh hhh b hb => ?_, fun w l hw hi hl hs => ?_⟩
  · obtain ⟨o, l, h1, h2, h3⟩ := W.row_final hX hP hC hD h0 h8 hi he hhh hb
    exact ⟨o, l, h1, h2, fun hm => close (k := k) (d := d) (c := q) hsz hm hi he hhh hb h3⟩
  · have hsp : d.V.spaceOf l = .global := by rw [← (W.space_ l).1]; exact hs
    by_cases hh : ∃ n o, l = .heap n o
    · obtain ⟨n, o, hh⟩ := hh
      rcases W.heap_at hi (.inr hw) hl hh with ⟨-, -, h⟩ | ⟨-, -, h | h⟩
      · exact (h hw).elim
      · obtain ⟨a, h1, h2, h3⟩ := W.tiled_rng h; exact .inl ⟨a - q.out, by omega, by rw [show q.out + (a - q.out) = a by omega]; exact h1⟩
      · obtain ⟨a, h1, h2, h3⟩ := W.logged_rng h; exact .inr ⟨a - q.lse, by omega, by rw [show q.lse + (a - q.lse) = a by omega]; exact h1⟩
    · exfalso
      cases l with
      | heap n o => exact hh ⟨n, o, rfl⟩
      | byte n c j =>
        cases c with
        | none => obtain ⟨-, hF⟩ := W.par_at hi hl rfl; exact W.V.fixed hw hi hl hF
        | some c => obtain ⟨c, v⟩ := c; cases v <;> simp [Vars.spaceOf] at hsp
      | _ => simp [Vars.spaceOf] at hsp

#print axioms results
end Lachesis.FA4Causal
