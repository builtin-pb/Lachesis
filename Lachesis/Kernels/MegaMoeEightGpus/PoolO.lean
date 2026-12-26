import Kernels.MegaMoeEightGpus.PoolT
import Kernels.MegaMoeEightGpus.PoolL
import Kernels.MegaMoeEightGpus.PoolC
import Kernels.MegaMoeEightGpus.PoolK

/-! # Who touches the ring's bytes -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- An operand in the ring's bytes: a turn's store, or a load of the epilogue. -/
theorem own_pool (TN : ToldAll W) {t : Thread k} {i j o : Nat} {e : W.E} {x : Access Loc Empty .thread} (L : Lands W e k.r o t i j x) (hR : Pooled o) :
    W.pc t i ∈ pullSt ∧ (∃ y ∈ gtaps (line (W.pc t i)).2, ∃ a, (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + a) ∧ a ≤ o ∧ o < a + y.2) ∨
      ¬W.H.Writes e ∧ (∃ y ∈ gtaps (line (W.pc t i)).2, ∃ a, (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + a) ∧ a ≤ o ∧ o < a + y.2) ∧ ((∃ c, (W.pc t i, c) ∈ wtLd) ∨ ∃ c w, (W.pc t i, c, w) ∈ owLd) := by
  obtain ⟨y, hy, v, j', g1, g2, g3⟩ := L.at_
  obtain ⟨a, lo, hi', h3, rfl, -, -, h6, h7, h8⟩ := asked (fetches_all W) TN L.lt L.past hy g1 g2 g3 (.inr hR)
  have h := List.all_eq_true.1 pool_lines _ h3
  unfold Pooled at hR
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ble_dec, decide_eq_true_eq, List.any_eq_true, beq_dec] at h
  have hb : ∃ y ∈ gtaps (line (W.pc t i)).2, ∃ a, (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + a) ∧ a ≤ o ∧ o < a + y.2 := ⟨y, hy, a, g1, h6.1, h6.2⟩
  rcases h with (((h | h) | h) | ⟨p, h, h9⟩) | ⟨h, h9⟩
  · omega
  · omega
  · omega
  · exact .inl ⟨by rw [h9]; exact h, hb⟩
  · refine .inr ⟨fun hw => ?_, hb, ?_⟩
    · have := L.writes hw; rw [h] at this; cases this
    · rcases h9 with ⟨⟨p, c⟩, h9, h10⟩ | ⟨⟨p, c, w⟩, h9, h10⟩
      · have h10 : p = W.pc t i := h10
        subst h10; exact .inl ⟨c, h9⟩
      · have h10 : p = W.pc t i := h10
        subst h10; exact .inr ⟨c, w, h9⟩

/-- **Whoever writes there writes for the place that its warp has in the turn.** -/
theorem put_for (S : Sums W) (TN : ToldAll W) {e : W.E} {o : Nat} (me : W.Mine e) (hw : W.H.Writes e) (hl : W.H.In e (buf k o)) (hR : Pooled o) : ∃ t i, i < (W.runs t).length ∧ W.Past t i ∧ W.Put e t i ∧ W.Spot t i o := by
  rcases lands me (.inr hw) hl with ⟨t, i, j, x, L⟩ | ⟨t, i, L⟩
  · rcases own_pool TN L hR with ⟨h1, y, hy, a, h2, h3⟩ | ⟨h1, -⟩
    swap
    · exact absurd hw h1
    obtain ⟨-, g1, g2, g3⟩ := put_adr S L.lt L.past h1 hy
    rw [h2] at g3
    have g3 := Option.some.inj g3
    obtain ⟨x', hr, -⟩ := turn_rec S L.lt L.past h1
    obtain ⟨rfl, rfl⟩ := sole_acc L.ev hr rfl
    have h757 : W.pc t i ≠ 757 := by intro h; rw [h] at h1; revert h1; decide
    refine ⟨t, i, L.lt, L.past, .inr ⟨h1, x', L.ev, hr⟩, .tail _ h1, g2, by omega, ?_⟩
    unfold putLen; rw [ite_eq_right h757]; omega
  · have hpc := copy_put L hw hR
    obtain ⟨i0, b, y, h1, h2⟩ := L.ev
    obtain ⟨-, -, -, ls, r, w, u0, g1, g2, g3, -, g4⟩ := out_events TN hpc h2
    have hlt := place_lt S L.lt L.past (by unfold Turning; omega)
    refine ⟨t, i, L.lt, L.past, .inl ⟨hpc, i0, y, b, h2, h1⟩, by rw [hpc]; exact .head _, ⟨ln_lt t, by omega⟩, ?_⟩
    rcases g4 h1 with rfl | rfl
    · exfalso; simp [Exec.Writes, Exec.acc?, g1, Op.writes] at hw
    · have h3 : buf k o ∈ (bufRun k k.r (391748352 + 7168 * (W.place t i % 122880)) 7168).map k.byte := by
        have h3 := hl; unfold Exec.In Exec.fp at h3; rw [g2] at h3; exact h3
      obtain ⟨l, h4, h5⟩ := List.mem_map.1 h3
      obtain ⟨b', h6, h7⟩ := bufRun_byte W.set W.set.gpu l h4
      rw [h5] at h7
      have h8 := (Prod.mk.inj h7).2
      injection h8 with _ h8
      rw [hpc]; simp only [putAt, putLen, reduceIte]; omega

/-- **Whoever reads there** is the epilogue, a weight in a task of kind 1, an origin in one of kind 2; or the tokens' loader in a task of kind 1. -/
theorem take_by (S : Sums W) (TN : ToldAll W) {e : W.E} {o : Nat} (me : W.Mine e) (hm : W.H.IsMemOp e) (hw : ¬W.H.Writes e) (hl : W.H.In e (buf k o)) (hR : Pooled o) :
    (∃ (t : Thread k) (i c n x : Nat) (u : Val), W.H.ev e = .own t (t, i) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (1492753152 + 4 * (192 * W.ρ t i 27612 + wtRow (wp t) (ln t) c)) 4, .read .weak .ret u⟩) ∧ (W.pc t i, c) ∈ wtLd ∧ 8 ≤ wp t ∧ W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 1 ∧ W.Posted t.1 n 4 (W.ρ t i 27612) ∧ x < 4 ∧ o = 1492753152 + 4 * (192 * W.ρ t i 27612 + wtRow (wp t) (ln t) c) + x) ∨
      (∃ (t : Thread k) (i c w n s x : Nat) (u : Val), W.H.ev e = .own t (t, i) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (155357952 + 12 * (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) + 4 * w) 4, .read .weak .ret u⟩) ∧ (W.pc t i, c, w) ∈ owLd ∧ w < 3 ∧ 8 ≤ wp t ∧ W.rnd t i = n + 1 ∧ W.Tasked t.1 n 2 (W.ρ t i 27612) s ∧ x < 4 ∧ o = 155357952 + 12 * (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) + 4 * w + x) ∨
      ∃ (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp), W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 (.issue c) ∧ Dev W e t i b ∧ W.H.address e = some (C.buffer k.r k.r) ∧ (W.pc t i = 1413 ∨ W.pc t i = 1417) ∧ W.ρ t i 9884 = 1 := by
  rcases lands me hm hl with ⟨t, i, j, x, L⟩ | ⟨t, i, L⟩
  · have hB := buf_room W W.set.gpu
    have hr := List.getElem?_eq_getElem L.lt
    have N := W.nx hr
    -- the record of such a load
    have go : ∀ {d a A}, line (W.pc t i) = (none, .ld .weak (.sp .global) 4 [d] a) → (W.st t i).val (env k t) a = some (C.buffer k.r k.r + A) → A + 4 ≤ At.size → A % 4 = 0 → (∃ y ∈ gtaps (line (W.pc t i)).2, ∃ a, (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + a) ∧ a ≤ o ∧ o < a + y.2) →
        (∃ u, W.H.ev e = .own t (t, i) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r A 4, .read .weak .ret u⟩)) ∧ A ≤ o ∧ o < A + 4 := fun {d a A} h1 h2 h3 h4 ⟨y, hy, a', h5, h6⟩ => by
      obtain ⟨u, -, hrec, -⟩ := N.rec_ld1 (show line (W.st t i).pc = _ from h1) h2 (W.set.bytes_buf t W.set.gpu h3 (by decide) (by decide) h4)
      obtain ⟨rfl, rfl⟩ := sole_acc L.ev hr hrec
      rw [h1] at hy
      obtain rfl := List.mem_singleton.1 hy
      have h7 := Option.some.inj (h5.symm.trans h2)
      obtain rfl : a' = A := by omega
      exact ⟨⟨u, L.ev⟩, h6.1, h6.2⟩
    have hsz : At.size = 3699186432 := rfl
    have hwl := W.wp_lt t
    have hll := ln_lt t
    rcases own_pool TN L hR with ⟨h1, -⟩ | ⟨-, hy, ⟨c, h1⟩ | ⟨c, w, h1⟩⟩
    · exfalso
      obtain ⟨x', hr', -⟩ := turn_rec S L.lt L.past h1
      obtain ⟨rfl, rfl⟩ := sole_acc L.ev hr' rfl
      exact hw (by simp [Exec.Writes, Exec.acc?, L.ev, Op.writes, Op.mapR])
    · obtain ⟨h2, n, h3, h4, h5, h6, d, a, h7, h8⟩ := weight_at TN L.lt L.past h1
      have hc : c ≤ 64 := (by decide : ∀ x ∈ wtLd, x.2 ≤ 64) _ h1
      obtain ⟨⟨u, h9⟩, h10, h11⟩ := go h7 h8 (by unfold wtRow; omega) (by omega) hy
      exact .inl ⟨t, i, c, n, o - (1492753152 + 4 * (192 * W.ρ t i 27612 + wtRow (wp t) (ln t) c)), u, h9, h1, h2, h3, h4, h5, by omega, by omega⟩
    · obtain ⟨h2, h2', n, s, h3, h4, h6, d, a, h7, h8⟩ := origin_at TN L.lt L.past h1
      have hc : c ≤ 88 := (by decide : ∀ x ∈ owLd, x.2.1 ≤ 88) _ h1
      obtain ⟨⟨u, h9⟩, h10, h11⟩ := go h7 h8 (by unfold owRow; omega) (by omega) hy
      exact .inr (.inl ⟨t, i, c, w, n, s, o - (155357952 + 12 * (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) + 4 * w), u, h9, h1, h2', h2, h3, h4, by omega, by omega⟩)
  · obtain ⟨_, _, _, h, -⟩ := L.ev
    obtain ⟨t, i, i0, b, c, h1, h2, h3, h4, h5, h5', h6⟩ := copy_take (World.tails (W := W)) TN me hm hl hR ⟨_, _, h⟩ hw
    refine .inr (.inr ⟨t, i, i0, b, c, h1, h2, h5, h5', h6, ?_⟩)
    obtain ⟨⟨h7, h8⟩, h9⟩ := loader_copy S h1 h2 h6 hw hm hl
    have hstep := step_low h4.le (by omega : 1380 ≤ W.pc t i ∧ W.pc t i < 1429)
    obtain ⟨n, -, a2, -, a4, a5, a7⟩ := la_words h4 h3 (by omega)
    obtain ⟨s3, a3⟩ := word_all a2 (x' := 3) (by decide)
    have hlow := tasked_low ⟨a2, a4, a3⟩
    have hr := task_height S (kd := W.ρ t i 9884) (by unfold sorts; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) a2 a4 a5
    have hs : (W.ρ t i 9884 = 3 → W.ρ t i 119969 < 56) ∧ (W.ρ t i 9884 = 4 → W.ρ t i 119969 < 24) := by
      rcases posted_kind a2 a7 with h | ⟨h', h⟩ | ⟨h', h⟩ <;> constructor <;> intro h'' <;> first | omega | (rw [h] at hstep; omega)
    have hb : W.ρ t i 9884 = 3 ∨ W.ρ t i 9884 = 4 → W.ρ t i 9892 < 11 := fun h => by unfold Kinds at hlow; omega
    unfold Pooled at hR
    generalize W.ρ t i 9884 = kd at *
    generalize W.ρ t i 9892 = tl at *
    generalize W.ρ t i 119969 = st at *
    generalize W.ρ t i 10404 = rw' at *
    by_contra h1'
    obtain rfl | rfl | rfl : kd = 2 ∨ kd = 3 ∨ kd = 4 := by omega
    · rcases h9 with ⟨-, z, hz, x, hx, rfl⟩ | ⟨-, z, hz, x, hx, rfl⟩ <;> simp only [rowsA, rowsS, List.getD_cons_succ, List.getD_cons_zero] at hR <;> omega
    · have := hb (.inl rfl); have := hs.1 rfl
      rcases h9 with ⟨-, z, hz, x, hx, rfl⟩ | ⟨-, z, hz, x, hx, rfl⟩ <;> simp only [rowsA, rowsS, List.getD_cons_succ, List.getD_cons_zero] at hR <;> omega
    · have := hb (.inr rfl); have := hs.2 rfl
      rcases h9 with ⟨-, z, hz, x, hx, rfl⟩ | ⟨-, z, hz, x, hx, rfl⟩ <;> simp only [rowsA, rowsS, List.getD_cons_succ, List.getD_cons_zero] at hR <;> omega
end World
end Lachesis.MegaMoeEightGpus
