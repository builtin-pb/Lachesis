import Kernels.MegaMoeEightGpus.DataSeed
import Kernels.MegaMoeEightGpus.DataRow
import Kernels.MegaMoeEightGpus.PoolP

/-! # What stands in the ring for the row at a place -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j p q x c : Nat}

/-- **What the parts places, pool and own say of the turns in which rows are fetched.** -/
structure RingFacts (W : World k C) : Prop where
  told : ToldAll W
  /-- Whoever writes there writes for the place that its warp has in the turn (pool, `put_for`). -/
  put : ∀ {e : W.E} {o : Nat}, W.Mine e → W.H.Writes e → W.H.In e (buf k o) → Pooled o → ∃ t i, i < (W.runs t).length ∧ W.Past t i ∧ W.Put e t i ∧ W.Spot t i o
  /-- What a lane has to store there it does (pool). -/
  puts : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.Done t i → W.pc t i ∈ pullSt → Lane (W.pc t i) (ln t) → ∃ w, W.Put w t i
  /-- Each turn is for one row of one rank, and all its lanes know which (places, `Totals.slot`). -/
  known : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → 643 ≤ W.pc t i ∧ W.pc t i < 777 → ∃ q x c, Turns W t i q x c
  one : RowOne W
  low : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → 643 ≤ W.pc t i ∧ W.pc t i < 777 → W.place t i < 122880
  /-- A place is one warp's in one turn (places, `place_once`). -/
  once : ∀ {t u : Thread k} {i j : Nat}, i < (W.runs t).length → j < (W.runs u).length → W.Past t i → W.Past u j → 643 ≤ W.pc t i ∧ W.pc t i < 777 → 643 ≤ W.pc u j ∧ W.pc u j < 777 → W.place t i = W.place u j → Mate t u ∧ trn W t i = trn W u j
  same : ∀ {t u : Thread k} {i j : Nat}, i < (W.runs t).length → j < (W.runs u).length → W.Past t i → W.Past u j → 643 ≤ W.pc t i ∧ W.pc t i < 777 → 643 ≤ W.pc u j ∧ W.pc u j < 777 → Mate t u → trn W t i = trn W u j → W.place t i = W.place u j
  /-- What a copy out of a warp's place reads was copied in in the same turn (own). -/
  row : RowFrom W

/-- **Who has the place of a seated row** fetches that row. -/
theorem RingFacts.turn (G : RingFacts W) (A : Sits W false p q x c) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 643 ≤ W.pc t i ∧ W.pc t i < 777) (hpl : W.place t i = p) : Turns W t i q x c := by
  obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7⟩ : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6 := A
  obtain ⟨hm, hn⟩ := G.once a1 hi a2 hp (by omega) h (a4.trans hpl.symm)
  obtain ⟨q', x', c', T⟩ := G.known a1 a2 (by omega)
  have T' := G.one a1 hi a2 hp (by omega) h hm hn T
  have e1 : q' = q := T.rank.symm.trans a5
  have e2 := T.word.symm.trans a6
  have e3 := T.copy
  obtain ⟨rfl, rfl, rfl⟩ : q' = q ∧ x' = x ∧ c' = c := ⟨e1, by omega, by omega⟩
  exact T'

/-- A store of a word leaves its four bytes. -/
theorem word_leaves {w : W.E} {o z : Nat} (hw : W.H.ev w = .own t (t, i) 0 (.acc ⟨bytesOf k k.r o 4, .write .weak z⟩)) {b : Nat} (hb : b < 4) : LeavesAt W.X w (buf k (o + b)) (z / 256 ^ b % 256) := by
  have hf : W.H.fp w = wordAt k.r o 4 := fp_word W.set.gpu hw
  refine ⟨by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR], by unfold Exec.In; rw [hf]; exact mem_word.2 ⟨b, hb, rfl⟩, fun p hp => ?_⟩
  rw [hf] at hp
  obtain ⟨h1, h2⟩ := word_get hp
  have h3 : o + b = o + p := by unfold buf bufOf at h2; injection h2 with _ h2; injection h2
  obtain rfl : p = b := by omega
  have hv : W.H.wv w = .num z := by simp [Exec.wv, Exec.acc?, hw, Op.mapR]
  rw [hv]
  show some (z / 2 ^ (8 * p) % 2 ^ 8) = _
  rw [pow_mul]; rfl

/-- **Whatever is written for a seated row in the ring leaves the row's numbers there**: the row, its scales, its weight. -/
theorem ring_leaves (F : Finished W) (G : RingFacts W) (A : Sits W false p q x c) {w : W.E} (mw : W.Mine w) (hw : W.H.Writes w) :
    (∀ z < 7168, W.H.In w (buf k (At.row + 7168 * p + z)) → LeavesAt W.X w (buf k (At.row + 7168 * p + z)) (given k.S (MegaMoeEightGpus.source k.j q) (7168 * x + z))) ∧
    (∀ a < 224, W.H.In w (buf k (ring.scaleAt At.rowScale p a)) → LeavesAt W.X w (buf k (ring.scaleAt At.rowScale p a)) (given k.S (MegaMoeEightGpus.source k.j q) (At.scale - At.token + 224 * x + a))) ∧
    ∀ b < 4, W.H.In w (buf k (1492753152 + 4 * p + b)) → LeavesAt W.X w (buf k (1492753152 + 4 * p + b)) (given k.S (MegaMoeEightGpus.source k.j q) (At.weight - At.token + 4 * (6 * x + c) + b)) := by
  have hc : At.row = 391748352 ∧ At.rowScale = 1272552192 ∧ At.scale = 289312512 ∧ At.token = 165449472 ∧ At.weight = 294012672 ∧ At.sharedInner = 325393152 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨u0, j0, a1, a2, a3, a4, -, -, hc6⟩ : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6 := id A
  have hp : p < 122880 := by rw [← a4]; exact G.low a1 a2 (by omega)
  have hsc := scr_lt (show p % 192 < 192 from Nat.mod_lt _ (by decide))
  -- the record that writes, and its place
  have key : ∀ {o P l : Nat}, Pooled o → P ∈ 757 :: pullSt → Lane P l → putAt P l p ≤ o ∧ o < putAt P l p + putLen P → W.H.In w (buf k o) → ∃ t i, i < (W.runs t).length ∧ W.Past t i ∧ W.Put w t i ∧ W.pc t i = P ∧ W.place t i = p ∧ (P = 709 ∨ P = 721 → ln t = l) ∧ Turns W t i q x c := fun {o P l} hR hP hl ho hin => by
    obtain ⟨t, i, b1, b2, b3, b4, b5, b6⟩ := G.put mw hw hin hR
    have hpc : 643 ≤ W.pc t i ∧ W.pc t i < 777 := by
      have := b4; simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at this; omega
    have hlow := G.low b1 b2 hpc
    obtain ⟨e1, e2, e3⟩ := put_inj b4 hP hlow hp b5 hl b6 ho
    exact ⟨t, i, b1, b2, b3, e2, e1, fun h => e3 (by rw [e2]; exact h), G.turn A b1 b2 hpc e1⟩
  refine ⟨fun z hz hin => ?_, fun a ha hin => ?_, fun b hb hin => ?_⟩
  · obtain ⟨t, i, b1, b2, b3, b4, b5, -, T⟩ := key (P := 757) (l := 0) (.inr (by omega)) (.head _) ⟨by decide, by decide⟩ ⟨by simp only [putAt]; omega, by simp only [putAt, putLen, ite_true]; omega⟩ hin
    obtain ⟨-, e0, y, b, h1, h2⟩ := b3.resolve_right fun h => by have := h.1; rw [b4] at this; revert this; decide
    obtain ⟨r, w', u0, c1, c2, c3⟩ := copied_out G.told b4 h1
    have hb' : b = ⟨bufRun k k.r (391748352 + 7168 * (W.place t i % 122880)) 7168, .copy r⟩ := by
      rcases c3 h2 with e | e
      · exfalso; rw [e] at hw; simp [Exec.Writes, Exec.acc?, c1, Op.writes] at hw
      · rw [e, c2] at h2; cases h2; rfl
    subst hb'
    have := row_value F G.told G.row G.one b4 h1 T h2 hz
    rw [b5, Nat.mod_eq_of_lt hp] at this
    exact this
  · have e0 : ring.scaleAt At.rowScale p a = 1272552192 + 4 * (983040 * (a / 4) + 256 * (p / 192) + scr (p % 192)) + a % 4 := by
      show At.rowScale + (4 * (983040 * (a / 4) + (256 * (p / 192) + turn (p % 192))) + a % 4) = _
      unfold MegaMoeEightGpus.turn scr; omega
    rw [e0] at hin ⊢
    have hR : Pooled (1272552192 + 4 * (983040 * (a / 4) + 256 * (p / 192) + scr (p % 192)) + a % 4) := .inr (by omega)
    by_cases h32 : a / 4 < 32
    · obtain ⟨t, i, b1, b2, b3, b4, b5, b6, T⟩ := key (P := 709) (l := a / 4) hR (by decide) ⟨h32, fun h => by omega⟩ ⟨by simp only [putAt]; omega, by rw [show putLen 709 = 4 from rfl]; simp only [putAt]; omega⟩ hin
      obtain ⟨-, z, h1, h2⟩ := b3.resolve_left fun h => by have := h.1; omega
      have hln := b6 (.inl rfl)
      have V := seed_value F (P := 709) (.head _) b1 b2 b4 T h2 (o := At.scale - At.token + 224 * x + 4 * (a / 4)) (by have := T.row; omega) (by omega) fun {j y a'} hj hpj hpc' Tj hl => by
        obtain ⟨-, -, s3, -⟩ := turn_srcs
        unfold srcIs at s3
        rw [hl] at s3
        obtain ⟨tm, f1, f2⟩ := (Option.any_eq_true _ _).1 s3
        have N := W.nx (List.getElem?_eq_getElem hj)
        have e2 : lnT.eval (W.ρ t j) = a / 4 := (ln_num hj.le).trans hln
        rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t j).pc) _ = some tm by rw [show (W.st t j).pc = 705 from hpc']; exact f1), ← strip_eval, sameT_eq f2, (turn_from hj.le hpj (by omega) Tj).2.2 lnT (by omega), e2]
        congr 1; omega
      rw [b4, b5, hln] at h1
      have := word_leaves h1 (Nat.mod_lt a (by decide : 0 < 4))
      rw [V _ (Nat.mod_lt a (by decide))] at this
      rw [show At.scale - At.token + 224 * x + a = At.scale - At.token + 224 * x + 4 * (a / 4) + a % 4 by omega]
      exact this
    · obtain ⟨t, i, b1, b2, b3, b4, b5, b6, T⟩ := key (P := 721) (l := a / 4 - 32) hR (by decide) ⟨by omega, fun _ => by omega⟩ ⟨by simp only [putAt]; omega, by rw [show putLen 721 = 4 from rfl]; simp only [putAt]; omega⟩ hin
      obtain ⟨-, z, h1, h2⟩ := b3.resolve_left fun h => by have := h.1; omega
      have hln := b6 (.inr rfl)
      have V := seed_value F (P := 721) (.tail _ (.head _)) b1 b2 b4 T h2 (o := At.scale - At.token + 224 * x + 4 * (a / 4)) (by have := T.row; omega) (by omega) fun {j y a'} hj hpj hpc' Tj hl => by
        obtain ⟨-, -, -, s4⟩ := turn_srcs
        unfold srcIs at s4
        rw [hl] at s4
        obtain ⟨tm, f1, f2⟩ := (Option.any_eq_true _ _).1 s4
        have N := W.nx (List.getElem?_eq_getElem hj)
        have e2 : (Term.binary (.add 32) lnT (.lit 32)).eval (W.ρ t j) = a / 4 := by
          have : lnT.eval (W.ρ t j) = a / 4 - 32 := (ln_num hj.le).trans hln
          simp only [Term.eval, op_add, this]; omega
        rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t j).pc) _ = some tm by rw [show (W.st t j).pc = 716 from hpc']; exact f1), ← strip_eval, sameT_eq f2, (turn_from hj.le hpj (by omega) Tj).2.2 _ (by omega), e2]
        congr 1; omega
      rw [b4, b5, hln] at h1
      have := word_leaves h1 (Nat.mod_lt a (by decide : 0 < 4))
      rw [V _ (Nat.mod_lt a (by decide))] at this
      rw [show At.scale - At.token + 224 * x + a = At.scale - At.token + 224 * x + 4 * (a / 4) + a % 4 by omega]
      have e3 : putAt 721 (a / 4 - 32) p + a % 4 = 1272552192 + 4 * (983040 * (a / 4) + 256 * (p / 192) + scr (p % 192)) + a % 4 := by simp only [putAt]; omega
      rw [e3] at this; exact this
  · obtain ⟨t, i, b1, b2, b3, b4, b5, -, T⟩ := key (P := 743) (l := 0) (.inr (by omega)) (by decide) ⟨by decide, by decide⟩ ⟨by simp only [putAt]; omega, by rw [show putLen 743 = 4 from rfl]; simp only [putAt]; omega⟩ hin
    obtain ⟨-, z, h1, h2⟩ := b3.resolve_left fun h => by have := h.1; omega
    have V := seed_value F (P := 743) (.tail _ (.tail _ (.head _))) b1 b2 b4 T h2 (o := At.weight - At.token + 4 * (6 * x + c)) (by have := T.row; omega) (by omega) fun {j y a'} hj hpj hpc' Tj hl => by
      obtain ⟨-, s2, -⟩ := turn_srcs
      unfold srcIs at s2
      rw [hl] at s2
      obtain ⟨tm, f1, f2⟩ := (Option.any_eq_true _ _).1 s2
      have N := W.nx (List.getElem?_eq_getElem hj)
      rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t j).pc) _ = some tm by rw [show (W.st t j).pc = 687 from hpc']; exact f1), ← strip_eval, sameT_eq f2, (turn_from hj.le hpj (by omega) Tj).2.1]
      congr 1; omega
    rw [b4, b5] at h1
    have := word_leaves h1 hb
    rw [V b hb] at this; exact this
end Lachesis.MegaMoeEightGpus
