import Kernels.MegaMoeEightGpus.PoolP
import Kernels.MegaMoeEightGpus.PoolI
import Kernels.MegaMoeEightGpus.PoolVT

/-! # Which lines touch the tiles' words, the ring and the table of origins, and where -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The bytes asked about: the tiles' and slices' words, and the ring's. -/
def InPool (o : Nat) : Prop := 37632 ≤ o ∧ o < 21140224 ∨ Pooled o

namespace World
/-- The ranks' buffers lie apart in a process. -/
theorem buf_same (W : World k C) {q q' x y : Nat} (hq : q < 8) (hq' : q' < 8) (hx : x < At.size) (hy : y < At.size) (h : C.buffer k.r q + x = C.buffer k.r q' + y) : q = q' := by
  have key : ∀ {q : Nat}, q < 8 → ∃ A, k.ℓ.allocs[q]? = some A ∧ A.base = C.buffer k.r q ∧ A.size = At.size := fun {q} hq => by
    have h1 := congrArg (·[q]?) W.set.host.tensors
    have h2 := W.set.host.buffers q hq
    simp only [List.getElem?_map] at h1
    rw [List.getElem?_append_left (by simpa using hq), List.getElem?_replicate, ite_eq_left (by omega)] at h1
    obtain ⟨A, h3, h4⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨A, h3, ?_, h4⟩
    unfold base at h2
    rw [h3] at h2; exact h2
  obtain ⟨A, a1, a2, a3⟩ := key hq
  obtain ⟨B, b1, b2, b3⟩ := key hq'
  obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := W.set.admits
  by_contra hne
  have := hdis _ _ _ _ a1 b1 hne
  omega

/-- **A line's operand reaches these bytes only at the lines of the tables**, on its size, and in its line's part. -/
theorem asked (K : Fetches W) (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) (hj : j < y.2) (ha : Addr k (v + j) k.r o) (hR : InPool o) :
    ∃ a lo hi', (W.pc t i, lo, hi') ∈ askT ++ wipeT ∧ v = C.buffer k.r k.r + a ∧ a % y.2 = 0 ∧ 128 % y.2 = 0 ∧ (a ≤ o ∧ o < a + y.2) ∧ lo ≤ a ∧ a + y.2 ≤ hi' := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hg := TN t i hi hp
  obtain ⟨ho, hsz⟩ := ha.buffer W.set W.set.gpu
  obtain ⟨hB, h64, h16⟩ := buf_room W W.set.gpu
  have hlt : W.pc t i < 6503 := by
    by_contra h
    have h1 : W.pc t i < 6505 := N.lt
    rcases (show W.pc t i = 6503 ∨ W.pc t i = 6504 by omega) with h | h <;> rw [h] at hy <;> cases hy
  have hs := starts_ok W t
  rcases offs_ok hlt with hc | ⟨⟨p, lo, hi'⟩, hx, h⟩ | h
  · exfalso
    unfold offOk at hc
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq, List.isEmpty_iff] at hc
    rcases hc with hc | ⟨h118, hc⟩
    · rw [hc] at hy; cases hy
    have hK := known_at hi hp hg.owed ⟨h118, hlt⟩
    rcases hc with h | h
    · obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 h
      rw [blt_dec, decide_eq_true_eq] at h4
      obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
      have := hK.cons hs (pos := false) (by simp [hK.past c0 h5]) c h6
      have h7 := this.1.trans this.2
      omega
    · have h3 := List.all_eq_true.1 h y hy
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
      obtain ⟨h16', h3⟩ := h3
      obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
      obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
      rw [Bool.and_eq_true, Bool.or_eq_true, beq_dec, beq_dec, decide_eq_true_eq, decide_eq_true_eq] at h7
      obtain ⟨hb, h7⟩ := h7
      have hv' := rd_ok N.win N.lt32 N.on.2 h4
      rw [hv] at hv'
      have hv' := Option.some.inj hv'
      -- a place in some rank's buffer is there in this one's
      have fin : ∀ {a b : Nat}, r.le ⟨r.b, a, b - y.2, 1, 0⟩ = true → y.2 ≤ b → b ≤ At.size → a ≤ o ∧ o < b := fun {a b} g hh hh' => by
        obtain ⟨s, z, e0, e1, e2, e3, -⟩ := le_ok (hK.at_ hs (by simp) h6) g
        have h5 : ∃ q < 8, s = C.buffer k.r q := by rcases hb with hb | hb <;> rw [hb] at e0 <;> [exact ⟨k.r, W.set.gpu, e0⟩; exact e0]
        obtain ⟨q, hq, rfl⟩ := h5
        rw [show wrap r.b = 0 by rcases hb with hb | hb <;> rw [hb] <;> exact wrap_off (by decide) (by decide), Nat.modEq_zero_iff, ← hv'] at e1
        have e2 : a ≤ z := e2
        have e3 : z ≤ b - y.2 := e3
        have : q = k.r := W.buf_same hq W.set.gpu (x := z + j) (y := o) (by omega) (by omega) (by omega)
        subst this; omega
      have hsz' : At.size = 3699186432 := rfl
      simp only [Bool.or_eq_true] at h7
      unfold InPool Pooled at hR
      rcases h7 with ((h7 | h7) | h7) | h7
      · have := fin h7 (by omega) (by omega); omega
      · have := fin h7 (by omega) (by omega); omega
      · have := fin h7 (by omega) (by omega); omega
      · have := fin h7 (by omega) (by omega); omega
  · obtain rfl : p = W.pc t i := h
    rcases List.mem_append.1 hx with hx1 | hx1
    · have h := List.all_eq_true.1 ask_ok _ hx1
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
      obtain ⟨⟨h118, -⟩, h⟩ := h
      have h := List.all_eq_true.1 h y hy
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq] at h
      obtain ⟨⟨⟨h8, h0⟩, h128⟩, h3⟩ := h
      obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
      obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
      obtain ⟨s, z, e0, e1, e2, e3, e4⟩ := le_ok ((known_at hi hp hg.owed ⟨h118, hlt⟩).at_ hs (by simp) h6) h7
      have hv' := rd_ok N.win N.lt32 N.on.2 h4
      rw [hv] at hv'
      rw [starts_one] at e0
      rw [show wrap 1 = 0 from wrap_off (by decide) (by decide), Nat.modEq_zero_iff, ← Option.some.inj hv', e0] at e1
      have e2 : lo ≤ z := e2
      have e3 : z ≤ hi' - y.2 := e3
      have e4 : z % y.2 = 0 := by have : z % y.2 = 0 % y.2 := e4; rw [this, Nat.zero_mod]
      have h9 : 8 ≤ hi' := (by decide : ∀ x ∈ askT, 8 ≤ x.2.2) _ hx1
      exact ⟨z, lo, hi', hx, e1, e4, h128, by omega, e2, by omega⟩
    · rcases List.mem_cons.1 hx1 with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        obtain ⟨g1, b, g2, g3⟩ := slices_at hi hp h1 hy
        rw [hv] at g3
        have g3 := Option.some.inj g3
        rw [g1] at hj ⊢
        exact ⟨21009152 + 4 * b, _, _, hx, by omega, by omega, by decide, by omega, by omega, by omega⟩
      · obtain ⟨⟨p, v', c, o', two⟩, h1, h2⟩ := List.mem_map.1 h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        have h3 : p = W.pc t i := h3
        subst h3
        obtain ⟨g1, g3⟩ := clears_at hi hp h1 hy
        have h640 := Nat.mod_lt (W.ρ t i v' % 2 ^ 32) (show 0 < 640 by decide)
        generalize W.ρ t i v' % 2 ^ 32 % 640 = b at *
        have ho' : o' % 8 = 0 := (by decide : ∀ x ∈ clears, x.2.2.2.1 % 8 = 0) _ h1
        rw [hv] at g3
        have g3 := Option.some.inj g3
        obtain ⟨ya, yn⟩ := y
        simp only at g1 hj
        cases two <;> simp only [ite_true, ite_false, Bool.false_eq_true] at g1 g3 <;> subst g1
        · exact ⟨o' + 4 * b, _, _, hx, by omega, by show (o' + 4 * b) % 4 = 0; omega, (by decide : 128 % 4 = 0), ⟨by omega, by show o < o' + 4 * b + 4; omega⟩, by omega, by show o' + 4 * b + 4 ≤ o' + 640 * 4; omega⟩
        · exact ⟨o' + 8 * b, _, _, hx, by omega, by show (o' + 8 * b) % 8 = 0; omega, (by decide : 128 % 8 = 0), ⟨by omega, by show o < o' + 8 * b + 8; omega⟩, by omega, by show o' + 8 * b + 8 ≤ o' + 640 * 8; omega⟩
  · exfalso
    unfold InPool Pooled at hR
    obtain ⟨x, hx', e1, -, e2, e3⟩ := at_site TN hi hp hy hv hj ha W.set.gpu
    have e4 := List.all_eq_true.1 far_sites x hx'
    simp only [e1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ble_dec, decide_eq_true_eq] at e4
    obtain ⟨e4, e5⟩ := e4
    have h1 : W.pc t i ∉ [6376, 6383, 6390, 6398, 6406, 6414, 6422, 6430, 6438, 6446, 6454, 6462, 6470, 6478] := fun h => by
      rw [List.any_eq_false] at e4; exact e4 _ h (by simp)
    by_cases h2 : W.pc t i ∈ [4055, 4589, 5141]
    · have := inner_far TN hi hp h2 hy hv hj ho; omega
    by_cases h3 : W.pc t i = 623
    · rw [h3] at e5; have := e5.resolve_left (by decide); omega
    by_cases h4 : W.pc t i = 5857
    · obtain ⟨q, -, e6, z, e7, e8, e9⟩ := fetch_site K hi hp h4 hy hv
      rw [e6 rfl] at e7; omega
    have h5 : W.pc t i ∈ rowLs.map (·.1) := by
      simp only [elsewhere, List.mem_cons, List.not_mem_nil, or_false] at h h1 h2
      simp only [rowLs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      omega
    obtain ⟨g1, e, he, q, hq, s, hs', g3⟩ := rows_at hi hp h5 hy
    rw [hv] at g3
    have g3 := Option.some.inj g3
    rw [g1] at hj
    unfold At.slot at g3; omega
end World
end Lachesis.MegaMoeEightGpus
