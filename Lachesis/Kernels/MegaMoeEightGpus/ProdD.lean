import Kernels.MegaMoeEightGpus.ProdC
import Kernels.MegaMoeEightGpus.CellsFrom

/-! # The events of a product -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i δ j : Nat} {i0 w r : W.E} {y : Ev Loc}

namespace World
theorem cell_bits (W : World k C) (c x y : Nat) : (W.H.space (k.own (.cell c x y))).bits = 32 := by
  rw [(res_cell W c x y).1]; rfl

/-- **What a write leaves, a read that takes it gets**, if all that the read takes is numbers. -/
theorem got {l : Loc} {p q n : Nat} (hr : W.H.Reads r) (hs : ∀ w' l', W.H.rf w' l' r → (W.H.wv w').obj = false) (h : W.H.rf w l r) (hp : (W.H.fp w)[p]? = some l) (hn : (W.H.wv w).part (W.H.space l).bits p = some n) (hq : (W.H.fp r)[q]? = some l) : (W.H.rv r).part (W.H.space l).bits q = some n := by
  rcases W.ha.wf.rv_wf r hr with ⟨ho, w', l', h1, h2⟩ | ⟨-, h1⟩
  · rw [h2, hs w' l' h1] at ho; cases ho
  · exact (h1 w l h).2 q p n hq hp hn

/-- What reads in a record's unit is an event with it. -/
theorem read_ev (hX : k.prog.Executes W.X.all W.H) {rc : Rec} (hr : (W.runs t)[i]? = some rc) {u p : Nat} {x : Ev Loc} {fp : List Loc} {op : AsyncOperand} {v : Val} (h : (rc.unit[u]?).bind (·[p]?) = some ⟨fp, .read .weak (.feed op) v⟩) (hx : (rc.own[0]?).bind (·[u]?) = some x) :
    ∃ e i1, W.H.ev e = .unit i1 ⟨fp, .read .weak (.feed op) v⟩ ∧ W.H.ev i1 = .own t (t, i) 0 x := by
  obtain ⟨e, i1, b, g1, g2, name', g3⟩ := hX.unit_event hr h ((own_of hr).2 hx)
  refine ⟨e, i1, ?_, g2⟩
  obtain ⟨h6, h7⟩ := Access.mk.inj g3
  rcases b with ⟨f, o⟩
  simp only at h6 h7
  subst h6
  cases o <;> simp [Op.mapR] at h7
  obtain ⟨rfl, rfl, rfl⟩ := h7; exact g1

/-- **The events of a product** at record `i`: for each block of the pair the reads of its unit; and its write, whose numbers are the arithmetic's of what these got. -/
theorem mul_ev (hX : k.prog.Executes W.X.all W.H) (TN : Sums W) (h0 : W.H.ev i0 = .own t (t, i) 0 y) (hy : y ≠ .fail) (hx : (W.pc t i, δ, j) ∈ mulL) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n q r kd : Nat) (own : Bool), rnd W t i = n + 1 ∧ stp W t i = begins W t.1 n + q + 1 ∧ q < lenAt W t.1 n ∧ W.Posted t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 192 ∧ W.Posted t.1 n 0 kd ∧ kd ≠ 0 ∧ own = decide (3 ≤ kd) ∧ ∀ h < 2, ∃ (acc : Bool) (m : Nat) (rs : List (List Loc × AsyncOperand)) (u : Nat → Val) (V : Nat), acc = decide (4 * q + j ≠ 0) ∧ m = r16 r / 2 ∧
      Reads k own (ld t.1) (ld t.1 + h) ((begins W t.1 n + q) % 6) j (192 * (n % 2)) m acc rs ∧ (∀ {p fp op}, rs[p]? = some (fp, op) → ∃ e i1, W.H.ev e = .unit i1 ⟨fp, .read .weak (.feed op) (u p)⟩ ∧ W.H.ev i1 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r)))) ∧
      (∀ {R M : Nat}, R < 128 → M < 2 * m → ∀ {xs ys : Nat → Nat} {c wa wb s : Nat}, (∀ i < 32, (u 0).part (wideA own) (32 * R + i) = some (xs i)) → (∀ i < 32, (u (1 + M / m)).part 8 (32 * (M % m) + i) = some (ys i)) →
        (if acc then (u 3).part 32 (2 * m * R + M) else some 0) = some c → (u (3 + acc.toNat)).part 32 R = some wa → (u (4 + acc.toNat)).part 32 (R / 32 * (2 * m) + M) = some wb → c < 2 ^ 32 →
        dot (core (eltOf own)) blackwell [bits wa (8 * j) 8] [bits wb (8 * j) 8] ⟨(List.range 32).map xs, operand_length⟩ ⟨(List.range 32).map ys, operand_length⟩ c = some s → (Val.num V).part 32 (2 * m * R + M) = some s) ∧
      ∀ {w i1 : W.E} {b : Access Loc W.E .unit} {x : Ev Loc} {v x1 y1 : Nat}, W.H.ev w = .unit i1 b → W.H.ev i1 = .own t (t, i) 0 x → b.op = .write .weak v → k.own (.cell (ld t.1 + h) x1 y1) ∈ b.fp →
        W.H.wv w = .num V ∧ ∀ R < 128, ∀ M < 2 * m, (W.H.fp w)[2 * m * R + M]? = some (k.own (.cell (ld t.1 + h) R (192 * (n % 2) + M))) := by
  have hi := in_runs h0
  have hp := past_of h0
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨a1, a2, n, q, r, kd, own, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3⟩ := mul_at TN hr hp (valid_of_ev h0 hy hr) hx
  refine ⟨a1, a2, n, q, r, kd, own, a3, a4, a5, a6, a7, a8, a9, a10, a11, fun h hh => ?_⟩
  obtain ⟨U, c1, rs, u, D, V, c2, c3, c4, c5, c6⟩ := b3 h hh
  refine ⟨_, _, rs, u, V, rfl, rfl, c2, fun {p fp op} hq => ?_, fun {R M} hR hM => c6 hR hM, fun {w i1 b x v x1 y1} e1 e2 e3 e4 => ?_⟩
  · have hplt := (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨e, i1, g1, g2⟩ := read_ev hX hr (u := h) (p := p) (x := .issue (.mma (192 * (n % 2)) (256, r16 r))) (fp := fp) (op := op) (v := u p) (by
      rw [c1, Option.bind_some, c5, List.getElem?_append_left (by simpa using hplt), List.getElem?_map, List.getElem?_zipIdx, hq]; simp) (by
      rw [b2]; simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, c1, Option.map_some])
    exact ⟨e, i1, g1, g2⟩
  · obtain ⟨t', n', h', j', rc', b0, x', d1, d2, d3, -, d4, -, -, -, -, d5⟩ := unit_pos e1 (.inl ⟨_, e4⟩)
    rw [e2] at d3; cases d3
    obtain rfl := Option.some.inj (hr.symm.trans d1)
    have d5 := (d5 .weak v).2 e3
    have write : ∀ {U : List (Access Loc Nat .unit)} {rs : List (List Loc × AsyncOperand)} {u : Nat → Val} {D : List Loc} {V : Nat}, U = rs.zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (u j)⟩ : Access Loc Nat .unit)) ++ [⟨D, .write .weak V⟩] → b0 ∈ U → b0.fp = D ∧ v = V := fun hU hb => by
      rw [hU] at hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩ := List.mem_map.1 hb; cases d5
      · rw [List.mem_singleton.1 hb] at d5 ⊢; cases d5; exact ⟨rfl, rfl⟩
    obtain ⟨U', d6, d7⟩ := Option.bind_eq_some_iff.1 d2
    have hh' : h' < 2 := by rw [← b1]; exact (List.getElem?_eq_some_iff.1 d6).1
    have hhh : h' = h := by
      obtain ⟨U2, k1, rs2, u2, D2, V2, -, -, k2, k3, -⟩ := b3 h' hh'
      rw [d6] at k1; cases k1
      obtain ⟨k4, -⟩ := write k3 (List.mem_of_getElem? d7)
      rw [d4, k4] at e4
      obtain ⟨_, _, k5⟩ := k2 _ e4
      have k5 := (Prod.mk.inj k5).2
      injection k5 with k5; omega
    subst hhh
    rw [d6] at c1; cases c1
    obtain ⟨k4, rfl⟩ := write c5 (List.mem_of_getElem? d7)
    refine ⟨by simp [Exec.wv, Exec.acc?, e1, e3], fun R hR M hM => ?_⟩
    exact unit_at_cell e1 (by rw [d4, k4]; exact c3 R hR M hM)
end World
end Lachesis.MegaMoeEightGpus
