import Kernels.MegaMoeEightGpus.DataSeat
import Kernels.MegaMoeEightGpus.Told13
import Kernels.MegaMoeEightGpus.PoolN

/-! # Whose row stands at a place of the ring

A rank that sends a row and place writes it into one word of the owner's list, by one lane of its own; so two places of the ring never have one row for one copy. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j q x c : Nat}

theorem lanes480 : ∀ w < 16, ∀ r < 2, (roleAt 480).testBit (2 * w + r) = true → w < 4 := by decide +kernel
/-- Within a launch one lane, once, stores a row and place. -/
theorem World.item_once (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) {t t' : Thread k} {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs t').length) (hp : W.Past t i) (hp' : W.Past t' i') (h : W.pc t i = 480) (h' : W.pc t' i' = 480) (he : item t = item t') : W.ρ t i 3780 = W.ρ t' i' 3780 := by
  obtain ⟨-, a1, -⟩ := at_slot U B Kn hi hp h
  obtain ⟨-, a2, -⟩ := at_slot U B Kn hi' hp' h'
  have r1 := lanes480 _ (W.wp_lt t) _ (rk_lt t) (by rw [← h]; exact role hi hp (by omega))
  have r2 := lanes480 _ (W.wp_lt t') _ (rk_lt t') (by rw [← h']; exact role hi' hp' (by omega))
  unfold item at he
  obtain rfl : t = t' := thr_ext (by omega) (by omega) (by omega)
  obtain rfl := pass_once (.tail _ (.head _)) hi hi' hp hp' h h' slot_lines.2.2.2.2.2.1 (by decide)
  rfl

/-- **A row and place stands in one word of an owner's list.** -/
theorem Listed.slot (U : W.X.Each Uses) (B : W.X.Each Begins) {e q s s' n : Nat} (h : Listed W e q s n) (h' : Listed W e q s' n) : s = s' := by
  obtain ⟨e1, q1, s1, a, rfl, rfl, rfl, a1, a2⟩ := h
  obtain ⟨e2, q2, s2, a', b1, b2, rfl, b3, b4⟩ := h'
  have b1 : e2 = e1 := Fin.ext b1
  have b2 : q2 = q1 := Fin.ext b2
  subst b1 b2
  obtain ⟨⟨t0, t1, t2, t3⟩, v, hv, -⟩ := id a1
  have hlt : kernel k.j q2 < k.S.launches.length := by rw [← show t0.1.val = kernel k.j q2 from t1]; exact t0.1.isLt
  have h' := W.X.ksetup (κ := ⟨_, hlt⟩) rfl q2.isLt
  obtain ⟨hj, hr'⟩ := Run.job_kernel (S := k.S) (κ := ⟨_, hlt⟩) (j := k.j) rfl q2.isLt
  let W' : World ⟨k.S, ⟨_, hlt⟩⟩ C := W.X.at (k := ⟨k.S, ⟨_, hlt⟩⟩) h'
  have e3 : W'.me = q2 := Fin.ext hr'
  have p1 : (W'.X.letters (Run.slots C)).put (W.me, e2, W'.me, s1) (⟨k.S, ⟨_, hlt⟩⟩ : Job).j a := by rw [e3, hj]; exact a1
  have p2 : (W'.X.letters (Run.slots C)).put (W.me, e2, W'.me, s2) (⟨k.S, ⟨_, hlt⟩⟩ : Job).j a' := by rw [e3, hj]; exact b3
  have Bg : Begins W' := B _ h' ⟨a, (Run.mine_iff (h := h')).2 ⟨t0, by obtain ⟨_, _, _, h⟩ := t2; simp [Exec.thOf, h], t1⟩⟩
  have Kn : Experts W' := World.experts (W := W') U
  obtain ⟨t, i, j, y, c1, c2, c3, c4⟩ := World.slot_put_is (W := W') U Bg Kn p1
  obtain ⟨t', i', j', y', d1, d2, d3, d4⟩ := World.slot_put_is (W := W') U Bg Kn p2
  have c5 := World.ev_slot (W := W') U Bg Kn c1 c2
  have d5 := World.ev_slot (W := W') U Bg Kn d1 d2
  have c6 : W.H.wv a = .num (item t + 1) := by simp [Exec.wv, Exec.acc?, show W.H.ev a = _ from c5]
  have d6 : W.H.wv a' = .num (item t' + 1) := by simp [Exec.wv, Exec.acc?, show W.H.ev a' = _ from d5]
  have hit : item t = item t' := by
    have e1 := Val.num.inj (c6.symm.trans a2)
    have e2 := Val.num.inj (d6.symm.trans b4)
    omega
  rw [← c4, ← d4]
  exact World.item_once (W := W') U Bg Kn (ev_len c1) (ev_len d1) (past_of c1) (past_of d1) c2 d2 hit

local notation "Nr" => rowsFor k C

/-- The row at place `p` is row `x` of rank `q`, for its copy `c`, whose expert is the rank's `e`. -/
structure Stood (W : World k C) (p q x c : Nat) : Prop where
  low : q < 8 ∧ x < k.rows ∧ c < 6
  expert : ∃ e < 48, C.expert k.j q x c = 48 * k.r + e ∧ ∃ z < Nr e, p = Arith.spot Nr e z ∧ ∃ s, (Arith.seat (fun q => C.sent k.j q k.r e) z).1.val = q ∧ (Arith.seat (fun q => C.sent k.j q k.r e) z).2 = s ∧ Listed W e q s (6 * x + c + 1)

/-- **The three words of an origin are of one row and place.** -/
theorem stood (S : Sums W) (T : CountsRead W) (L : W.X.Lone) (V : W.X.Posted (Run.slots C)) {p q x c : Nat} (h0 : W.At p 0 q) (h1 : W.At p 1 x) (h2 : W.At p 2 c) : Stood W p q x c := by
  obtain ⟨u0, i0, a1, a2, a3, a4, a5⟩ := h0
  obtain ⟨u1, i1, b1, b2, b3, b4, b5⟩ := h1
  obtain ⟨u2, i2, c1, c2, c3, c4, c5⟩ := h2
  obtain ⟨e, he, z, hz, q0, s, -, a6, a7, a8, -, -⟩ := known_at S T L V a1 a2 (by omega)
  obtain ⟨e', -, z', hz', q1, s', -, b6, b7, -, -, b9, r, hr, b10⟩ := known_at S T L V b1 b2 (by omega)
  obtain ⟨e'', -, z'', hz'', q2, s'', -, c6, c7, -, -, c9, -⟩ := known_at S T L V c1 c2 (by omega)
  obtain ⟨rfl, rfl⟩ := Arith.spot_inj hz hz' (a6.symm.trans (a4.trans (b4.symm.trans b6)))
  obtain ⟨rfl, rfl⟩ := Arith.spot_inj hz hz'' (a6.symm.trans (a4.trans (c4.symm.trans c6)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a7.symm.trans b7)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a7.symm.trans c7)
  have hn := b9.one V c9
  obtain ⟨r1, r2, r3⟩ := rows_most W.set hr
  have hx : r.1 < k.rows := by
    simp only [Calls.places, Finset.mem_filter, Finset.mem_product, Finset.mem_range, W.set.rows, Option.getD_some] at hr
    exact hr.1.1
  have e1 := (rowNo_eval (ρ := W.ρ u1 i1) (x := r.1) (c := r.2) b10 r2 r1.le).1
  obtain ⟨f1, f2⟩ := rowNo_eval (ρ := W.ρ u2 i2) (x := r.1) (c := r.2) (hn.symm.trans b10) r2 r1.le
  have hq : q = q0.val := by
    have a8 : (originT 0).eval (W.ρ u0 i0) = q0 := a8
    rw [a5, a8]; omega
  have hx' : x = r.1 := by
    have e1 : (originT 1).eval (W.ρ u1 i1) = r.1 := e1
    rw [b5, e1]; omega
  have hc : c = r.2 := by
    rw [c5]
    change AluOp.apply (.sub 32) [(Term.binary (.add 32) (.var 5084) (.lit 4294967295)).eval (W.ρ u2 i2), AluOp.apply (.mulLo 32) [rowNoT.eval (W.ρ u2 i2), 6]] % 2 ^ 32 = _
    rw [f1, f2, op_mul, op_sub _ _ _ (by omega)]; omega
  subst hq hx' hc
  refine ⟨⟨q0.isLt, hx, r2⟩, e, he, r3, z, hz, a4.symm.trans a6, s, by rw [a7], by rw [a7], ?_⟩
  rw [← b10]; exact b9

/-- **A row and copy stand at one place.** -/
theorem Stood.one (U : W.X.Each Uses) (B : W.X.Each Begins) {p p' q x c : Nat} (h : Stood W p q x c) (h' : Stood W p' q x c) : p = p' := by
  obtain ⟨-, e, he, h1, z, hz, h2, s, h3, h4, h5⟩ := h
  obtain ⟨-, e', he', h1', z', hz', h2', s', h3', h4', h5'⟩ := h'
  obtain rfl : e = e' := by omega
  obtain rfl := h5.slot U B h5'
  have h32 : ∀ q : Fin 8, C.sent k.j q k.r e < 2 ^ 32 := fun q => by have := W.X.sent_le k.j q k.r e; omega
  have := Arith.seat_inj h32 hz hz' (Prod.ext (Fin.ext (h3.trans h3'.symm)) (h4.trans h4'.symm))
  rw [h2, h2', this]
end Lachesis.MegaMoeEightGpus
