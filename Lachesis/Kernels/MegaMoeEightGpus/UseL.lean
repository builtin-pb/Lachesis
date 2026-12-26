import Kernels.MegaMoeEightGpus.UseK
import Kernels.MegaMoeEightGpus.OwnFull
import Kernels.MegaMoeEightGpus.Places5
import Kernels.MegaMoeEightGpus.FarewellAll
import Kernels.MegaMoeEightGpus.OutAddr

/-! # The pulls from other ranks are over when the launch leaves its call

A load of another rank's expert, weight or scales comes before its warp's meeting at 722, and so before the turn's add; the copy of the row (680) tells the warp's barrier when it is over, a lane waits for that in the same turn (753), and the turn's add comes after. All adds come before the farewell, whose lanes signal the leave (1072). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- A lane past its turn's meeting at 761 has heard the turn's wait for its row. -/
theorem turn_wait (TN : ToldAll W) {t : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) (h : 761 < W.pc t i ∧ W.pc t i < 778) : ∃ q, (pullP W t.1 (wp t)).wait () (trn W t i + 1) q ∧ W.H.BasePath q e := by
  have T := W.way t
  have hi := ev_lt he
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := chosen753
  obtain ⟨j1, j2, j3, e1, -⟩ := dom_visit a7 hi.le h.1 h.2 (by decide)
  have h0 : 0 < cnt (W.st t) 726 j1 := by
    have := T.pot p726b (i := j1) (by omega) (a := 1) (by rw [show (W.st t j1).pc = 761 from j3]; decide) (by rw [show (W.st t j1).pc = 761 from j3]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  obtain ⟨u, J, b1, b2, b3, b4, b5, b6, b7⟩ := chosen a1 a2 (by decide) (by decide) a3 a4 a5 a6 p726b (β := 1) (by decide) he hc (i' := j1) (by omega) j3 h0
  obtain ⟨u0, u1, hrec⟩ := pull_wait b3 b4 b2 (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.X.all u J 1 0 = some _)
  have e2 : trn W u J = trn W t i := (b6 777 a8 (.inr (by decide))).trans e1
  exact ⟨q, ⟨u, J, u1, congrArg Fin.val b1.1, b1.2, b3, b2, by rw [e2], by rw [hq, e2, b1.1, b1.2]⟩, (b7 hq (tc_read hq)).1⟩

/-- **The turn's wait has heard that the copy in is over**, what it reads as well as what it writes. -/
theorem in_over (TN : ToldAll W) {t : Thread k} {i : Nat} {e0 q : W.E} {y : Ev Loc} (hx : W.pc t i = 680) (he0 : W.H.ev e0 = .own t (t, i) 0 y) (hq : (pullP W t.1 (wp t)).wait () (trn W t i + 1) q) :
    ∃ s, W.H.BasePath s q ∧ ∀ {e : W.E}, W.H.issueOf e = some e0 → W.H.obj e = false → W.H.CompletedBy e s := by
  have hi := ev_lt he0
  have hp := past_of he0
  have hw := pull_warp hi hp (by omega)
  obtain ⟨z, L⟩ := pull_rules TN hw he0 (by omega) rfl
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, hsy⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (by change 1 < 1 + 1; decide)
  obtain ⟨uq, jq, vq, k1, k2, k3, k4, k5, k6⟩ := hq
  have m : Mate t' t := ⟨Fin.ext h1, h2⟩
  rcases pullSeat_is hs with ⟨-, h, -⟩ | ⟨hpc, -, rfl, rfl⟩
  · cases h
  obtain ⟨rfl, rfl⟩ := lone_one m (p := 680) (K := 662) (by decide) h3 hi h4 hp hpc hx h5
  obtain ⟨-, rfl, b0, -⟩ := in_events TN hx he0
  rcases id hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
  · obtain rfl := b0 h6; rw [he0] at h6; cases h6
  obtain rfl := b0 h6
  exact ⟨a, (hA.sync h1 k6 k1 hsy).2, fun he ho => ⟨ho, .inl ⟨⟨i0, he, by simp [Exec.issueOf, h7]⟩, by simp [Exec.obj, Exec.acc?, h7, Access.signal, Op.obj, Upd.obj]⟩⟩⟩

/-- **Behind the farewell every turn's add is over**: that of the turn in which a lane is at a line of the turn. -/
theorem turn_added (S : Sums W) (O : Opened W) {u t : Thread k} {i1 i2 j2 : Nat} {e2 : W.E} {y2 : Ev Loc} (l1 : i1 < (W.runs u).length) (p1 : W.Past u i1) (hp : 572 ≤ W.pc u i1 ∧ W.pc u i1 < 778) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : W.Aft t i2) (c2 : W.H.tcgen05 e2 = false) :
    ∃ (v : Thread k) (iv : Nat) (a : W.E) (y : Ev Loc), Mate v u ∧ W.pc v iv = 776 ∧ trn W v iv = trn W u i1 ∧ W.H.ev a = .own v (v, iv) 0 y ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e2 := by
  obtain ⟨e, he, x, hx, g1⟩ := row_at S l1 p1 hp
  obtain ⟨v, iv, a, y, d1, d2, d3, d4, d5⟩ := add_over S O h2 ht c2 he hx
  have l2 := ev_lt d3
  have p2 := past_of d3
  obtain ⟨x', b1, -, b3, -, b5⟩ := turn_place S l2 p2 (by omega)
  obtain ⟨c3, c4⟩ := Arith.spot_inj b1 hx (b5.symm.trans d2)
  rw [num_is S l1 p1 (by omega)] at g1
  rw [num_is S l2 p2 (by omega), c3, c4, ← g1] at b3
  obtain ⟨s1, s2, s3⟩ := num_one (pulls_only l2 p2 (by omega)) (pulls_only l1 p1 (by omega)) (W.set.cta v) (W.set.cta u) b3
  exact ⟨v, iv, a, _, ⟨Fin.ext s1, s2⟩, d1, s3, d3, d4, d5.1⟩

/-- **A pull is over behind the farewell.** -/
theorem pull_over (TN : ToldAll W) (S : Sums W) (O : Opened W) {e a : W.E} {u t : Thread k} {i i2 j2 : Nat} {y2 : Ev Loc} (hi : i < (W.runs u).length) (hp : W.Past u i) (h : W.Pulls e u i) (pl : W.H.Plain e) (h2 : W.H.ev a = .own t (t, i2) j2 y2) (ht : W.Aft t i2) (c2 : W.H.tcgen05 a = false) : W.H.BaseCause e a := by
  rcases h with ⟨h, j, y, ev⟩ | ⟨h, i0, b, y, ev, ev0⟩
  · exact (polls_over S O ev h2 ((by decide : ∀ p ∈ pullLs, 572 ≤ p ∧ p < 722) _ h) ht pl.1 c2).1.reach
  · obtain ⟨v, iv, z, y', m, hz, hn, ez, cz, pz⟩ := turn_added S O hi hp (by omega) h2 ht c2
    obtain ⟨q, h3, h4⟩ := turn_wait TN ez cz (by omega)
    rw [m.1, m.2, hn] at h3
    obtain ⟨s, h5, h6⟩ := in_over TN h ev0 h3
    exact (h6 (by simp [Exec.issueOf, ev]) (pl.2 i0 (by simp [Exec.issueOf, ev])).2).reach.path ((h5.trans h4).trans pz)

/-- **The tokens** (`Rooms.tokens`): of any rank they are only read, the rank's own behind the wait for the writer, another's behind the announcements of all and before the launch leaves its call. -/
theorem tokens (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) (F : Tails W) (TN : ToldAll W) (S : Sums W) (O : Opened W) {e : W.E} {q o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hq : q < 8) (h1 : At.token ≤ o) (h2 : o < At.sharedInner) (hl : W.H.In e (bufOf q o)) :
    (W.H.Data e ∧ ¬W.H.Writes e) ∧ W.H.proxy e ≠ .tensormap ∧ W.H.proxy e ≠ .texture ∧ (q = k.r ∧ PastWait W e ∨ ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ Behind_ W p e ∧ ∀ {s d' : Fin 8} {a}, s.val = k.r → W.X.ranks.leave k.j s d' a → W.H.BaseCause e a) := by
  have K : Fetches W := fun hi hp hpc => fetch_at Kn hi hp hpc
  have Q : Polled W := fun hi hp hpc => by
    obtain ⟨P, hP, h⟩ : ∃ P ∈ pollsT, P.p = 491 := by decide
    obtain ⟨h48, p, y, a1, a2, a3⟩ := poll_seen hP hi hp (hpc.trans h.symm)
    exact ⟨_, _, p, y, rfl, a1, by obtain ⟨_, _, _, _, rfl⟩ := a2; exact tc_read a1, a3⟩
  obtain ⟨hd, h3, h4, h⟩ := token_read K F Q TN hM hmo hq h1 h2 hl
  refine ⟨hd, h3, h4, h.imp_right ?_⟩
  rintro ⟨t, i, hi, hp, hpl, d, x, p, a1, a2, a3⟩
  refine ⟨d, x, p, a1, a2, a3, fun {s d' a} hs ha => ?_⟩
  obtain rfl : s = W.me := Fin.ext hs
  obtain ⟨u, iu, j, b, b1, b2, b3, b4⟩ := leave_is U B ha
  have ca : W.H.tcgen05 a = false := by obtain ⟨⟨_, -, -, h⟩, -⟩ := ha; exact h
  exact pull_over TN S O hi hp hpl (use_plain hM hmo hl).1 b1 (aft_clear (ev_lt b1) (past_of b1) (by omega)) ca
end World
end Lachesis.MegaMoeEightGpus
