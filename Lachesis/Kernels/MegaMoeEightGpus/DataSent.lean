import Kernels.MegaMoeEightGpus.DataSeat
import Kernels.MegaMoeEightGpus.Told13
import Kernels.MegaMoeEightGpus.PlacesC

/-! # Every row that a rank sends stands in the owner's list, and so has a turn -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j q x c e : Nat}

local notation "Nr" => rowsFor k C

/-- A thread of the first four warps that ends has come to the clearing of the words, line 785. -/
theorem past784 {z : W.E} {n q : Nat} (hz : W.H.ev z = .own t (t, n) q .exit) (hw : wp t < 4) : ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i = 785 := by
  have hn : n < (W.runs t).length := ev_lt hz
  have he := World.exit_pc hz
  have h0 := potR_at (t := t) (reach784 _ (by have := rk_lt t; rw [List.mem_range]; omega)) hn.le (past_of hz) (a := 1) (by rw [he]; decide) (by rw [he]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
  obtain ⟨i, h1, h2, -⟩ := (W.way t).nth (K := 784) (n := 0) (i := n) (by omega)
  obtain ⟨a1, a2⟩ := walk_flat (m := 1) hn he h1.le h2 (by decide +kernel) (by decide)
  exact ⟨i + 1, by omega, (past_of hz).mono a1, a2 1 le_rfl⟩

theorem reach_end : ∀ r ∈ List.range 8, ∀ q < tlen, potR (tab [(0, 531, 0), (531, 785, 1), (785, 1088, 2), (6486, 6487, 2), (6487, 6492, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] r q = true := tabR_ok (by decide +kernel)
/-- Such a thread's exit is past the farewell to the tasks. -/
theorem exit_aft {z : W.E} {n q : Nat} (hz : W.H.ev z = .own t (t, n) q .exit) (hw : wp t < 4) : W.Aft t n := by
  have hn : n < (W.runs t).length := ev_lt hz
  have he := World.exit_pc hz
  have h0 := potR_at (t := t) (reach_end _ (by have := rk_lt t; rw [List.mem_range]; omega)) hn.le (past_of hz) (a := 2) (by rw [he]; decide) (by rw [he]; decide)
  refine .inl ⟨hw, ?_⟩
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
  have e1 : cntL (barLs 1) (W.st t) n = cnt (W.st t) 530 n + (cnt (W.st t) 784 n + (cnt (W.st t) 3278 n + (cnt (W.st t) 5803 n + 0))) := by
    rw [show barLs 1 = [530, 784, 3278, 5803] from rfl, Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_nil]
  omega

/-- **What rank `q` sends to the rank's expert `e` stands in the list**, each row and place in a word. -/
theorem sent_listed (F : Finished W) (hq : q < 8) (hx : x < k.rows) (hc : c < 6) (he : e < 48) (hr : C.expert k.j q x c = 48 * k.r + e) : ∃ s < C.sent k.j q k.r e, Listed W e q s (6 * x + c + 1) := by
  have hlt : kernel k.j q < k.S.launches.length := by
    obtain ⟨ds, h1, -⟩ := W.set.all
    have h2 := (List.getElem?_eq_some_iff.1 W.set.rows).1
    have h3 := h1.calls.2
    unfold kernel; omega
  have h' := W.X.ksetup (κ := ⟨_, hlt⟩) rfl hq
  obtain ⟨hj, hr'⟩ := Run.job_kernel (S := k.S) (κ := ⟨_, hlt⟩) (j := k.j) rfl hq
  let W' : World ⟨k.S, ⟨_, hlt⟩⟩ C := W.X.at (k := ⟨k.S, ⟨_, hlt⟩⟩) h'
  have hrows : (⟨k.S, ⟨_, hlt⟩⟩ : Job).rows = k.rows := by
    have h1 := h'.rows
    rw [hj, W.set.rows] at h1; exact (Option.some.inj h1).symm
  obtain ⟨u, -, u2, u3, u4⟩ := World.lane_of W' (x := 6 * x + c) (by rw [hrows]; omega)
  obtain ⟨z, n, m, hz⟩ := F.ended ⟨⟨_, hlt⟩, u⟩
  have B : Begins W' := F.begins _ h' ⟨z, u, by show W.H.thOf z = _; simp only [Exec.thOf, show W.H.ev z = _ from hz]⟩
  have Kn : Experts W' := World.experts (W := W') F.uses
  obtain ⟨i, i1, i2, i3⟩ := past784 (W := W') hz u2
  obtain ⟨j, j1, j2, -⟩ := (W'.way u).since_dom dom485 i1.le (by rw [show (W'.st u i).pc = 785 from i3]; decide) (by rw [show (W'.st u i).pc = 785 from i3]; decide)
  have hex : expertAt ⟨k.S, ⟨_, hlt⟩⟩ C (item u) = 48 * k.r + e := by
    unfold expertAt; rw [u4, hj, hr', show (6 * x + c) / 6 = x by omega, show (6 * x + c) % 6 = c by omega]; exact hr
  have hk := W.set.gpu
  obtain ⟨m', m1, m2⟩ := World.slot_stored (W := W') F.uses B Kn (u := u) (i := j) (by omega) (i2.mono j1.le) j2 u3 (by rw [u4, hrows]; omega) (by rw [hex]; omega)
  have hm : m' < (W'.runs u).length := by omega
  obtain ⟨-, -, -, b1, b2⟩ := World.at_slot (W := W') F.uses B Kn hm (i2.mono (by omega)) m2
  obtain ⟨a, ha⟩ := World.there hm (i2 m' (by omega)) b2
  obtain ⟨s, s1, s2⟩ := World.slot_put_at (W := W') F.uses B Kn ha m2
  rw [hex, hr', show (48 * k.r + e) / 48 = k.r by omega, show (48 * k.r + e) % 48 = e by omega, ← s1, hj] at b1
  refine ⟨s, b1, ⟨e, he⟩, ⟨q, hq⟩, s, a, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hex, hj] at s2
    have e1 : rankOfE (48 * k.r + e) = W.me := Fin.ext ((rankOfE_val (by omega)).trans (by show _ = k.r; omega))
    have e2 : expertOfE (48 * k.r + e) = ⟨e, he⟩ := Fin.ext (by show (48 * k.r + e) % 48 = e; omega)
    have e3 : W'.me = ⟨q, hq⟩ := Fin.ext hr'
    rw [e1, e2, e3] at s2
    exact s2
  · have : W.H.wv a = .num (item u + 1) := by simp [Exec.wv, Exec.acc?, show W.H.ev a = _ from ha]
    rw [this, u4]

/-- **Each row that one of the rank's experts gets is put somewhere in the ring.** -/
theorem seat_there (F : Finished W) (hq : q < 8) (hx : x < k.rows) (hc : c < 6) (he : C.expert k.j q x c < 384) (hr : C.expert k.j q x c / 48 = k.r) : ∃ p, Sits W false p q x c := by
  obtain ⟨e, he⟩ : ∃ e, C.expert k.j q x c % 48 = e := ⟨_, rfl⟩
  have h48 : e < 48 := by omega
  obtain ⟨s, hs, hl⟩ := sent_listed F hq hx hc h48 (by omega)
  have h32 : ∀ q : Fin 8, C.sent k.j q k.r e < 2 ^ 32 := fun q => by have := W.X.sent_le k.j q k.r e; omega
  obtain ⟨g1, g2⟩ := Arith.seat_onto h32 (q := ⟨q, hq⟩) hs
  -- somebody past the farewell
  obtain ⟨v, -, v2, -⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, n, m, hz⟩ := F.ended (k.th v)
  obtain ⟨u, iu, a, y, d1, d2, d3, -⟩ := World.add_over F.totals.toSums F.opened hz (exit_aft hz (by omega)) (by simp [Exec.tcgen05, show W.H.ev z = _ from hz]) h48 g1
  have hiu := ev_lt d3
  have hpu := past_of d3
  obtain ⟨e', he', z', hz', q1, s1, a1, a2, a3, b2, -, b4, r, hr1, b5⟩ := known_at F.totals.toSums F.totals.count F.lone F.slots hiu hpu (by omega)
  obtain ⟨rfl, rfl⟩ := Arith.spot_inj hz' g1 (a2.symm.trans d2)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a3.symm.trans g2)
  exact ⟨_, u, iu, hiu, hpu, d1, rfl, b2, b4.one F.slots hl, hc⟩
end Lachesis.MegaMoeEightGpus
