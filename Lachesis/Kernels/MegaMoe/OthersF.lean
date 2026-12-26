import Kernels.MegaMoe.OthersE

/-! # Everybody passes the opening -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec}

namespace World
/-- The first lane of the pair's other block, or of a thread's own. -/
theorem lead_of (W : World k d C) (t : Thread k) {r : Nat} (hr : r < 2) : ∃ u : Thread k, wp u = 3 ∧ ln u = 0 ∧ rk u = r ∧ ld u.1 = ld t.1 := by
  have := W.set.cta t
  obtain ⟨u, h1, h2, h3⟩ := W.thread (ld t.1 + r) 3 0 (by unfold ld; omega) (by decide) (by decide)
  exact ⟨u, h2, h3, by unfold rk; rw [h1]; unfold ld; omega, by rw [h1]; unfold ld; omega⟩

/-- **Nobody halts at the allocation.** -/
theorem no_146 (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hpc : W.pc t i = 146) : ¬W.Rests t i := by
  classical
  rintro ⟨j, a, h, hno⟩
  have hw := warp146 h.lt h.past hpc
  -- the warp's first lane has arrived a second time
  obtain ⟨u, iu, e, je, ve, hm, hu0, hpu, he, hrec, hstop⟩ : ∃ (u : Thread k) (iu : Nat) (e : W.E) (je : Nat) (ve : Val), Mate t u ∧ ln u = 0 ∧ W.pc u iu = 146 ∧ W.H.ev e = .own u (u, iu) je (.acc (lastA (.meet u.1 (wp u) full (W.st u iu).meets) ve)) ∧
      (∀ rc, (W.runs u)[iu]? = some rc → rc.own[je]? = some [.acc (lastA (.meet u.1 (wp u) full (W.st u iu).meets) ve)]) ∧ 2 ≤ je := by
    obtain ⟨l0, a1, a2, a3, a4⟩ := lead_of W t (r := 0) (by decide)
    obtain ⟨l1, b1, b2, b3, b4⟩ := lead_of W t (r := 1) (by decide)
    obtain ⟨i0, i1, e0, e1, j0, j1, v0, v1, g0, g1, h1, h2, h3, h4, h5, h6⟩ := handed S R a1 a2 a3 b1 b2 b3 (a4.trans b4.symm)
    have hr := rk_lt t
    by_cases h0 : rk t = 0
    · refine ⟨l0, i0, e0, j0, v0, ⟨Fin.ext ?_, hw.trans a1.symm⟩, a2, h1, h3, h5, g0⟩
      unfold ld rk at *; omega
    · refine ⟨l1, i1, e1, j1, v1, ⟨Fin.ext ?_, hw.trans b1.symm⟩, b2, h2, h4, h6, g1⟩
      unfold ld rk at *; omega
  obtain ⟨hm1, hm2⟩ := id hm
  -- all lanes have arrived at one meeting
  have hK : (line (W.pc t i)).2.mask.isSome := by rw [hpc]; decide +kernel
  obtain ⟨q, j', s, x, -, hq⟩ := h.after hno hK
  have join : ∀ v, Mate t v → ∃ (i' k' : Nat) (e : W.E) (s1 : Strength (Rd × Wr)) (u1 : Val) (j1 : Nat) (o : Offer) (ins : Offers), W.H.ev e = .own v (v, i') k' (.acc ⟨[.meet t.1 (wp t) full (W.st t i).meets], .rmw s1 .rendezvousArrive none u1⟩) ∧ ownAt W.runs v i' k' j1 = some (.meet (.meet t.1 (wp t) full (W.st t i).meets) o ins) := fun v hv => by
    obtain ⟨z, hz, hrf, e, ⟨i', k', s1, u1, he, j1, o, ins, hme⟩, hco⟩ := World.has_joined hq (congrArg Fin.val hv.1.symm) hv.2.symm
    exact ⟨i', k', e, s1, u1, j1, o, ins, he, hme⟩
  -- the first lane's is the meeting of its allocation
  have hword : (W.st u iu).meets = (W.st t i).meets := by
    obtain ⟨i', k', e', s1, u1, j1, o, ins, h1, h2⟩ := join u hm
    have hlt : i' < (W.runs u).length := by obtain ⟨_, _, _, g1, g2, -⟩ := own_pos h1; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
    have hlt' : iu < (W.runs u).length := by obtain ⟨_, _, _, g1, g2, -⟩ := own_pos he; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
    have hr := List.getElem?_eq_getElem hlt
    obtain ⟨m1, m2, -⟩ := meets_at hr ⟨k', j1, (own_of hr).1 h2⟩
    injection m2 with _ _ _ m2
    have hT := ((prem W).meet hm h.lt hlt h.past (past_of h1) (W.clean h.past) (W.clean (past_of h1)) hK m1 trivial m2).1
    obtain rfl := once146 hlt hlt' (past_of h1) (past_of he) (hT.2.symm.trans hpc) hpu
    exact m2.symm
  obtain ⟨rc, rest, j0, hr, hA, hown, rfl, ha⟩ := h.alloc hno hpc
  have hb := h.blocks
  -- where it halts, it waits for 33 arrivals
  obtain ⟨v5, rfl⟩ : ∃ v, a = allA (.meet t.1 (wp t) full (W.st t i).meets) v := by
    by_cases h0 : ln t = 0
    · obtain rfl : t = u := thr_ext (congrArg Fin.val hm1) hm2 (h0.trans hu0.symm)
      obtain rfl := once146 h.lt (by obtain ⟨_, _, _, g1, g2, -⟩ := own_pos he; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1) h.past (past_of he) hpc hpu
      have hle := h.last he
      have hje := hrec rc hr
      obtain ⟨j2, rfl⟩ : ∃ j2, je = j2 + 2 := ⟨je - 2, by omega⟩
      have hj : j2 ≤ j0 := by rcases hle with h1 | h1 <;> omega
      have hl := (List.getElem?_eq_some_iff.1 ha).1
      rw [hown j2 (by omega)] at hje
      have stop : ∀ {y : Access Loc Empty .thread}, rest[j2]? = some [.acc y] → y = lastA (.meet t.1 (wp t) full (W.st t i).meets) ve := fun {y} h1 => by
        rw [hje] at h1; simpa using h1.symm
      cases hA with
      | lane v hn => exact absurd h0 hn
      | odd v0 v1 v2 fp _ hr1 hfp =>
        rcases odd_at ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain rfl : j2 = 0 := by omega
          cases stop rfl
        · cases hb
        · cases hb
        · cases hb
        · exact ⟨_, rfl⟩
      | even b v0 v2 v3 v4 v5 fp cs m _ _ hfp hcs _ hm' =>
        have low : 5 ≤ j2 := by
          rcases even_at hm' hje with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, _, h1⟩ | ⟨h1, -⟩
          all_goals first | exact h1 | cases h1
        rcases even_at hm' ha with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
        any_goals omega
        · obtain rfl : j2 = j0 := by omega
          cases stop ha
        · cases hb
        · exact ⟨_, rfl⟩
    · cases hA with
      | lane v hn => rcases j0 with _ | j0 <;> simp at ha; exact ⟨v, ha.symm⟩
      | odd _ _ _ _ h1 => exact absurd h1 h0
      | even _ _ _ _ _ _ _ _ _ h1 => exact absurd h1 h0
  have hC : W.H.Counted (.meet t.1 (wp t) full (W.st t i).meets) := W.met_counted t.1 (wp t) _
  let A := (Exec.Counted.finite W.he (.meet t.1 (wp t) full (W.st t i).meets)).toFinset
  have hAa : ∀ a, a ∈ A ↔ W.H.Arrival (.meet t.1 (wp t) full (W.st t i).meets) a := fun a => by simp [A]
  have hlt := h.lacks S hC hAa
  let lane (q : Fin 32) : Thread k := (t.1, ⟨t.2.val / 32 * 32 + q.val, by have := q.isLt; have := t.2.isLt; have := W.set.nthreads; omega⟩)
  have hl : ∀ q, Mate t (lane q) := fun q => ⟨rfl, by change t.2.val / 32 = (t.2.val / 32 * 32 + q.val) / 32; have := q.isLt; omega⟩
  choose ii kk ev ss uu jj oo ins hev hme using fun q => join (lane q) (hl q)
  have hinj : Function.Injective ev := fun q q' hq => by
    have h1 := hev q
    rw [hq, hev q'] at h1
    have := congrArg (fun t : Thread k => t.2.val) (Event.own.inj h1).1
    dsimp [lane] at this
    exact Fin.ext (by omega)
  have hnew : e ∉ Finset.univ.image ev := fun hmem => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hmem
    have h1 := hev q
    rw [hq, he] at h1
    obtain ⟨h2, h3, h4, -⟩ := Event.own.inj h1
    have h5 := hme q
    rw [← h2, ← h4, ← (Prod.mk.inj h3).2] at h5
    simp only [ownAt, Option.bind_eq_some_iff] at h5
    obtain ⟨rc2, g1, st, g2, g3⟩ := h5
    rw [hrec rc2 g1] at g2; cases g2
    have g4 := List.mem_of_getElem? g3
    rw [List.mem_singleton] at g4; cases g4
  have h1 : insert e (Finset.univ.image ev) ⊆ A := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [hword, ← hm1, ← hm2] at he
      exact (hAa _).2 ⟨_, _, _, _, _, he⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
      exact (hAa _).2 ⟨_, _, _, _, _, hev q⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem hnew, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem lines242 : domOk 242 [(243, 5930)] = true ∧ domOk 240 [(241, 5930)] = true ∧ (∀ p ∈ standLs, p = 119 ∨ p = 146 ∨ 241 ≤ p) := by decide +kernel
theorem pc_len (hi : i < (W.runs t).length) : W.pc t i < 5930 := (W.way t).pc_lt hi

/-- Nobody halts at line 241. -/
theorem no_241 (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hpc : W.pc t i = 241) : ¬W.Rests t i := by
  obtain ⟨-, d2, o1⟩ := lines242
  obtain ⟨-, -, -, -, -, -, -, -, o2, -⟩ := open_lines
  refine no_round (n := 1) S (.inr ⟨rfl, hpc⟩) fun u _ => all_pass (n := 1) S R (P := fun _ => True) (fun _ _ => trivial) o2 (fun {t i} _ hs => ?_) u trivial
  have h5 : W.pc t i = 5923 ∨ W.Rests t i := hs.symm.imp_left fun h => h.2.2
  have h6 : 241 ≤ W.pc t i := by
    rcases h5 with h5 | h5
    · omega
    · rcases o1 _ (stands_in hs) with h | h | h
      · exact absurd h5 (no_119 S R h)
      · exact absurd h5 (no_146 S R h)
      · exact h
  exact stand_dom d2 hs (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h6, pc_len hs.lt⟩)

/-- **Nobody halts in the opening.** -/
theorem stand_open (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hs : W.Stands t i) : 242 < W.pc t i := by
  have o := (by decide +kernel : ∀ p ∈ standLs, p = 119 ∨ p = 146 ∨ p = 241 ∨ 242 < p) _ (stands_in hs)
  rcases hs with h | h
  · rcases o with o | o | o | o
    · exact absurd h (no_119 S R o)
    · exact absurd h (no_146 S R o)
    · exact absurd h (no_241 S R o)
    · exact o
  · omega
end World
end Lachesis.MegaMoe
