import Kernels.MegaMhc.Halted
import Kernels.MegaMhc.Grant

/-! # Nobody stops before the first barrier is behind

The one line there with a wait of its own is the allocation: its lane finds the block's Tensor Memory unallocated, so it is granted, and then all lanes of the warp have what they wait for. So all of the block come to the barrier. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

private theorem early_waits : (Tag.all.all fun t => t.log.items.all fun it => !(waitK (lines it.pc).2 && t.opens) || Nat.beq it.pc 53) = true := by decide +kernel
private theorem alloc_meets : (lines 53).2.mask.isSome = true := by decide +kernel

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {κ : Fin S.launches.length} {u v : Threads S} {i j : Nat} {a : Access Loc Empty .thread}

/-- The record of the allocation's step. -/
theorem alloc_rec (hi : i < (X.all u).length) (hp : W.Paid u i) (hne : (X.all u)[i] ≠ ⟨[], []⟩) (h53 : (W.st u i).pc = 53) :
    i < W.gate u ∧ (W.who u).w = 3 ∧ Meets ⟨S, u.1⟩ u.2 (W.st u i) (W.st u (i + 1)) (Nat.pair 256 (1024 + 226584)) false true (fun _ rest => ∃ rest' v, rest = rest' ++ [[.acc ⟨[meetOf u (W.st u i).meets], .read .weak (.wait (.reached 33)) v⟩]] ∧
      if u.2.2.val % 32 = 0 then Granted ⟨S, u.1⟩ u.2 (W.st u i) 226584 rest' else rest' = []) (X.all u)[i] := by
  obtain ⟨x, it, h1, h2, h3, -, h4, A⟩ := W.at_alloc hi hp hne h53
  refine ⟨?_, h4, At.alloc (X.setup u.1) A (by decide) (by decide)⟩
  have := W.base_lt u h1 (j' := 6 - (W.who u).skip) (by have := W.skip_le u; omega)
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u h1)
  have := ((walk_o hf).2 it h2).2
  unfold gate; change it.o < x.1.log.len at this; omega

/-- A thread at a line past the first barrier's is past that barrier. -/
theorem past_gate {k : Nat} {e : X.E} {z : Ev Loc} (he : X.H.ev e = .own v (v, i) k z) (h : 462 < (W.st v i).pc ∧ (W.st v i).pc < 4184) : W.gate v < i := by
  have hl := Guide.lt_of he
  have h0 : 0 < crossed (W.st v) i := Nat.pos_of_ne_zero fun h0 => by
    rcases early_pc (X.setup v.1) (W.tape v) hl.le h0 with h1 | h1 <;> omega
  obtain ⟨g, h1, h2, h3⟩ := crossed_at h0
  obtain ⟨w, y, h5, -⟩ := W.came h2 (by omega)
  obtain ⟨e0, h6⟩ := X.back he (.inl h1) h5
  exact W.gate_one h6 h2 h3 ▸ h1

variable (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n))
include hT

/-- **The block's Tensor Memory has room**: nobody else takes any of it, and it is given back after the barrier. -/
theorem no_room (st : X.Stops κ) {b : Nat} {m : Val} (h : X.Halts u i 2 ⟨[((some u.1.val, .alloc u.2.1.val 1) : Loc)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) m⟩)
    (hr : ((X.all u)[i]'h.lt).own[2]? = some [.acc ⟨[((some u.1.val, .alloc u.2.1.val 1) : Loc)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) m⟩]) (h53 : (W.st u i).pc = 53) (hl : u.2.2.val % 32 = 0) : False := by
  have lone : (sid S).Lone ((some u.1.val, .alloc u.2.1.val 1) : Loc) := Launches.lone nofun
  have ne : ∀ {v : Threads S} {i : Nat} {k : Nat} {e : X.E} {z : Ev Loc}, X.H.ev e = .own v (v, i) k z → ∀ hi : i < (X.all v).length, (X.all v)[i] ≠ ⟨[], []⟩ := fun he hi h0 => by
    obtain ⟨r, k, h1, h2⟩ := X.own_pos he
    rw [List.getElem?_eq_getElem hi, h0] at h1; cases h1; simp at h2
  have hne : (X.all u)[i]'h.lt ≠ ⟨[], []⟩ := fun h0 => by rw [h0] at hr; simp at hr
  obtain ⟨hg, hw, -⟩ := W.alloc_rec h.lt (W.paid_at h) hne h53
  have hf : ([((some u.1.val, .alloc u.2.1.val 1) : Loc)]).map (sid S).byte = [((some u.1.val, .alloc u.2.1.val 1) : Loc)] := by rw [List.map_cons, lone.byte]; rfl
  have := h.obj st (v0 := .tmem [TmemState.init]) rfl (l0 := (some u.1.val, .alloc u.2.1.val 1)) (hf ▸ List.mem_singleton_self _ : ((some u.1.val, .alloc u.2.1.val 1) : Loc) ∈ ([((some u.1.val, .alloc u.2.1.val 1) : Loc)]).map (sid S).byte) fun w l h1 h2 => by
    have h1 : l ∈ ([((some u.1.val, .alloc u.2.1.val 1) : Loc)]).map (sid S).byte := h1
    rw [hf, List.mem_singleton] at h1; subst h1
    by_cases hi : X.H.IsInit w
    · obtain ⟨l, v, he⟩ := hi
      have hl := h2.2.1
      unfold Exec.In at hl
      rw [show X.H.fp w = [l] by simp [Exec.fp, he], List.mem_singleton] at hl
      subst hl
      rw [show X.H.wv w = v by simp [Exec.wv, he], X.he.initial_value he]
      change ((some u.1.val).bind (S.launches[·]?)).elim Val.leftover (fun g => g.ℓ.init g.d (.alloc u.2.1.val 1)) = _
      rw [show (some u.1.val).bind (S.launches[·]?) = some S.launches[u.1] from List.getElem?_eq_getElem u.1.isLt]; rfl
    exfalso
    obtain ⟨u', i', j', b', he, ⟨up, use, y, rfl, -⟩, hκ, hc, hp⟩ := W.alloc_ev hT h2.2.1 hi (.inr h2.1)
    have hlt := Guide.lt_of he
    rcases hp with hp | hp
    · obtain ⟨-, hw', M⟩ := W.alloc_rec hlt (W.paid u' _ hlt.le (Run.here he)) (ne he hlt) hp
      obtain ⟨r, k, h3, h4⟩ := X.own_pos he
      rw [List.getElem?_eq_getElem hlt] at h3; cases h3
      obtain ⟨-, ins, ⟨-, b1, c, rest, hr', rest', y', rfl, hg'⟩ | ⟨-, hr'⟩⟩ := M <;> rw [hr'] at h4
      · by_cases hl' : u'.2.2.val % 32 = 0
        · obtain rfl : u' = u := by
            rw [W.isW] at hw hw'
            obtain ⟨κ1, c1, l1⟩ := u; obtain ⟨κ2, c2, l2⟩ := u'
            dsimp only at hκ; subst hκ
            dsimp only at hc hl hl' hw hw'
            exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hc) (Fin.ext (by dsimp only; omega))))
          obtain rfl := W.one_alloc hlt (W.paid u' _ hlt.le (Run.here he)) (ne he hlt) hp h.lt (W.paid_at h) hne h53
          rcases h.last he with h5 | ⟨-, h5⟩
          · omega
          · rcases j' with _ | _ | _ | j'
            · rcases k with _ | _ | k <;> simp [met] at h4
            · rcases k with _ | k <;> simp [met] at h4
            · exact h.absent (List.getElem?_eq_getElem h.lt) hr he
            · omega
        · rw [ite_eq_right hl'] at hg'; subst hg'
          rcases j' with _ | _ | _ | j' <;> rcases k with _ | _ | k <;> simp [met] at h4
      · rcases j' with _ | _ | j' <;> rcases k with _ | k <;> simp [missed] at h4
    · obtain ⟨q, k, y, h3, -, h4⟩ := W.opened he (W.past_gate he (by omega))
      obtain ⟨⟨h5, h6⟩, -⟩ := h4 u hκ.symm hc.symm
      obtain ⟨e, he⟩ := h6 i hg 2 0 _ (by rw [Guide.own_rec h.lt, hr]; rfl)
      exact h.absent (List.getElem?_eq_getElem h.lt) hr he
  revert this
  have : (Cond.room 8).eval (.tmem [TmemState.init]) = some true := by decide +kernel
  simp [Op.withVal, Op.answers, this]

omit hT in
/-- Whoever has come to its warp's meeting, and not stopped before, has arrived there: its first stage is done. -/
theorem first_there (st : X.Stops κ) {s' : State} {x : Nat} {ord agree : Bool} {good : Offers → List (List (Ev Loc)) → Prop} (hi : i < (X.all v).length) (M : Meets ⟨S, v.1⟩ v.2 (W.st v i) s' x ord agree good (X.all v)[i])
    (h : X.Here v (i + 1) ∨ ∃ j a, X.Halts v i j a) : ∃ e s y, X.H.ev e = .own v (v, i) 0 (.acc ⟨[meetOf v (W.st v i).meets], .rmw s .rendezvousArrive none y⟩) := by
  obtain ⟨-, ins, ⟨-, b, c, rest, hr, hg⟩ | ⟨-, hr⟩⟩ := M
  · have hz : ownAt X.all v i 0 1 = some (.acc ⟨[meetOf v (W.st v i).meets], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none b⟩) := by rw [Guide.own_rec hi, hr]; rfl
    rcases h with h | ⟨j, a, h⟩
    · obtain ⟨e, he⟩ := Guide.own_ev h hz; exact ⟨e, _, _, he⟩
    · have hj : 0 < j := Nat.pos_of_ne_zero fun h0 => by
        subst h0
        obtain ⟨m, hm⟩ := h.at_
        have hb := h.blocks
        rw [Guide.own_rec hi, hr] at hm
        rcases m with _ | _ | m <;> simp [met] at hm
        subst hm; cases hb
      obtain ⟨e, he⟩ := h.before hj hz; exact ⟨e, _, _, he⟩
  · exfalso
    rcases h with h | ⟨j, a, h⟩
    · obtain ⟨e, he⟩ := Guide.own_ev h (k := 1) (j := 0) (z := .fail) (by rw [Guide.own_rec hi, hr]; rfl)
      exact st.fine he
    · obtain ⟨m, hm⟩ := h.at_
      rw [Guide.own_rec hi, hr] at hm
      rcases j with _ | _ | j <;> rcases m with _ | m <;> simp [missed] at hm

omit hT in
/-- Before the first barrier only the allocation waits by itself. -/
theorem early_halt (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (hg : i < W.gate u) : (W.st u i).pc = 53 := by
  obtain ⟨l, x, it, h1, h2, h3, hI, -⟩ := W.halts_step h
  have hl : l + (W.who u).skip < 6 := by
    by_contra hc
    have := W.base_mono u (show 6 - (W.who u).skip ≤ l by omega)
    unfold gate at hg; omega
  have h4 : x.1.opens = true := by
    have h5 : (W.who u).sched (l + (W.who u).skip) = some x := h1
    unfold Who.sched at h5
    rw [ite_eq_left (by omega)] at h5; cases h5
    exact (W.who u).early_opens hl
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 early_waits _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
  rw [← hI.pc, (W.halts_wait h hno).1, h4] at h5
  simpa using h5

/-- **Nobody stops at the allocation.** -/
theorem no_alloc (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (h53 : (W.st u i).pc = 53) : False := by
  classical
  have ne : ∀ {v : Threads S} {i j : Nat} {a}, (h : X.Halts v i j a) → (X.all v)[i]'h.lt ≠ ⟨[], []⟩ := fun h h0 => by
    obtain ⟨m, hm⟩ := h.at_
    rw [Guide.own_rec h.lt, h0] at hm; simp at hm
  -- the room is there, so whoever stops does for the arrivals
  have last : ∀ {v : Threads S} {i j : Nat} {a}, v.1 = κ → (h : X.Halts v i j a) → ¬W.AtMeet v i a → (W.st v i).pc = 53 → 3 ≤ j ∨ ¬v.2.2.val % 32 = 0 := fun {v i j a} hv h hno h53 => by
    obtain ⟨hg, hw, M⟩ := W.alloc_rec h.lt (W.paid_at h) (ne h) h53
    obtain ⟨ins, b, c, rest, j', m, hr, ⟨rest', y, rfl, hg'⟩, rfl, hm⟩ := W.halts_rest h hno M
    by_cases hl : v.2.2.val % 32 = 0
    · refine .inl ?_
      by_contra hj
      obtain rfl : j' = 0 := by omega
      rw [ite_eq_left hl] at hg'
      obtain ⟨b1, l, m1, m2, m3, -, -, -, rfl⟩ := hg'
      rcases m with _ | m <;> simp at hm
      subst hm
      exact W.no_room hT st h (by rw [hr]; rfl) h53 hl
    · exact .inr hl
  obtain ⟨hg, hw, M⟩ := W.alloc_rec h.lt (W.paid_at h) (ne h) h53
  obtain ⟨insu, h0⟩ := M.first (X.setup u.1)
  have hMu : Warp.MeetR ((X.all u)[i]'h.lt) (meetOf u (W.st u i).meets) _ insu := ⟨0, 0, h0⟩
  obtain ⟨ins, b, c, rest, j', m, hr, ⟨rest', y, rfl, hg'⟩, rfl, hm⟩ := W.halts_rest h hno M
  -- each lane has come here
  obtain ⟨e1, he1⟩ := h.before (j' := 1) (m := 0) (by omega) (by rw [Guide.own_rec h.lt, hr]; rfl)
  have come : ∀ q : Fin 32, ∃ v, Mate u v ∧ v.2.2.val % 32 = q.val ∧ ∃ i', ∃ hi' : i' < (X.all v).length, (W.st v i').pc = 53 ∧ (W.st v i').meets = (W.st u i).meets ∧ (X.all v)[i'] ≠ ⟨[], []⟩ ∧ W.Paid v i' ∧ (X.Here v (i' + 1) ∨ ∃ j a, X.Halts v i' j a) := fun q => by
    obtain ⟨t, g1, g2, g3, i', k, p, o, x, g4, e', z, g5⟩ := X.all_here he1 q
    have hlt := Guide.lt_of g5
    rw [Guide.own_rec hlt] at g4
    have hM' : Warp.MeetR ((X.all ⟨u.1, t⟩)[i']'hlt) _ o x := ⟨k, p, g4⟩
    obtain ⟨m', he⟩ := W.mate_of hlt hM'
    have hP := W.paid ⟨u.1, t⟩ i' hlt.le (Run.here g5)
    have hpc : (W.st ⟨u.1, t⟩ i').pc = 53 := by
      obtain ⟨_, _, _, it, _, _, I, _, hs, -, -⟩ := W.meets_in u h.lt (W.paid_at h) hMu
      obtain ⟨_, _, _, it', _, _, I', _, hs', -, -⟩ := W.meets_in ⟨u.1, t⟩ hlt hP hM'
      rw [I'.pc, ← hs', ← (W.one_line m' h.lt hlt (W.paid_at h) hP hMu hM' he.symm).1, hs, ← I.pc, h53]
    have hn0 : (X.all ⟨u.1, t⟩)[i']'hlt ≠ ⟨[], []⟩ := fun h0 => by rw [h0] at g4; simp at g4
    refine ⟨⟨u.1, t⟩, m', g3, i', hlt, hpc, he, hn0, hP, on st hu g5 fun hx => ?_⟩
    rw [List.getElem?_eq_getElem hlt] at hx
    rw [Option.some.inj hx] at g4
    rcases k with _ | k <;> rcases p with _ | p <;> simp at g4
  -- and the first a second time
  obtain ⟨v0, m0, hl0, i0, hi0, hp0, hn0, hne0, hP0, h1⟩ := come 0
  have hl0 : v0.2.2.val % 32 = 0 := hl0
  obtain ⟨hg0, hw0, M0⟩ := W.alloc_rec hi0 hP0 hne0 hp0
  have twice : ∃ e y, X.H.ev e = .own v0 (v0, i0) 5 (.acc ⟨[meetOf v0 (W.st v0 i0).meets], .rmw .weak .rendezvousArrive none y⟩) := by
    have shape : ∀ {ins b c rest rest' y}, (X.all v0)[i0] = ⟨met ⟨S, v0.1⟩ v0.2 (W.st v0 i0) (Nat.pair 256 (1024 + 226584)) false ins b c ++ rest, []⟩ → rest = rest' ++ [[.acc ⟨[meetOf v0 (W.st v0 i0).meets], .read .weak (.wait (.reached 33)) y⟩]] →
        (if v0.2.2.val % 32 = 0 then Granted ⟨S, v0.1⟩ v0.2 (W.st v0 i0) 226584 rest' else rest' = []) → ∃ b l m1 m2 y', rest = [[.acc ⟨[((some v0.1.val, .alloc v0.2.1.val 1) : Loc)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) m1⟩], [.acc ⟨l, .rmw .weak (.alloc b 8) none m2⟩],
          [.acc ⟨smw ⟨S, v0.1⟩ v0.2.1 226584 4, .write .weak (32 * b)⟩], [.acc ⟨[meetOf v0 (W.st v0 i0).meets], .rmw .weak .rendezvousArrive none y'⟩], [.acc ⟨[meetOf v0 (W.st v0 i0).meets], .read .weak (.wait (.reached 33)) y⟩]] := by
      intro ins b c rest rest' y _ h2 h3
      rw [ite_eq_left hl0] at h3
      obtain ⟨b1, l, m1, m2, m3, -, -, -, rfl⟩ := h3
      exact ⟨b1, l, m1, m2, m3, h2⟩
    rcases h1 with h1 | ⟨j0, a0, h1⟩
    · obtain ⟨-, ins, ⟨-, b, c, rest, hr, rest', y, h2, h3⟩ | ⟨-, hr⟩⟩ := M0
      · obtain ⟨_, _, _, _, y', rfl⟩ := shape hr h2 h3
        obtain ⟨e, he⟩ := Guide.own_ev h1 (k := 5) (j := 0) (z := .acc ⟨[meetOf v0 (W.st v0 i0).meets], .rmw .weak .rendezvousArrive none y'⟩) (by rw [Guide.own_rec hi0, hr]; rfl)
        exact ⟨e, y', he⟩
      · obtain ⟨e, he⟩ := Guide.own_ev h1 (k := 1) (j := 0) (z := .fail) (by rw [Guide.own_rec hi0, hr]; rfl)
        exact (st.fine he).elim
    · have hno0 : ¬W.AtMeet v0 i0 a0 := fun hat => by
        obtain ⟨v', i', j', a', m', h2, h3, h4⟩ := W.behind st _ (m0.launch.trans hu) h1 hat rfl
        have mu := m0.trans m'
        obtain ⟨v2, m2, hl2, i2, hi2, hp2, hn2, hne2, hP2, -⟩ := come ⟨v'.2.2.val % 32, Nat.mod_lt _ (by decide)⟩
        obtain rfl : v2 = v' := by
          have mm := m2.symm.trans mu
          obtain ⟨κ1, c1, l1⟩ := v2; obtain ⟨κ2, c2, l2⟩ := v'
          obtain ⟨q1, q2, q3⟩ := mm
          dsimp only at q1; subst q1
          exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext q2.symm) (Fin.ext (by dsimp only at q3 hl2 ⊢; omega))))
        have hle : i' ≤ i2 := by
          by_contra hc
          have h5 := (W.alloc_rec hi2 hP2 hne2 hp2).2.2.1
          have h6 := W.meets_mono v2 (show i2 + 1 ≤ i' by omega) h2.lt.le
          rcases h4 with h4 | ⟨h4, -⟩ <;> omega
        have h7 := W.early_halt h2 h3 (Nat.lt_of_le_of_lt hle (W.alloc_rec hi2 hP2 hne2 hp2).1)
        obtain rfl := W.one_alloc h2.lt (W.paid_at h2) (ne h2) h7 hi2 hP2 hne2 hp2
        rcases h4 with h4 | ⟨-, h4⟩
        · omega
        · rw [h7] at h4; have := alloc_meets; rw [h4] at this; cases this
      have hj := (last (m0.launch.trans hu) h1 hno0 hp0).resolve_right (by simp [hl0])
      obtain ⟨ins, b, c, rest, j', m, hr, ⟨rest', y, h2, h3⟩, rfl, hm⟩ := W.halts_rest h1 hno0 M0
      obtain ⟨_, _, _, _, y', rfl⟩ := shape hr h2 h3
      have hb := h1.blocks
      have hj : 3 < j' := by
        by_contra hc
        rcases j' with _ | _ | _ | _ | j' <;> [omega; skip; skip; skip; omega] <;> rcases m with _ | m <;> simp at hm <;> subst hm <;> cases hb
      obtain ⟨e, he⟩ := h1.before (j' := 5) (m := 0) (by omega) (by rw [Guide.own_rec hi0, hr]; rfl)
      exact ⟨e, _, he⟩
  -- so the wait has its thirty-three
  have hj := last hu h hno h53
  have ha : a = ⟨[meetOf u (W.st u i).meets], .read .weak (.wait (.reached 33)) y⟩ := by
    have hb := h.blocks
    split at hg'
    · next hl =>
      obtain ⟨b1, l, m1, m2, m3, -, -, -, rfl⟩ := hg'
      have hj := hj.resolve_right (by simp [hl])
      rcases j' with _ | _ | _ | _ | _ | j' <;> [omega; skip; skip; skip; skip; skip] <;> rcases m with _ | m <;> simp at hm
      all_goals first | exact hm.symm | (subst hm; cases hb; done)
    · subst hg'
      rcases j' with _ | j' <;> rcases m with _ | m <;> simp at hm
      exact hm.symm
  subst ha
  have hC : X.H.Counted (meetOf u (W.st u i).meets) := MegaMoeEightGpus.Crew.meet_counted (K := ⟨S, u.1⟩) X.later X.he u.2.1.val (u.2.2.val / 32) full _
  let A := (Exec.Counted.finite X.he (meetOf u (W.st u i).meets)).toFinset
  have hA : ∀ a, a ∈ A ↔ X.H.Arrival (meetOf u (W.st u i).meets) a := fun a => by simp [A]
  haveI : (sid S).Lone (meetOf u (W.st u i).meets) := Launches.lone nofun
  have hlt := h.lacks st hC hA
  choose lane hm hlane rec hrec hpc hmeets hne hpaid hthere using come
  have arrive := fun q => W.first_there st (hrec q) (W.alloc_rec (hrec q) (hpaid q) (hne q) (hpc q)).2.2 (hthere q)
  choose ev s z hev using arrive
  obtain ⟨e2, y2, he2⟩ := twice
  have hinj : Function.Injective ev := fun q q' hq => by
    have h1 := hev q
    rw [hq, hev q'] at h1
    have := (Event.own.inj h1).1
    exact Fin.ext (by rw [← hlane q, ← hlane q', this])
  have h2 : insert e2 (Finset.univ.image ev) ⊆ A := fun e hm' => by
    rcases Finset.mem_insert.1 hm' with rfl | hm'
    · exact (hA _).2 ⟨_, _, _, _, _, by rw [he2, hn0, m0.word]⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm'
      exact (hA _).2 ⟨_, _, _, _, _, by rw [hev q, hmeets q, (hm q).word]⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_insert_of_notMem (fun hm' => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm'
    have := hev q
    rw [hq, he2] at this
    simp at this), Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- **Nobody stops before the first barrier.** -/
theorem no_early (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) : W.gate u ≤ i := by
  by_contra hc
  by_cases hno : W.AtMeet u i a
  · obtain ⟨v, i', j', a', m, h1, h2, h3⟩ := W.behind st _ hu h hno rfl
    refine W.no_alloc hT st (m.launch.trans hu) h1 h2 (W.early_halt h1 h2 ?_)
    obtain ⟨l, x, it, H⟩ := W.halts_met h hno
    have hl : l + (W.who u).skip < 6 := by
      by_contra hc'
      have := W.base_mono u (show 6 - (W.who u).skip ≤ l by omega)
      have := H.step
      unfold gate at hc; omega
    have h4 := (List.getElem?_eq_some_iff.1 H.site).1
    have h5 : (W.who u).past (l + (W.who u).skip + 1) = (W.who u).past (l + (W.who u).skip) + x.1.sites.length := by
      change _ + _ = _; rw [show (W.who u).sched (l + (W.who u).skip) = some x from H.tag]; rfl
    have h6 := (W.who u).past_mono (show l + (W.who u).skip + 1 ≤ 6 by omega)
    by_contra hg
    have hs := W.skip_le v
    have h7 := Guide.count (W := W.toGuide) v (j := 6 - (W.who v).skip) (x := ((W.who v).goes, (W.who v).start)) (by unfold Guide.tag; rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega]; rfl) (o := 0) (Nat.zero_le _) ((Nat.le_of_not_lt hg).trans h1.lt.le) ((W.paid_at h1).mono (Nat.le_of_not_lt hg))
    rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega, Who.past_6, (W.who_mate m).w, ← Who.past_6] at h7
    have h8 := W.meets_mono v (Nat.le_of_not_lt hg) h1.lt.le
    have h9 := H.meets
    unfold gate at h8
    rw [Nat.add_zero] at h7
    rcases h3 with h3 | ⟨h3, -⟩ <;> omega
  · exact W.no_alloc hT st hu h hno (W.early_halt h hno (Nat.lt_of_not_le hc))
end Ways
end Lachesis.MegaMhc
