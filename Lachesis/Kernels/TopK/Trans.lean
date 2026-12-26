import Kernels.TopK.Cells4

/-! # From one phase to the next -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

theorem quiet_counts {t : Thread k} {j : Nat} (hq : ∀ i r, j ≤ i → i < n t → (runs t)[i]? = some r → Quiet r) {i : Nat} (h1 : j ≤ i) (h2 : i ≤ n t) : rnd (runs t) i = rnd (runs t) j ∧ cc (runs t) i = cc (runs t) j :=
  let h := quiet_same (j1 := n t) (fun i h1 h2 r h3 => hq i r h1 h2 h3) i h1 h2
  ⟨h.1, h.2.1⟩

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- Up to the end of its log a thread comes to no barrier of the phase. -/
theorem Hyp.log_sync {t : Thread k} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {rd : Loc → Prop} {Pa : E → Prop} {j : Nat} {es : List Eff} (hL : Log d runs G n M Pa rd t (I t) (2 * σ) j es) {i : Nat} (hi : i < j) {r0 : Rec} (hr : (runs t)[i]? = some r0) :
    (r0.isBar = true → rnd (runs t) i < b) ∧ (isArr r0 = true → cc (runs t) i < 2 * σ) := by
  have W := H.ru.world
  rcases Nat.lt_or_ge i (I t) with h | h
  · refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have := rnd_lt hr h1 h; have := hb.bars; omega
    · have := count_lt (p := fun r => isArr r || isAwait r) hr (by simp [h1]) h
      have h2 := hb.stand.cur.cc
      change cc _ _ < cc _ _ at this; omega
  · obtain ⟨r', hr', -, hq | ⟨a, ans, xs, hd, -, he, -⟩⟩ := hL.at_ h hi <;> obtain rfl := Option.some.inj (hr.symm.trans hr')
    · obtain ⟨-, g2, -, g4⟩ := hq.shape
      exact ⟨(fun h => by rw [g4] at h; cases h), (fun h => by rw [g2] at h; cases h)⟩
    · obtain ⟨-, g2, -, g4⟩ := hd.shape (words W.set t)
      exact ⟨(fun h => by obtain ⟨s, rfl⟩ := g4.1 h; cases he), (fun h => by obtain ⟨s, rfl⟩ := g2.1 h; cases he)⟩

/-- A lane that stopped comes to no barrier of the phase. -/
theorem Hyp.dead_sync {t : Thread k} (hc : t.1.val = c) {rd : Loc → Prop} {Pa : E → Prop} {j m : Nat} {es : List Eff} (hL : Log d runs G n M Pa rd t (I t) (2 * σ) j es) (hd : Dead runs n b σ t j m) {i : Nat} (hi : i ≤ n t) {r0 : Rec} (hr : (runs t)[i]? = some r0) :
    (r0.isBar = true → rnd (runs t) i < b) ∧ (isArr r0 = true → cc (runs t) i < 2 * σ) := by
  have W := H.ru.world
  rcases H.bg t hc with hb | hg
  swap
  · exact ⟨hg.bar i r0 hi hr, hg.arr i r0 hi hr⟩
  rcases Nat.lt_or_ge i j with h | h
  · exact H.log_sync hb hL h hr
  · rcases Nat.lt_or_eq_of_le hi with h1 | rfl
    · obtain ⟨-, g2, -, g4⟩ := (hd.quiet i r0 h h1 hr).shape
      exact ⟨(fun h => by rw [g4] at h; cases h), (fun h => by rw [g2] at h; cases h)⟩
    · obtain ⟨g1, g2⟩ := quiet_counts hd.quiet h le_rfl
      obtain ⟨g3, g4⟩ := hL.counts W
      have hcr := W.cr_eq (t := t) (i := n t)
      have h3 := hb.bars; have h4 := hb.stand.cur.cc
      obtain ⟨g5, g6⟩ := hd.out r0 hr (by omega) (by omega)
      exact ⟨(fun h => by rw [g5] at h; cases h), (fun h => by rw [g6] at h; cases h)⟩

/-- **Where one thread has passed the phase's barrier, no lane stopped.** -/
theorem Hyp.all_live {C : Nat} {Tr : Nat → Tree} {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C)
    (h : (∃ (t : Thread k) (i : Nat), t.1.val = c ∧ i ≤ n t ∧ b < rnd (runs t) i) ∨ ∃ (t : Thread k) (i : Nat), rw_ k t.1 = rw_ k c ∧ i ≤ n t ∧ σ < cr (runs t) i) {q : Nat} (hq : q < 1024) :
    ∃ j, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C ∧ ex q = [] := by
  have W := H.ru.world
  cases hL q hq with
  | live hb hSt hx => exact ⟨_, hb, hSt, hx⟩
  | gone _ hl hd _ =>
    exfalso
    rcases h with ⟨t, i, hc, hi, h⟩ | ⟨t, i, hc, hi, h⟩
    · obtain ⟨i0, g1, g2, _, _, _, _, _, r0, -, -, -, -, -, -, g3, g4⟩ := W.bar_all (t := th H.ru.world.set c q) (Fin.ext hc.symm) hi h
      have := (H.dead_sync rfl hl hd g1 g3).1 g4; omega
    · obtain ⟨_, _, _, -, -, -, hall⟩ := W.round_all hi h
      obtain ⟨i0, r0, _, _, g1, g2, g3, g4, -⟩ := hall (th H.ru.world.set c q) hc.symm
      have := (H.dead_sync rfl hl hd g1 g2).2 g3; omega

/-- **Where a stall is looked at, every thread of the block comes to its barrier**, and no lane waits there for its warp. -/
theorem Hyp.come {C : Nat} (hst : Stall runs n) {Tr : Nat → Tree} {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C) {a : Act} {s : Nat} {K : Nat → List Nat → Tree} (hK : ∀ q < 1024, Tr q = .act a (K q))
    (ha : a = .bar s ∨ a = .arr s) {q : Nat} (hq : q < 1024) : ∃ j j1 r0 ans, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C ∧ j ≤ j1 ∧ j1 ≤ n (th H.ru.world.set c q) ∧
      (runs (th H.ru.world.set c q))[j1]? = some r0 ∧ Did (env k d (th H.ru.world.set c q)) (m' (q / 32)) (2 * σ) a ans r0 ∧ mc (runs (th H.ru.world.set c q)) j1 = m' (q / 32) ∧ cc (runs (th H.ru.world.set c q)) j1 = 2 * σ ∧ (∀ i, j ≤ i → i < j1 → ∀ r', (runs (th H.ru.world.set c q))[i]? = some r' → Quiet r') ∧
      (j1 = n (th H.ru.world.set c q) → a = .bar s) ∧ rnd (runs (th H.ru.world.set c q)) j1 = b := by
  have W := H.ru.world
  have hof : a.offer = some ⟨s, 0⟩ := by rcases ha with rfl | rfl <;> rfl
  have hme : a.meets = 1 := by rcases ha with rfl | rfl <;> rfl
  have hout : ¬Out (2 * σ) a := by rcases ha with rfl | rfl <;> rintro (⟨⟨_, h⟩, h'⟩ | ⟨⟨_, h⟩, -⟩) <;> first | (cases h; done) | omega
  have hnc : ∀ s g f, a ≠ .coll s g f := by rcases ha with rfl | rfl <;> nofun
  -- each lane's record
  have one {q : Nat} (hq : q < 1024) : ∃ j j1 r0, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C ∧ j ≤ j1 ∧ j1 ≤ n (th H.ru.world.set c q) ∧
      (runs (th H.ru.world.set c q))[j1]? = some r0 ∧ mc (runs (th H.ru.world.set c q)) j1 = m' (q / 32) ∧ cc (runs (th H.ru.world.set c q)) j1 = 2 * σ ∧ (∀ i, j ≤ i → i < j1 → ∀ r', (runs (th H.ru.world.set c q))[i]? = some r' → Quiet r') ∧
      ((∃ ans, Did (env k d (th H.ru.world.set c q)) (m' (q / 32)) (2 * σ) a ans r0) ∨ Bad (env k d (th H.ru.world.set c q)) (m' (q / 32)) a r0) := by
    have hmt : 32 * (q / 32) + q % 32 = q := by omega
    cases hL q hq with
    | gone _ _ _ hs _ => exact (hs hst).elim
    | @live j hb hSt hx =>
      have hS : ∀ p < 32, H.LaneAt (th H.ru.world.set c (32 * (q / 32) + p)) (.act a (K (32 * (q / 32) + p))) (m' (q / 32)) (es (32 * (q / 32) + p)) (ex (32 * (q / 32) + p)) C := fun p hp => by
        have := hL (32 * (q / 32) + p) (by omega)
        rw [hK _ (by omega), show (32 * (q / 32) + p) / 32 = q / 32 by omega] at this; exact this
      have hSt' := hSt
      rw [hK q hq] at hSt'
      have := H.meets (w := q / 32) (by omega) (a := fun _ => a) (K := fun p => K (32 * (q / 32) + p)) (o := fun _ => ⟨s, 0⟩) (s := s) (es := fun p => es (32 * (q / 32) + p)) (ex := fun p => ex (32 * (q / 32) + p)) hS (fun _ _ => hof) (fun _ _ => rfl)
        (fun _ _ => hout) (q0 := q % 32) (Nat.mod_lt _ (by decide)) (fun _ _ _ h => (hnc _ _ _ h).elim) (fun _ _ _ _ => rfl) (j := j) (by rw [hmt]; exact hb.le) (by rw [hmt]; exact hSt')
      simp only [hmt] at this
      rcases this with ⟨-, hs, -⟩ | ⟨j1, r0, ⟨g1, -⟩, g2, g3, g4, g5, g6, ⟨g7, hw⟩ | ⟨g7, -, ans, g8, -⟩⟩
      · exact (hs hst).elim
      · exact ⟨j, j1, r0, hb, hSt, g1, g7.le, g2, g3, g5, g6, hw⟩
      · exact ⟨j, j1, r0, hb, hSt, g1, g7.le, g2, g3, g5, g6, .inl ⟨ans, g8⟩⟩
  obtain ⟨j, j1, r0, hb, hSt, g1, g2, g3, g4, g5, g6, g7⟩ := one hq
  have hqv := th_val W.set (c := c) hq
  have hrn : rnd (runs (th H.ru.world.set c q)) j1 = b := by
    have h1 := (hSt.log.counts W).1; have h2 := hb.bars
    have : ∀ i, j ≤ i → i ≤ j1 → rnd (runs (th H.ru.world.set c q)) i = rnd (runs (th H.ru.world.set c q)) j := fun i h1 => by
      induction h1 with
      | refl => intro _; rfl
      | @step i h1 ih =>
        intro h2
        have hlt : i < (runs (th H.ru.world.set c q)).length := by have := (List.getElem?_eq_some_iff.1 g3).1; omega
        rw [rnd_succ (List.getElem?_eq_getElem hlt), (g6 i h1 (by omega) _ (List.getElem?_eq_getElem hlt)).shape.2.2.2]; simpa using ih (by omega)
    rw [this j1 g1 le_rfl]; omega
  -- its warp has come
  have came : ∀ p : Fin 32, ∃ e i v', G.ev e = .own (mate W.set (th H.ru.world.set c q) p) (mate W.set (th H.ru.world.set c q) p, i) 0 (.acc ⟨[.meet (th H.ru.world.set c q).1 ((th H.ru.world.set c q).2.val / 32) full (m' (q / 32))], .rmw .weak .rendezvousArrive none v'⟩) := fun p => by
    have hp := p.isLt
    obtain ⟨_, i, r1, _, _, _, k2, k3, _, _, _, k7⟩ := one (q := 32 * (q / 32) + p) (by omega)
    rw [show (32 * (q / 32) + p.val) / 32 = q / 32 by omega] at k7
    obtain ⟨e, v', he⟩ := W.came hst k2 k3 (k7.imp_left fun ⟨ans, hd⟩ => ⟨ans, hd, hme⟩)
    have hm := mate_th W.set (c := c) (w := q / 32) (q0 := q % 32) (by omega) (Nat.mod_lt _ (by decide)) p
    rw [show 32 * (q / 32) + q % 32 = q by omega] at hm
    refine ⟨e, i, v', ?_⟩
    rw [hm, hqv, he, th_val W.set (by omega), show (32 * (q / 32) + p.val) / 32 = q / 32 by omega]; rfl
  rcases Nat.lt_or_eq_of_le g2 with h | rfl
  · rcases g7 with ⟨ans, g7⟩ | g7
    · exact ⟨j, j1, r0, ans, hb, hSt, g1, g2, g3, g7, g4, g5, g6, fun h' => by omega, hrn⟩
    · exact absurd (W.mode hst h g3) (by rw [g7.fails]; decide)
  · rcases W.past_meet g3 (g7.imp_left fun ⟨ans, hd⟩ => ⟨ans, hd, hme⟩) came with ⟨s', ans, h, hd⟩ | ⟨s', ans, h, hd⟩
    · refine ⟨j, _, r0, ans, hb, hSt, g1, g2, g3, hd, g4, g5, g6, fun _ => ?_, hrn⟩
      rcases ha with rfl | rfl
      · rfl
      · cases h
    · rcases ha with rfl | rfl <;> cases h

/-- **Where a stall is looked at, every thread passes the block's barrier.** -/
theorem Hyp.bar_on {C : Nat} (hst : Stall runs n) {Tr : Nat → Tree} {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C) {s : Nat} {K : Nat → List Nat → Tree} (hK : ∀ q < 1024, Tr q = .act (.bar s) (K q))
    {q : Nat} (hq : q < 1024) : ∃ j j1 r0 ans, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C ∧ j ≤ j1 ∧ j1 < n (th H.ru.world.set c q) ∧
      (runs (th H.ru.world.set c q))[j1]? = some r0 ∧ Did (env k d (th H.ru.world.set c q)) (m' (q / 32)) (2 * σ) (.bar s) ans r0 ∧ mc (runs (th H.ru.world.set c q)) j1 = m' (q / 32) ∧ cc (runs (th H.ru.world.set c q)) j1 = 2 * σ ∧ (∀ i, j ≤ i → i < j1 → ∀ r', (runs (th H.ru.world.set c q))[i]? = some r' → Quiet r') ∧
      rnd (runs (th H.ru.world.set c q)) j1 = b := by
  have W := H.ru.world
  have hcome := fun {q} (hq : q < 1024) => H.come hst hL hK (.inl rfl) hq
  -- its warp has come
  have came {q : Nat} (hq : q < 1024) : ∀ p : Fin 32, ∃ e i v', G.ev e = .own (mate W.set (th H.ru.world.set c q) p) (mate W.set (th H.ru.world.set c q) p, i) 0 (.acc ⟨[.meet (th H.ru.world.set c q).1 ((th H.ru.world.set c q).2.val / 32) full (m' (q / 32))], .rmw .weak .rendezvousArrive none v'⟩) := fun p => by
    have hp := p.isLt
    obtain ⟨_, i, r1, ans, _, _, _, k2, k3, k4, _⟩ := hcome (q := 32 * (q / 32) + p) (by omega)
    rw [show (32 * (q / 32) + p.val) / 32 = q / 32 by omega] at k4
    obtain ⟨e, v', he⟩ := W.came hst k2 k3 (.inl ⟨ans, k4, rfl⟩)
    have hm := mate_th W.set (c := c) (w := q / 32) (q0 := q % 32) (by omega) (Nat.mod_lt _ (by decide)) p
    rw [show 32 * (q / 32) + q % 32 = q by omega] at hm
    refine ⟨e, i, v', ?_⟩
    rw [hm, th_val W.set hq, he, th_val W.set (by omega), show (32 * (q / 32) + p.val) / 32 = q / 32 by omega]; rfl
  -- who waits, waits at the barrier itself
  have third {q : Nat} (hq : q < 1024) {r0 : Rec} {ans c2} (hr : (runs (th H.ru.world.set c q))[n (th H.ru.world.set c q)]? = some r0) (hd : Did (env k d (th H.ru.world.set c q)) (m' (q / 32)) c2 (.bar s) ans r0) :
      ∃ u : Val, (∃ e, G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, n (th H.ru.world.set c q)) 2 (.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 1024 1) none u⟩)) ∧
        ∀ z : Val, z.obj = true → (∀ w, ∀ l ∈ ([.bar c 0] : Fp), LastAt G l w → G.wv w = z) → (Cond.past u.phase).eval z ≠ some true := by
    obtain ⟨k', p, fp, sq, cd, v, h1, -, h2, h3⟩ := W.stuck hr
    cases hd with
    | @bar _ ins u0 w0 u w hs' =>
      rcases k' with _ | _ | _ | _ | k' <;> rcases p with _ | _ | p <;> simp [barRec, Warp.env_meet, Warp.env_bar, W.set.peers] at h1
      · obtain ⟨rfl, -, rfl, -⟩ := h1
        exact (W.meet_answers (came hq) h3).elim
      · obtain ⟨rfl, -, rfl, -⟩ := h1
        refine ⟨u, h2 2 0 _ (by decide) ?_, h3⟩
        simp [barRec, weight_one W.set, W.set.ctaSize, Warp.env_bar]; rfl
  obtain ⟨j0, j1, r1, ans1, hb0, hSt0, k1, k2, k3, k4, k5, k6, k7, -, k8⟩ := hcome hq
  rcases Nat.lt_or_eq_of_le k2 with h | rfl
  · exact ⟨j0, j1, r1, ans1, hb0, hSt0, k1, h, k3, k4, k5, k6, k7, k8⟩
  exfalso
  obtain ⟨u, ⟨e, he⟩, h3⟩ := third hq k3 k4
  -- every thread has come to it
  have hall : ∀ t : Thread k, t.1.val = c → ∃ a, G.Arrives (.bar c 0) 0 1024 1 t a ∧ ridx runs G a = b := fun t hc => by
    obtain ⟨p, hp, rfl⟩ : ∃ q < 1024, t = th H.ru.world.set c q := ⟨_, H.ru.world.set.tid t, th_of H.ru.world.set hc⟩
    obtain ⟨j, j2, r2, ans2, hb, hSt, g1, g2, g3, g4, g5, g6, g7, _, hrn⟩ := hcome hp
    rcases Nat.lt_or_eq_of_le g2 with h | rfl
    · cases g4 with
      | @bar _ ins u0 w0 u w hs' =>
        obtain ⟨a, ha⟩ := W.event (k' := 2) (j := 0) (x := .acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 1024 1) none u⟩) h (by simp [ownAt, g3, barRec, weight_one W.set, W.set.ctaSize, Warp.env_bar]; rfl)
        exact ⟨a, ⟨_, _, _, ha⟩, by simp [ridx, ha, hrn]⟩
    · obtain ⟨u, ⟨a, ha⟩, -⟩ := third hp g3 g4
      exact ⟨a, ⟨_, _, _, ha⟩, by simp [ridx, ha, hrn]⟩
  -- the phase that its arrival read
  have hph : u.phase = b := by
    have := (W.bar_word c c.isLt).phase W.adm (a := e) (t := th H.ru.world.set c q) ⟨_, _, _, he⟩
    have hrv : G.rv e = u := by simp [Exec.rv, Exec.acc?, he, Op.rv?]
    rw [hrv] at this; rw [this]; simp [ridx, he, k8]
  rw [hph] at h3
  exact W.bar_answers c.isLt hall h3

/-- **Where the threads stand after a barrier of the block.** -/
theorem Hyp.to_bar {C : Nat} {Tr : Nat → Tree} {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C) {s : Nat} {K : Nat → List Nat → Tree} (hK : ∀ q < 1024, Tr q = .act (.bar s) (K q)) :
    ∃ I' : Thread k → Nat, ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c (b + 1) σ I' (fun w => (S w s).getD []) (fun w => m' w + 1) (fun t => (Tr t.2).next []) t ∧ Cur' k d runs n t (I' t) ((Tr t.2).next []) (m' (t.2.val / 32) + 1) (2 * σ) (C + (Qb + 1)) ∨
      Gone runs n (b + 1) σ I' (fun w => m' w + 1) t ∧ Few runs n t C := by
  have W := H.ru.world
  suffices key : ∀ t : Thread k, ∃ i0, t.1.val = c → (Begin k d runs n M0 Inp X S c (b + 1) σ (fun _ => i0) (fun w => (S w s).getD []) (fun w => m' w + 1) (fun t => (Tr t.2).next []) t ∧ Cur' k d runs n t i0 ((Tr (Prod.snd t).val).next []) (m' ((Prod.snd t).val / 32) + 1) (2 * σ) (C + (Qb + 1)) ∨ Gone runs n (b + 1) σ (fun _ => i0) (fun w => m' w + 1) t ∧ Few runs n t C) by
    choose I' hI' using key
    refine ⟨I', fun t hc => (hI' t hc).imp (fun ⟨h, h'⟩ => ⟨⟨h.stand, h.bars, h.le, h.first⟩, h'⟩) fun ⟨h, h'⟩ => ⟨⟨h.le, h.safe, h.none, h.met, h.bar, h.arr⟩, h'⟩⟩
  intro t
  by_cases hc : t.1.val = c
  swap
  · exact ⟨0, fun h => (hc h).elim⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q < 1024, t = th H.ru.world.set c q := ⟨_, H.ru.world.set.tid t, th_of H.ru.world.set hc⟩
  have hqv := th_val H.ru.world.set (c := c) hq
  -- a lane that stopped, or stops here
  have stop (hs : ¬Stall runs n) (hk : Few runs n (th H.ru.world.set c q) C) (h1 : ∀ i r, i ≤ n (th H.ru.world.set c q) → (runs (th H.ru.world.set c q))[i]? = some r → rnd (runs (th H.ru.world.set c q)) i ≤ b)
      (h2 : ∀ i r, i ≤ n (th H.ru.world.set c q) → (runs (th H.ru.world.set c q))[i]? = some r → isMeet r = true → mc (runs (th H.ru.world.set c q)) i < m' (q / 32) + 1)
      (h3 : ∀ i r, i ≤ n (th H.ru.world.set c q) → (runs (th H.ru.world.set c q))[i]? = some r → isArr r = true → cc (runs (th H.ru.world.set c q)) i < 2 * σ) :
      ∃ i0, (th H.ru.world.set c q).1.val = c → (Begin k d runs n M0 Inp X S c (b + 1) σ (fun _ => i0) (fun w => (S w s).getD []) (fun w => m' w + 1) (fun t => (Tr t.2).next []) (th H.ru.world.set c q) ∧ Cur' k d runs n (th H.ru.world.set c q) i0 ((Tr (Prod.snd (th H.ru.world.set c q)).val).next []) (m' ((Prod.snd (th H.ru.world.set c q)).val / 32) + 1) (2 * σ) (C + (Qb + 1)) ∨ Gone runs n (b + 1) σ (fun _ => i0) (fun w => m' w + 1) (th H.ru.world.set c q) ∧ Few runs n (th H.ru.world.set c q) C) :=
    ⟨n (th H.ru.world.set c q), fun _ => .inr ⟨⟨le_rfl, hs, fun i r h4 h5 => .inl (by have := h1 i r h4 h5; omega), fun i r h4 h5 h6 => by rw [hqv]; exact h2 i r h4 h5 h6, fun i r h4 h5 _ => by have := h1 i r h4 h5; omega, h3⟩, hk⟩⟩
  -- a lane that passes
  have pass {j j1 : Nat} {r0 : Rec} {ans : List Nat} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q)) (hSt : Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C) (g7 : j1 < n (th H.ru.world.set c q))
      (g2 : (runs (th H.ru.world.set c q))[j1]? = some r0) (g8 : Did (env k d (th H.ru.world.set c q)) (m' (q / 32)) (2 * σ) (.bar s) ans r0) (g9 : Cur' k d runs n (th H.ru.world.set c q) (j1 + 1) (K q ans) (m' (q / 32) + 1) (2 * σ) (C + (Qb + 1))) (hr1 : rnd (runs (th H.ru.world.set c q)) j1 = b) :
      ∃ i0, (th H.ru.world.set c q).1.val = c → (Begin k d runs n M0 Inp X S c (b + 1) σ (fun _ => i0) (fun w => (S w s).getD []) (fun w => m' w + 1) (fun t => (Tr t.2).next []) (th H.ru.world.set c q) ∧ Cur' k d runs n (th H.ru.world.set c q) i0 ((Tr (Prod.snd (th H.ru.world.set c q)).val).next []) (m' ((Prod.snd (th H.ru.world.set c q)).val / 32) + 1) (2 * σ) (C + (Qb + 1)) ∨ Gone runs n (b + 1) σ (fun _ => i0) (fun w => m' w + 1) (th H.ru.world.set c q) ∧ Few runs n (th H.ru.world.set c q) C) := by
    have hans := g8.answers
    obtain rfl := List.length_eq_zero_iff.1 hans
    obtain ⟨L, hv⟩ := hSt.vis
    rw [hK q hq] at hv
    have hst := hv.stand H.ru.told hb.stand
    obtain ⟨L2, hl, hstay⟩ := hst.1.stay.next (a := .bar s) nofun
    have hS2 : S ((th H.ru.world.set c q).2.val / 32) s = some L2 := hl.2
    refine ⟨j1 + 1, fun _ => .inl ⟨⟨⟨?_, ?_⟩, ?_, by omega, fun i hi => .inl ?_⟩, by rw [hqv, hK q hq]; exact g9⟩⟩
    · rw [hqv, hK q hq]; exact g9.toCur
    · have h5 := hstay [] ⟨rfl, trivial⟩
      beta_reduce; rw [hS2, hqv, hK q hq]; rw [hqv] at h5; exact h5
    · rw [rnd_succ g2, (g8.shape (words W.set _)).2.2.2.2 ⟨_, rfl⟩, hr1]; simp
    · have := rnd_mono (runs (th H.ru.world.set c q)) (show i ≤ j1 by omega); omega
  by_cases hst : Stall runs n
  · obtain ⟨j, j1, r0, ans, hb, hSt, g1, g2, g3, g4, g5, g6, g7, g8⟩ := H.bar_on hst hL hK hq
    refine pass hb hSt g2 g3 g4 ?_ g8
    have hSt' := hSt.cur
    rw [hK q hq] at hSt'
    rcases hSt'.step W.set with ⟨h, -⟩ | ⟨j2, r2, h1, h2, h3, h4, h5, hw⟩
    · have := (h j1 r0 g1 g3).shape.2.2.2
      rw [(g4.shape (words W.set _)).2.2.2.2 ⟨_, rfl⟩] at this; cases this
    have hbr := (g4.shape (words W.set _)).2.2.2.2 ⟨_, rfl⟩
    have hj : j2 = j1 := by
      rcases Nat.lt_trichotomy j2 j1 with h | h | h
      · have h6 := g7 j2 h1 h r2 h2
        cases hw with
        | did hd => have := h6.shape.2.2.2; rw [(hd.shape (words W.set _)).2.2.2.2 ⟨_, rfl⟩] at this; cases this
        | bad hb => have := h6.shape.1; rw [hb.shape.1] at this; cases this
        | out ho => rcases ho with ⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
      · exact h
      · have := (h3 j1 g1 h r0 g3).shape.2.2.2; rw [hbr] at this; cases this
    subst hj
    obtain rfl := Option.some.inj (h2.symm.trans g3)
    cases hw with
    | did hd hcu hjC =>
      have h7 := hd.answers; have h8 := g4.answers
      obtain rfl := List.length_eq_zero_iff.1 h7
      obtain rfl := List.length_eq_zero_iff.1 h8
      exact hcu.mono (by omega)
    | bad hb => have := hb.shape.2.2.2; rw [hbr] at this; cases this
    | out ho => rcases ho with ⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
  cases hL q hq with
  | @gone j es0 h hl hd hs hk =>
    refine stop hs hk (fun i r h1 h2 => ?_) (fun i r h1 h2 h3 => by have := hd.met i r h1 h2 h3; omega) fun i r h1 h2 h3 => (H.dead_sync rfl hl hd h1 h2).2 h3
    by_contra hn
    obtain ⟨i0, h3, r', h4, h5, h6⟩ := Phased.bar_of_lt (rs := runs (th H.ru.world.set c q)) (i := i) (m := b) (by omega)
    have := (H.dead_sync rfl hl hd (by omega) h4).1 h5; omega
  | @live j hb hSt hx =>
    set t := th H.ru.world.set c q with ht
    have hcnt := hSt.log.counts W
    have hbars := hb.bars; have hccI := hb.stand.cur.cc
    have low : ∀ i, i ≤ j → rnd (runs t) i ≤ b := fun i hi => by have := rnd_mono (runs t) hi; omega
    have hmt : 32 * (q / 32) + q % 32 = q := by omega
    have hS : ∀ p < 32, H.LaneAt (th H.ru.world.set c (32 * (q / 32) + p)) (.act (.bar s) (K (32 * (q / 32) + p))) (m' (q / 32)) (es (32 * (q / 32) + p)) (ex (32 * (q / 32) + p)) C := fun p hp => by
      have := hL (32 * (q / 32) + p) (by omega)
      rw [hK _ (by omega), show (32 * (q / 32) + p) / 32 = q / 32 by omega] at this; exact this
    have M {p : Nat} (hp : p < 32) {j : Nat} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c (32 * (q / 32) + p))) (hSt : Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * (q / 32) + p)) (.act (.bar s) (K (32 * (q / 32) + p))) (m' (q / 32)) j (es (32 * (q / 32) + p)) C) :=
      H.meets (w := q / 32) (by omega) (a := fun _ => .bar s) (K := fun p => K (32 * (q / 32) + p)) (o := fun _ => ⟨s, 0⟩) (s := s) (es := fun p => es (32 * (q / 32) + p)) (ex := fun p => ex (32 * (q / 32) + p)) hS (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => by rintro (⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩) <;> cases h) hp (fun _ _ _ h => by cases h) (fun _ _ _ _ => rfl) hb.le hSt
    have hSt' := hSt
    rw [hK q hq] at hSt'
    have := M (p := q % 32) (Nat.mod_lt _ (by decide)) (j := j) (by rw [hmt]; exact hb) (by rw [hmt]; exact hSt')
    simp only [hmt] at this
    simp only [← ht] at this
    rcases this with ⟨h, hs, hk⟩ | ⟨j1, r0, ⟨g1, g1'⟩, g2, g3, g4, g5, g6, g7⟩
    · -- it does not come to the barrier
      have hq0 : ∀ i r, j ≤ i → i < n t → (runs t)[i]? = some r → Quiet r := fun i r h1 h2 h3 => (h i r h1 h2.le h3).2 h2
      refine stop hs hk (fun i r h1 h2 => ?_) (fun i r h1 h2 h3 => ?_) fun i r h1 h2 h3 => ?_
      · rcases Nat.le_total i j with h4 | h4
        · exact low i h4
        · rw [(quiet_counts hq0 h4 h1).1]; exact low j le_rfl
      · rcases Nat.lt_or_ge i j with h4 | h4
        · have h5 := count_lt (p := isMeet) h2 h3 h4; have h6 := hSt.cur.mc; change mc _ _ < mc _ _ at h5; omega
        · rw [(h i r h4 h1 h2).1] at h3; cases h3
      · rcases Nat.lt_or_ge i j with h4 | h4
        · exact (H.log_sync hb hSt.log h4 h2).2 h3
        · have := W.no_sync h2 (h i r h4 h1 h2).1; rw [this.2] at h3; cases h3
    have hr1 : rnd (runs t) j1 = b := by
      have : ∀ i, j ≤ i → i ≤ j1 → rnd (runs t) i = rnd (runs t) j := fun i h1 => by
        induction h1 with
        | refl => intro _; rfl
        | @step i h1 ih =>
          intro h2
          have hlt : i < (runs t).length := by have := (List.getElem?_eq_some_iff.1 g2).1; omega
          rw [rnd_succ (List.getElem?_eq_getElem hlt), (g6 i h1 (by omega) _ (List.getElem?_eq_getElem hlt)).shape.2.2.2]; simpa using ih (by omega)
      rw [this j1 g1 le_rfl]; omega
    rcases g7 with ⟨g7, hw0⟩ | ⟨g7, -, ans, g8, g9, -⟩
    · -- it waits there
      have hj1 : j1 = n t := g7
      refine stop hst (fun i h _ => by omega) (fun i r h1 h2 => by have := rnd_mono (runs t) (show i ≤ j1 by omega); omega) (fun i r h1 h2 h3 => ?_) fun i r h1 h2 h3 => ?_
      · rcases Nat.lt_or_ge i j1 with h4 | h4
        · have h5 := count_lt (p := isMeet) h2 h3 h4; change mc _ _ < mc _ _ at h5; omega
        · obtain rfl : i = j1 := by omega
          omega
      · rcases Nat.lt_or_ge i j with h4 | h4
        · exact (H.log_sync hb hSt.log h4 h2).2 h3
        rcases Nat.lt_or_ge i j1 with h5 | h5
        · rw [(g6 i h4 h5 r h2).shape.2.1] at h3; cases h3
        · obtain rfl : i = j1 := by omega
          obtain rfl := Option.some.inj (h2.symm.trans g2)
          rcases hw0 with ⟨ans, hd⟩ | hbd
          · obtain ⟨_, h⟩ := (hd.shape (words W.set _)).2.1.1 h3; cases h
          · rw [hbd.shape.2.1] at h3; cases h3
    · exact pass hb hSt g7 g2 g8 g9 hr1
end
end Lachesis.TopK
