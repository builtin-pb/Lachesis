import Kernels.TopK.Chain

/-! # Where threads go on to their ends, a row of blocks passes the cluster's barrier -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- A thread stands at the second half of the cluster's barrier, or has passed it. -/
structure AtRound (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (t : Thread k) (m σ : Nat) : Prop where
  arr : ∃ a, G.Arrival (.cround (rw_ k t.1) σ) a ∧ G.thOf a = some t
  next : ∃ j r s, j ≤ n t ∧ (runs t)[j]? = some r ∧ mc (runs t) j = m ∧ cc (runs t) j = 2 * σ + 1 ∧ ((∃ ans, Did (env k d t) m (2 * σ + 1) (.await s) ans r) ∨ Bad (env k d t) m (.await s) r)

/-- **In a run that goes on to its end, a block at rest at the cluster's barrier has come to it.** -/
theorem Hyp.waits {c : Fin k.nctas} {C : Nat} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (hst : Stall runs n) {Tr : Nat → Tree} {m' : Nat → Nat} {es : Nat → List Eff} (hL : ∀ q < 1024, ∃ j, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C)
    {s : Nat} (hs : ∀ q < 1024, ∃ K K', Tr q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') {q : Nat} (hq : q < 1024) : AtRound k d runs G n (th H.ru.world.set c q) (m' (q / 32) + 1) σ := by
  have W := H.ru.world
  choose! K K' hK hK' using hs
  obtain ⟨j, j1, r0, ans, hb, hSt, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := H.come hst (Tr := Tr) (m' := m') (es := es) (ex := fun _ => []) (fun q hq => by obtain ⟨j, h1, h2⟩ := hL q hq; exact .live h1 h2 rfl) hK (.inr rfl) hq
  set t := th H.ru.world.set c q with ht
  have hj1 : j1 < n t := lt_of_le_of_ne g2 fun h => by cases g8 h
  -- after its arrival
  have hcu : Cur' k d runs n t (j1 + 1) (K q ans) (m' (q / 32) + 1) (2 * σ + 1) (C + (Qb + 1)) := by
    have hc := hSt.cur
    rw [hK q hq] at hc
    have hbr := ((g4.shape (words W.set _)).2.1.2 ⟨_, rfl⟩)
    rcases hc.step W.set with ⟨h, -⟩ | ⟨j2, r2, h1, h2, h3, h4, h5, hw⟩
    · have := (h j1 r0 g1 g3).shape.2.1
      rw [hbr] at this; cases this
    have hj : j2 = j1 := by
      rcases Nat.lt_trichotomy j2 j1 with h | h | h
      · have h6 := g7 j2 h1 h r2 h2
        cases hw with
        | did hd => have := h6.shape.2.1; rw [(hd.shape (words W.set _)).2.1.2 ⟨_, rfl⟩] at this; cases this
        | bad hb => have := h6.shape.1; rw [hb.shape.1] at this; cases this
        | out ho => rcases ho with ⟨-, h⟩ | ⟨⟨_, h⟩, -⟩ <;> first | omega | cases h
      · exact h
      · have := (h3 j1 g1 h r0 g3).shape.2.1; rw [hbr] at this; cases this
    subst hj
    obtain rfl := Option.some.inj (h2.symm.trans g3)
    cases hw with
    | did hd hcu hjC =>
      have h7 := hd.answers; have h8 := g4.answers
      obtain rfl := List.length_eq_zero_iff.1 h7
      obtain rfl := List.length_eq_zero_iff.1 h8
      exact hcu.mono (by omega)
    | bad hb => have := hb.shape.2.1; rw [hbr] at this; cases this
    | out ho => rcases ho with ⟨-, h⟩ | ⟨⟨_, h⟩, -⟩ <;> first | omega | cases h
  have hans := g4.answers
  obtain rfl := List.length_eq_zero_iff.1 hans
  rw [hK' q hq] at hcu
  constructor
  · cases g4 with
    | @arr _ mt u hc hs' =>
      obtain ⟨a, ha⟩ := W.event (k' := 2) (j := 0) (x := .acc ⟨[.cround (rw_ k t.1) σ], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none u⟩) hj1 (by simp [ownAt, g3, arrRec, meetRec, W.set.round])
      exact ⟨a, ⟨_, _, _, _, _, ha⟩, by simp [Exec.thOf, ha]⟩
  · have hhalf {i : Nat} (hi : n t = i) (hlt : i < (runs t).length) (hq : ∀ r, (runs t)[i]? = some r → Quiet r) : False := by
      subst hi; exact W.half_live (List.getElem?_eq_getElem hlt) (hq _ (List.getElem?_eq_getElem hlt))
    rcases hcu.step W.set with ⟨h, hnx⟩ | ⟨j2, r2, h1, h2, h3, h4, h5, hw⟩
    · exact (hhalf rfl ((hnx.1 hst).resolve_right fun h => h.elim (fun ⟨_, h⟩ => no_stop (o := ⟨s + 1, 0⟩) rfl h) (not_out_await (by omega))) fun r hr => h _ r hj1 hr).elim
    refine ⟨j2, r2, s + 1, ?_, h2, h4, h5, ?_⟩
    · by_contra hn
      exact hhalf rfl (by have := (List.getElem?_eq_some_iff.1 h2).1; omega) fun r hr => h3 _ hj1 (by omega) r hr
    · cases hw with
      | did hd => exact .inl ⟨_, hd⟩
      | bad hb => exact .inr hb
      | out ho => exact (not_out_await (by omega) ho).elim

/-- **Where a whole row has come to the cluster's barrier, none waits there for ever.** -/
theorem World.row_on (W : World k d T0 runs G n) (hst : Stall runs n) {ρ : Nat} (hρ : ρ < rows k) {m : Thread k → Nat} (hm : ∀ t u : Thread k, u.1 = t.1 → u.2.val / 32 = t.2.val / 32 → m u = m t) (hat : ∀ t : Thread k, rw_ k t.1 = ρ → AtRound k d runs G n t (m t) σ) {t : Thread k} (ht : rw_ k t.1 = ρ) : σ < cr (runs t) (n t) := by
  obtain ⟨j, r, s, h1, h2, h3, h4, h5⟩ := (hat t ht).next
  have hj : j < n t := by
    refine lt_of_le_of_ne h1 fun hj => ?_
    subst hj
    have came : ∀ q : Fin 32, ∃ a i v', G.ev a = .own (mate W.set t q) (mate W.set t q, i) 0 (.acc ⟨[.meet t.1 (t.2.val / 32) full (m t)], .rmw .weak .rendezvousArrive none v'⟩) := fun q => by
      have hq : (mate W.set t q).2.val / 32 = t.2.val / 32 := by have := q.isLt; change (32 * (t.2.val / 32) + q.val) / 32 = _; omega
      obtain ⟨i, r', s', g1, g2, g3, g4, g5⟩ := (hat (mate W.set t q) ht).next
      rw [hm t (mate W.set t q) rfl hq] at g5
      obtain ⟨e, v', he⟩ := W.came hst g1 g2 (g5.imp_left fun ⟨ans, hd⟩ => ⟨ans, hd, rfl⟩)
      rw [hq] at he
      exact ⟨e, i, v', he⟩
    rcases W.past_meet h2 (h5.imp_left fun ⟨ans, hd⟩ => ⟨ans, hd, rfl⟩) came with ⟨_, _, h, -⟩ | ⟨s', ans, h, hd⟩
    · cases h
    obtain ⟨k', p, fp, sq, cd, v, k1, -, k2, k3⟩ := W.stuck h2
    cases hd with
    | @await _ mt u hc hs' =>
      rcases k' with _ | _ | _ | k' <;> rcases p with _ | _ | p <;> simp [awaitRec, meetRec, Warp.env_meet, W.set.peers, W.set.round, W.set.cluSize] at k1
      · obtain ⟨rfl, -, rfl, -⟩ := k1
        exact W.meet_answers came k3
      · obtain ⟨rfl, -, rfl, -⟩ := k1
        rw [show (2 * σ + 1) / 2 = σ by omega] at k3
        refine W.round_answers ?_ (by decide) k3
        have : Nonempty E := ⟨(hat t ht).arr.choose⟩
        choose! f hf using fun t ht => (hat t ht).arr
        refine ⟨(Finset.univ.filter fun t : Thread k => rw_ k t.1 = ρ).image f, fun a ha => ?_, ?_⟩
        · obtain ⟨t', h7, rfl⟩ := Finset.mem_image.1 ha
          have h8 := (Finset.mem_filter.1 h7).2
          have := (hf t' h8).1; rwa [h8, ← ht] at this
        · rw [Finset.card_image_of_injOn, W.set.row_card hρ]
          intro t1 h7 t2 h8 h9
          have h7 := (Finset.mem_filter.1 h7).2; have h8 := (Finset.mem_filter.1 h8).2
          have g1 := (hf t1 h7).2; have g2 := (hf t2 h8).2
          rw [h9] at g1; rw [g1] at g2; exact Option.some.inj g2
  have hw : isAwait r = true := by
    rcases h5 with ⟨ans, hd⟩ | hb
    · exact (hd.shape (words W.set _)).2.2.1.2 ⟨_, rfl⟩
    · exact absurd (W.mode hst hj h2) (by rw [hb.fails]; decide)
  have h6 : cc (runs t) (j + 1) = 2 * σ + 2 := by rw [cc_succ h2, hw, h4]; simp
  have h7 := cc_mono (rs := runs t) (show j + 1 ≤ n t from hj)
  have := W.cr_eq (t := t) (i := n t); omega

/-- The block of rank `r` in row `ρ`. -/
def blk (W : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) : Fin k.nctas := ⟨ctaOf k ρ (r % 8), by
  refine lt_of_lt_of_eq ?_ W.nctas.symm
  have h : r % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold ctaOf
  calc _ < rows k + rows k * (r % 8) := by omega
    _ = rows k * (r % 8 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ h⟩

theorem blk_row (W : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) : rw_ k (blk W hρ r).val = ρ := W.rw_ctaOf hρ
theorem blk_rk (W : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat} (hr : r < 8) : rk k (blk W hρ r).val = r := (W.rk_ctaOf hρ).trans (Nat.mod_eq_of_lt hr)
theorem blk_of (W : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {t : Thread k} (ht : rw_ k t.1 = ρ) : t.1 = blk W hρ (rk k t.1) :=
  Fin.ext (by change _ = ctaOf k ρ (rk k t.1 % 8); rw [Nat.mod_eq_of_lt (W.rk_lt t), ← ht]; exact (ctaOf_self _).symm)

/-- Block `c`'s thread `t` before step `σ` of its row, at the tree `T`. -/
structure Ready (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (b σ : Nat) (I : Thread k → Nat) (m0 : Nat → Nat) (T : Tree) (C : Nat) (t : Thread k) : Prop where
  cur : Cur' k d runs n t (I t) T (m0 (t.2.val / 32)) (2 * σ) C
  bars : rnd (runs t) (I t) = b
  le : I t ≤ n t
  first : ∀ j < I t, rnd (runs t) j < b ∨ cr (runs t) j < σ

/-- The row's writes before step `σ`, and its accesses from there on. -/
def RowPast (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (ρ σ : Nat) (w : E) : Prop := G.IsInit w ∨ ∃ t i, Of G w t i ∧ rw_ k t.1 = ρ ∧ cr (runs t) i < σ
def RowLater (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (ρ σ : Nat) (e : E) : Prop := ∃ (t : Thread k) (i k' : Nat) (fp : Fp) (o : Op Empty .thread), G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ rw_ k t.1 = ρ ∧ σ ≤ cr (runs t) i

/-- **Where a row stands before step `σ`.** -/
structure RowAt (W : Setup k d) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Inp : Loc → Prop) (Gx D : Nat → Loc → Prop) {ρ : Nat} (hρ : ρ < rows k) (σ : Nat) (b : Nat → Nat) (I : Thread k → Nat) (m0 : Nat → Nat → Nat) (Ts : Nat → Nat → Tree) (M : Mem) (C : Nat) : Prop where
  bg : ∀ r < 8, ∀ q < 1024, Ready k d runs n (b r) σ I (m0 r) (Ts r q) C (th W (blk W hρ r) q) ∨ Gone runs n (b r) σ I (m0 r) (th W (blk W hρ r) q) ∧ Few runs n (th W (blk W hρ r) q) C
  old : ∀ (t : Thread k) (i : Nat), rw_ k t.1 = ρ → i < n t → rnd (runs t) i < b (rk k t.1) → cr (runs t) i < σ
  mem : MemOK G (RowPast runs G ρ σ) (RowLater runs G ρ σ) 0 M
  flat : ∀ l, M l = .obj ∨ (M l).plain
  hist : ∀ (t : Thread k) (i : Nat), rw_ k t.1 = ρ → i < n t → cr (runs t) i < σ → ∃ O Z K, Sound k d runs G n Inp Gx D O Z K t.1 (rnd (runs t) i) (cr (runs t) i)

/-- **A block at rest**, seen from its row: its memory `M'`, its trees `Tr`, and where its threads go on. -/
theorem Halted.out {c : Fin k.nctas} {C : Nat} {Fin : Mem → (Nat → Tree) → Prop} (W : World k d T0 runs G n) (h : Halted k d T0 runs G n M0 Inp Gx D X S c σ Fin C) :
    ∃ (M' : Mem) (Tr : Nat → Tree) (b : Nat) (m' : Nat → Nat), Fin M' Tr ∧ Halt Tr ∧ MemOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c M' ∧
      (∀ q < 1024, (∀ i ≤ n (th W.set c q), cr (runs (th W.set c q)) i = σ → rnd (runs (th W.set c q)) i ≤ b) ∧ (∀ i < n (th W.set c q), rnd (runs (th W.set c q)) i < b → cr (runs (th W.set c q)) i ≤ σ) ∧ (Tr q = .done → (∀ i ≤ n (th W.set c q), cr (runs (th W.set c q)) i ≤ σ) ∧ (Stall runs n → (runs (th W.set c q)).length ≤ n (th W.set c q))) ∧
        ∃ i', (Stall runs n → σ < cr (runs (th W.set c q)) (n (th W.set c q))) → Ready k d runs n b (σ + 1) (fun _ => i') (fun w => m' w + 2) (((Tr q).next []).next []) (C + 2 * (Qb + 1)) (th W.set c q) ∨ Gone runs n b (σ + 1) (fun _ => i') (fun w => m' w + 2) (th W.set c q) ∧ Few runs n (th W.set c q) (C + 2 * (Qb + 1))) ∧
      (Stall runs n → ∀ s, (∀ q < 1024, ∃ K K', Tr q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') → ∀ q < 1024, AtRound k d runs G n (th W.set c q) (m' (q / 32) + 1) σ) := by
  obtain ⟨b, I, L0, m0, Ts, M, R, A, x, v, r, H, Tr, m', es, M', hL, hH, hF, hM⟩ := h
  refine ⟨M', Tr, b, m', hF, hH, hM, fun q hq => ?_, fun hst s hs q hq => H.waits hst hL hs hq⟩
  obtain ⟨j, hb, hSt⟩ := hL q hq
  have hqv := th_val W.set (c := c) hq
  set t := th W.set c q with ht
  have hc : t.1.val = c := rfl
  have hr0 : rnd (runs t) j = b := (hSt.log.counts W).1.trans hb.bars
  have hcc := hSt.cur.cc; have hmc := hSt.cur.mc
  have hcr := fun i => W.cr_eq (t := t) (i := i)
  have hjn : j ≤ n t := hSt.log.lt hb.le
  have low : ∀ i ≤ j, rnd (runs t) i ≤ b ∧ cr (runs t) i ≤ σ := fun i hi => by
    have h1 := rnd_mono (runs t) hi; have h2 := cr_mono (rs := runs t) hi; have := hcr j; omega
  have hT : Tr q = .done ∨ ∃ s K K', Tr q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K' := hH.imp (fun h => h q hq) fun ⟨s, h⟩ => ⟨s, h q hq⟩
  -- one that goes no further
  have stop (h : ∀ i, j ≤ i → i ≤ n t → rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ mc (runs t) i ≤ m' (q / 32) + 1 ∧ ∀ r, (runs t)[i]? = some r → r.isBar = false ∧ (isMeet r = true → mc (runs t) i < m' (q / 32) + 2)) (hs : ¬Stall runs n) :
      Gone runs n b (σ + 1) (fun _ => n t) (fun w => m' w + 2) t := by
    have all : ∀ i ≤ n t, cr (runs t) i ≤ σ := fun i hi => by
      rcases Nat.le_total i j with h1 | h1
      · exact (low i h1).2
      · exact (h i h1 hi).2.1.le
    refine ⟨le_rfl, hs, fun i r h1 _ => .inr (Nat.lt_succ_of_le (all i h1)), fun i r h1 h2 h3 => ?_, fun i r h1 h2 h3 => ?_, fun i r h1 _ _ => by have := all i h1; have := hcr i; omega⟩
    · rw [hqv]
      rcases Nat.lt_or_ge i j with h4 | h4
      · have := count_mono (p := isMeet) (rs := runs t) h4.le; change mc _ _ ≤ mc _ _ at this; show _ < _ + 2; omega
      · exact ((h i h4 h1).2.2.2 r h2).2 h3
    · rcases Nat.lt_or_ge i j with h4 | h4
      · exact (H.log_sync hb hSt.log h4 h2).1 h3
      · rw [((h i h4 h1).2.2.2 r h2).1] at h3; cases h3
  rcases H.halted hc hb hSt hT with ⟨h, hfew⟩ | ⟨j2, K', h1, h2, ⟨s, K, h3, h4⟩, h5, h6, h7⟩
  · have all : ∀ i ≤ n t, rnd (runs t) i ≤ b ∧ cr (runs t) i ≤ σ := fun i hi => by
      rcases Nat.le_total i j with h1 | h1
      · exact low i h1
      · exact ⟨(h i h1 hi).1.le, (h i h1 hi).2.1.le⟩
    refine ⟨fun i hi _ => (all i hi).1, fun i hi _ => (all i hi.le).2, fun hd => ⟨fun i hi => (all i hi).2, fun hst => ?_⟩, n t, fun hp => .inr ⟨stop h fun hst => ?_, hfew.mono (by omega)⟩⟩
    · by_contra hlt
      have hlt : n t < (runs t).length := by omega
      have hcu := hSt.cur; rw [hd] at hcu
      exact W.half_live (List.getElem?_eq_getElem hlt) (hcu.toCur.spent (.inl rfl) _ _ hjn (List.getElem?_eq_getElem hlt))
    · have := hp hst; have := (all _ le_rfl).2; omega
  · have pre : ∀ i ≤ j2, rnd (runs t) i ≤ b ∧ cr (runs t) i ≤ σ := fun i hi => by
      rcases Nat.le_total i j with h1 | h1
      · exact low i h1
      · exact ⟨(h5 i h1 hi).1.le, (h5 i h1 hi).2.le⟩
    have post : ∀ i, j2 < i → b ≤ rnd (runs t) i ∧ σ < cr (runs t) i := fun i hi => by
      have h8 := rnd_mono (runs t) (show j2 + 1 ≤ i from hi); have h9 := cr_mono (rs := runs t) (show j2 + 1 ≤ i from hi)
      have := hcr (j2 + 1); have := h7.cc; omega
    refine ⟨fun i hi h => ?_, fun i hi h => ?_, fun hd => (by rw [hd] at h3; cases h3), j2 + 1, fun _ => .inl ⟨?_, h6, h2, fun i hi => .inr (Nat.lt_succ_of_le (pre i (by omega)).2)⟩⟩
    · rcases Nat.lt_or_ge j2 i with h8 | h8
      · have := (post i h8).2; omega
      · exact (pre i h8).1
    · rcases Nat.lt_or_ge j2 i with h8 | h8
      · have := (post i h8).1; omega
      · exact (pre i h8).2
    · rw [hqv, h3]; simp only [Tree.next, h4]; exact h7

/-- **A write of the step stays where the thread's tree allows.** -/
theorem step_in (Ru : Rules k d T0 runs G n M0 Inp Gx D) {c : Nat} (Bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t) (hold : ∀ (t : Thread k) (i : Nat), t.1.val = c → i < n t → rnd (runs t) i < b → cr (runs t) i < σ)
    {w : E} {l : Loc} {t : Thread k} {j : Nat} (hB : IsB l) (hw : World.WriteAt d runs G n w l t j) (hc : t.1.val = c) (h2 : cr (runs t) j = σ) : X l := by
  have W := Ru.world
  obtain ⟨-, hj⟩ := hw.of
  obtain ⟨r, hr⟩ : ∃ r, (runs t)[j]? = some r := by cases hw <;> exact ⟨_, ‹_›⟩
  rcases Bg t hc with h | h
  swap
  · rcases h.none j r hj.le hr with h | h
    · have := hold t j hc hj h; omega
    · omega
  have hi : I t ≤ j := by
    by_contra hn
    rcases h.first j (by omega) with h | h
    · have := hold t j hc hj h; omega
    · omega
  have hcr := W.cr_eq (t := t) (i := j)
  have hs := W.cover Ru.told (Begin.start Bg hc) h.stand (by omega) hr hj.le (by omega) hi
  obtain ⟨i, L, a, K, ans, hv, -, -, -, hm, hin, -⟩ := seen_node Ru hB hw hr hs
  have hst := (hv.stand Ru.told h.stand).1.stay
  exact hin X (by cases a <;> first | exact hst.1 | exact (by cases hm))

/-- **A write of the step, from phase `b` on, stays in `X`**, where the block's phases are cut at a point from which its tree says so. -/
theorem cut_in (Ru : Rules k d T0 runs G n M0 Inp Gx D) {c : Fin k.nctas} {first : Bool} (hf : first = true ↔ σ = 0) {rdU O Z X' : Loc → Prop} (hop : ∀ l, IsB l → rdU l → Open k d runs G n Gx D c 0 σ l ∧ Z l) {B : Nat}
    {e' : Nat → Env Reg Loc} (heq : ∀ q < 1024, e' q = env k d (th Ru.world.set c q)) (hO : ∀ l, O l → X' l) {w : E} {l : Loc} {t : Thread k} {i : Nat} (hB : IsB l) (hw : World.WriteAt d runs G n w l t i) (hc : t.1.val = c) (h2 : cr (runs t) i = σ) :
    ∀ (N u b : Nat) {C : Nat} {M : Mem} {Tr : Nat → Tree} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree}, (first = true → u = b) → Cut e' M0 Inp rdU O (D c) first B X' N u M Tr → (∀ q < 1024, Tr q = Ts (th Ru.world.set c q)) →
      Stage k d runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M C → b ≤ rnd (runs t) i → X' l := by
  have W := Ru.world
  obtain ⟨hof, hin⟩ := hw.of
  obtain ⟨hww, hwl⟩ : G.Writes w ∧ G.In w l := hw.writes
  -- from the cut on
  have cut {b C : Nat} {M : Mem} {Tr : Nat → Tree} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} (h : ∃ (G : Nat → Nat → Option (List Nat)) (L : Nat → List Nat), ∀ t < 1024, Stay (e' t) M0 Inp X' (G (t / 32)) (L (t / 32)) (Tr t)) (hTr : ∀ q < 1024, Tr q = Ts (th Ru.world.set c q))
      (St : Stage k d runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M C) (hb : b ≤ rnd (runs t) i) : X' l := by
    obtain ⟨S', L', hst⟩ := h
    have Bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X' S' c b σ I L' m0 Ts t ∨ Gone runs n b σ I m0 t := fun t hc => (St.bg t hc).imp_left fun h => by
      refine ⟨⟨h.stand.cur, ?_⟩, h.bars, h.le, h.first⟩
      obtain ⟨q, hq, rfl⟩ : ∃ q < 1024, t = th W.set c q := ⟨_, W.set.tid t, th_of W.set hc⟩
      have := hst q hq
      rw [heq q hq, hTr q hq] at this
      rw [th_val W.set hq]; exact this
    obtain ⟨r, hr⟩ : ∃ r, (runs t)[i]? = some r := by cases hw <;> exact ⟨_, ‹_›⟩
    rcases Bg t hc with h | h
    swap
    · rcases h.none i r hin.le hr with h | h <;> omega
    have hi : I t ≤ i := by
      by_contra hn
      rcases h.first i (by omega) with h | h <;> omega
    have hcr := W.cr_eq (t := t) (i := i)
    have hs := W.cover Ru.told (Begin.start Bg hc) h.stand (by omega) hr hin.le (by omega) hi
    obtain ⟨i, L, a, K, ans, hv, -, -, -, hm, hin, -⟩ := seen_node Ru hB hw hr hs
    have hst := (hv.stand Ru.told h.stand).1.stay
    exact hin X' (by cases a <;> first | exact hst.1 | exact (by cases hm))
  intro N
  induction N with
  | zero => intro u b C M Tr I L0 m0 Ts _ h hTr St hb; exact cut h hTr St hb
  | succ N ih =>
    intro u b C M Tr I L0 m0 Ts hu h hTr St hb
    rcases h with h | ⟨R, A, x, v, r, Q, P⟩
    · exact cut h hTr St hb
    have ph := phase_sound Ru hf hop heq hu P hTr St (K := C + cost B + (Qb + 1)) le_rfl
    have own {b'} (hS : Sound k d runs G n Inp Gx D O Z (C + cost B + (Qb + 1)) c b' σ) (h1 : rnd (runs t) i = b') : X' l := hO l (hS.own t i w l ⟨hc, hin, h1, h2⟩ hof hwl hB hww)
    rcases Nat.lt_or_eq_of_le hb with h1 | h1
    swap
    · exact own ph.1 h1.symm
    rcases ph.2 with ⟨I', L', m', Ts', M', Tr', g2, g3, g4⟩ | ⟨g2, -⟩
    · exact ih (u + 1) (b + 1) (fun h => by rw [hu h]) g2 g3 g4 h1
    · exact own (g2 _ h1) rfl

/-- What is known of a byte, said for another time: the writes there are the same, the accesses to come no more. -/
theorem cell_le {P P' L L' : E → Prop} {c c' : Nat} {l : Loc} {a b : Cell} (h : CellOK G P L c l b) (hle : a.le b) (hP : IsB l → ∀ w, G.Writes w → G.In w l → (P' w ↔ P w)) (hL : ∀ e, L' e → L e) : CellOK G P' L' c' l a := by
  rcases hle with rfl | ⟨hp, hab⟩
  · trivial
  have clean (hB : IsB l) (h : Clean G P L l) : Clean G P' L' l := fun w h1 h2 h3 => (h w ((hP hB w h2 h3).1 h1) h2 h3).imp_right (·.imp_right fun h e he => h e (hL e he))
  cases b with
  | any =>
    obtain rfl : a = .any := by rcases hab with h | h <;> exact h
    exact ⟨h.1, clean h.1 h.2⟩
  | num z =>
    obtain ⟨h1, h2, w, h3, h4, h5, h6, h7⟩ := h
    rcases hab with rfl | rfl
    · exact ⟨clean h2 h1, h2, w, (hP h2 w h4 h5).2 h3, h4, h5, h6, fun w' g1 g2 g3 => h7 w' ((hP h2 w' g2 g3).1 g1) g2 g3⟩
    · exact ⟨h2, clean h2 h1⟩
  | _ => exact hp.elim

/-- **What step `σ` of row `ρ` adds**: `O r` holds of what block `r` changes, `Z r` of what it loads, `home r` of what is not another block's; where it is not, the row has passed a barrier before and passes one after. -/
structure Stepped (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Inp : Loc → Prop) (Gx D home : Nat → Loc → Prop) (ρ σ : Nat) (O Z : Nat → Loc → Prop) (rem : Bool) (K : Nat) : Prop where
  sound : ∀ t : Thread k, rw_ k t.1 = ρ → ∀ b, Sound k d runs G n Inp Gx D (O (rk k t.1)) (Z (rk k t.1)) K t.1 b σ
  apart : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l
  mine : rem = true ∨ ∀ r < 8, ∀ l, O r l ∨ Z r l → home r l
  after : rem = true → Stall runs n → 0 < σ ∧ ∀ t : Thread k, rw_ k t.1 = ρ → σ < cr (runs t) (n t)

/-- Nobody in the row passes barrier `σ`; and in a run that goes on, all have come to their ends. -/
def Over (runs : Thread k → List Rec) (n : Thread k → Nat) (ρ σ : Nat) : Prop := ∀ t : Thread k, rw_ k t.1 = ρ → (∀ i ≤ n t, cr (runs t) i ≤ σ) ∧ (Stall runs n → (runs t).length ≤ n t)

theorem Over.stepped {home : Nat → Loc → Prop} {ρ σ σ' K : Nat} (h : Over runs n ρ σ) (hs : σ < σ') : Stepped k d runs G n Inp Gx D home ρ σ' (fun _ _ => False) (fun _ _ => False) false K :=
  ⟨fun t ht b => .none fun t' i ⟨h1, h2, _, h4⟩ => by have := (h t' (by rw [h1]; exact ht)).1 i h2.le; omega, fun _ _ _ _ _ _ h => h.elim, .inr fun _ _ _ h => by simp at h, nofun⟩

/-- **One step of a row.** -/
theorem row_step {C K : Nat} (Ru : Rules k d T0 runs G n M0 Inp Gx D) {ρ : Nat} (hρ : ρ < rows k) {e : Nat → Nat → Env Reg Loc} (he : ∀ r < 8, ∀ q < 1024, e r q = env k d (th Ru.world.set (blk Ru.world.set hρ r) q)) {away : Loc → Prop} {D' home : Nat → Loc → Prop}
    (hD : ∀ r < 8, D' r = D (blk Ru.world.set hρ r)) (haway : ∀ l, (∃ i o, l = .heap i o) ∨ (∃ v o, l = .byte v none o) → ∀ i, i ≠ ρ → Gx i l → away l) {End : Mem → Prop} {N B : Nat} {After : Mem → (Nat → Nat → Tree) → Prop} {first : Bool} (hf : first = true ↔ σ = 0)
    {M : Mem} {Ts : Nat → Nat → Tree} {X O : Nat → Loc → Prop} {Gs : Nat → Nat → Nat → Option (List Nat)} {L : Nat → Nat → List Nat} {rem : Bool} {Fn : Nat → Mem → (Nat → Tree) → Prop} (St : Step e M0 Inp away D' home End N B After first M Ts X O Gs L rem Fn)
    {b : Nat → Nat} {I : Thread k → Nat} {m0 : Nat → Nat → Nat} (h0 : σ = 0 → ∀ r < 8, b r = 0) (H : RowAt Ru.world.set runs G n Inp Gx D hρ σ b I m0 Ts M C) (hK : C + (N + 1) * (cost B + (Qb + 1)) + 2 * (Qb + 1) ≤ K) :
    ∃ Z, Stepped k d runs G n Inp Gx D home ρ σ O Z rem K ∧ (Over runs n ρ σ ∧ (Stall runs n → ∃ M', End M' ∧ MemOK G (RowPast runs G ρ (σ + 1)) (RowLater runs G ρ (σ + 1)) 0 M') ∨ ∃ b' I' m' M' Ts', After M' Ts' ∧ RowAt Ru.world.set runs G n Inp Gx D hρ (σ + 1) b' I' m' Ts' M' (C + (N + 1) * (cost B + (Qb + 1)) + 2 * (Qb + 1))) := by
  have W := Ru.world
  let c := fun r => blk W.set hρ r
  let Z : Nat → Loc → Prop := fun r l => rem = true ∨ home r l
  -- where each block stands
  have hcr : ∀ r < 8, ∀ t : Thread k, t.1.val = c r → rw_ k t.1 = ρ ∧ rk k t.1 = r := fun r hr t hc => ⟨by rw [hc]; exact blk_row W.set hρ r, by rw [hc]; exact blk_rk W.set hρ hr⟩
  obtain ⟨X0, hstay0, hnar⟩ := St.stay
  have hbeg : ∀ r < 8, ∀ q < 1024, Ready k d runs n (b r) σ I (m0 r) (Ts r q) C (th W.set (c r) q) → Begin k d runs n M0 Inp (X0 r) (Gs r) (c r) (b r) σ I (L r) (m0 r) (fun t => Ts r t.2) (th W.set (c r) q) := fun r hr q hq h => by
    refine ⟨⟨?_, ?_⟩, h.bars, h.le, h.first⟩
    · simp only [th_val W.set hq]; have := h.cur.toCur; rwa [th_val W.set hq] at this
    · simp only [th_val W.set hq]; have := hstay0 r hr q hq; rwa [he r hr q hq] at this
  have hBg : ∀ r < 8, ∀ t : Thread k, t.1.val = c r → Begin k d runs n M0 Inp (X0 r) (Gs r) (c r) (b r) σ I (L r) (m0 r) (fun t => Ts r t.2) t ∨ Gone runs n (b r) σ I (m0 r) t := fun r hr t hc => by
    obtain ⟨q, hq, rfl⟩ : ∃ q < 1024, t = th W.set (c r) q := ⟨_, W.set.tid t, th_of W.set hc⟩
    exact (H.bg r hr q hq).imp (hbeg r hr q hq) And.left
  have hold : ∀ r < 8, ∀ (t : Thread k) (i : Nat), t.1.val = c r → i < n t → rnd (runs t) i < b r → cr (runs t) i < σ := fun r hr t i hc hi h => by
    obtain ⟨h1, h2⟩ := hcr r hr t hc
    exact H.old t i h1 hi (by rw [h2]; exact h)
  have hX0 : ∀ r < 8, ∀ {w l t i}, IsB l → WriteAt d runs G n w l t i → t.1.val = c r → cr (runs t) i = σ → X0 r l := fun r hr w l t i hB hw hc hi => step_in Ru (hBg r hr) (hold r hr) hB hw hc hi
  have hstage : ∀ r < 8, Stage k d runs G n M0 Inp Gx D (X0 r) (Gs r) (c r) (b r) σ I (L r) (m0 r) (fun t => Ts r t.2) M C := fun r hr => by
    refine ⟨hBg r hr, fun t hc => ?_, fun l => ?_, fun t i hi ho => ?_⟩
    · obtain ⟨q, hq, rfl⟩ : ∃ q < 1024, t = th W.set (c r) q := ⟨_, W.set.tid t, th_of W.set hc⟩
      rcases H.bg r hr q hq with h | h
      · exact .inl ⟨hbeg r hr q hq h, by simpa only [th_val W.set hq] using h.cur⟩
      · exact .inr h
    · refine cell_le (H.mem l) ((H.flat l).imp_right fun h => ⟨h, .inl rfl⟩) (fun hB w hw hl => ⟨fun h => ?_, fun h => ?_⟩) fun f hf => ?_
      · by_cases hi : G.IsInit w
        · exact .inl hi
        obtain ⟨t, i, hwa⟩ := W.write_at hw hl hB hi
        rcases h with h | ⟨t', i', hO, h⟩
        · exact .inl h
        obtain ⟨rfl, rfl⟩ := hO.unique hwa.of.1
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨_, _, hO, (hcr r hr _ h1).1, hold r hr _ _ h1 hwa.of.2 h2⟩
        · exact .inr ⟨_, _, hO, h1.trans (blk_row W.set hρ r), h2⟩
      · rcases h with h | ⟨t, i, hO, h1, h2⟩
        · exact .inl h
        · exact .inr ⟨t, i, hO, .inr ⟨h1.trans (blk_row W.set hρ r).symm, h2⟩⟩
      · obtain ⟨t, i, k', fp, o, hev, ⟨h1, -, h2⟩ | ⟨h1, h2⟩⟩ := hf
        · exact ⟨t, i, k', fp, o, hev, (hcr r hr _ h1).1, h2⟩
        · exact ⟨t, i, k', fp, o, hev, h1.trans (blk_row W.set hρ r), h2.le⟩
    · rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact H.hist t i (hcr r hr _ h1).1 hi (hold r hr _ _ h1 hi h2)
      · exact H.hist t i (h1.trans (blk_row W.set hρ r)) hi h2
  -- what the others may load of, by the wide claim or the narrow
  have hopen {X' : Nat → Loc → Prop} (hX' : ∀ r < 8, ∀ {w l t i}, IsB l → WriteAt d runs G n w l t i → t.1.val = c r → cr (runs t) i = σ → X' r l) : ∀ r < 8, ∀ l, IsB l → (¬away l ∧ (∀ r' < 8, r' ≠ r → ¬X' r' l) ∧ (rem = true ∨ home r l)) → Open k d runs G n Gx D (c r) 0 σ l ∧ Z r l := fun r hr l hB hl => by
    refine ⟨⟨hB, fun hg i hi hx => ?_, fun u i w h1 h2 h3 h4 => ?_⟩, hl.2.2⟩
    · rw [show rw_ k (c r) = ρ from blk_row W.set hρ r] at hi; exact hl.1 (haway l hg i hi hx)
    · have h5 := h1.trans (blk_row W.set hρ r)
      have h6 := blk_of W.set hρ h5
      refine hl.2.1 (rk k u.1) (W.set.rk_lt u) (fun h => h2 ?_) (hX' _ (W.set.rk_lt u) hB h4 (congrArg Fin.val h6) h3)
      rw [← h]; exact congrArg Fin.val h6
  have hX : ∀ r < 8, ∀ {w l t i}, IsB l → WriteAt d runs G n w l t i → t.1.val = c r → cr (runs t) i = σ → X r l := fun r hr w l t i hB hw hc hi => by
    rcases hnar with h | h
    · exact h r hr l (hX0 r hr hB hw hc hi)
    obtain ⟨h1, h2⟩ := h r hr
    rw [hD r hr] at h2
    refine cut_in Ru hf (hopen hX0 r hr) (he r hr) h1 hB hw hc hi N 0 (b r) (fun h => (h0 (hf.1 h) r hr).symm) h2 (fun q hq => by simp only [th_val W.set hq]) (hstage r hr) ?_
    by_contra hn
    have := hold r hr t i hc hw.of.2 (by omega); omega
  -- each block's phases
  have hblock : ∀ r < 8, (∀ b' ≥ b r, Sound k d runs G n Inp Gx D (O r) (Z r) K (c r) b' σ) ∧ (Halted k d T0 runs G n M0 Inp Gx D (X0 r) (Gs r) (c r) σ (Fn r) (C + (N + 1) * (cost B + (Qb + 1))) ∨ Stays k runs n (c r) σ) := fun r hr => by
    have hrun := St.run r hr
    rw [hD r hr] at hrun
    exact block_sound Ru hf (hopen hX r hr) (he r hr) N 0 (b r) (fun h => (h0 (hf.1 h) r hr).symm) hrun (fun q hq => by simp only [th_val W.set hq]) (hstage r hr) (by omega)
  have hsound : ∀ t : Thread k, rw_ k t.1 = ρ → ∀ b', Sound k d runs G n Inp Gx D (O (rk k t.1)) (Z (rk k t.1)) K t.1 b' σ := fun t ht b' => by
    have hr := W.set.rk_lt t
    have hc := congrArg Fin.val (blk_of W.set hρ ht)
    rcases Nat.lt_or_ge b' (b (rk k t.1)) with h | h
    · refine .none fun t' i ⟨h1, h2, h3, h4⟩ => ?_
      have := hold _ hr t' i (h1.trans hc) h2 (by rw [h3]; exact h); omega
    · have := (hblock _ hr).1 b' h
      rwa [← hc] at this
  have hmine : rem = true ∨ ∀ r < 8, ∀ l, O r l ∨ Z r l → home r l := by
    by_cases h : rem = true
    · exact .inl h
    · refine .inr fun r hr l hl => ?_
      rcases hl with hl | hl | hl
      · exact (St.own.resolve_left h) r hr l hl
      · exact (h hl).elim
      · exact hl
  by_cases hstay : ∃ r < 8, Stays k runs n (c r) σ
  · -- a block that stays keeps the row
    obtain ⟨r, hr, h1, h2⟩ := hstay
    rw [show rw_ k (c r) = ρ from blk_row W.set hρ r] at h2
    exact ⟨Z, ⟨hsound, St.apart, hmine, fun _ h => (h1 h).elim⟩, .inl ⟨fun t ht => ⟨fun i hi => h2 t i ht hi, fun h => (h1 h).elim⟩, fun h => (h1 h).elim⟩⟩
  have hhalt : ∀ r < 8, Halted k d T0 runs G n M0 Inp Gx D (X0 r) (Gs r) (c r) σ (Fn r) (C + (N + 1) * (cost B + (Qb + 1))) := fun r hr => (hblock r hr).2.resolve_right fun h => hstay ⟨r, hr, h⟩
  have hout := fun r hr => (hhalt r hr).out W
  have : Nonempty Mem := ⟨M⟩
  have : Nonempty (Nat → Tree) := ⟨fun _ => .done⟩
  choose! Ms Tr b1 m1 hFn hH hM hlane hround using hout
  have hrow : ∀ t : Thread k, rw_ k t.1 = ρ → ∃ r < 8, ∃ q < 1024, t = th W.set (c r) q ∧ rk k t.1 = r := fun t ht =>
    ⟨_, W.set.rk_lt t, _, W.set.tid t, th_of W.set (congrArg Fin.val (blk_of W.set hρ ht)), rfl⟩
  have hlow : ∀ (t : Thread k) (i : Nat), rw_ k t.1 = ρ → i < n t → rnd (runs t) i < b1 (rk k t.1) → cr (runs t) i < σ + 1 := fun t i ht hi h => by
    obtain ⟨r, hr, q, hq, rfl, h1⟩ := hrow t ht
    rw [h1] at h
    exact Nat.lt_succ_of_le ((hlane r hr q hq).2.1 i hi h)
  -- the bytes
  have hbytes (M' : Mem) (hM' : Joined O Ms M M') : MemOK G (RowPast runs G ρ (σ + 1)) (RowLater runs G ρ (σ + 1)) 0 M' := fun l => by
    rcases hM' l with ⟨r, hr, hO, hle⟩ | ⟨hO, hle⟩
    · refine cell_le (hM r hr l) hle (fun hB w hw hl => ⟨fun h => ?_, fun h => ?_⟩) fun f hf => ?_
      · rcases h with h | ⟨t, i, hOf, ht, h⟩
        · exact .inl (.inl h)
        by_cases hi : G.IsInit w
        · exact .inl (.inl hi)
        obtain ⟨t', i', hwa⟩ := W.write_at hw hl hB hi
        obtain ⟨rfl, rfl⟩ := hOf.unique hwa.of.1
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h1 | h1
        · exact .inl (.inr ⟨_, _, hOf, .inr ⟨ht.trans (blk_row W.set hρ r).symm, h1⟩⟩)
        have h2 := (hsound t ht (rnd (runs t) i)).own t i w l ⟨rfl, hwa.of.2, rfl, h1⟩ hOf hl hB hw
        obtain ⟨r', hr', q, hq, rfl, h3⟩ := hrow t ht
        rw [h3] at h2
        obtain rfl : r' = r := by by_contra hne; exact St.apart r hr r' hr' hne l hO h2
        have h4 := (hlane r' hr q hq).1 i hwa.of.2.le h1
        rcases Nat.lt_or_eq_of_le h4 with h4 | h4
        · exact .inl (.inr ⟨_, _, hOf, .inl ⟨rfl, h4⟩⟩)
        · exact .inr ⟨_, _, rfl, hOf, hwa.of.2, h4, h1⟩
      · have at_ {t : Thread k} {i : Nat} (hOf : Of G w t i) : i < n t := by
          have hi : ¬G.IsInit w := by rintro ⟨_, _, hi⟩; rcases hOf with ⟨_, _, h⟩ | ⟨_, _, _, _, h, -⟩ <;> rw [hi] at h <;> cases h
          obtain ⟨t', i', hwa⟩ := W.write_at hw hl hB hi
          obtain ⟨rfl, rfl⟩ := hOf.unique hwa.of.1
          exact hwa.of.2
        rcases h with (h | ⟨t, i, hOf, h⟩) | ⟨t, i, h1, hOf, hi, h2, h3⟩
        · exact .inl h
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain ⟨h3, h4⟩ := hcr r hr t h1
            exact .inr ⟨t, i, hOf, h3, hlow t i h3 (at_ hOf) (by rw [h4]; exact h2)⟩
          · exact .inr ⟨t, i, hOf, h1.trans (blk_row W.set hρ r), Nat.lt_succ_of_lt h2⟩
        · exact .inr ⟨t, i, hOf, (hcr r hr t h1).1, by omega⟩
      · obtain ⟨t, i, k', fp, o, hev, h1, h2⟩ := hf
        exact ⟨t, i, k', fp, o, hev, .inr ⟨h1.trans (blk_row W.set hρ r).symm, h2⟩⟩
    · refine cell_le (H.mem l) hle (fun hB w hw hl => ⟨fun h => ?_, fun h => h.imp_right fun ⟨t, i, h1, h2, h3⟩ => ⟨t, i, h1, h2, by omega⟩⟩) fun f ⟨t, i, k', fp, o, hev, h1, h2⟩ => ⟨t, i, k', fp, o, hev, h1, by omega⟩
      rcases h with h | ⟨t, i, hOf, ht, h⟩
      · exact .inl h
      by_cases hi : G.IsInit w
      · exact .inl hi
      obtain ⟨t', i', hwa⟩ := W.write_at hw hl hB hi
      obtain ⟨rfl, rfl⟩ := hOf.unique hwa.of.1
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h1 | h1
      · exact .inr ⟨_, _, hOf, ht, h1⟩
      · exact (hO _ (W.set.rk_lt t) ((hsound t ht (rnd (runs t) i)).own t i w l ⟨rfl, hwa.of.2, rfl, h1⟩ hOf hl hB hw)).elim
  rcases St.next Ms Tr hFn with ⟨hrem, hdone, M', hM', hE⟩ | ⟨hrem, harr, M', hM', hAfter⟩
  · refine ⟨Z, ⟨hsound, St.apart, hmine, fun h => (by rw [hrem] at h; cases h)⟩, .inl ⟨fun t ht => ?_, fun _ => ⟨M', hE, hbytes M' hM'⟩⟩⟩
    obtain ⟨r, hr, q, hq, rfl, -⟩ := hrow t ht
    exact (hlane r hr q hq).2.2.1 (hdone r hr q hq)
  -- in a run that goes on, all pass
  have hpass (hst : Stall runs n) {t : Thread k} (ht : rw_ k t.1 = ρ) : σ < cr (runs t) (n t) := by
    refine W.row_on hst hρ (m := fun t => m1 (rk k t.1) (t.2.val / 32) + 1) (fun t u h1 h2 => by simp only [h1, h2]) (fun t ht => ?_) ht
    obtain ⟨r, hr, q, hq, rfl, h⟩ := hrow t ht
    obtain ⟨s, hs⟩ := harr r hr
    have := hround r hr hst s hs q hq
    simp only [h, th_val W.set hq]; exact this
  refine ⟨Z, ⟨hsound, St.apart, hmine, fun h hst => ⟨?_, fun t ht => hpass hst ht⟩⟩, .inr ?_⟩
  · have h1 := hrem h
    exact Nat.pos_of_ne_zero fun h => by rw [hf.2 h] at h1; cases h1
  have hnext : ∀ t : Thread k, ∃ i', rw_ k t.1 = ρ → Ready k d runs n (b1 (rk k t.1)) (σ + 1) (fun _ => i') (fun w => m1 (rk k t.1) w + 2) (((Tr (rk k t.1) t.2).next []).next []) (C + (N + 1) * (cost B + (Qb + 1)) + 2 * (Qb + 1)) t ∨ Gone runs n (b1 (rk k t.1)) (σ + 1) (fun _ => i') (fun w => m1 (rk k t.1) w + 2) t ∧ Few runs n t (C + (N + 1) * (cost B + (Qb + 1)) + 2 * (Qb + 1)) := fun t => by
    by_cases ht : rw_ k t.1 = ρ
    swap
    · exact ⟨0, fun h => (ht h).elim⟩
    obtain ⟨r, hr, q, hq, rfl, h⟩ := hrow t ht
    obtain ⟨i', h1⟩ := (hlane r hr q hq).2.2.2
    refine ⟨i', fun _ => ?_⟩
    rw [h, th_val W.set hq]
    exact h1 fun hst => hpass hst ht
  choose I' hI' using hnext
  refine ⟨b1, I', fun r w => m1 r w + 2, M', fun r q => ((Tr r q).next []).next [], hAfter _ fun _ _ _ _ => rfl, fun r hr q hq => ?_, hlow, fun l => ?_, fun l => ?_, fun t i ht hi h => ?_⟩
  · have ht : rw_ k (th W.set (c r) q).1 = ρ := blk_row W.set hρ r
    have hrk : rk k (th W.set (c r) q).1 = r := blk_rk W.set hρ hr
    have := hI' (th W.set (c r) q) ht
    rw [hrk, th_val W.set hq] at this
    exact this.imp (fun h => ⟨h.cur, h.bars, h.le, h.first⟩) fun ⟨h, h'⟩ => ⟨⟨h.le, h.safe, h.none, h.met, h.bar, h.arr⟩, h'⟩
  · exact hbytes M' hM' l
  · have flat {a b : Cell} (h : a.le b) : a = .obj ∨ a.plain := by
      rcases h with h | ⟨h1, h2 | h2⟩
      · exact .inl h
      · exact .inr (h2 ▸ h1)
      · exact .inr (h2 ▸ trivial)
    rcases hM' l with ⟨r, -, -, h⟩ | ⟨-, h⟩ <;> exact flat h
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h1 | h1
    · exact H.hist t i ht hi h1
    · rw [h1]; exact ⟨_, _, _, hsound t ht _⟩
end Lachesis.TopK
#print axioms Lachesis.TopK.row_step
