import Kernels.TopK.Facts
import Kernels.TopK.Fine

/-! # A block's phases between two barriers of its cluster, one after another -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

theorem _root_.Lachesis.TopK.Free.mono {e : Env Reg Loc} {R R' A : Loc → Prop} {x : Fp} {B : Nat} (h : ∀ l, R l → R' l) : ∀ {T : Tree} {r : Nat}, Free e M0 Inp R A x B r T → Free e M0 Inp R' A x B r T := by
  intro T
  have into {a : Act} (h1 : a.into e (if a.isAtom then fun l => A l ∧ l ∉ x else R)) : a.into e (if a.isAtom then fun l => A l ∧ l ∉ x else R') := by
    cases a <;> simp only [Act.isAtom, Act.into, ite_true, ite_false, Bool.false_eq_true] at h1 ⊢
    all_goals first | exact h1 | exact fun fp hf l hl => h l (h1 fp hf l hl) | exact fun fps hf fp hfp l hl => h l (h1 fps hf fp hfp l hl) | exact ⟨fun fp hf l hl => h l (h1.1 fp hf l hl), fun fp hf l hl => h l (h1.2 fp hf l hl)⟩
  induction T with
  | done | more => intro _ _; trivial
  | tau T ih => intro r h1; exact ih h1
  | act a K ih =>
    intro r h1
    rcases h1 with h1 | ⟨h1, h2⟩ | ⟨p, h1, h2, h3, h4⟩
    · exact .inl h1
    · exact .inr (.inl ⟨into h1, fun as h => ih as (h2 as h)⟩)
    · exact .inr (.inr ⟨p, h1, h2, h3, fun y hy => ih _ (h4 y hy)⟩)

theorem Sound.none {O Z : Loc → Prop} {K c : Nat} (h : ∀ t i, ¬InPh runs n c b σ t i) : Sound k d runs G n Inp Gx D O Z K c b σ :=
  ⟨fun _ _ _ _ _ _ _ _ hp => (h _ _ hp).elim, fun _ _ _ _ hp => (h _ _ hp).elim, fun _ _ _ _ hp => (h _ _ hp).elim, fun _ _ _ hp => (h _ _ hp).elim, fun _ _ _ _ hp => (h _ _ hp).elim, fun _ _ _ _ _ hp => (h _ _ hp).elim, fun _ _ _ _ _ _ hp => (h _ _ hp).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hp => (h _ _ hp).elim, fun _ _ hp => (h _ _ hp).elim, fun _ _ _ _ hp => (h _ _ hp).elim⟩

/-- **Where a block stands before a phase**: its threads, what is known of the bytes, and what was done before. -/
structure Stage (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (M0 : Mem) (Inp : Loc → Prop) (Gx D : Nat → Loc → Prop) (X : Loc → Prop) (S : Nat → Nat → Option (List Nat)) (c b σ : Nat) (I : Thread k → Nat) (L0 : Nat → List Nat) (m0 : Nat → Nat)
    (Ts : Thread k → Tree) (M : Mem) (C : Nat) : Prop where
  bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t
  few : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∧ Cur' k d runs n t (I t) (Ts t) (m0 (t.2.val / 32)) (2 * σ) C ∨ Gone runs n b σ I m0 t ∧ Few runs n t C
  mem : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M
  hist : ∀ (t : Thread k) (i : Nat), i < n t → Old k runs c b σ t i → ∃ O Z K, Sound k d runs G n Inp Gx D O Z K t.1 (rnd (runs t) i) (cr (runs t) i)

/-- The cluster's barriers a thread has passed before a phase of step `σ`. -/
theorem World.cap (W : World k d T0 runs G n) {c : Nat} {t : Thread k} (h : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t) {i : Nat} (hi : i ≤ n t) (h1 : rnd (runs t) i < b) : cr (runs t) i ≤ σ := by
  rcases h with h | h
  · have h2 : i ≤ I t := by
      by_contra hn
      have := h.bars; have := rnd_mono (runs t) (show I t ≤ i by omega); omega
    have h3 := cr_mono (rs := runs t) h2
    have h4 := h.stand.cur.cc
    have := W.cr_eq (t := t) (i := I t); omega
  · by_contra hn
    have h5 := W.cr_eq (t := t) (i := i)
    have h6 : 2 * σ < cc (runs t) i := by omega
    obtain ⟨j, hj, r', hr, hp, hc⟩ := count_find (p := fun r => isArr r || isAwait r) h6
    have hc' : cc (runs t) j = 2 * σ := hc
    have : isArr r' = true := by
      by_contra hna
      have haw : isAwait r' = true := by simpa [hna] using hp
      rcases W.desc hr with hq | hd | hf | hb'
      · rw [hq.shape.2.2.1] at haw; cases haw
      · obtain ⟨s, rfl⟩ := (hd.shape (words W.set t)).2.2.1.1 haw
        cases hd with | await hc => omega
      · subst hf; cases haw
      · rw [hb'.shape.2.2.1] at haw; cases haw
    have := h.arr j r' (by omega) hr this; omega

theorem Stage.tidy (W : World k d T0 runs G n) {c C : Nat} (H : Stage k d runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M C) : Tidy k runs G n Inp D c b σ := by
  refine ⟨fun t i f l hO hi ho hl hB => ?_, fun hσ hb t i f l hO hi ho hl hB hD => ?_⟩
  · obtain ⟨O, Z, K, hs⟩ := H.hist t i hi ho
    exact (hs.even t i f l ⟨rfl, hi, rfl, rfl⟩ hO hl hB).imp_right (·.imp_right And.right)
  · obtain ⟨O, Z, K, hs⟩ := H.hist t i hi ho
    rcases ho with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have := W.cap (H.bg t h1) hi.le h2
      exact hs.early (by omega) (by omega) t i f l ⟨rfl, hi, rfl, rfl⟩ hO hl hB (by rw [h1]; exact hD)
    · omega

theorem MemOK.congr {P P' L L' : E → Prop} {c : Nat} (hP : ∀ w l, G.Writes w → G.In w l → IsB l → P' w → P w) (hP' : ∀ w, P w → P' w) (hL : ∀ e, L' e → L e) (hf : ∀ {w t i fp cnt}, G.ev w = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩) → ∀ l ∈ fp, IsB l) (h : MemOK G P L c M) : MemOK G P' L' c M := by
  intro l
  have hc := h l
  have clean (hB : IsB l) (h : Clean G P L l) : Clean G P' L' l := fun w h1 h2 h3 => (h w (hP w l h2 h3 hB h1) h2 h3).imp_right (·.imp_right fun h e he => h e (hL e he))
  have beg {fp cnt w} (h : Begun G P L fp cnt w) : Begun G P' L' fp cnt w := ⟨hP' _ h.past, h.ev, fun e he => h.later e (hL e he)⟩
  have hB {fp cnt w} (h : Begun G P L fp cnt w) : ∀ l ∈ fp, IsB l := by obtain ⟨_, _, h⟩ := h.ev; exact hf h
  cases hM : M l with
  | obj => trivial
  | any => rw [hM] at hc; exact ⟨hc.1, clean hc.1 hc.2⟩
  | num z =>
    rw [hM] at hc
    obtain ⟨h1, h2, w, h3, h4, h5, h6, h7⟩ := hc
    exact ⟨clean h2 h1, h2, w, hP' w h3, h4, h5, h6, fun w' g1 g2 g3 => h7 w' (hP w' l g2 g3 h2 g1) g2 g3⟩
  | mb fp m =>
    rw [hM] at hc
    obtain ⟨cnt, w0, h1, h2, h3, h4⟩ := hc
    exact ⟨cnt, w0, h1, h2, beg h3, fun l' hl' w' g1 g2 g3 => h4 l' hl' w' (hP w' l' g2 g3 (hB h3 l' hl') g1) g2 g3⟩
  | armed fp =>
    rw [hM] at hc
    obtain ⟨cnt, w0, a, h1, hA⟩ := hc
    have hb := hB hA.toBegun
    obtain ⟨t, i, v, tx, g1, g2, g3, g4, g5, g6⟩ := hA.arr
    refine ⟨cnt, w0, a, h1, beg hA.toBegun, hA.one, fun w' l hrf => hP' _ (hA.src w' l hrf), t, i, v, tx, g1, hP' _ g2, fun e he => g3 e (hL e he), g4, g5, ?_⟩
    rcases g6 with ⟨g6, g7⟩ | ⟨s, j, v', ij, f1, f2, f3, f4, f5, f6, f7, f8⟩
    · exact .inl ⟨g6, fun l' hl' w' k1 k2 k3 => g7 l' hl' w' (hP w' l' k2 k3 (hb l' hl') k1) k2 k3⟩
    · exact .inr ⟨s, j, v', ij, f1, f2, hP' _ f3, f4, f5, f6, f7, fun l' hl' w' k1 k2 k3 => f8 l' hl' w' (hP w' l' k2 k3 (hb l' hl') k1) k2 k3⟩
  | pend mb z =>
    rw [hM] at hc
    obtain ⟨hB, w, s, j, t, i, v, tx, rd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
    exact ⟨hB, w, s, j, t, i, v, tx, rd, hP' _ h1, hP' _ h2, h3, h4, h5, h6, h7, h8, fun w' g1 g2 g3 => (h9 w' (hP w' l g2 g3 hB g1) g2 g3).imp_right fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.imp_right fun h e he => h e (hL e he)⟩⟩

/-- **A block whose threads have all come to the cluster's barrier, or to their end**, with the memory `M'` and at the trees `Tr`. -/
def Halted (k : KLaunch) (d : KDecoded) (T0 : Thread k → Tree) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (M0 : Mem) (Inp : Loc → Prop) (Gx D : Nat → Loc → Prop) (X : Loc → Prop) (S : Nat → Nat → Option (List Nat)) (c : Fin k.nctas) (σ : Nat) (Fin : Mem → (Nat → Tree) → Prop) (C : Nat) : Prop :=
  ∃ (b : Nat) (I : Thread k → Nat) (L0 : Nat → List Nat) (m0 : Nat → Nat) (Ts : Thread k → Tree) (M : Mem) (R : Thread k → Loc → Prop) (A : Loc → Prop) (x : Fp) (v r : Nat) (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (Tr : Nat → Tree) (m' : Nat → Nat) (es : Nat → List Eff) (M' : Mem),
    (∀ q < 1024, ∃ j, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c q) (Tr q) (m' (q / 32)) j (es q) C) ∧ Halt Tr ∧ Fin M' Tr ∧ MemOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c M'

/-- Nobody in block `c`'s row passes the cluster's barrier `σ`. -/
def Stays (k : KLaunch) (runs : Thread k → List Rec) (n : Thread k → Nat) (c σ : Nat) : Prop := ¬Stall runs n ∧ ∀ (t : Thread k) (i : Nat), rw_ k t.1 = rw_ k c → i ≤ n t → cr (runs t) i ≤ σ

/-- In a lane at rest no more barriers are passed. -/
theorem Hyp.halted {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {T : Tree} {m j C : Nat} {es : List Eff} (hSt : Stood k d runs G n M Gx D c b σ I R A x H.Vs t T m j es C)
    (hT : T = .done ∨ ∃ s K K', T = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') :
    (∀ i, j ≤ i → i ≤ n t → rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ mc (runs t) i ≤ m + 1 ∧ ∀ r, (runs t)[i]? = some r → r.isBar = false ∧ (isMeet r = true → mc (runs t) i < m + 2)) ∧ Few runs n t (C + (Qb + 1)) ∨
      ∃ j2 K', j ≤ j2 ∧ j2 < n t ∧ (∃ s K, T = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') ∧ (∀ i, j ≤ i → i ≤ j2 → rnd (runs t) i = b ∧ cr (runs t) i = σ) ∧ rnd (runs t) (j2 + 1) = b ∧ Cur' k d runs n t (j2 + 1) (K' []) (m + 2) (2 * σ + 2) (C + 2 * (Qb + 1)) := by
  have W := H.ru.world
  have hr0 : rnd (runs t) j = b := (hSt.log.counts W).1.trans hb.bars
  have hcc := hSt.cur.cc; have hmc := hSt.cur.mc
  have hcr := fun i => W.cr_eq (t := t) (i := i)
  -- it goes on no more
  have spent (h : Spent runs t j) : ∀ i, j ≤ i → i ≤ n t → rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ mc (runs t) i ≤ m + 1 ∧ ∀ r, (runs t)[i]? = some r → r.isBar = false ∧ (isMeet r = true → mc (runs t) i < m + 2) := fun i h1 _ => by
    obtain ⟨g1, g2, g3⟩ := quiet_same (rs := runs t) (j := j) (j1 := i) (fun i' h1 _ r' h3 => h i' r' h1 h3) i h1 le_rfl
    have := hcr i
    exact ⟨g1.trans hr0, by omega, by omega, fun r hr => ⟨(h i r h1 hr).shape.2.2.2, fun h => by omega⟩⟩
  rcases hT with rfl | ⟨s, K, K', rfl, hK⟩
  · refine .inl ⟨spent (hSt.cur.toCur.spent (.inl rfl)), fun i _ hi => ?_⟩
    obtain ⟨-, -, q, T', m1, c1, hp, hq', -⟩ := hSt.cur
    have := hp.done_len (.inl rfl)
    simp at this; omega
  obtain ⟨L, hv⟩ := hSt.vis
  have hst := Begin.start H.bg hc
  rcases hSt.cur.step W.set with ⟨h, -, hlen⟩ | ⟨j1, r1, h1, h2, h3, h4, h5, hw⟩
  · exact .inl ⟨spent h, fun i _ hi => by omega⟩
  have hjC := hw.le
  have low : ∀ i, j ≤ i → i ≤ j1 → rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ mc (runs t) i = m := fun i g1 g2 => by
    obtain ⟨g1, g2, g3⟩ := quiet_same h3 i g1 g2
    have := hcr i
    exact ⟨g1.trans hr0, by omega, by omega⟩
  by_cases hj1 : n t ≤ j1
  · refine .inl ⟨fun i g1 g2 => ?_, fun i h _ => by omega⟩
    obtain ⟨f1, f2, f3⟩ := low i g1 (by omega)
    refine ⟨f1, f2, by omega, fun r hr => ⟨?_, fun _ => by omega⟩⟩
    rcases Nat.lt_or_ge i j1 with h | h
    · exact (h3 i g1 h r hr).shape.2.2.2
    · obtain rfl : i = j1 := by omega
      obtain rfl := Option.some.inj (h2.symm.trans hr)
      cases hw with
      | did hd => 
        by_contra hb
        obtain ⟨_, h⟩ := (hd.shape (words W.set t)).2.2.2.1 (by simpa using hb); cases h
      | out _ hr => subst hr; rfl
      | bad hb => exact hb.shape.2.2.2
  have h1n : j1 < n t := by omega
  cases hw with
  | out ho _ => exact (not_out (hv.stand H.ru.told hb.stand).1.stay (by omega) ho).elim
  | bad hbd => exact (W.arr_good H.ru.told hst hb.stand (by omega) hv h2 h1n.le hbd).elim
  | @did ans hd hcu _ =>
    obtain rfl := List.length_eq_zero_iff.1 hd.answers
    rw [hK] at hcu
    have hsh := hd.shape (words W.set t)
    have hr1 : rnd (runs t) (j1 + 1) = b := by
      rw [rnd_succ h2, show r1.isBar = false by by_contra hb; obtain ⟨_, h⟩ := hsh.2.2.2.1 (by simpa using hb); cases h]; simpa using (low j1 h1 le_rfl).1
    have hcu1 := hcu.cc; have hcu2 := hcu.mc
    simp only [Act.clus, Act.meets] at hcu1 hcu2
    -- up to the arrival
    have pre : ∀ i, j ≤ i → i ≤ j1 → rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ mc (runs t) i ≤ m + 1 ∧ ∀ r, (runs t)[i]? = some r → r.isBar = false ∧ (isMeet r = true → mc (runs t) i < m + 2) := fun i g1 g2 => by
      obtain ⟨f1, f2, f3⟩ := low i g1 g2
      refine ⟨f1, f2, by omega, fun r hr => ⟨?_, fun _ => by omega⟩⟩
      rcases Nat.lt_or_ge i j1 with h | h
      · exact (h3 i g1 h r hr).shape.2.2.2
      · obtain rfl : i = j1 := by omega
        obtain rfl := Option.some.inj (h2.symm.trans hr)
        by_contra hb
        obtain ⟨_, h⟩ := hsh.2.2.2.1 (by simpa using hb); cases h
    rcases hcu.step W.set with ⟨h, -, hlen⟩ | ⟨j2, r2, g1, g2, g3, g4, g5, hw⟩
    · refine .inl ⟨fun i f1 f2 => ?_, fun i _ _ => by omega⟩
      rcases Nat.lt_or_ge j1 i with f3 | f3
      swap
      · exact pre i f1 f3
      obtain ⟨e1, e2, e3⟩ := quiet_same (rs := runs t) (j := j1 + 1) (j1 := i) (fun i' h1 _ r' h3 => h i' r' h1 h3) i f3 le_rfl
      have := hcr i
      exact ⟨e1.trans hr1, by omega, by omega, fun r hr => ⟨(h i r f3 hr).shape.2.2.2, fun h => by omega⟩⟩
    have hjC2 := hw.le
    have mid : ∀ i, j1 + 1 ≤ i → i ≤ j2 → rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ mc (runs t) i = m + 1 := fun i e1 e2 => by
      obtain ⟨e1, e2, e3⟩ := quiet_same g3 i e1 e2
      have := hcr i
      exact ⟨e1.trans hr1, by omega, by omega⟩
    have nb : r2.isBar = false := by
      cases hw with
      | did hd => 
        by_contra hb
        obtain ⟨_, h⟩ := (hd.shape (words W.set t)).2.2.2.1 (by simpa using hb); cases h
      | out _ hr => subst hr; rfl
      | bad hb => exact hb.shape.2.2.2
    by_cases hj2 : n t ≤ j2
    · refine .inl ⟨fun i f1 f2 => ?_, fun i _ _ => by omega⟩
      rcases Nat.lt_or_ge j1 i with f3 | f3
      swap
      · exact pre i f1 f3
      obtain ⟨e1, e2, e3⟩ := mid i f3 (by omega)
      refine ⟨e1, e2, by omega, fun r hr => ⟨?_, fun _ => by omega⟩⟩
      rcases Nat.lt_or_ge i j2 with h | h
      · exact (g3 i f3 h r hr).shape.2.2.2
      · obtain rfl : i = j2 := by omega
        obtain rfl := Option.some.inj (g2.symm.trans hr); exact nb
    refine .inr ⟨j2, K', by omega, by omega, ⟨s, K, rfl, hK⟩, fun i f1 f2 => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge j1 i with f3 | f3
      · exact ⟨(mid i f3 f2).1, (mid i f3 f2).2.1⟩
      · exact ⟨(pre i f1 f3).1, (pre i f1 f3).2.1⟩
    · rw [rnd_succ g2, nb]; simpa using (mid j2 g1 le_rfl).1
    · cases hw with
      | out ho => exact (not_out_await (by omega) ho).elim
      | bad hbd => exact (W.await_good H.ru.told hst hb.stand (by omega) hv h2 h1n hd g2 (by omega) hbd).elim
      | @did ans hd hcu _ =>
        obtain rfl := List.length_eq_zero_iff.1 hd.answers
        exact hcu.mono (by omega)

theorem Halted.mono {c : Fin k.nctas} {Fin : Mem → (Nat → Tree) → Prop} {C C' : Nat} (hC : C ≤ C') (h : Halted k d T0 runs G n M0 Inp Gx D X S c σ Fin C) : Halted k d T0 runs G n M0 Inp Gx D X S c σ Fin C' :=
  let ⟨b, I, L0, m0, Ts, M, R, A, x, v, r, H, Tr, m', es, M', h1, h2⟩ := h
  ⟨b, I, L0, m0, Ts, M, R, A, x, v, r, H, Tr, m', es, M', fun q hq => let ⟨j, h3, h4⟩ := h1 q hq; ⟨j, h3, h4.cur.mono hC, h4.log, h4.pol, h4.vis⟩, h2⟩

section
variable (Ru : Rules k d T0 runs G n M0 Inp Gx D) {c : Fin k.nctas} {first : Bool} (hf : first = true ↔ σ = 0) {rdU O Z : Loc → Prop} (hop : ∀ l, IsB l → rdU l → Open k d runs G n Gx D c 0 σ l ∧ Z l) {B : Nat} {Fin : Mem → (Nat → Tree) → Prop}
  {e' : Nat → Env Reg Loc} (heq : ∀ q < 1024, e' q = env k d (th Ru.world.set c q))
include Ru hf hop heq

/-- **One phase.** -/
theorem phase_sound {C K : Nat} {After : Mem → (Nat → Tree) → Prop} {u : Nat} (hu : first = true → u = b) {Tr : Nat → Tree} {R : Nat → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat} {Q : Nat → (Nat → List Eff) → (Nat → Tree) → Prop}
    (P : Phase e' M0 Inp rdU O (D c) first B Fin After u M Tr R A x v r Q) (hTr : ∀ q < 1024, Tr q = Ts (th Ru.world.set c q)) (St : Stage k d runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M C) (hK : C + cost B + (Qb + 1) ≤ K) :
    Sound k d runs G n Inp Gx D O Z K c b σ ∧ ((∃ I' L' m' Ts' M' Tr', After M' Tr' ∧ (∀ q < 1024, Tr' q = Ts' (th Ru.world.set c q)) ∧ Stage k d runs G n M0 Inp Gx D X S c (b + 1) σ I' L' m' Ts' M' (C + cost B + (Qb + 1))) ∨
      (∀ b' > b, Sound k d runs G n Inp Gx D O Z K c b' σ) ∧ (Halted k d T0 runs G n M0 Inp Gx D X S c σ Fin (C + cost B) ∨ Stays k runs n c σ)) := by
  have W := Ru.world
  have thr {t : Thread k} (hc : t.1.val = c) : ∃ q < 1024, t = th W.set c q := ⟨_, W.set.tid t, th_of W.set hc⟩
  have hclear : ∀ l, IsB l → rdU l → (first = true → u ≤ 1 → ¬D c l) → Clear k d runs G n Gx D c b σ l := fun l hB h1 h2 =>
    ⟨⟨hB, (hop l hB h1).1.away, (hop l hB h1).1.others⟩, fun h3 h4 => h2 (hf.2 h3) (by rw [hu (hf.2 h3)]; exact h4)⟩
  have H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M (fun t l => R t.2 l ∨ ¬Z l) A x v r := by
    obtain ⟨M1, I1, hsh, hPf⟩ := P.free
    refine ⟨Ru, St.bg, St.mem, P.word, fun l hB hl => ?_, M1, I1, fun t hc => ?_, fun t hc _ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := P.atoms l hl
      exact ⟨hclear l hB h1 h2, fun t _ => not_or.2 ⟨h3 _ (W.set.tid t), not_not.2 (hop l hB h1).2⟩⟩
    · intro j m c' r a ans g1 g2 g3 g4 g5 g6
      rcases hsh with ⟨rfl, rfl⟩ | ⟨rfl, Wd, hWx, hWd, hI1⟩
      · exact Ru.told _ _ _ _ _ _ _ g2 g5 g6
      · refine told_wide (W := Wd) Ru St.bg St.mem P.word hWx (fun l hl => ?_) (fun t hc _ => ?_) (fun l hl => ?_) t hc g1 g2 g3 g4 g5 g6
        · obtain ⟨h1, h2, -⟩ := P.atoms l (.inr hl)
          have hB : IsB l := by
            rcases P.word with h | ⟨h, -⟩
            · rw [h] at hl; cases hl
            · obtain ⟨y, hy⟩ := word_num h l hl
              have := St.mem l; rw [hy] at this; exact this.2.1
          exact hclear l hB h1 h2
        · obtain ⟨q, hq, rfl⟩ := thr hc
          have := hWd q hq
          rwa [heq q hq, hTr q hq] at this
        · obtain ⟨h1, h0, h2, h3, y, hy⟩ := hI1 l hl
          have hB : IsB l := by have := St.mem l; rw [hy] at this; exact this.2.1
          exact ⟨h1, h0, hclear l hB h2 h3, y, hy⟩
    · obtain ⟨q, hq, rfl⟩ := thr hc
      have := hPf q hq
      rw [heq q hq, hTr q hq] at this
      rw [th_val W.set hq]; exact this.mono fun _ => .inl
  obtain ⟨bd, cp, hcp, htight, hrun⟩ := P.run
  have hbd : ∀ q < 1024, H.Tame bd (th W.set c q) := fun q _ => by
    refine H.tame ?_ rfl
    rcases htight with h | ⟨N, Ix, r', h1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    refine .inr ⟨N, Ix, fun t => r' t.2.val, h1, h2, h3, fun l hl => ?_, fun t hc _ => ?_, fun s hs => ?_⟩
    · obtain ⟨g1, g2, g3, g4, g5, y, hy⟩ := h4 l hl
      have hB : IsB l := by have := H.mem l; rw [hy] at this; exact this.2.1
      exact ⟨hclear l hB g1 g2, g3, g4, fun t' _ => not_or.2 ⟨g5 _ (W.set.tid t'), not_not.2 (hop l hB g1).2⟩, y, hy⟩
    · obtain ⟨q, hq, rfl⟩ := thr hc
      have := h5 q hq
      rw [heq q hq, hTr q hq] at this
      beta_reduce; rw [th_val W.set hq]; exact this
    · rw [← Finset.sum_image (f := r') (g := fun t : Thread k => t.2.val) fun a ha b hb e => by rw [th_of W.set (hs a ha), th_of W.set (hs b hb)]; exact congrArg _ e]
      refine (Finset.sum_le_sum_of_subset (t := Finset.range 1024) fun y hy => ?_).trans (le_trans (le_of_eq ?_) h6)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hy; exact Finset.mem_range.2 (W.set.tid t)
      · simp [Finset.sum, Finset.range, Multiset.range]
  obtain ⟨es, ex, Tr', m', fin0, hQ, hlin0, hL, hlast0⟩ := H.block (C := C) (fun q hq => by have := St.few (th W.set c q) rfl; rwa [th_val W.set hq] at this) (e' := e') heq (rd' := _) (fun q hq l hB hl => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl
    refine ⟨hclear l hB h1 h2, h3, h4, fun t' hc hne => ?_⟩
    obtain ⟨q', hq', rfl⟩ := thr hc
    show ¬(R (th W.set c q').2.val l ∨ ¬Z l)
    rw [th_val W.set hq']
    exact not_or.2 ⟨h5 q' hq' fun h => hne (by rw [h]), not_not.2 (hop l hB h1).2⟩) (cp := cp) (fun q hq => by have := hcp q hq; rwa [heq q hq] at this) hbd hrun fun q hq => by rw [hTr q hq]
  obtain ⟨fin, hfin, hbrings⟩ := brings_fin runs G n c b σ fin0
  have hlin : Linear M es fin := fun fp v h1 h2 => by rw [hfin fp h1]; exact hlin0 fp v h1 h2
  obtain ⟨hcomp, hown, hput, hsrc, hbeg, hexp⟩ := P.fits es fin Tr' hQ hlin
  obtain ⟨M', hN, hnext⟩ := P.next es fin Tr' hQ hlin
  have hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es := ⟨hcomp, fun q hq fp v hy => ⟨(hput q hq fp v hy).1, fun h => (hput q hq fp v hy).2 (hf.2 h.1) (by rw [hu (hf.2 h.1)]; exact h.2)⟩, hsrc⟩
  have hsites : Sites Tr' := by
    rcases hnext with ⟨h | ⟨s, h⟩, -⟩ | ⟨⟨s, h⟩, -⟩
    · exact .inl h
    · exact .inr (.inr ⟨s, h⟩)
    · exact .inr (.inl ⟨s, h⟩)
  obtain ⟨xs, hxs⟩ := H.tells hsites (fun q hq => (hL q hq).2) hcomp.2
  have hTd := St.tidy W
  have hbeg' : ∀ q < 1024, ∀ fp m, .mbI fp m ∈ es q → σ = 0 ∧ b = 0 := fun q hq fp m hy => by
    obtain ⟨h1, h2⟩ := hbeg q hq fp m hy
    exact ⟨hf.1 h1, by rw [← hu h1]; exact h2⟩
  have hS : Sound k d runs G n Inp Gx D O Z K c b σ := H.sound hTd hG hxs hbeg' hown (K := K) (hZ := fun q hq l hr => by
    by_contra hz
    have hne : th W.set c ((q + 1) % 1024) ≠ th W.set c q := fun h => by
      have := congrArg (fun t : Thread k => t.2.val) h
      simp only [th_val W.set hq, th_val W.set (Nat.mod_lt _ (by decide))] at this; omega
    exact hr.2.2.2 _ rfl hne (.inr hz)) (fun q hq i r h1 h2 h3 h4 => (H.few hsites (fun q hq => (hL q hq).2) hq i r h1 h2 h3 h4).trans (by omega))
  refine ⟨hS, ?_⟩
  -- where someone goes on, all have ended the phase
  have whole (hp : ((∃ (t : Thread k) (i : Nat), t.1.val = c ∧ i ≤ n t ∧ b < rnd (runs t) i) ∨ ∃ (t : Thread k) (i : Nat), rw_ k t.1 = rw_ k c ∧ i ≤ n t ∧ σ < cr (runs t) i) ∨ Stall runs n) :
      (∀ q < 1024, ∃ j, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th W.set c q) ∧ Stood k d runs G n M Gx D c b σ I (fun t l => R t.2 l ∨ ¬Z l) A x H.Vs (th W.set c q) (Tr' q) (m' (q / 32)) j (es q) (C + cost B)) ∧ MemOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c M' := by
    have live : ∀ q < 1024, ∃ j, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th W.set c q) ∧ Stood k d runs G n M Gx D c b σ I (fun t l => R t.2 l ∨ ¬Z l) A x H.Vs (th W.set c q) (Tr' q) (m' (q / 32)) j (es q) (C + cost B) ∧ ex q = [] := fun q hq => by
      rcases hp with hp | hp
      · exact H.all_live (fun q hq => (hL q hq).2) hp hq
      · cases (hL q hq).2 with
        | live hb hSt hx => exact ⟨_, hb, hSt, hx⟩
        | gone _ _ _ hs _ => exact (hs hp).elim
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨j, hb, hSt, hx⟩ := live q hq; exact ⟨j, hb, hSt⟩
    · have hlast := hlast0 fun q hq => by obtain ⟨j, -, -, h⟩ := live q hq; exact h
      refine Hyp.Whole.mem (H := H) (xs := xs) ⟨hG, hxs, fun q hq => ?_, fun fp v0 h1 h2 => by rw [hfin fp h1]; exact hlast fp v0 h1 h2, hbrings, hbeg', fun q hq fp tx hy l hl hB => ?_, hTd⟩ hN
      · obtain ⟨j, hb, hSt, -⟩ := live q hq; exact ⟨hb.bars, j, hSt.log, hSt.pol⟩
      · have := (hop l hB (hexp q hq fp tx hy l hl)).1; exact ⟨hB, this.away, this.others⟩
  have stays (hp : ¬((∃ (t : Thread k) (i : Nat), rw_ k t.1 = rw_ k c ∧ i ≤ n t ∧ σ < cr (runs t) i) ∨ Stall runs n)) : Stays k runs n c σ :=
    ⟨fun h => hp (.inr h), fun t i h1 h2 => by by_contra hn; exact hp (.inl ⟨t, i, h1, h2, by omega⟩)⟩
  rcases hnext with ⟨hH, hFin⟩ | ⟨⟨s, hbar⟩, hAfter⟩
  · right
    refine ⟨fun b' hb' => .none ?_, ?_⟩
    · rintro t i ⟨hc, hi, h1, h2⟩
      obtain ⟨q, hq, rfl⟩ := thr hc
      obtain ⟨j, hb, hSt⟩ := (whole (.inl (.inl ⟨_, i, hc, hi.le, by omega⟩))).1 q hq
      have hji : j ≤ i := by
        by_contra hn
        have := rnd_mono (runs (th W.set c q)) (show i ≤ j by omega); have := (hSt.log.counts W).1; have := hb.bars; omega
      rcases H.halted rfl hb hSt (hH.imp (fun h => h q hq) fun ⟨s, h⟩ => ⟨s, h q hq⟩) with ⟨h, -⟩ | ⟨j2, K', h3, h4, -, h5, h6, h7⟩
      · have := (h i hji hi.le).1; omega
      · rcases Nat.lt_or_ge j2 i with h8 | h8
        · have := cr_mono (rs := runs (th W.set c q)) (show j2 + 1 ≤ i from h8); have := h7.cc; have := W.cr_eq (t := th W.set c q) (i := j2 + 1); omega
        · have := (h5 i hji h8).1; omega
    · by_cases hp : (∃ (t : Thread k) (i : Nat), rw_ k t.1 = rw_ k c ∧ i ≤ n t ∧ σ < cr (runs t) i) ∨ Stall runs n
      · obtain ⟨h1, h2⟩ := whole (hp.imp_left .inr)
        exact .inl ⟨b, I, L0, m0, Ts, M, _, A, x, v, r, H, Tr', m', es, M', h1, hH, hFin, h2⟩
      · exact .inr (stays hp)
  · choose! K hK using hbar
    have hK' : ∀ q < 1024, Tr' q = .act (.bar s) (K q) := hK
    by_cases hp : (∃ (t : Thread k) (i : Nat), t.1.val = c ∧ i ≤ n t ∧ b < rnd (runs t) i) ∨ (∃ (t : Thread k) (i : Nat), rw_ k t.1 = rw_ k c ∧ i ≤ n t ∧ σ < cr (runs t) i) ∨ Stall runs n
    · left
      obtain ⟨h1, h2⟩ := whole (or_assoc.2 hp)
      obtain ⟨I', hbg2⟩ := H.to_bar (es := es) (ex := fun _ => []) (fun q hq => by obtain ⟨j, h3, h4⟩ := h1 q hq; exact .live h3 h4 rfl) hK'
      have hbg := fun t hc => (hbg2 t hc).imp And.left And.left
      replace hbg2 := fun t hc => (hbg2 t hc).imp_right fun h => And.intro h.1 (h.2.mono (Nat.le_add_right _ (Qb + 1)))
      refine ⟨I', _, _, _, M', fun q => (Tr' q).next [], hAfter _ fun _ _ => rfl, fun q hq => by simp only [th_val W.set hq], hbg, hbg2, ?_, fun t i hi ho => ?_⟩
      · refine h2.congr (fun w l hw hl hB h => ?_) (fun w h => ?_) (fun e he => ?_) fun he => W.fresh_isB he
        · rcases h with h | ⟨t, i, hO, h⟩
          · exact .inl (.inl h)
          by_cases hi : G.IsInit w
          · exact .inl (.inl hi)
          obtain ⟨t2, i2, hwa⟩ := W.write_at hw hl hB hi
          obtain ⟨rfl, rfl⟩ := hO.unique hwa.of.1
          rcases h with ⟨hc, h⟩ | h
          · have hcap := W.cap (hbg t hc) hwa.of.2.le h
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h3 | h3
            · exact .inl (.inr ⟨t, i, hO, .inl ⟨hc, h3⟩⟩)
            rcases Nat.lt_or_eq_of_le hcap with h4 | h4
            · exact .inl (.inr ⟨t, i, hO, .inr ⟨by rw [hc], h4⟩⟩)
            · exact .inr ⟨t, i, hc, hO, hwa.of.2, h3, h4⟩
          · exact .inl (.inr ⟨t, i, hO, .inr h⟩)
        · rcases h with (h | ⟨t, i, hO, h⟩) | ⟨t, i, hc, hO, hi, h3, h4⟩
          · exact .inl h
          · exact .inr ⟨t, i, hO, h.imp_left fun h => ⟨h.1, by omega⟩⟩
          · exact .inr ⟨t, i, hO, .inl ⟨hc, by omega⟩⟩
        · obtain ⟨t, i, k', fp, o, he, h⟩ := he
          exact ⟨t, i, k', fp, o, he, h.imp_left fun h => ⟨h.1, by omega, h.2.2⟩⟩
      · by_cases h : Old k runs c b σ t i
        · exact St.hist t i hi h
        rcases ho with ⟨hc, ho⟩ | ho
        swap
        · exact (h (.inr ho)).elim
        have hcap := W.cap (hbg t hc) hi.le ho
        have h3 : rnd (runs t) i = b := by
          by_contra hn; exact h (.inl ⟨hc, by omega⟩)
        have h4 : cr (runs t) i = σ := by
          by_contra hn; exact h (.inr ⟨by rw [hc], by omega⟩)
        rw [h3, h4, hc]; exact ⟨_, _, _, hS⟩
    · right
      refine ⟨fun b' hb' => .none ?_, .inr (stays fun h => hp (.inr h))⟩
      rintro t i ⟨hc, hi, h1, h2⟩
      exact hp (.inl ⟨t, i, hc, hi.le, by omega⟩)

/-- **A block's phases**, whichever they are. -/
theorem block_sound {K : Nat} : ∀ (N u b : Nat) {C : Nat} {M : Mem} {Tr : Nat → Tree} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree}, (first = true → u = b) → Cta e' M0 Inp rdU O (D c) first B Fin N u M Tr → (∀ q < 1024, Tr q = Ts (th Ru.world.set c q)) →
    Stage k d runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M C → C + (N + 1) * (cost B + (Qb + 1)) ≤ K → (∀ b' ≥ b, Sound k d runs G n Inp Gx D O Z K c b' σ) ∧ (Halted k d T0 runs G n M0 Inp Gx D X S c σ Fin (C + (N + 1) * (cost B + (Qb + 1))) ∨ Stays k runs n c σ) := by
  have W := Ru.world
  -- nothing more to do
  have stop {u b C : Nat} {M : Mem} {Tr : Nat → Tree} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} (hu : first = true → u = b) (hH : Halt Tr) (hFin : Fin M Tr) (hTr : ∀ q < 1024, Tr q = Ts (th Ru.world.set c q)) (St : Stage k d runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M C) (hK : C + (cost B + (Qb + 1)) ≤ K) :
      (∀ b' ≥ b, Sound k d runs G n Inp Gx D O Z K c b' σ) ∧ (Halted k d T0 runs G n M0 Inp Gx D X S c σ Fin (C + (cost B + (Qb + 1))) ∨ Stays k runs n c σ) := by
    have hrest : ∀ q < 1024, (Tr q).halts := fun q hq => by
      rcases hH with h | ⟨s, h⟩
      · rw [h q hq]; trivial
      · obtain ⟨K, K', h, -⟩ := h q hq; rw [h]; rfl
    have P : Phase e' M0 Inp rdU O (D c) first B (fun M' Tr' => M' = M ∧ ∀ q < 1024, Tr' q = Tr q) (fun _ _ => False) u M Tr (fun _ _ => False) (fun _ => False) [] 0 0 (fun w es T => ∀ q < 32, es (32 * w + q) = [] ∧ T (32 * w + q) = Tr (32 * w + q)) := by
      have agree {es : Nat → List Eff} {Ts' : Nat → Tree} (h : ∀ w < 32, OnWarp (fun w es T => ∀ q < 32, es (32 * w + q) = [] ∧ T (32 * w + q) = Tr (32 * w + q)) es Ts' w) : ∀ q < 1024, es q = [] ∧ Ts' q = Tr q := fun q hq => by
        obtain ⟨es1, T1, h1, h2⟩ := h (q / 32) (by omega)
        have h3 := h1 (q % 32) (by omega); have h4 := h2 (q % 32) (by omega)
        rw [show 32 * (q / 32) + q % 32 = q by omega] at h3 h4
        exact ⟨h4.1 ▸ h3.1, h4.2 ▸ h3.2⟩
      refine ⟨.inl rfl, fun l h => by simp at h, ⟨_, _, .inl ⟨rfl, rfl⟩, fun t ht => ?_⟩, ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, fun w hw => .stop (fun _ _ => ⟨rfl, rfl⟩) fun q hq => hrest _ (by omega)⟩, fun es fin Ts' h _ => ?_, fun es fin Ts' h _ => ⟨M, fun l => ?_, .inl ⟨?_, rfl, fun q hq => (agree h q hq).2⟩⟩⟩
      · have := hrest t ht
        cases hT : Tr t with
        | done | more => simp [Free]
        | tau T => rw [hT] at this; exact this.elim
        | act a K => rw [hT] at this; exact .inl this
      · have h' := agree h
        refine ⟨⟨fun t ht t' _ _ x hx => ?_, fun t ht => ?_⟩, fun l => ?_, fun t ht fp v hv => ?_, fun t ht _ _ _ hv => ?_, fun t ht _ _ hv => ?_, fun t ht _ _ hv => ?_⟩
        · rw [(h' t ht).1] at hx; cases hx
        · rw [(h' t ht).1]; exact .nil
        · rintro ⟨t, ht, x, hx, -⟩; rw [(h' t ht).1] at hx; cases hx
        all_goals rw [(h' t ht).1] at hv; cases hv
      · exact .same (by rintro ⟨t, ht, x, hx, -⟩; rw [(agree h t ht).1] at hx; cases hx)
      · rcases hH with h1 | ⟨s, h1⟩
        · exact .inl fun q hq => by rw [(agree h q hq).2]; exact h1 q hq
        · exact .inr ⟨s, fun q hq => by rw [(agree h q hq).2]; exact h1 q hq⟩
    obtain ⟨h1, ⟨_, _, _, _, _, _, h, -⟩ | ⟨h2, h3⟩⟩ := phase_sound Ru hf hop heq hu P hTr St (K := K) (by omega)
    · exact h.elim
    refine ⟨fun b' hb' => ?_, h3.imp_left fun h3 => Halted.mono (C := C + cost B) (by omega) ?_⟩
    swap
    · obtain ⟨b, I, L0, m0, Ts, M, R, A, x, v, r, H, Tr', m', es, M', h4, h5, h6, h7⟩ := h3
      refine ⟨b, I, L0, m0, Ts, M, R, A, x, v, r, H, Tr, m', es, M', fun q hq => ?_, hH, by rw [h6.1]; exact hFin, h7⟩
      rw [← h6.2 q hq]; exact h4 q hq
    · rcases Nat.lt_or_eq_of_le hb' with h | rfl
      · exact h2 b' h
      · exact h1
  intro N
  induction N with
  | zero => intro u b C M Tr I L0 m0 Ts hu h hTr St hK; simpa using stop hu h.1 h.2 hTr St (by omega)
  | succ N ih =>
    intro u b C M Tr I L0 m0 Ts hu h hTr St hK
    have hN : C + (cost B + (Qb + 1)) ≤ C + (N + 1 + 1) * (cost B + (Qb + 1)) := by rw [Nat.succ_mul]; omega
    rcases h with ⟨h1, h2⟩ | ⟨R, A, x, v, r, Q, P⟩
    · obtain ⟨h3, h4⟩ := stop hu h1 h2 hTr St (hN.trans hK)
      exact ⟨h3, h4.imp_left (Halted.mono hN)⟩
    obtain ⟨h1, ⟨I', L', m', Ts', M', Tr', h2, h3, h4⟩ | ⟨h2, h3⟩⟩ := phase_sound Ru hf hop heq hu P hTr St (K := K) (by omega)
    · obtain ⟨h5, h6⟩ := ih (u + 1) (b + 1) (fun h => by rw [hu h]) h2 h3 h4 (by rw [Nat.succ_mul] at hK; omega)
      refine ⟨fun b' hb' => ?_, h6.imp_left (Halted.mono (by rw [Nat.succ_mul (N + 1)]; omega))⟩
      rcases Nat.lt_or_eq_of_le hb' with h | rfl
      · exact h5 b' h
      · exact h1
    · refine ⟨fun b' hb' => ?_, h3.imp_left (Halted.mono (by omega))⟩
      rcases Nat.lt_or_eq_of_le hb' with h | rfl
      · exact h2 b' h
      · exact h1
end
end Lachesis.TopK
#print axioms Lachesis.TopK.block_sound
