import Kernels.TopK.Meets

/-! # A block's phase -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- The atomics on `fp` that a thread's log tells of, in order: the events are those of its records. -/
theorem Log.ticks (W : World k d T0 runs G n) {M : Mem} {Pa : E → Prop} {rd : Loc → Prop} {t : Thread k} {I c0 j : Nat} {es : List Eff} (h : Log d runs G n M Pa rd t I c0 j es) (fp : Fp) :
    ∃ evs : List E, evs.Nodup ∧ (∀ e, e ∈ evs ↔ ∃ i op a v, I ≤ i ∧ i < j ∧ G.ev e = .own t (t, i) 0 (.acc ⟨fp, atomOp op a v⟩) ∧ (runs t)[i]? = some ⟨[[.acc ⟨fp, atomOp op a v⟩]], []⟩) ∧
      ((∀ e ∈ evs, ∃ z, G.rv e = .num z ∧ z < 2 ^ 32) → evs.map (InLine.entry G (opOf G)) = ticksAt fp es) := by
  -- a record with no atomic on `fp` adds none
  have none {j : Nat} {r : Rec} {evs : List E} (hle : I ≤ j) (hr : (runs t)[j]? = some r) (hn : ∀ op a v, r ≠ ⟨[[.acc ⟨fp, atomOp op a v⟩]], []⟩) (h2 : ∀ e, e ∈ evs ↔ ∃ i op a v, I ≤ i ∧ i < j ∧ G.ev e = .own t (t, i) 0 (.acc ⟨fp, atomOp op a v⟩) ∧ (runs t)[i]? = some ⟨[[.acc ⟨fp, atomOp op a v⟩]], []⟩) :
      ∀ e, e ∈ evs ↔ ∃ i op a v, I ≤ i ∧ i < j + 1 ∧ G.ev e = .own t (t, i) 0 (.acc ⟨fp, atomOp op a v⟩) ∧ (runs t)[i]? = some ⟨[[.acc ⟨fp, atomOp op a v⟩]], []⟩ := by
    intro e
    rw [h2]
    constructor
    · rintro ⟨i, op, a, v, h3, h4, h5⟩; exact ⟨i, op, a, v, h3, by omega, h5⟩
    · rintro ⟨i, op, a, v, h3, h4, h5, h6⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h4 | rfl
      · exact ⟨i, op, a, v, h3, h4, h5, h6⟩
      · rw [hr] at h6; exact (hn _ _ _ (Option.some.inj h6)).elim
  induction h with
  | nil => exact ⟨[], .nil, by simp; intro; omega, fun _ => rfl⟩
  | skip h hj hr hq ih =>
    obtain ⟨evs, h1, h2, h3⟩ := ih
    exact ⟨evs, h1, none h.le hr (fun op a v h => by subst h; have := hq.isAtom; cases this) h2, h3⟩
  | @act j es r a ans xs h hj hr hd hc he hx hl hh ih =>
    obtain ⟨evs, h1, h2, h3⟩ := ih
    by_cases hat : ∃ op a v, r = ⟨[[.acc ⟨fp, atomOp op a v⟩]], []⟩
    · obtain ⟨op, a', v, rfl⟩ := hat
      obtain ⟨op', p, z, rfl⟩ := hd.isAtom rfl
      obtain ⟨e, hev⟩ := W.event hj (show ownAt runs t j 0 0 = some (.acc ⟨fp, atomOp op a' v⟩) by simp [ownAt, hr])
      have hne : e ∉ evs := fun hm => by
        obtain ⟨i, _, _, _, -, h4, h5, -⟩ := (h2 e).1 hm; rw [hev] at h5; simp at h5; omega
      refine ⟨evs ++ [e], ?_, fun e' => ?_, fun hv => ?_⟩
      · exact List.Nodup.append h1 (by simp) (by simpa using hne)
      · rw [List.mem_append, h2, List.mem_singleton]
        constructor
        · rintro (⟨i, op, a, v, h3, h4, h5⟩ | rfl)
          · exact ⟨i, op, a, v, h3, by omega, h5⟩
          · exact ⟨j, _, _, _, h.le, by omega, hev, hr⟩
        · rintro ⟨i, op1, a1, v1, h4, h5, h6, h7⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h5 | rfl
          · exact .inl ⟨i, op1, a1, v1, h4, h5, h6, h7⟩
          · right
            refine W.place (x := .acc ⟨fp, atomOp op a' v⟩) (by simp [ownAt, hr]) (fun q y hq => ?_) ?_ hev
            · rcases q with _ | q <;> simp [ownAt, hr] at hq ⊢
            · rw [hr] at h7; cases h7; exact h6
      · rw [List.map_append, h3 fun e he => hv e (List.mem_append.2 (.inl he)), ticksAt_append]
        congr 1
        obtain ⟨z', hz1, hz2⟩ := hv e (List.mem_append.2 (.inr (.head _)))
        generalize hrr : (⟨[[.acc ⟨fp, atomOp op a' v⟩]], []⟩ : Rec) = r1 at hd
        cases hx with
        | atom hby =>
          cases hd with
          | atomNot => cases hrr
          | atom hby' hy =>
            simp only [StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq, atomOp, Op.rmw.injEq, Upd.atom.injEq, true_and] at hrr
            obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hrr
            rw [hby] at hby'; cases hby'
            have : v = .num z' := by simpa [Exec.rv, Exec.acc?, hev, atomOp, Op.rv?] using hz1
            subst this
            simp [ticksAt, InLine.entry, opOf_eq hev, hz1, numOf, Loaded.eq hy]; omega
    · refine ⟨evs, h1, none h.le hr (fun op a v h => hat ⟨op, a, v, h⟩) h2, fun hv => ?_⟩
      rw [ticksAt_append, h3 hv, show ticksAt fp xs = [] from ?_, List.append_nil]
      cases hx with
      | @atom op a v y fp' hby =>
        have : fp' ≠ fp := by
          rintro rfl
          cases hd with
          | atomNot h => rw [hby] at h; cases h
          | atom h => rw [hby] at h; cases h; exact hat ⟨_, _, _, rfl⟩
        simp [ticksAt, this]
      | st => 
        simp only [ticksAt, List.filterMap_map]
        exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
      | _ => rfl

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- **Where a lane halts, it writes no more in the phase**, and its log is all that it did. -/
theorem Hyp.no_more {t : Thread k} (hc : t.1.val = c) {T : Tree} {m : Nat} {es ex : List Eff} {C : Nat} (h : H.LaneAt t T m es ex C) (hT : T.halts) :
    ∃ j es0, es = es0 ++ ex ∧ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es0 ∧ ∀ i, j ≤ i → rnd (runs t) i = b → cr (runs t) i = σ → ∀ w l, IsB l → ¬WriteAt d runs G n w l t i := by
  have W := H.ru.world
  cases h with
  | @gone j es0 h hl hd _ _ =>
    refine ⟨j, es0, h, hl, fun i hi _ _ w l _ hw => ?_⟩
    obtain ⟨r0, hr0⟩ : ∃ r, (runs t)[i]? = some r := by cases hw <;> exact ⟨_, ‹_›⟩
    exact (hw.into W hr0 (R := fun _ => False) (.quiet (hd.quiet i r0 hi hw.of.2 hr0))).elim
  | @live j hb hSt hx =>
    subst hx
    refine ⟨j, es, by simp, hSt.log, fun i hi h1 h2 w l hB hw => ?_⟩
    have hin := hw.of.2
    obtain ⟨-, -, r0, _, _, a, _, ans, hr0, -, -, hd, hcc, hm, -, -⟩ := write_node H.ru H.bg hB hw hc h1 h2
    have noq (h : Quiet r0) : False := hw.into W hr0 (R := fun _ => False) (.quiet h)
    cases T with
    | done => exact noq (hSt.cur.toCur.spent (.inl rfl) i r0 hi hr0)
    | more => exact hT.elim
    | tau => exact hT.elim
    | act a' K =>
      obtain ⟨L, hv⟩ := hSt.vis
      have st := (hv.stand H.ru.told hb.stand).1
      rcases hSt.cur.step W.set with ⟨h, hnx⟩ | ⟨j1, r1, g1, g2, g3, g4, g5, hwent⟩
      · exact noq (h i r0 hi hr0)
      rcases Nat.lt_trichotomy i j1 with h | rfl | h
      · exact noq (g3 i hi h r0 hr0)
      · obtain rfl := Option.some.inj (hr0.symm.trans g2)
        have h3 : isMeet r0 = false := Bool.eq_false_iff.2 fun h => by rw [(hd.shape (words W.set t)).1.1 h] at hm; cases hm
        cases hwent with
        | did hd' => rw [(hd'.shape (words W.set t)).1.2 (by cases a' <;> simp [Tree.halts, Act.ends] at hT <;> rfl)] at h3; cases h3
        | bad hb => rw [hb.shape.1] at h3; cases h3
        | out ho => exact (not_out st.stay (by omega) ho).elim
      · have hrn := rnd_mono (runs t) (show j1 + 1 ≤ i by omega)
        have hcn := cc_mono (rs := runs t) (show j1 + 1 ≤ i by omega)
        have hj1 : rnd (runs t) j1 = b := by
          have h5 := rnd_mono (runs t) g1; have h6 := (hSt.log.counts W).1; have h7 := hb.bars; have h8 := rnd_mono (runs t) (show j1 ≤ i by omega); omega
        cases a' with
        | bar s =>
          cases hwent with
          | did hd' => rw [rnd_succ g2, (hd'.shape (words W.set t)).2.2.2.2 ⟨_, rfl⟩] at hrn; simp at hrn; omega
          | bad hb hbar => exact hbar s rfl i r0 h hr0
          | out ho => exact (not_out st.stay (by omega) ho).elim
        | arr s =>
          cases hwent with
          | did hd' hcu => have := hcu.cc; simp [Act.clus] at this; omega
          | bad hb' => exact W.arr_good H.ru.told (Begin.start H.bg hc) hb.stand (by omega) hv g2 (by omega) hb'
          | out ho => exact (not_out st.stay (by omega) ho).elim
        | await s => exact st.stay.elim
        | _ => simp [Tree.halts, Act.ends] at hT

/-- An atomic writes. -/
theorem Hyp.atom_write {e : E} {fp : Fp} {t : Thread k} {i : Nat} {op a v0} (hev : G.ev e = .own t (t, i) 0 (.acc ⟨fp, atomOp op a v0⟩)) (hr : (runs t)[i]? = some ⟨[[.acc ⟨fp, atomOp op a v0⟩]], []⟩) (hi : i < n t) : ∃ l, IsB l ∧ WriteAt d runs G n e l t i := by
  have W := H.ru.world
  have hd := W.desc hr
  rcases hd with h | h | h | h
  · have := h.isAtom; cases this
  · obtain ⟨op', p, v', rfl⟩ := h.isAtom rfl
    generalize hrr : (⟨[[.acc ⟨fp, atomOp op a v0⟩]], []⟩ : Rec) = r1 at h
    cases h with
    | atomNot => cases hrr
    | atom hby =>
      simp only [StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
      obtain ⟨rfl, hop⟩ := hrr
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (bytes_ne hby)
      have hB := bytes_isB W.set hby l hl
      obtain ⟨t', i', hw⟩ := W.write_at (w := e) (l := l) (by simp [Exec.Writes, Exec.acc?, hev, atomOp, Op.writes]) (by simp [Exec.In, Exec.fp, hev, Ev.fp, hl]) hB (not_init_own hev)
      obtain ⟨rfl, rfl⟩ := hw.of.1.unique (.inl ⟨_, _, hev⟩)
      exact ⟨l, hB, hw⟩
  · cases h
  · cases h

omit H in
/-- A tree that is bent to a halt was there. -/
theorem Bend.halts {e : Env Reg Loc} {bd : Fp → Nat → Prop} {cp : Tree → Tree} (h : Bend e bd cp) {T : Tree} (hT : (cp T).halts) : cp T = T := by
  cases T with
  | done => exact h.done
  | more => rw [h.more] at hT; exact hT.elim
  | tau T => rw [h.tau] at hT; exact hT.elim
  | act a K => obtain ⟨K', h1, h2, -⟩ := h.act a K; rw [h1] at hT ⊢; rw [h2 hT]

/-- The warps, one after another. -/
theorem Hyp.warps {C : Nat} {e' : Nat → Env Reg Loc} (heq : ∀ q < 1024, e' q = env k d (th H.ru.world.set c q)) {rd' : Nat → Loc → Prop} (hrd : ∀ q < 1024, ∀ l, IsB l → rd' q l → Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q) l)
    {bd : Fp → Nat → Prop} {cp : Nat → Tree → Tree} (hcp : ∀ q < 1024, Bend (env k d (th H.ru.world.set c q)) bd (cp q)) (hbd : ∀ q < 1024, H.Tame bd (th H.ru.world.set c q)) {Q : Nat → (Nat → List Eff) → (Nat → Tree) → Prop} {N : Nat} {Tr : Nat → Tree} (hW : ∀ w < 32, Ww e' M rd' w (Q w) N (fun _ => []) Tr) (hS : ∀ q < 1024, H.LaneC (cp q) (th H.ru.world.set c q) (Tr q) (m0 (q / 32)) [] [] C) :
    ∀ u ≤ 32, ∀ {V : Fp → Nat}, (∀ fp, V fp < 2 ^ 32) → ∃ (es ex : Nat → List Eff) (Tr' : Nat → Tree) (m' : Nat → Nat) (V' : Fp → Nat), (∀ w < u, OnWarp Q es Tr' w) ∧
      (∀ q < 32 * u, (Tr' q).halts ∧ H.LaneC (cp q) (th H.ru.world.set c q) (Tr' q) (m' (q / 32)) (es q) (ex q) (C + cost N)) ∧ Thought V ex (List.range (32 * u)) V' := by
  intro u
  induction u with
  | zero => intro _ V hV; exact ⟨fun _ => [], fun _ => [], Tr, m0, V, by simp, by simp, hV, [], .nil, by simp [ticksAt]⟩
  | succ u ih =>
    intro hu V hV
    obtain ⟨es1, ex1, Tr1, m1, V1, h1, h2, h3⟩ := ih (by omega) hV
    obtain ⟨es2, Tr2, ex2, m2, V2, h4, h5, h6⟩ := H.warp (w := u) (by omega) heq hrd hcp hbd (hW u (by omega)) (m := m0 u) (ex := fun _ => []) h3.1 fun q hq => by
      have := hS (32 * u + q) (by omega); rwa [show (32 * u + q) / 32 = u by omega] at this
    refine ⟨fun q => if q / 32 = u then es2 q else es1 q, fun q => if q / 32 = u then ex2 q else ex1 q, fun q => if q / 32 = u then Tr2 q else Tr1 q, fun w => if w = u then m2 else m1 w, V2, fun w hw => ?_, fun q hq => ?_, h6.1, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | rfl
      · obtain ⟨es3, T3, h7, h8⟩ := h1 w hw
        refine ⟨es3, T3, h7, fun q hq => ?_⟩
        beta_reduce; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h8 q hq
      · refine ⟨es2, Tr2, h4, fun q hq => ?_⟩
        beta_reduce; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact ⟨rfl, rfl⟩
    · by_cases hqu : q / 32 = u
      · simp only [hqu, ite_true]
        obtain ⟨q', hq', rfl⟩ : ∃ q' < 32, q = 32 * u + q' := ⟨q % 32, Nat.mod_lt _ (by decide), by omega⟩
        simpa using h5 q' hq'
      · simp only [hqu, ite_false]; exact h2 q (by omega)
    · obtain ⟨-, W1, h7, h8⟩ := h3
      obtain ⟨-, W2, h7', h8'⟩ := h6
      refine ⟨W1 ++ W2, h7.append h7', fun fp => ?_⟩
      rw [ticksAt_append, Nat.mul_succ, List.range_add, List.flatMap_append]
      refine List.Perm.append ((h8 fp).trans (List.Perm.of_eq ?_)) ((h8' fp).trans (List.Perm.of_eq ?_))
      · exact List.flatMap_congr fun q hq => by beta_reduce; rw [ite_eq_right (by have := List.mem_range.1 hq; omega)]
      · refine List.flatMap_congr fun q hq => ?_
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        beta_reduce; rw [ite_eq_left (by have := List.mem_range.1 hq'; omega)]

/-- Where a word stands after the phase's atomics that were done. -/
theorem Hyp.stands (fp : Fp) : ∃ z < 2 ^ 32, ∀ v0, fp.length = 4 → M.word [] fp = some v0 → ∃ Sx : Finset E, (∀ e, e ∈ Sx ↔ AtomAt runs G n c b σ fp e) ∧ (∀ e ∈ Sx, ∃ z, G.rv e = .num z ∧ z < 2 ^ 32) ∧
    (∃ L, L.Perm (Sx.toList.map (InLine.entry G (opOf G))) ∧ Chain v0 L z) ∧ (Sx.Nonempty → ∃ p ∈ Sx, (∀ b ∈ Sx, b ≠ p → G.co b p) ∧ G.wv p = .num z) := by
  by_cases h : fp.length = 4 ∧ ∃ v0, M.word [] fp = some v0
  swap
  · exact ⟨0, by norm_num, fun v0 h1 h2 => (h ⟨h1, v0, h2⟩).elim⟩
  obtain ⟨hlen, v0, hv⟩ := h
  by_cases he : ∃ e, AtomAt runs G n c b σ fp e
  · obtain ⟨e, he⟩ := he
    obtain ⟨Sx, hS, hl, -⟩ := H.line hv he
    obtain ⟨z, L, h1, h2, h3, h4⟩ := hl.all H.ru.world.adm
    refine ⟨z, h3, fun v1 _ hv1 => ?_⟩
    rw [hv] at hv1; cases hv1
    exact ⟨Sx, hS, fun e he => by obtain ⟨z, _, h, h', _⟩ := hl.value H.ru.world.adm e he; exact ⟨z, h, h'⟩, ⟨L, h1, h2⟩, h4⟩
  · refine ⟨v0, H.word_lt hlen hv, fun v1 _ hv1 => ?_⟩
    rw [hv] at hv1; cases hv1
    exact ⟨∅, fun e => ⟨by simp, fun h => (he ⟨e, h⟩).elim⟩, by simp, ⟨[], by simp, rfl⟩, by simp⟩

/-- **A block's phase**: what its threads did, and are thought to have done where they stopped, is as the phase's trees say, the atomics in one line; `Wd` where the words stand after those that were done. -/
theorem Hyp.block {C : Nat} (hC : ∀ q < 1024, Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) ∧ Cur' k d runs n (th H.ru.world.set c q) (I (th H.ru.world.set c q)) (Ts (th H.ru.world.set c q)) (m0 (q / 32)) (2 * σ) C ∨ Gone runs n b σ I m0 (th H.ru.world.set c q) ∧ Few runs n (th H.ru.world.set c q) C) {e' : Nat → Env Reg Loc} (heq : ∀ q < 1024, e' q = env k d (th H.ru.world.set c q)) {rd' : Nat → Loc → Prop} (hrd : ∀ q < 1024, ∀ l, IsB l → rd' q l → Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q) l)
    {bd : Fp → Nat → Prop} {cp : Nat → Tree → Tree} (hcp : ∀ q < 1024, Bend (env k d (th H.ru.world.set c q)) bd (cp q)) (hbd : ∀ q < 1024, H.Tame bd (th H.ru.world.set c q)) {Q : Nat → (Nat → List Eff) → (Nat → Tree) → Prop} {N : Nat} {Tr : Nat → Tree} (hW : ∀ w < 32, Ww e' M rd' w (Q w) N (fun _ => []) Tr) (hTr : ∀ q < 1024, Tr q = cp q (Ts (th H.ru.world.set c q))) :
    ∃ (es ex : Nat → List Eff) (Tr' : Nat → Tree) (m' : Nat → Nat) (fin : Fp → Nat), (∀ w < 32, OnWarp Q es Tr' w) ∧ Linear M es fin ∧
      (∀ q < 1024, (Tr' q).halts ∧ H.LaneAt (th H.ru.world.set c q) (Tr' q) (m' (q / 32)) (es q) (ex q) (C + cost N)) ∧
      ((∀ q < 1024, ex q = []) → ∀ fp v0, fp.length = 4 → M.word [] fp = some v0 → ∃ Sx : Finset E, (∀ e, e ∈ Sx ↔ AtomAt runs G n c b σ fp e) ∧ (Sx.Nonempty → ∃ p ∈ Sx, (∀ b ∈ Sx, b ≠ p → G.co b p) ∧ G.wv p = .num (fin fp))) := by
  have W := H.ru.world
  choose Vr hlt hVr using H.stands
  have hS : ∀ q < 1024, H.LaneC (cp q) (th H.ru.world.set c q) (Tr q) (m0 (q / 32)) [] [] C := fun q hq => by
    refine .on (hTr q hq) ?_
    rcases hC q hq with ⟨hb, hcu⟩ | ⟨hg, hk⟩
    · have hst := hb.stand
      rw [th_val _ hq] at hst
      refine .live hb ⟨hcu, .nil, nofun, L0 ((th H.ru.world.set c q).2.val / 32), ?_⟩ rfl
      have := Vis.start (k := k) (d := d) (runs := runs) (n := n) (S := S ((th H.ru.world.set c q).2.val / 32)) (t := th H.ru.world.set c q) (i0 := I (th H.ru.world.set c q)) (L0 := L0 ((th H.ru.world.set c q).2.val / 32)) (T0 := Ts (th H.ru.world.set c q)) (m0 := m0 ((th H.ru.world.set c q).2.val / 32)) (c0 := 2 * σ)
      rwa [th_val _ hq] at this ⊢
    · refine .gone (by simp) .nil ⟨fun i r h1 h2 => by have := hg.le; omega, fun i r h1 h2 h3 => ?_, fun r hr h1 h2 => by have := hg.none _ r le_rfl hr; omega⟩ hg.safe hk
      have := hg.met i r h1 h2 h3; rwa [th_val _ hq] at this
  obtain ⟨es, ex, Tr', m', V', h1, h2c, h3, WW, h4, h5⟩ := H.warps heq hrd hcp hbd hW hS 32 le_rfl hlt
  have h2 : ∀ q < 32 * 32, (Tr' q).halts ∧ H.LaneAt (th H.ru.world.set c q) (Tr' q) (m' (q / 32)) (es q) (ex q) (C + cost N) := fun q hq => by
    obtain ⟨g1, g2⟩ := h2c q hq
    refine ⟨g1, ?_⟩
    rcases g2 with @⟨T, hT, g2⟩ | ⟨g2, -⟩
    · rw [hT] at g1 ⊢; rw [(hcp q hq).halts g1]; exact g2
    · exact g2 _
  refine ⟨es, ex, Tr', m', V', h1, fun fp v0 hlen hv => ?_, h2, fun hex fp v0 hlen hv => ?_⟩
  · obtain ⟨Sx, hSx, hnum, ⟨L, hL, hch⟩, -⟩ := hVr fp v0 hlen hv
    refine ⟨L ++ ticksAt fp WW, ?_, hch.append (h4.chain fp)⟩
    -- each thread's log, done and thought
    have key : ∀ q < 1024, ∃ evs : List E, evs.Nodup ∧ (∀ e, e ∈ evs ↔ e ∈ Sx ∧ ∃ i k' y, G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) k' y) ∧ ticksAt fp (es q) = evs.map (InLine.entry G (opOf G)) ++ ticksAt fp (ex q) := fun q hq => by
      obtain ⟨j, es0, g1, g2, g3⟩ := H.no_more rfl (h2 q hq).2 (h2 q hq).1
      obtain ⟨evs, g4, g5, g6⟩ := g2.ticks W fp
      have hiff : ∀ e, e ∈ evs ↔ e ∈ Sx ∧ ∃ i k' y, G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) k' y := by
        intro e
        rw [g5, hSx]
        constructor
        · rintro ⟨i, op, a, y, k1, k2, k3, k4⟩
          obtain ⟨c1, c2⟩ := g2.counts W
          have hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c q) := (H.bg _ rfl).resolve_right fun hg => by
            have := g2.at_ k1 k2; have := hg.le; omega
          have r1 := rnd_mono (runs (th H.ru.world.set c q)) k1; have r2 := rnd_mono (runs (th H.ru.world.set c q)) k2.le
          have s1 := cc_mono (rs := runs (th H.ru.world.set c q)) k1; have s2 := cc_mono (rs := runs (th H.ru.world.set c q)) k2.le
          have r3 := hb.bars; have s3 := hb.stand.cur.cc; have s4 := W.cr_eq (t := th H.ru.world.set c q) (i := i)
          exact ⟨⟨_, i, op, a, y, k3, rfl, by omega, by omega, (g2.at_ k1 k2).choose_spec.2.1, k4⟩, i, 0, _, k3⟩
        · rintro ⟨⟨t, i, op, a, y, k3, k4, k5, k6, k7, k8⟩, i', k', y', k9⟩
          rw [k3] at k9; simp only [Event.own.injEq, Prod.mk.injEq] at k9
          obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := k9
          obtain ⟨t2, j2, _, -, -, -, k10, ⟨_, _, _, k11⟩, -⟩ := H.atom_rec ⟨_, i, op, a, y, k3, k4, k5, k6, k7, k8⟩
          rw [k3] at k11; simp only [Event.own.injEq, Prod.mk.injEq] at k11
          obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := k11
          refine ⟨i, op, a, y, k10, ?_, k3, k8⟩
          by_contra hn
          obtain ⟨l, hB, hw⟩ := H.atom_write k3 k8 k7
          exact g3 i (by omega) k5 k6 e l hB hw
      exact ⟨evs, g4, hiff, by rw [g1, ticksAt_append, g6 fun e he => hnum e ((hiff e).1 he).1]⟩
    choose! evs k1 k2 k3 using key
    have hreal : ((List.range 1024).flatMap evs).Perm Sx.toList := by
      refine (List.perm_ext_iff_of_nodup ?_ Sx.nodup_toList).2 fun e => ?_
      · refine List.nodup_flatMap.2 ⟨fun q hq => k1 q (List.mem_range.1 hq), ?_⟩
        refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 1024))
        intro q q' hq hq' hne e he he'
        obtain ⟨-, i, _, _, g1⟩ := (k2 q (List.mem_range.1 hq) e).1 he
        obtain ⟨-, i', _, _, g2⟩ := (k2 q' (List.mem_range.1 hq') e).1 he'
        rw [g1] at g2; simp only [Event.own.injEq] at g2
        have := congrArg (fun t : Thread k => t.2.val) g2.1
        simp only [th_val _ (List.mem_range.1 hq), th_val _ (List.mem_range.1 hq')] at this
        exact hne this
      · rw [Finset.mem_toList, List.mem_flatMap]
        constructor
        · rintro ⟨q, hq, he⟩; exact ((k2 q (List.mem_range.1 hq) e).1 he).1
        · intro he
          obtain ⟨t, i, op, a, y, g1, g2, -⟩ := (hSx e).1 he
          have ht : t = th H.ru.world.set c t.2.val := th_of _ g2
          have hq := H.ru.world.set.tid t
          exact ⟨t.2.val, List.mem_range.2 hq, (k2 _ hq e).2 ⟨he, i, 0, _, by rw [← ht]; exact g1⟩⟩
    refine (List.Perm.append (hL.trans (hreal.symm.map _)) (h5 fp)).trans ?_
    rw [List.map_flatMap]
    refine (List.flatMap_append_perm _ _ _).trans (List.Perm.of_eq ?_)
    exact List.flatMap_congr fun q hq => (k3 q (List.mem_range.1 hq)).symm
  · obtain ⟨Sx, hSx, -, -, hlast⟩ := hVr fp v0 hlen hv
    refine ⟨Sx, hSx, fun hne => ?_⟩
    obtain ⟨p, g1, g2, g3⟩ := hlast hne
    refine ⟨p, g1, g2, ?_⟩
    have := h4.chain fp
    have hnil : ticksAt fp WW = [] := by
      have := h5 fp
      rw [show (List.range (32 * 32)).flatMap (fun q => ticksAt fp (ex q)) = [] from List.flatMap_eq_nil_iff.2 fun q hq => by rw [hex q (by simpa using hq)]; rfl] at this
      exact this.eq_nil
    rw [hnil] at this
    rw [g3, show V' fp = Vr fp from this]
end
end Lachesis.TopK
