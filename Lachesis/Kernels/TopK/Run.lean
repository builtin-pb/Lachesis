import Kernels.TopK.PollEnd

/-! # A lane goes along its tree as the phase says -/

namespace Lachesis.TopK
open Front Exec Phased World

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat}

/-- Thread `t` stands at `T` before its record `j`, with the log `es`. -/
structure Stood (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (M : Mem) (Gx D : Nat → Loc → Prop) (c b σ : Nat) (I : Thread k → Nat) (R : Thread k → Loc → Prop) (A : Loc → Prop) (x : Fp)
    (V : Thread k → Nat → Tree → Nat → Prop) (t : Thread k) (T : Tree) (m j : Nat) (es : List Eff) (C : Nat) : Prop where
  cur : Cur' k d runs n t j T m (2 * σ) C
  log : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es
  pol : PolOK runs G c b σ t j es
  vis : V t j T m

/-- Thread `t` does nothing more, but that it may be waiting at an mbarrier; where a stall is looked at, no thread stops so. -/
structure Ended (runs : Thread k → List Rec) (n : Thread k → Nat) (t : Thread k) (j : Nat) : Prop where
  quiet : ∀ i r, j ≤ i → i < n t → (runs t)[i]? = some r → Quiet r
  half : ∀ r, (runs t)[n t]? = some r → isMeet r = false
  safe : ¬Stall runs n

theorem mbCount_some {m : Nat} (h : 0 < m ∧ m < 2 ^ 20) : ∃ c, mbCount (m % 2 ^ 32) = some c ∧ c.1 = m := by
  have : m % 2 ^ 32 = m := Nat.mod_eq_of_lt (by omega)
  rw [this]; unfold mbCount; rw [dite_eq_left h]; exact ⟨_, rfl, rfl⟩

theorem PolOK.mono {t : Thread k} {j j' : Nat} {es : List Eff} (h : PolOK runs G c b σ t j es) (hj : j ≤ j') : PolOK runs G c b σ t j' es :=
  fun mb hm w s i rd tx vs t' q h1 h2 h3 h4 h5 y ty jy k' fp o h6 h7 => h mb hm w s i rd tx vs t' q h1 h2 h3 h4 h5 y ty jy k' fp o h6 (h7.imp_left fun h => ⟨h.1, by omega⟩)

theorem PolOK.app {t : Thread k} {j : Nat} {es xs : List Eff} (h : PolOK runs G c b σ t j es) (hx : ∀ mb, .pol mb ∉ xs) : PolOK runs G c b σ t j (es ++ xs) :=
  fun mb hm => h mb ((List.mem_append.1 hm).resolve_right (hx mb))

/-- The action has its places, so it does not fail. -/
def Act.sure (e : Env Reg Loc) : Act → Prop
  | .ld sp w m a => (e.elems sp w m a).isSome
  | .st sp w a vs => (e.elems sp w vs.length a).isSome
  | .atom _ a _ => (e.bytes (.sp .shared) 4 4 a).isSome
  | .mapa a r => (e.mapa a r).isSome
  | .mbInit a m | .expect a m _ => (e.mbar (.sp .shared) a).isSome ∧ (mbCount (m % 2 ^ 32)).isSome
  | .copy dst src m a => m % 2 ^ 32 % 16 = 0 ∧ (e.bytes (.sp .global) 16 (m % 2 ^ 32) src).isSome ∧ (e.bytes (.sp .shared) 16 (m % 2 ^ 32) dst).isSome ∧ (e.bytes (.sp .shared) 8 8 a).isSome
  | .poll a _ => (e.mbar (.sp .shared) a).isSome
  | .pick .. => True
  | _ => False
theorem Act.sure.did {e : Env Reg Loc} {a : Act} (hs : a.sure e) {m c : Nat} {ans : List Nat} : ¬Did e m c a ans failRec := fun h => by
  generalize hr : failRec = r at h
  cases h with
  | ld | st => have hr := hr.symm; simp [failRec, List.map_eq_cons_iff] at hr
  | ldNot he | stNot he | atomNot he | mapaNot he | pollNot he => simp [Act.sure, he] at hs
  | mbInitNot he | expectNot he => obtain ⟨h1, h2⟩ := hs; rcases he with he | he <;> [rw [he] at h1; rw [he] at h2] <;> contradiction
  | copyNot he => exact he hs
  | _ => simp [failRec, meetRec, arrRec, awaitRec, barRec, tileRec] at hr

section
variable (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- The nodes where a thread comes in the phase. -/
def Hyp.Vs (_ : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (t : Thread k) (j : Nat) (T : Tree) (m : Nat) : Prop := ∃ L, Vis k d runs n (S (t.2.val / 32)) t (I t) (L0 (t.2.val / 32)) (Ts t) (m0 (t.2.val / 32)) (2 * σ) j L T m

/-- Thread `t` issues nothing past record `C`. -/
def Few (runs : Thread k → List Rec) (n : Thread k → Nat) (t : Thread k) (C : Nat) : Prop := ∀ i, i < n t → i < (runs t).length → i ≤ C

omit H in
theorem Few.mono {t : Thread k} {C C' : Nat} (h : Few runs n t C) (hC : C ≤ C') : Few runs n t C' := fun i h1 h2 => (h i h1 h2).trans hC

/-- **An action's step.** -/
theorem Hyp.act_step {t : Thread k} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {a : Act} {K : List Nat → Tree} {m j : Nat} {es : List Eff} {C : Nat} (h : Stood k d runs G n M Gx D c b σ I R A x H.Vs t (.act a K) m j es C) (ha : a.meets = 0) (hsu : a.sure (env k d t))
    (hpw : a.isPoll = true → Stall runs n → ∀ r0 ans, j ≤ n t → (runs t)[n t]? = some r0 → (∀ i, j ≤ i → i < n t → ∀ r', (runs t)[i]? = some r' → Quiet r') → Did (env k d t) (mc (runs t) (n t)) (2 * σ) a ans r0 → cc (runs t) (n t) = 2 * σ → False) :
    Ended runs n t j ∧ Few runs n t C ∨ ∃ j1 r0 ans, j ≤ j1 ∧ j1 < n t ∧ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j1 es ∧ PolOK runs G c b σ t j1 es ∧ (runs t)[j1]? = some r0 ∧
      Did (env k d t) (mc (runs t) j1) (2 * σ) a ans r0 ∧ cc (runs t) j1 = 2 * σ ∧ Cur' k d runs n t (j1 + 1) (K ans) m (2 * σ) (C + (Qb + 1)) ∧ H.Vs t (j1 + 1) (K ans) m := by
  have W := H.ru.world
  have hle := h.log.lt hb.le
  have hcl : a.clus = 0 := by cases a <;> simp [Act.meets] at ha <;> rfl
  have fin (hq : ∀ i r, j ≤ i → i ≤ n t → (runs t)[i]? = some r → Quiet r) (hx : Stall runs n → n t < (runs t).length) : Ended runs n t j :=
    ⟨fun i r h1 h2 h3 => hq i r h1 h2.le h3, fun r hr => ((W.half_live hr) (hq _ r hle le_rfl hr)).elim, fun hst => by
      have hlt : n t < (runs t).length := hx hst
      exact W.half_live (List.getElem?_eq_getElem hlt) (hq _ _ hle le_rfl (List.getElem?_eq_getElem hlt))⟩
  rcases h.cur.step W.set with ⟨h1, hnx⟩ | ⟨j1, r0, h1, h2, h3, h4, h5, hw⟩
  · exact .inl ⟨fin (fun i r h2 _ h3 => h1 i r h2 h3) fun hst => (hnx.1 hst).resolve_right fun h => h.elim (fun ⟨_, h⟩ => hsu.did h) fun h => (by rcases h with ⟨⟨_, rfl⟩, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> simp [Act.meets] at ha), fun i _ h => by have := hnx.2; omega⟩
  have nob {m r} : ¬Bad (env k d t) m a r := fun hb => by obtain ⟨o, _, h, -⟩ := hb.is_meet; cases a <;> simp [Act.offer] at h <;> simp [Act.meets] at ha
  rcases Nat.lt_trichotomy j1 (n t) with hlt | rfl | hlt
  · right
    cases hw with
    | bad h => exact (nob h).elim
    | out h => rcases h with ⟨⟨_, rfl⟩, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> simp [Act.meets] at ha
    | @did ans hd hcu hjC =>
      rw [ha, hcl] at hcu
      obtain ⟨L, hv⟩ := h.vis
      have ne : ∀ s, a ≠ .arr s := by rintro s rfl; cases ha
      obtain ⟨L2, hl, -⟩ := (hv.stand H.ru.told hb.stand).1.stay.next ne
      exact ⟨j1, r0, ans, h1, hlt, h.log.skips h1 hlt.le (List.getElem?_eq_some_iff.1 h2).1.le h3, h.pol.mono h1, h2, by rw [h4]; exact hd, h5, hcu.mono (by omega), L2, by simpa [ha] using hv.step h1 hlt h2 h4 hd (by rw [ha]; exact hcu.toCur) hl h3⟩
  · left
    have hjC := hw.le
    refine ⟨?_, fun i h _ => by omega⟩
    obtain ⟨ans, hd⟩ : ∃ ans, Did (env k d t) m (2 * σ) a ans r0 := by
      cases hw with
      | bad h => exact (nob h).elim
      | out h => rcases h with ⟨⟨_, rfl⟩, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> simp [Act.meets] at ha
      | did hd => exact ⟨_, hd⟩
    refine ⟨fun i r h6 h7 h8 => h3 i h6 h7 r h8, fun r hr => ?_, fun hst => ?_⟩
    · obtain rfl := Option.some.inj (hr.symm.trans h2)
      exact Bool.eq_false_iff.2 fun h => by rw [(hd.shape (words W.set t)).1.1 h] at ha; cases ha
    · by_cases hp : a.isPoll = true
      · exact hpw hp hst r0 ans h1 h2 h3 (by rw [h4]; exact hd) h5
      · obtain ⟨k', q, fp, s, cd, v, h6, -⟩ := W.stuck h2
        exact hd.no_wait ha (Bool.eq_false_iff.2 hp) h6
  · have hjC := hw.le
    exact .inl ⟨fin (fun i r h6 h7 h8 => h3 i h6 (by omega) r h8) fun _ => by have := (List.getElem?_eq_some_iff.1 h2).1; omega, fun i h _ => by omega⟩

/-- What every atomic of thread `t` in the phase was answered is within `bd`. -/
def Hyp.Tame (_ : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (bd : Fp → Nat → Prop) (t : Thread k) : Prop := ∀ {j m' c' : Nat} {r0 : Rec} {op : AtomOp} {p v' y : Nat} {fp : Fp}, I t ≤ j → j < n t → rnd (runs t) j = b → cc (runs t) j = 2 * σ → (runs t)[j]? = some r0 → Did (env k d t) m' c' (.atom op p v') [y] r0 → (env k d t).bytes (.sp .shared) 4 4 p = some fp → bd fp y

omit H in
theorem Bend.inv {e : Env Reg Loc} {bd : Fp → Nat → Prop} {cp : Tree → Tree} (h : Bend e bd cp) {T : Tree} {a : Act} {K : List Nat → Tree} (hT : .act a K = cp T) : ∃ K1, T = .act a K1 ∧ (a.ends = true → K = K1) ∧ (a.ends = false → ∀ as, (∀ op p v fp y, a = .atom op p v → e.bytes (.sp .shared) 4 4 p = some fp → as = [y] → bd fp y) → K as = cp (K1 as)) := by
  cases T with
  | done => rw [h.done] at hT; cases hT
  | more => rw [h.more] at hT; cases hT
  | tau T => rw [h.tau] at hT; cases hT
  | act a' K' =>
    obtain ⟨K2, h1, h2, h3⟩ := h.act a' K'
    rw [h1] at hT; cases hT
    exact ⟨K', rfl, h2, h3⟩
omit H in
theorem Bend.inv_tau {e : Env Reg Loc} {bd : Fp → Nat → Prop} {cp : Tree → Tree} (h : Bend e bd cp) {T T0 : Tree} (hT : .tau T0 = cp T) : ∃ T1, T = .tau T1 ∧ T0 = cp T1 := by
  cases T with
  | done => rw [h.done] at hT; cases hT
  | more => rw [h.more] at hT; cases hT
  | tau T => rw [h.tau] at hT; cases hT; exact ⟨T, rfl, rfl⟩
  | act a' K' => obtain ⟨K2, h1, -⟩ := h.act a' K'; rw [h1] at hT; cases hT

set_option maxHeartbeats 1000000 in
/-- **A lane's run.** -/
theorem Hyp.lane {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {e' : Nat → Env Reg Loc} {q : Nat} (heq : e' q = env k d t) {rd' : Nat → Loc → Prop} (hrd : ∀ l, IsB l → rd' q l → Rd k d runs G n Gx D c b σ R A x t l)
    {Q : List Eff → Tree → Prop} {N : Nat} {es : List Eff} {Tc : Tree} {bd : Fp → Nat → Prop} {cp : Tree → Tree} (hcp : Bend (env k d t) bd cp) (hbd : H.Tame bd t) (hL : Lw e' M rd' q Q N es Tc) : ∀ {T : Tree} {m j C : Nat}, Tc = cp T → Stood k d runs G n M Gx D c b σ I R A x H.Vs t T m j es C →
    ∃ N' ≤ N, ∃ es' T', Lw e' M rd' q Q N' es' (cp T') ∧ ∃ j' C', j ≤ j' ∧ C' + N' * (Qb + 1) ≤ C + N * (Qb + 1) ∧ ((Stood k d runs G n M Gx D c b σ I R A x H.Vs t T' m j' es' C' ∧ (cp T').rests ∧ Q es' (cp T')) ∨ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j' es' ∧ Ended runs n t j' ∧ mc (runs t) j' = m ∧ Few runs n t C') := by
  have W := H.ru.world
  have numB {M : Mem} {l : Loc} {ps y} (hM : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M) (h : (M l).get ps = some y) : IsB l := by
    have := hM l
    unfold Cell.get at h
    split at h
    · rename_i h'; rw [h'] at this; exact this.2.1
    · rename_i h'; rw [h'] at this; exact this.1
    · cases h
  induction hL with
  | @stop N es T hQ hr => intro T1 m j C hT h; subst hT; exact ⟨N, le_rfl, es, T1, .stop hQ hr, j, C, le_rfl, le_rfl, .inl ⟨h, hr, hQ⟩⟩
  | tau h ih => intro T1 m j C hT h'; obtain ⟨T2, rfl, hT2⟩ := hcp.inv_tau hT; obtain ⟨N', h1, es', T', g2, j', C', g3, g5, g4⟩ := ih hT2 ⟨h'.cur.tau, h'.log, h'.pol, let ⟨L, hv⟩ := h'.vis; ⟨L, hv.tau⟩⟩; exact ⟨N', by omega, es', T', g2, j', C', g3, by rw [Nat.succ_mul]; omega, g4⟩
  | @ld N es sp w m' a K fps vs he hv hr h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he
    rcases H.act_step hb h' rfl (by rw [Act.sure, he]; rfl) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .ld (heq ▸ he) hv hr h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hrd' : ∀ fp ∈ fps, ∀ l ∈ fp, Rd k d runs G n Gx D c b σ R A x t l ∧ ∀ x ∈ es, l ∉ x.locs := fun fp hf l hl => by
      obtain ⟨_, -, hw⟩ : ∃ y, _ ∧ M.word (polled es) fp = some y := by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
        obtain ⟨g1, g2⟩ := mapM_getElem? hv
        have g3 := g2 i
        rw [hi, Option.bind_some, List.getElem?_eq_getElem (by rw [g1]; exact (List.getElem?_eq_some_iff.1 hi).1)] at g3
        exact ⟨_, trivial, g3⟩
      obtain ⟨bs, g1, -⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
      obtain ⟨g2, g3⟩ := mapM_getElem? g1
      have g4 := g3 i
      rw [hi, Option.bind_some, List.getElem?_eq_getElem (by rw [g2]; exact (List.getElem?_eq_some_iff.1 hi).1)] at g4
      exact ⟨hrd l (numB H.mem g4) (hr fp hf l hl).1, (hr fp hf l hl).2⟩
    obtain ⟨rfl, hfed⟩ := H.load hc hb h3 h2 h7 h4 he hv hrd' h5 h6
    obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih (hK1 rfl _ nofun) ⟨h8, by simpa using h3.act h2 h5 h6 h7 rfl (.ld (by rw [he]; rfl)) hfed (by simp), h4.mono (by omega), hvs⟩
    exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @st N es sp w a vs K fps he hdj h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he
    rcases H.act_step hb h' rfl (by rw [Act.sure, he]; rfl) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .st (heq ▸ he) hdj h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hans : ans = [] := List.length_eq_zero_iff.1 h6.answers
    subst hans
    obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih (hK1 rfl _ nofun) ⟨h8, h3.act h2 h5 h6 h7 rfl (.st he hdj) trivial (by simp [Held]), (h4.mono (by omega)).app (by simp), hvs⟩
    exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @atom N es op a v' K fp he hv h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he
    rcases H.act_step hb h' rfl (by rw [Act.sure, he]; rfl) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .atom (heq ▸ he) hv h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hd := h6
    cases h6 with
    | atomNot h => rw [he] at h; cases h
    | @atom _ _ _ fp' w y he' hy =>
      rw [he] at he'; cases he'
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hv
      obtain ⟨hc1, hc2⟩ := h3.counts W
      have hcr := W.cr_eq (t := t) (i := j1)
      obtain ⟨e, hev⟩ := W.event h2 (show ownAt runs t j1 0 0 = some (.acc ⟨fp, atomOp op (v' % 2 ^ 32) w⟩) by simp [ownAt, h5, atomOp])
      have hat : AtomAt runs G n c b σ fp e := ⟨t, j1, op, _, w, hev, hc, hc1.trans hb.bars, by omega, h2, h5⟩
      obtain ⟨Sx, hS, hline, -⟩ := H.line hv0 hat
      obtain ⟨z, _, hz, hlt, -⟩ := hline.value W.adm e ((hS e).2 hat)
      have hw : w = .num z := by simpa [Exec.rv, Exec.acc?, hev, atomOp, Op.rv?] using hz
      subst hw
      have hyz : y = z := by rw [Loaded.eq hy]; exact Nat.mod_eq_of_lt hlt
      subst hyz
      obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih y hlt (hK1 rfl _ fun op' p' v'' fp' y' e1 e2 e3 => by cases e1; rw [he] at e2; cases e2; cases e3; exact hbd (by have := h3.le; omega) h2 (hc1.trans hb.bars) h7 h5 hd he) ⟨h8, h3.act h2 h5 hd h7 rfl (.atom he) trivial (by simpa [Held, Mem.all] using ⟨v0, hv0⟩), (h4.mono (by omega)).app (by simp), hvs⟩
      exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @pick N es o vs K hn h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rcases H.act_step hb h' rfl trivial nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .pick hn h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hd := h6
    cases h6 with
    | pick hg =>
      obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih _ hg (hK1 rfl _ nofun) ⟨h8, by simpa using h3.act h2 h5 hd h7 rfl .pick trivial (by simp), h4.mono (by omega), hvs⟩
      exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @mapa N es a r' y K hx h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at hx
    rcases H.act_step hb h' rfl (by rw [Act.sure, hx]; rfl) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .mapa (heq ▸ hx) h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hd := h6
    cases h6 with
    | mapaNot h => rw [hx] at h; cases h
    | mapa hg =>
      rw [hx] at hg; cases hg
      obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih (hK1 rfl _ nofun) ⟨h8, by simpa using h3.act h2 h5 hd h7 rfl (.mapa (by rw [hx]; rfl)) trivial (by simp), h4.mono (by omega), hvs⟩
      exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @mbInit N es a m' fp K he hm hp h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he
    rcases H.act_step hb h' rfl (by obtain ⟨_, h9, -⟩ := mbCount_some hm; rw [Act.sure, he, h9]; exact ⟨rfl, rfl⟩) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .mbInit (heq ▸ he) hm hp h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hans : ans = [] := List.length_eq_zero_iff.1 h6.answers
    subst hans
    obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih (hK1 rfl _ nofun) ⟨h8, h3.act h2 h5 h6 h7 rfl (.mbInit he hm) trivial (by simpa [Held, Mem.all] using hp), (h4.mono (by omega)).app (by simp), hvs⟩
    exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @expect N es a tx fp K he hm hx h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he
    rcases H.act_step hb h' rfl (by rw [Act.sure, he]; exact ⟨rfl, rfl⟩) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .expect (heq ▸ he) hm hx h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 h6.answers
    obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih y (hK1 rfl _ nofun) ⟨h8, h3.act h2 h5 h6 h7 rfl (.expect he hx) trivial (by simpa [Held, Mem.all] using hm), (h4.mono (by omega)).app (by simp), hvs⟩
    exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @copy N es dst src m' a ls ld fp K hls hld he hm hbb hv hr hp h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he hls hld
    rcases H.act_step hb h' rfl (by rw [Act.sure, Nat.mod_eq_of_lt (show m' < 2 ^ 32 by omega), hls, hld, he]; exact ⟨hm.1, rfl, rfl, rfl⟩) nofun with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .copy (heq ▸ hls) (heq ▸ hld) (heq ▸ he) hm hbb hv hr hp h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hans : ans = [] := List.length_eq_zero_iff.1 h6.answers
    subst hans
    obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih (hK1 rfl _ nofun) ⟨h8, h3.act h2 h5 h6 h7 rfl (.copy hls hld he hm) trivial (by simpa [Held, Mem.all] using ⟨hp, hbb, hv⟩), (h4.mono (by omega)).app (by simp), hvs⟩
    exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
  | @poll N es a fp K he hm hr h ih =>
    intro T1 m j C hT h'
    obtain ⟨K1, rfl, -, hK1⟩ := hcp.inv hT
    rw [heq] at he
    have hB := bytes_isB W.set he
    rcases H.act_step hb h' rfl (by rw [Act.sure, he]; rfl) (fun _ _ r1 ans1 g1 g2 g3 g4 g5 => H.poll_answers hc hb h'.log g1 g3 g2 (List.length_eq_zero_iff.1 g4.answers ▸ g4) g5 he (fun l hl => hm l hl) fun l hl => ⟨hrd l (hB l hl) (hr l hl).1, (hr l hl).2⟩) with ⟨h1, hfew⟩ | ⟨j1, r0, ans, h1, h2, h3, h4, h5, h6, h7, h8, hvs⟩
    · exact ⟨N + 1, le_rfl, es, .act _ K1, by rw [← hT]; exact .poll (heq ▸ he) hm hr h, j, C, le_rfl, le_rfl, .inr ⟨h'.log, h1, h'.cur.mc, hfew⟩⟩
    have hans : ans = [] := List.length_eq_zero_iff.1 h6.answers
    subst hans
    have hrec : ∃ v1 v2, r0 = ⟨[[.acc ⟨fp, .read (.strong .relaxed .cta) (.test (.parity false)) v1⟩], [.acc ⟨fp, .read (.strong .acquire .cta) (.wait (.parity false)) v2⟩]], []⟩ := by
      generalize ha0 : (0 : Nat) = p0 at h6
      cases h6 with
      | pollNot h => rw [he] at h; cases h
      | poll h => rw [he] at h; cases h; subst ha0; exact ⟨_, _, rfl⟩
    obtain ⟨v1, v2, rfl⟩ := hrec
    have hnw : ∀ w l, ¬WriteAt d runs G n w l t j1 := fun w l h => h.into W h5 (R := fun _ => False) (.did (a := .poll a 0) (h7 ▸ h6) trivial)
    have hpol := H.poll_ok hc hb h3 h2 h7 h4 (bytes_ne he) (fun l hl => hm l hl) (fun l hl => ⟨hrd l (hB l hl) (hr l hl).1, (hr l hl).2⟩) h5 hnw
    obtain ⟨N', g1, es', T', g2, j', C', g3, g5, g4⟩ := ih (hK1 rfl _ nofun) ⟨h8, h3.act h2 h5 h6 h7 rfl (.poll he) (fun fp' h' l hl => by rw [he] at h'; cases h'; exact hrd l (hB l hl) (hr l hl).1) (by simpa [Held, Mem.all] using hm), hpol, hvs⟩
    exact ⟨N', by omega, es', T', g2, j', C', by omega, by rw [Nat.succ_mul]; omega, g4⟩
end
end Lachesis.TopK
