import Kernels.TopK.Run

/-! # A warp goes along its trees; a lane that stopped is thought to go on

What a stopped lane would have done is added to its log: its atomics after all that were done, `V` the words as they stand.
-/

namespace Lachesis.TopK
open Front Exec Phased World Classical

/-- The atomics of a list of effects done one after another, on words that stand at `V`. -/
inductive Vrun : (Fp → Nat) → List Eff → (Fp → Nat) → Prop
  | nil {V} : Vrun V [] V
  | tick {V V' fp op a es} (h : Vrun (Function.update V fp (op.apply (V fp) [a] % 2 ^ 32)) es V') : Vrun V (.tick fp op a (V fp) :: es) V'
  | other {V V' y es} (hy : ∀ fp op a x, y ≠ .tick fp op a x) (h : Vrun V es V') : Vrun V (y :: es) V'

theorem Vrun.append {V V' V'' : Fp → Nat} {es es' : List Eff} (h : Vrun V es V') (h' : Vrun V' es' V'') : Vrun V (es ++ es') V'' := by
  induction h with
  | nil => exact h'
  | tick _ ih => exact .tick (ih h')
  | other hy _ ih => exact .other hy (ih h')

theorem Vrun.chain {V V' : Fp → Nat} {es : List Eff} (h : Vrun V es V') (fp : Fp) : Chain (V fp) (ticksAt fp es) (V' fp) := by
  induction h with
  | nil => rfl
  | @tick V V' fp' op a es _ ih =>
    by_cases hf : fp' = fp
    · subst hf
      simp only [ticksAt, List.filterMap_cons, ite_true]
      rw [Function.update_self] at ih
      exact ⟨rfl, ih⟩
    · simp only [ticksAt, List.filterMap_cons, hf, ite_false]
      rw [Function.update_of_ne (Ne.symm hf)] at ih; exact ih
  | @other V V' y es hy _ ih =>
    have : ticksAt fp (y :: es) = ticksAt fp es := by
      cases y <;> first | rfl | exact (hy _ _ _ _ rfl).elim
    rw [this]; exact ih

theorem ticksAt_append (fp : Fp) (es es' : List Eff) : ticksAt fp (es ++ es') = ticksAt fp es ++ ticksAt fp es' := by simp [ticksAt, List.filterMap_append]

/-- **A lane can always go on**, its atomics told what the words hold. -/
theorem Lw.finish {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {t : Nat} {Q : List Eff → Tree → Prop} {N : Nat} {es : List Eff} {T : Tree} (h : Lw e M rd t Q N es T) :
    ∀ {V : Fp → Nat}, (∀ fp, V fp < 2 ^ 32) → ∃ ex T' V', Q (es ++ ex) T' ∧ T'.rests ∧ Vrun V ex V' ∧ ∀ fp, V' fp < 2 ^ 32 := by
  have add {es : List Eff} {y : List Eff} {V : Fp → Nat} (hy : ∀ z ∈ y, ∀ fp op a x, z ≠ .tick fp op a x) (h : ∃ ex T' V', Q (es ++ y ++ ex) T' ∧ T'.rests ∧ Vrun V ex V' ∧ ∀ fp, V' fp < 2 ^ 32) :
      ∃ ex T' V', Q (es ++ ex) T' ∧ T'.rests ∧ Vrun V ex V' ∧ ∀ fp, V' fp < 2 ^ 32 := by
    obtain ⟨ex, T', V', h1, h2, h3, h4⟩ := h
    refine ⟨y ++ ex, T', V', by rwa [← List.append_assoc], h2, ?_, h4⟩
    clear h1
    induction y with
    | nil => exact h3
    | cons z y ih => exact .other (hy z (.head _)) (ih fun z hz => hy z (.tail _ hz))
  induction h with
  | @stop n es T h hr => intro V hV; exact ⟨[], T, V, by simpa using h, hr, .nil, hV⟩
  | tau _ ih => exact ih
  | ld _ _ _ _ ih => exact ih
  | st _ _ _ ih => intro V hV; exact add (by simp) (ih hV)
  | @atom n es op a v K fp he hv _ ih =>
    intro V hV
    obtain ⟨ex, T', V', h1, h2, h3, h4⟩ := ih (V fp) (hV fp) (V := Function.update V fp (op.apply (V fp) [v % 2 ^ 32] % 2 ^ 32)) fun fp' => by
      by_cases h : fp' = fp
      · subst h; rw [Function.update_self]; exact Nat.mod_lt _ (by norm_num)
      · rw [Function.update_of_ne h]; exact hV fp'
    exact ⟨_ :: ex, T', V', by rw [List.append_assoc] at h1; exact h1, h2, .tick h3, h4⟩
  | pick hn _ ih => intro V hV; obtain ⟨x, hx⟩ := hn; exact ih x hx hV
  | mapa _ _ ih => exact ih
  | mbInit _ _ _ _ ih => intro V hV; exact add (by simp) (ih hV)
  | expect _ _ _ _ ih => intro V hV; exact add (by simp) (ih 0 hV)
  | copy _ _ _ _ _ _ _ _ _ ih => intro V hV; exact add (by simp) (ih hV)
  | poll _ _ _ _ ih => intro V hV; exact add (by simp) (ih hV)

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- A record that is no meeting is no barrier's. -/
theorem World.no_sync (W : World k d T0 runs G n) {t : Thread k} {i : Nat} {r : Rec} (hr : (runs t)[i]? = some r) (h9 : isMeet r = false) : r.isBar = false ∧ isArr r = false := by
  rcases W.desc hr with h | h | h | h
  · exact ⟨h.shape.2.2.2, h.shape.2.1⟩
  · obtain ⟨g1, g2, -, g4⟩ := h.shape (words W.set t)
    exact ⟨Bool.eq_false_iff.2 (fun h' => by obtain ⟨s, rfl⟩ := g4.1 h'; rw [g1.2 rfl] at h9; cases h9), Bool.eq_false_iff.2 (fun h' => by obtain ⟨s, rfl⟩ := g2.1 h'; rw [g1.2 rfl] at h9; cases h9)⟩
  · subst h; exact ⟨rfl, rfl⟩
  · exact ⟨h.shape.2.2.2, h.shape.2.1⟩

/-- Thread `t` has stopped: what is left of it are quiet records, and it comes to no meeting from the `m`-th on. -/
structure Dead (runs : Thread k → List Rec) (n : Thread k → Nat) (b σ : Nat) (t : Thread k) (j m : Nat) : Prop where
  quiet : ∀ i r, j ≤ i → i < n t → (runs t)[i]? = some r → Quiet r
  met : ∀ i r, i ≤ n t → (runs t)[i]? = some r → isMeet r = true → mc (runs t) i < m
  out : ∀ r, (runs t)[n t]? = some r → rnd (runs t) (n t) = b → cr (runs t) (n t) = σ → r.isBar = false ∧ isArr r = false

/-- A lane with the log `es`, that stands at `T`; or, stopped, is thought to have gone there, `ex` what it is thought to have done. -/
inductive Hyp.LaneAt (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (t : Thread k) (T : Tree) (m : Nat) (es ex : List Eff) (C : Nat) : Prop
  | live {j} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) (h : Stood k d runs G n M Gx D c b σ I R A x H.Vs t T m j es C) (hx : ex = [])
  | gone {j es0} (h : es = es0 ++ ex) (hl : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es0) (hd : Dead runs n b σ t j m) (hs : ¬Stall runs n) (hk : Few runs n t C)

theorem Hyp.LaneAt.mono {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {t : Thread k} {T : Tree} {m C C' : Nat} {es ex : List Eff} (hC : C ≤ C') (h : H.LaneAt t T m es ex C) : H.LaneAt t T m es ex C' := by
  cases h with
  | live hb h hx => exact .live hb ⟨h.cur.mono hC, h.log, h.pol, h.vis⟩ hx
  | gone h hl hd hs hk => exact .gone h hl hd hs (hk.mono hC)

/-- A lane at the bent tree `Tc`: at the tree that it is bent from; or stopped, wherever it is thought to have gone. -/
inductive Hyp.LaneC (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (cp : Tree → Tree) (t : Thread k) (Tc : Tree) (m : Nat) (es ex : List Eff) (C : Nat) : Prop
  | on {T} (hT : Tc = cp T) (h : H.LaneAt t T m es ex C)
  | off (h : ∀ T, H.LaneAt t T m es ex C) (h' : ∃ j es0, es = es0 ++ ex ∧ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es0 ∧ Dead runs n b σ t j m ∧ ¬Stall runs n ∧ Few runs n t C)

theorem Hyp.LaneC.gone {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {cp : Tree → Tree} {t : Thread k} {Tc : Tree} {m C j : Nat} {es ex es0 : List Eff} (h : es = es0 ++ ex) (hl : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es0) (hd : Dead runs n b σ t j m) (hs : ¬Stall runs n) (hk : Few runs n t C) : H.LaneC cp t Tc m es ex C :=
  .off (fun _ => .gone h hl hd hs hk) ⟨_, _, h, hl, hd, hs, hk⟩
theorem Hyp.LaneC.mono {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {cp : Tree → Tree} {t : Thread k} {Tc : Tree} {m C C' : Nat} {es ex : List Eff} (h : H.LaneC cp t Tc m es ex C) (hC : C ≤ C') : H.LaneC cp t Tc m es ex C' := by
  rcases h with ⟨hT, h⟩ | ⟨-, _, _, h, hl, hd, hs, hk⟩
  · exact .on hT (h.mono hC)
  · exact .gone h hl hd hs (hk.mono hC)

theorem Dead.mono {t : Thread k} {j m m' : Nat} (h : Dead runs n b σ t j m) (hm : m ≤ m') : Dead runs n b σ t j m' := ⟨h.quiet, fun i r h1 h2 h3 => (h.met i r h1 h2 h3).trans_le hm, h.out⟩

/-- The thread `q` of block `c`. -/
def th (W : Setup k d) (c : Fin k.nctas) (q : Nat) : Thread k := (c, ⟨q % 1024, lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) W.nthreads.symm⟩)

theorem th_val (W : Setup k d) {c : Fin k.nctas} {q : Nat} (hq : q < 1024) : (th W c q).2.val = q := Nat.mod_eq_of_lt hq
theorem th_self (W : Setup k d) {t : Thread k} : th W t.1 t.2.val = t := Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt (W.tid t)))

theorem th_of (W : Setup k d) {t : Thread k} {c : Fin k.nctas} (hc : t.1.val = c) : t = th W c t.2.val := Prod.ext (Fin.ext hc) (Fin.ext (Nat.mod_eq_of_lt (W.tid t)).symm)

/-- What some lanes are thought to have done, in one line. -/
def Thought (V : Fp → Nat) (ex : Nat → List Eff) (qs : List Nat) (V' : Fp → Nat) : Prop := (∀ fp, V' fp < 2 ^ 32) ∧ ∃ W, Vrun V W V' ∧ ∀ fp, (ticksAt fp W).Perm (qs.flatMap fun q => ticksAt fp (ex q))

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- A lane's run, that is thought to go on where it stops. -/
theorem Hyp.lane_on {t : Thread k} (hc : t.1 = c) {e' : Nat → Env Reg Loc} {q : Nat} (heq : e' q = env k d t) {rd' : Nat → Loc → Prop} (hrd : ∀ l, IsB l → rd' q l → Rd k d runs G n Gx D c b σ R A x t l)
    {Q : List Eff → Tree → Prop} {bd : Fp → Nat → Prop} {cp : Tree → Tree} (hcp : Bend (env k d t) bd cp) (hbd : H.Tame bd t) {N : Nat} {es ex : List Eff} {T : Tree} (hL : Lw e' M rd' q Q N es T) {m : Nat} {V : Fp → Nat} (hV : ∀ fp, V fp < 2 ^ 32) {C : Nat} (hS : H.LaneC cp t T m es ex C) :
    ∃ es' ex' T' V', Q es' T' ∧ T'.rests ∧ H.LaneC cp t T' m es' (ex ++ ex') (C + N * (Qb + 1)) ∧ Vrun V ex' V' ∧ ∀ fp, V' fp < 2 ^ 32 := by
  have go (hg : ∃ j es0, es = es0 ++ ex ∧ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es0 ∧ Dead runs n b σ t j m ∧ ¬Stall runs n ∧ Few runs n t C) :
      ∃ es' ex' T' V', Q es' T' ∧ T'.rests ∧ H.LaneC cp t T' m es' (ex ++ ex') (C + N * (Qb + 1)) ∧ Vrun V ex' V' ∧ ∀ fp, V' fp < 2 ^ 32 := by
    obtain ⟨j, es0, h, hl, hd, hs, hk⟩ := hg
    obtain ⟨ex', T', V', h1, h2, h3, h4⟩ := hL.finish hV
    exact ⟨_, ex', T', V', h1, h2, .gone (by rw [h, List.append_assoc]) hl hd hs (hk.mono (by omega)), h3, h4⟩
  rcases hS with @⟨T1, hT1, hS⟩ | ⟨-, hg⟩
  swap
  · exact go hg
  cases hS with
  | gone h hl hd hs hk => exact go ⟨_, _, h, hl, hd, hs, hk⟩
  | @live j hb h hx =>
    subst hx
    obtain ⟨N', -, es', T', h1, j', C', h2, hC, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, hk⟩⟩ := H.lane (by rw [hc]) hb heq hrd hcp hbd hL hT1 h
    · exact ⟨es', [], cp T', V, h5, h4, .on rfl (.live hb ⟨h3.cur.mono (by omega), h3.log, h3.pol, h3.vis⟩ rfl), .nil, hV⟩
    · obtain ⟨ex', T', V', g5, g6, g7, g8⟩ := h1.finish hV
      refine ⟨_, ex', T', V', g5, g6, .gone rfl h3 ⟨h4.quiet, fun i r hi hr hm => ?_, fun r hr _ _ => ?_⟩ h4.safe (hk.mono (by omega)), g7, g8⟩
      swap
      · exact H.ru.world.no_sync hr (h4.half r hr)
      have hij : i < j' := by
        by_contra hn
        rcases Nat.lt_or_eq_of_le hi with h9 | rfl
        · have := (h4.quiet i r (by omega) h9 hr).shape.1; rw [hm] at this; cases this
        · rw [h4.half r hr] at hm; cases hm
      have := count_lt (p := isMeet) hr hm hij
      change mc _ _ < mc _ _ at this; omega

/-- **The lanes of a warp, one after another.** -/
theorem Hyp.lanes_on (hw : w < 32) {e' : Nat → Env Reg Loc} (heq : ∀ q < 1024, e' q = env k d (th H.ru.world.set c q)) {rd' : Nat → Loc → Prop} (hrd : ∀ q < 1024, ∀ l, IsB l → rd' q l → Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q) l)
    {bd : Fp → Nat → Prop} {cp : Nat → Tree → Tree} (hcp : ∀ q < 1024, Bend (env k d (th H.ru.world.set c q)) bd (cp q)) (hbd : ∀ q < 1024, H.Tame bd (th H.ru.world.set c q)) {P : Nat → List Eff → Tree → Prop} {N m C : Nat} {es ex : Nat → List Eff} {Tr : Nat → Tree} (hL : ∀ q < 32, Lw e' M rd' (32 * w + q) (P q) N (es (32 * w + q)) (Tr (32 * w + q))) (hS : ∀ q < 32, H.LaneC (cp (32 * w + q)) (th H.ru.world.set c (32 * w + q)) (Tr (32 * w + q)) m (es (32 * w + q)) (ex (32 * w + q)) C) :
    ∀ u ≤ 32, ∀ {V : Fp → Nat}, (∀ fp, V fp < 2 ^ 32) → ∃ (es' ex' : Nat → List Eff) (Tr' : Nat → Tree) (V' : Fp → Nat), (∀ q < u, P q (es' (32 * w + q)) (Tr' (32 * w + q)) ∧ (Tr' (32 * w + q)).rests ∧ H.LaneC (cp (32 * w + q)) (th H.ru.world.set c (32 * w + q)) (Tr' (32 * w + q)) m (es' (32 * w + q)) (ex (32 * w + q) ++ ex' (32 * w + q)) (C + N * (Qb + 1))) ∧
      Thought V ex' ((List.range u).map (32 * w + ·)) V' := by
  intro u
  induction u with
  | zero => intro _ V hV; exact ⟨es, ex, Tr, V, by simp, hV, [], .nil, by simp [ticksAt]⟩
  | succ u ih =>
    intro hu V hV
    obtain ⟨es1, ex1, Tr1, V1, h1, h2, W1, h3, h4⟩ := ih (by omega) hV
    obtain ⟨es2, ex2, T2, V2, h5, h6, h7, h8, h9⟩ := H.lane_on rfl (heq (32 * w + u) (by omega)) (hrd (32 * w + u) (by omega)) (hcp _ (by omega)) (hbd _ (by omega)) (hL u (by omega)) h2 (hS u (by omega))
    refine ⟨Function.update es1 (32 * w + u) es2, Function.update ex1 (32 * w + u) ex2, Function.update Tr1 (32 * w + u) T2, V2, fun q hq => ?_, h9, W1 ++ ex2, h3.append h8, fun fp => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h1 q hq
      · rw [Function.update_self, Function.update_self, Function.update_self]; exact ⟨h5, h6, h7⟩
    · rw [ticksAt_append, List.range_succ, List.map_append, List.flatMap_append]
      refine List.Perm.append ((h4 fp).trans (List.Perm.of_eq ?_)) (by simp)
      refine List.flatMap_congr fun q hq => ?_
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      rw [Function.update_of_ne (by have := List.mem_range.1 hq'; omega)]
end
end Lachesis.TopK
