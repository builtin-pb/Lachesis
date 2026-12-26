import Kernels.TopK.Wait
import Kernels.TopK.MbVal

/-! # A wait at an mbarrier that a phase may come to returns -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat}

/-- Where all writes at its bytes are told of, an mbarrier that all has been asked of is one of one arrival. -/
theorem Armed.one' {Past Later : E → Prop} {fp : Fp} {cnt : MbCount} {w a : E} (hA : Armed G Past Later c fp cnt w a) (hne : fp ≠ []) (hall : ∀ l ∈ fp, ∀ w', G.Writes w' → G.In w' l → Past w') :
    ∃ tx, OneMb G fp w tx ∧ IsExp G fp tx a ∧ (0 < tx → ∃ s, IsSig G fp tx s) := by
  obtain ⟨t1, i1, v1, tx, hae, hap, -, -, hwa, h⟩ := hA.arr
  obtain ⟨t0, i0, hwe⟩ := hA.ev
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hne
  have expw {e} (he : IsExp G fp tx e) : G.Writes e ∧ G.In e l0 := by obtain ⟨_, _, _, h⟩ := he; exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp [Exec.In, Exec.fp, h, Ev.fp, hl0]⟩
  have sigw {e} (he : IsSig G fp tx e) : G.Writes e ∧ G.In e l0 := by obtain ⟨_, _, h⟩ := he; exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Access.signal], by simp [Exec.In, Exec.fp, h, Access.signal, hl0]⟩
  have expi {e} (he : IsExp G fp tx e) : ¬G.IsInit e ∧ e ≠ w := by obtain ⟨_, _, _, hx⟩ := he; exact ⟨not_init_own hx, by rintro rfl; rw [hx] at hwe; simp at hwe⟩
  have sigi {e} (he : IsSig G fp tx e) : ¬G.IsInit e ∧ e ≠ w ∧ e ≠ a := by obtain ⟨_, _, hx⟩ := he; exact ⟨(by rintro ⟨_, _, h'⟩; rw [hx] at h'; cases h'), (by rintro rfl; rw [hx] at hwe; cases hwe), (by rintro rfl; rw [hx] at hae; cases hae)⟩
  have ha : IsExp G fp tx a := ⟨_, _, _, hae⟩
  rcases h with ⟨rfl, h⟩ | ⟨s, j, v2, ij, hs, -, hsp, -, hws, h1, h2, h⟩
  · have nos : ∀ e, ¬IsSig G fp 0 e := fun e he => by
      obtain ⟨g1, g2, g3⟩ := sigi he
      rcases h l0 hl0 e (hall l0 hl0 e (sigw he).1 (sigw he).2) (sigw he).1 (sigw he).2 with h | h | h
      · exact g1 h
      · exact g2 h
      · exact g3 h
    have one : ∀ e, IsExp G fp 0 e → e = a := fun e he => by
      obtain ⟨g1, g2⟩ := expi he
      rcases h l0 hl0 e (hall l0 hl0 e (expw he).1 (expw he).2) (expw he).1 (expw he).2 with h | h | h
      · exact (g1 h).elim
      · exact (g2 h).elim
      · exact h
    refine ⟨0, ⟨hne, ⟨_, _, _, hwe, fun _ => hA.one⟩, by norm_num, fun l hl e h1 h2 => ?_, fun e e' h1 h2 => (one e h1).trans (one e' h2).symm, fun e _ h1 _ => (nos e h1).elim, fun e h1 => (nos e h1).elim, fun e he => ?_⟩, ha, by simp⟩
    · rcases h l hl e (hall l hl e h1 h2) h1 h2 with h | h | rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ha))
    · obtain rfl := one e (he.resolve_right (nos e)); exact hwa
  · have hsig : IsSig G fp tx s := ⟨_, _, hs⟩
    have one : ∀ e, IsExp G fp tx e → e = a := fun e he => by
      obtain ⟨g1, g2⟩ := expi he
      rcases h l0 hl0 e (hall l0 hl0 e (expw he).1 (expw he).2) (expw he).1 (expw he).2 with h | h | h | rfl
      · exact (g1 h).elim
      · exact (g2 h).elim
      · exact h
      · obtain ⟨_, _, _, h⟩ := he; rw [hs] at h; cases h
    have ones : ∀ e, IsSig G fp tx e → e = s := fun e he => by
      obtain ⟨g1, g2, g3⟩ := sigi he
      rcases h l0 hl0 e (hall l0 hl0 e (sigw he).1 (sigw he).2) (sigw he).1 (sigw he).2 with h | h | h | h
      · exact (g1 h).elim
      · exact (g2 h).elim
      · exact (g3 h).elim
      · exact h
    refine ⟨tx, ⟨hne, ⟨_, _, _, hwe, fun _ => hA.one⟩, ⟨h1.le, h2⟩, fun l hl e h3 h4 => ?_, fun e e' h3 h4 => (one e h3).trans (one e' h4).symm, fun e e' h3 h4 => (ones e h3).trans (ones e' h4).symm, fun _ _ => h1, fun e he => ?_⟩, ha, fun _ => ⟨s, hsig⟩⟩
    · rcases h l hl e (hall l hl e h3 h4) h3 h4 with h | h | rfl | rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ha))
      · exact .inr (.inr (.inr hsig))
    · rcases he with he | he
      · obtain rfl := one e he; exact hwa
      · obtain rfl := ones e he; exact hws

section
variable (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- **A wait at an mbarrier in a phase**: the last writes there would let it go on. -/
theorem Hyp.poll_answers {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {rd : Loc → Prop} {j : Nat} {es : List Eff} (hL : Log d runs G n M (Past runs G c b σ) rd t (I t) (2 * σ) j es) (hj : j ≤ n t)
    (hq : ∀ i, j ≤ i → i < n t → ∀ r', (runs t)[i]? = some r' → Quiet r') {r0 : Rec} (hr : (runs t)[n t]? = some r0) {p : Nat} {ans : List Nat} (hd : Did (env k d t) (mc (runs t) (n t)) (2 * σ) (.poll p 0) ans r0) (hcc : cc (runs t) (n t) = 2 * σ) {mb : Fp}
    (hby : (env k d t).mbar (.sp .shared) p = some mb) (harm : ∀ l ∈ mb, M l = .armed mb) (hrd : ∀ l ∈ mb, Rd k d runs G n Gx D c b σ R A x t l ∧ ∀ y ∈ es, l ∉ y.locs) : False := by
  have W := H.ru.world
  obtain ⟨hc1, hc2⟩ := hL.counts W
  have hbar : rnd (runs t) (n t) = b := by
    have := hb.bars
    rw [(quiet_same hq _ hj le_rfl).1, hc1]; assumption
  have hcr := W.cr_eq (t := t) (i := n t)
  have hrec : ∃ v1 v2, r0 = ⟨[[.acc ⟨mb, .read (.strong .relaxed .cta) (.test (.parity false)) v1⟩], [.acc ⟨mb, .read (.strong .acquire .cta) (.wait (.parity false)) v2⟩]], []⟩ := by
    generalize ha0 : (0 : Nat) = p0 at hd
    cases hd with
    | pollNot h => rw [hby] at h; cases h
    | poll h => rw [hby] at h; cases h; subst ha0; exact ⟨_, _, rfl⟩
  obtain ⟨v1, v2, rfl⟩ := hrec
  have hne := bytes_ne hby
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hne
  -- every write there is past
  have past : ∀ l ∈ mb, ∀ w', G.Writes w' → G.In w' l → Past runs G c b σ w' := by
    intro l hl w' h1 h2
    by_cases hi : G.IsInit w'
    · exact .inl hi
    obtain ⟨hR, hes⟩ := hrd l hl
    obtain ⟨u, i, hw⟩ := W.write_at h1 h2 hR.1.byte hi
    have hin := hw.of.2
    have hrow : rw_ k u.1 = rw_ k c := by
      obtain ⟨v, o, rfl⟩ := bytes_shared W.set hby l hl
      rcases (hw.reach W hR.1.byte).rowOf W.set hR.1.byte with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
      · cases h
      · cases h
      · simp only [rowOf, Option.some.injEq] at h; rw [← h, hc]
    have old (h : Old k runs c b σ u i) : Past runs G c b σ w' := .inr ⟨u, i, hw.of.1, h⟩
    have nobar : ¬(StepOut.isBar ⟨[[.acc ⟨mb, .read (.strong .relaxed .cta) (.test (.parity false)) v1⟩], [.acc ⟨mb, .read (.strong .acquire .cta) (.wait (.parity false)) v2⟩]], []⟩ = true) := by simp [StepOut.isBar]
    rcases Nat.lt_trichotomy (cr (runs u) i) σ with h3 | h3 | h3
    · exact old (.inr ⟨hrow, h3⟩)
    · by_cases hu : u.1.val = c
      swap
      · exact (hR.1.others u i w' hrow hu h3 hw).elim
      rcases Nat.lt_trichotomy (rnd (runs u) i) b with h4 | h4 | h4
      · exact old (.inl ⟨hu, h4⟩)
      · exfalso
        obtain ⟨hI, -, -, -, -, -, -, -, ⟨h | h, -⟩ | ⟨h, -⟩⟩ := H.writes hR.1.byte hw hu h4 h3
        · exact hR.2.1 h
        · exact hR.2.2.1 h
        by_cases hut : u = t
        swap
        · exact hR.2.2.2 u hu hut h
        subst hut
        by_cases hij : i < j
        · obtain ⟨y, h5, h6⟩ := hL.wrote W hw hI hij; exact hes y h5 h6
        · obtain ⟨r', hr'⟩ : ∃ r, (runs u)[i]? = some r := by cases hw <;> exact ⟨_, ‹_›⟩
          exact hw.into W hr' (R := fun _ => False) (.quiet (hq i (by omega) hin r' hr'))
      · exfalso
        obtain ⟨i0, h5, h6, _, _, _, _, _, r', -, -, -, -, -, -, h7, h8⟩ := W.bar_all (t := t) (t' := u) (Fin.ext (by rw [hc, hu])) hin.le h4
        rcases Nat.lt_or_eq_of_le h5 with h9 | rfl
        · have := rnd_lt h7 h8 h9; omega
        · rw [hr] at h7; cases h7; exact nobar h8
    · exfalso
      obtain ⟨_, _, _, -, -, -, hall⟩ := W.round_all hin.le h3
      obtain ⟨i0, r', _, _, h5, h6, h7, h8, -, -⟩ := hall t (by rw [hrow, hc])
      rcases Nat.lt_or_eq_of_le h5 with h9 | rfl
      · have := count_lt (p := fun r => isArr r || isAwait r) h6 (by simp [h7]) h9
        change cc _ _ < cc _ _ at this; omega
      · rw [hr] at h6; cases h6; simp [isArr] at h7
  have hcell := H.mem l0
  rw [harm l0 hl0] at hcell
  obtain ⟨cnt, w0, a0, -, hA⟩ := hcell
  obtain ⟨tx, O, hea, hsg⟩ := hA.one' hne past
  obtain ⟨k', q, fp, s, cd, v, h1, -, -, h2⟩ := W.stuck hr
  rcases k' with _ | _ | k' <;> rcases q with _ | q <;> simp at h1
  obtain ⟨rfl, -, rfl, rfl⟩ := h1
  exact h2 (.mbar ⟨1, 1, 1, 0⟩) rfl (fun w l hl hw => O.last W.adm hea hsg hl hw.1 hw.2.1 hw.2.2) (by simp [Cond.eval])
end
end Lachesis.TopK
