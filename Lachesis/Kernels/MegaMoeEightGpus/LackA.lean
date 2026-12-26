import Kernels.MegaMoeEightGpus.LackT
import Kernels.MegaMoeEightGpus.OthersG
import Kernels.MegaMoeEightGpus.OthersR
import Kernels.MegaMoeEightGpus.StageS
import Kernels.MegaMoeEightGpus.Epi2

/-! # What a warp that has stopped has done, and what a mate of its lacks

A warp elects one lane, always the same. If that lane has not made its `n`-th arrival behind a wait, then it stands before it, or meets its warp there for ever; so a lane of its warp rests that has not met behind that arrival either (`lacks`). And no lane goes on past a meeting to which a mate does not come (`Rests.ahead`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

theorem cntL_nil {st : Nat → State} : ∀ i, cntL [] st i = 0
  | 0 => rfl
  | i + 1 => by rw [cntL, cntL_nil i]; rfl
theorem cntL_one {st : Nat → State} (K i : Nat) : cntL [K] st i = cnt st K i := by rw [Epi.cntL_cons (by simp), cntL_nil, Nat.add_zero]
theorem cntL_le {st st' : Nat → State} {i j : Nat} : ∀ {L : List Nat}, L.Nodup → (∀ K ∈ L, cnt st K i ≤ cnt st' K j) → cntL L st i ≤ cntL L st' j
  | [], _, _ => by rw [cntL_nil]; exact Nat.zero_le _
  | K :: L, h, h1 => by
    rw [List.nodup_cons] at h
    rw [Epi.cntL_cons h.1, Epi.cntL_cons h.1]
    exact Nat.add_le_add (h1 K (.head _)) (cntL_le h.2 fun K' h' => h1 K' (.tail _ h'))
theorem weigh_map {st : Nat → State} {x : Int} (i : Nat) : ∀ {L : List Nat}, L.Nodup → weigh st (L.map (·, x)) i = x * cntL L st i
  | [], _ => by rw [cntL_nil]; simp [weigh]
  | K :: L, h => by
    rw [List.nodup_cons] at h
    have := weigh_map i (st := st) (x := x) h.2
    simp only [weigh, List.map_cons, List.sum_cons] at this ⊢
    rw [show (List.map (fun x_1 : Nat × Int => x_1.2 * (cnt st x_1.1 i : Int)) (L.map (·, x))).sum = x * cntL L st i from this, Epi.cntL_cons h.1]; push_cast; ring
theorem weigh_vs {st : Nat → State} {Ls Bs : List Nat} (h : Ls.Nodup) (h' : Bs.Nodup) (i : Nat) : weigh st (vs Ls Bs) i = cntL Ls st i - cntL Bs st i := by
  have h1 := weigh_map i (st := st) (x := 1) h
  have h2 := weigh_map i (st := st) (x := -1) h'
  simp only [weigh, vs, List.map_append, List.sum_append] at h1 h2 ⊢
  rw [h1, h2]; ring

namespace World
/-- What a table says where a thread stands. -/
theorem vs_at {m : Nat} {X : List (Nat × Nat)} {Ls Bs : List Nat} {l : List (Nat × Nat × Int)} (ok : tabX m X l (vs Ls Bs) = true) (nL : Ls.Nodup) (nB : Bs.Nodup) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) {x : Int} (h : tab l (W.pc t i) = some x) (hl : W.pc t i < 6503 := by omega) :
    (cntL Ls (W.st t) i : Int) - cntL Bs (W.st t) i = x := (weigh_vs nL nB i).symm.trans (potX_at (tabX_all ok) hm hX hi hp hl h)

/-- **What a warp's line makes of a lane that has stopped**: it has been at the lines `Ls` for the time after `n`, or somebody of its warp stands who has been at the lines `Bs` behind them no more often than `n + d`. -/
theorem lacks (S : W.Stopped) {m d : Nat} {X : List (Nat × Nat)} {Ls Bs : List Nat} {l : List (Nat × Nat × Int)} (ok : tabX m X l (vs Ls Bs) = true ∧ overOk m d l = true) (nL : Ls.Nodup) (nB : Bs.Nodup) (tB : ∀ K ∈ Bs, together K = true ∧ 24 ≤ K ∧ K < 6503) (hm : m.testBit (2 * wp u + rk u) = true) (hX : W.Shuns u X) (n : Nat) :
    (∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ Ls ∧ cntL Ls (W.st u) i = n) ∨ ∃ v i, Mate u v ∧ W.Stands v i ∧ cntL Bs (W.st v) i ≤ n + d := by
  have go : ∀ {i}, i < (W.runs u).length → W.Past u i → 24 ≤ W.pc u i ∧ W.pc u i < 6503 → ((line (W.pc u i)).2.mask.isSome ∨ W.pc u i ∈ standLs) →
      (∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ Ls ∧ cntL Ls (W.st u) i = n) ∨ cntL Bs (W.st u) i ≤ n + d := fun {i} hi hp h24 h2 => by
    have hr := role hi hp h24
    have h3 := List.all_eq_true.1 ok.2 _ (List.mem_range.2 ((W.way u).pc_lt hi))
    simp only [Bool.or_eq_true] at h3
    rcases h3 with (h3 | h3) | h3
    · exfalso
      have := congrArg (Nat.testBit · (2 * wp u + rk u)) (Nat.beq_eq.symm ▸ h3 : Nat.land (roleAt (W.pc u i)) m = 0)
      rw [show Nat.land (roleAt (W.pc u i)) m = roleAt (W.pc u i) &&& m from rfl] at this
      simp only [Nat.testBit_and, hr, hm, Nat.zero_testBit] at this
      exact absurd this (by simp)
    · exfalso
      rw [Bool.not_eq_true', Bool.or_eq_false_iff] at h3
      rcases h2 with h2 | h2
      · rw [show (line (W.st u i).pc).2.mask.isSome = true from h2] at h3; cases h3.1
      · have : standLs.any (Nat.beq (W.pc u i)) = true := List.any_eq_true.2 ⟨_, h2, Nat.beq_refl _⟩
        rw [show standLs.any (Nat.beq (W.st u i).pc) = true from this] at h3; cases h3.2
    · cases hx : tab l (W.pc u i) with
      | none => rw [show tab l (W.st u i).pc = none from hx] at h3; cases h3
      | some x =>
        rw [show tab l (W.st u i).pc = some x from hx] at h3
        have h3 := of_decide_eq_true h3
        have h4 := vs_at ok.1 nL nB hm hX hi.le hp hx h24.2
        by_cases h5 : n < cntL Ls (W.st u) i
        · obtain ⟨j, h6, h7, h8⟩ := cntL_nth h5
          exact .inl ⟨j, by omega, hp.mono h6, h7, h8⟩
        · right; omega
  have stand : ∀ {i}, W.Stands u i → (∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ Ls ∧ cntL Ls (W.st u) i = n) ∨ ∃ v i, Mate u v ∧ W.Stands v i ∧ cntL Bs (W.st v) i ≤ n + d := fun {i} hs =>
    (go hs.lt hs.past (stand_lt hs) (.inr (stands_in hs))).imp_right fun h => ⟨u, i, ⟨rfl, rfl⟩, hs, h⟩
  rcases S.stands u with h1 | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way u).nth (left_by S h1)
    exact stand (.inr ⟨g1, h1.1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet u i a
    · obtain ⟨v, iv, jv, av, g1, g2, g3, g4⟩ := mate_halts S _ h hat rfl
      by_cases h24 : 24 ≤ W.pc u i ∧ W.pc u i < 6503
      · refine (go h.lt h.past h24 (.inl (h.met hat).1)).imp_right fun h1 => ⟨v, iv, g1, .inl ⟨_, _, g2, g3⟩, ?_⟩
        exact (cntL_le nB fun K hK => g4 K (tB K hK).1).trans h1
      · refine .inr ⟨v, iv, g1, .inl ⟨_, _, g2, g3⟩, ?_⟩
        by_contra hlt
        have h1 := cntL_le nB fun K hK => g4 K (tB K hK).1
        obtain ⟨j, h2, h3, -⟩ := cntL_nth (L := Bs) (st := W.st u) (n := 0) (i := i) (by omega)
        obtain ⟨-, h4, h5⟩ := tB _ h3
        have hlt := h.lt
        have hj : skip (env k u) ≤ j := (W.way u).skip_le (by omega) (show (W.st u j).pc < tlen from h5)
        exact h24 ⟨(W.way u).past23 (i := j) hj (by omega) h4 h2.le hlt.le, (W.way u).lt_text (by omega) hlt⟩
    · exact stand (.inl ⟨_, _, h, hat⟩)

/-- As `lacks`, for lines at which whole warps are. -/
theorem lacks_all (S : W.Stopped) {L : List Nat} (nL : L.Nodup) (tL : ∀ K ∈ L, together K = true) (u : Thread k) (n : Nat) :
    (∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ L ∧ cntL L (W.st u) i = n) ∨ ∃ v i, Mate u v ∧ W.Stands v i ∧ cntL L (W.st v) i ≤ n := by
  have go : ∀ {i}, i < (W.runs u).length → W.Past u i → n < cntL L (W.st u) i → ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ L ∧ cntL L (W.st u) i = n := fun {i} hi hp h => by
    obtain ⟨j, h1, h2, h3⟩ := cntL_nth h
    exact ⟨j, by omega, hp.mono h1, h2, h3⟩
  have stand : ∀ {i}, W.Stands u i → (∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i ∈ L ∧ cntL L (W.st u) i = n) ∨ ∃ v i, Mate u v ∧ W.Stands v i ∧ cntL L (W.st v) i ≤ n := fun {i} hs => by
    by_cases h : n < cntL L (W.st u) i
    · exact .inl (go hs.lt hs.past h)
    · exact .inr ⟨u, i, ⟨rfl, rfl⟩, hs, by omega⟩
  rcases S.stands u with h1 | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way u).nth (left_by S h1)
    exact stand (.inr ⟨g1, h1.1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet u i a
    · by_cases h1 : n < cntL L (W.st u) i
      · exact .inl (go h.lt h.past h1)
      · obtain ⟨v, iv, jv, av, g1, g2, g3, g4⟩ := mate_halts S _ h hat rfl
        exact .inr ⟨v, iv, g1, .inl ⟨_, _, g2, g3⟩, (cntL_le nL fun K hK => g4 K (tL K hK)).trans (by omega)⟩
    · exact stand (.inl ⟨_, _, h, hat⟩)

/-- **A mate of a lane that is past a meeting has come to it**, as often. -/
theorem mate_met_as (hm : Mate u t) {b : Nat} (hb : b < (W.runs u).length) (hp : W.Past u (b + 1)) (hk : (line (W.pc u b)).2.mask.isSome) :
    ∃ (i j : Nat) (e : W.E) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.pc t i = W.pc u b ∧ (∀ K, together K = true → cnt (W.st t) K i = cnt (W.st u) K b) ∧ (W.st t i).meets = (W.st u b).meets := by
  have hr := List.getElem?_eq_getElem hb
  have hd : W.Done u b := hp b (Nat.lt_succ_self b)
  have hpb := hp.mono (Nat.le_succ b)
  have hf := W.all_good hr hk hd hpb
  have N := W.nx hr
  have hv : Valid (env k u) (W.st u b) (W.runs u)[b] (W.st u (b + 1)) := N.next.resolve_right fun h => by rw [h.fail] at hf; cases hf
  have h3 := hk
  have h4 := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st u b).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [show line (W.pc u b) = _ from hl] at h3
  rw [hl] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
  obtain ⟨h5, h6⟩ := h4.resolve_left (by intro h; rw [h] at h3; cases h3)
  subst h6
  obtain ⟨pre, x, ord, told, rest, h7, -⟩ := N.shape hl h3 h5 hv hf
  obtain ⟨q, hq⟩ := hd (k' := pre.length + 1) (j := 0) (z := .acc ⟨[(env k u).meet full (W.st u b).meets], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached ((env k u).peers full))) (told.own 1)⟩) ((own_of hr).2 (by
    rw [h7, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl))
  rw [W.set.peers, meet_word] at hq
  obtain ⟨z, hz, hrf, e, ⟨i', k', s1, u1, he, j1, o, ins, hme⟩, hco⟩ := Crew.joined W.set W.later W.he covered W.ha hq (congrArg Fin.val hm.1.symm) hm.2.symm
  have hp' := past_of he
  have hlt : i' < (W.runs t).length := ev_lt he
  have hr' := List.getElem?_eq_getElem hlt
  obtain ⟨m1, m2, -⟩ := meets_at hr' ⟨k', j1, (own_of hr').1 hme⟩
  injection (Prod.mk.inj m2).2 with _ _ _ m2
  have hT := ((prem W).meet hm hb hlt hpb hp' (W.clean hpb) (W.clean hp') hk m1 trivial m2).1
  exact ⟨i', k', e, _, he, hT.2.symm, fun K hK => (hT.1.cnt K hK).symm, m2.symm⟩
theorem mate_met (hm : Mate u t) {b : Nat} (hb : b < (W.runs u).length) (hp : W.Past u (b + 1)) (hk : (line (W.pc u b)).2.mask.isSome) :
    ∃ (i j : Nat) (e : W.E) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.pc t i = W.pc u b ∧ ∀ K, together K = true → cnt (W.st t) K i = cnt (W.st u) K b := by
  obtain ⟨i, j, e, y, h1, h2, h3, -⟩ := mate_met_as hm hb hp hk
  exact ⟨i, j, e, y, h1, h2, h3⟩

/-- **Nobody is past more of a warp's meetings than a mate that rests has come to.** -/
theorem Rests.ahead (h : W.Rests t i) (hm : Mate u t) {L : List Nat} (nL : L.Nodup) (hL : ∀ K ∈ L, together K = true ∧ (line K).2.mask.isSome ∧ waitK (line K).2 = false) {iu : Nat} (hi : iu ≤ (W.runs u).length) (hp : W.Past u iu) : cntL L (W.st u) iu ≤ cntL L (W.st t) i := by
  by_contra hlt
  obtain ⟨b, h1, h2, h3⟩ := cntL_nth (L := L) (st := W.st u) (n := cntL L (W.st t) i) (i := iu) (by omega)
  obtain ⟨i', j', e, y, h4, h5, h6⟩ := mate_met hm (b := b) (by omega) (hp.mono h1) (hL _ h2).2.1
  have h7 : cntL L (W.st t) i ≤ cntL L (W.st t) i' := h3 ▸ cntL_le nL fun K hK => (h6 K (hL K hK).1).ge
  have h8 : W.pc t i' ∈ L := h5 ▸ h2
  obtain ⟨j0, a0, hh, hno⟩ := h
  rcases hh.last h4 with h9 | ⟨h9, -⟩
  · have := cntL_mono (L := L) (st := W.st t) (show i' + 1 ≤ i from h9)
    rw [show cntL L (W.st t) (i' + 1) = cntL L (W.st t) i' + 1 by simp only [cntL]; rw [ite_eq_left h8]] at this
    omega
  · subst h9
    exact absurd ((hL _ h8).2.2.symm.trans (hh.wait hno).1) (by decide)
theorem Rests.ahead1 (h : W.Rests t i) (hm : Mate u t) {K : Nat} (hK : together K = true ∧ (line K).2.mask.isSome ∧ waitK (line K).2 = false) {iu : Nat} (hi : iu ≤ (W.runs u).length) (hp : W.Past u iu) : cnt (W.st u) K iu ≤ cnt (W.st t) K i := by
  have := h.ahead hm (L := [K]) (by simp) (fun K' h' => List.mem_singleton.1 h' ▸ hK) hi hp
  rwa [cntL_one, cntL_one] at this
end World
end Lachesis.MegaMoeEightGpus
