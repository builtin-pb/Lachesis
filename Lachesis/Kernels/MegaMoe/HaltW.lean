import Kernels.MegaMoe.Halt
import Kernels.MegaMoe.Behind
import Kernels.MegaMoe.Rounds
import Kernels.MegaMoe.Shape

/-! # Who halts at a meeting has a mate that halts elsewhere -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- What a halting wait's word holds does not answer it. -/
theorem Halts.obj (S : W.Stopped) (h : W.Halts t i j a) {v0 : Val} (ho : v0.obj = true) {l0 : Loc} (hl0 : l0 ∈ a.fp) (H : ∀ w l, l ∈ a.fp → W.LastW w l → W.H.wv w = v0) : (a.op.withVal v0).answers = false := by
  obtain ⟨v, h1, h2⟩ := h.fails
  obtain ⟨w, hw⟩ := S.last_ l0
  obtain ⟨w', l', ⟨h3, h4⟩, h5⟩ := h1.object_source (h1.obj_of (w := w) (l := l0) ⟨hl0, hw⟩ (by rw [H w l0 hl0 hw]; exact ho))
  rw [H w' l' h3 h4] at h5
  exact h5 ▸ h2

/-- The last write of a counted word holds the number of its arrivals. -/
theorem counted_last {l : Loc} (hC : W.H.Counted l) {w : W.E} (hw : W.LastW w l) {A : Finset W.E} (hA : ∀ a, a ∈ A ↔ W.H.Arrival l a) : W.H.wv w = .arrived A.card := by
  classical
  obtain ⟨h1, h2, h3⟩ := hw
  have hcnt := bar_count W.ha (fun x l' h1 h2 => hC.one h1 h2) (A := A) (fun w h4 h5 => (hC.writes h4 h5).imp_right (hA w).2) (fun a ha => (hA a).1 ha) hC.init
  have hev : ∀ x ∈ A, W.H.Writes x ∧ W.H.In x l ∧ ¬W.H.IsInit x := fun x hx => by
    obtain ⟨t, r, k, s, u, he⟩ := (hA x).1 hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp [Exec.In, Exec.fp, he, Ev.fp], not_init_own he⟩
  rcases hC.writes h1 h2 with hi | ha
  · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨hwx, hlx, hix⟩ := hev x hx
      exact h3 x hwx hlx (W.ha.wf.co_init w x hi hwx ⟨l, h2, hlx⟩ fun e => by subst e; exact hix hi)
    rw [hA0, hC.init w hi h2]; rfl
  · have ha := (hA w).2 ha
    rw [hcnt w ha]
    have hf : A.filter (W.H.co · w) = A.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact W.ha.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨hwx, hlx, -⟩ := hev x hx
        refine ⟨hx, ?_⟩
        rcases W.ha.wf.co_total x w hwx h1 ⟨l, hlx, h2⟩ hne with hco | hco
        · exact hco
        · exact absurd hco (h3 x hwx hlx)
    rw [hf, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨w, ha⟩
    congr 1
    omega

/-- **Whoever halts at a counted word lacks an arrival.** -/
theorem Halts.lacks (S : W.Stopped) {l : Loc} {s : Strength Rd} {n : Nat} {v : Val} (h : W.Halts t i j ⟨[l], .read s (.wait (.reached n)) v⟩) (hC : W.H.Counted l) {A : Finset W.E} (hA : ∀ a, a ∈ A ↔ W.H.Arrival l a) : A.card < n := by
  have := h.obj S (v0 := .arrived A.card) rfl (List.mem_singleton_self l) fun w l' h1 h2 => by
    rw [List.mem_singleton] at h1; subst h1; exact counted_last hC h2 hA
  simpa [Op.withVal, Op.answers, Cond.eval] using this

/-- The wait at which a lane halts is its warp's meeting. -/
def AtMeet (W : World k d C) (t : Thread k) (i : Nat) (a : Access Loc Empty .thread) : Prop := ∃ s v, a = ⟨[.meet t.1 (wp t) full (W.st t i).meets], .read s (.wait (.reached 32)) v⟩

/-- A lane that has met more often than `n` times has arrived at its warp's `n`-th meeting. -/
theorem arrived_at {F n : Nat} (hF : F ≤ (W.runs u).length) (hp : W.Past u F) (hn : n < (W.st u F).meets) : ∃ (e : W.E) (m j : Nat) (s : Strength (Rd × Wr)) (v : Val), m < F ∧ W.H.ev e = .own u (u, m) j (.acc ⟨[.meet u.1 (wp u) full n], .rmw s .rendezvousArrive none v⟩) := by
  have T := W.way u
  have good : ∀ {m : Nat}, m < F → (line (W.pc u m)).2.mask.isSome → ((W.runs u)[m]?.any fun r => !r.fails) = true := fun {m} hm hk => by
    have hr := List.getElem?_eq_getElem (l := W.runs u) (i := m) (by omega)
    rw [hr]; simp [W.all_good hr hk (hp m hm) (hp.mono hm.le)]
  obtain ⟨m, h1, h2, h3⟩ : ∃ m < F, (W.st u m).meets = n ∧ (line (W.pc u m)).2.mask.isSome := by
    clear hp
    induction F with
    | zero =>
      have : (W.st u 0).meets = 0 := by rw [(W.tape u).start.1]; rfl
      omega
    | succ F ih =>
      by_cases h : n < (W.st u F).meets
      · obtain ⟨m, h1, h2⟩ := ih (by omega) h fun hm => good (by omega); exact ⟨m, by omega, h2⟩
      · refine ⟨F, by omega, ?_, ?_⟩
        all_goals
          have hr := List.getElem?_eq_getElem (l := W.runs u) (i := F) (by omega)
          have N := W.nx hr
          cases hk : (line (W.st u F).pc).2.mask with
          | none => rw [N.meets0 hk] at hn; omega
          | some x =>
            first
            | rfl
            | have h4 := good (m := F) (by omega) (by rw [show line (W.pc u F) = line (W.st u F).pc from rfl, hk]; rfl)
              rw [hr] at h4
              rw [N.counts (by rw [hk]; rfl) (by simpa using h4)] at hn
              omega
  have hr := List.getElem?_eq_getElem (l := W.runs u) (i := m) (by omega)
  have hf := W.all_good hr h3 (hp m h1) (hp.mono h1.le)
  have hv := prem_valid W hr h3 (hp.mono h1.le) (W.clean (hp.mono h1.le))
  have N := W.nx hr
  have h4 := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st u m).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [show line (W.pc u m) = _ from hl] at h3
  rw [hl] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
  obtain ⟨⟨h5, h6⟩, -⟩ := h4.resolve_left (by intro h; rw [h] at h3; cases h3)
  subst h6
  obtain ⟨pre, x, ord, told, rest, h7, -⟩ := N.shape hl h3 h5 hv hf
  obtain ⟨e, he⟩ := hp m h1 (k' := pre.length) (j := 1) ((own_of hr).2 (by
    rw [h7, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl))
  exact ⟨e, m, pre.length, _, _, h1, by rw [he, meet_word, h2]⟩

end World
theorem outs : ((List.range len).all fun p => match (line p).2 with | .exit => Nat.beq p 5923 || Nat.beq p 5929 | .trap => Nat.beq p 2738 | .bra q => Nat.blt q len && Nat.blt (p + 1) len && (match (line p).1 with | none => true | some (_, b) => b) | i => plain i && Nat.blt (p + 1) len) = true ∧ line 5928 = (none, .bra 634) ∧ (cutOf 5929).isNone = true ∧ together 5923 = true ∧ line 5923 = (none, .exit) := by decide +kernel
namespace World
/-- A thread leaves at line 5923. -/
theorem left_by (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hp : W.Past u (W.runs u).length) (hl : W.pc u (W.runs u).length = len) : 0 < cnt (W.st u) 5923 (W.runs u).length := by
  have T := W.way u
  obtain ⟨m, hm⟩ : ∃ m, (W.runs u).length = m + 1 := by
    cases h : (W.runs u).length with
    | zero => rw [h] at hl; exact absurd (T.pc0.symm.trans hl) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hr := List.getElem?_eq_getElem (l := W.runs u) (i := m) (by omega)
  have N := W.nx hr
  have hf := W.fine_all (R W) hr (hp m (by omega))
  rw [hm] at hl hp ⊢
  obtain ⟨o1, o2, o3, -, -⟩ := outs
  have h1 := List.all_eq_true.1 o1 _ (List.mem_range.2 N.lt)
  have hl : (W.st u (m + 1)).pc = len := hl
  suffices h : W.pc u m = 5923 by simp only [cnt, show (W.st u m).pc = 5923 from h, ite_true]; omega
  obtain ⟨g, i0, hg⟩ : ∃ g i0, line (W.st u m).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [hg] at h1
  have str : ∀ {i0 : Instr Nat}, line (W.st u m).pc = (g, i0) → (plain i0 && Nat.blt ((W.st u m).pc + 1) len) = true → False := fun {i0} h2 h3 => by
    rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h3
    have := N.straight h2 h3.1 (.inr hf); omega
  split at h1
  · rename_i heq
    simp only at heq; subst heq
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
    refine h1.resolve_right fun h2 => ?_
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
      cases m with
      | zero => exact absurd (T.pc0.symm.trans h2) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have h3 := (T.came (i := m') (by omega) N.lt).2
    rw [h2, Option.isNone_iff_eq_none.1 o3] at h3
    have h3 := List.mem_singleton.1 h3
    have N' := W.nx (List.getElem?_eq_getElem (l := W.runs u) (i := m') (by omega))
    have := (N'.goes (by rw [h3]; exact o2)).1
    rw [h2] at this; cases this
  · rw [Nat.beq_eq] at h1
    exact absurd h1 (no_trap (by omega) (hp.mono (by omega)))
  · rename_i q heq
    simp only at heq; subst heq
    rw [Bool.and_eq_true, Bool.and_eq_true, blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h1
    rcases g with _ | ⟨c, b⟩
    · have := (N.goes hg).1; omega
    · obtain rfl : b = true := h1.2
      obtain ⟨v, -, h2, -⟩ := N.branch hg
      split at h2 <;> omega
  · exact (str hg h1).elim

/-- Who halts at its warp's meeting stands at a line where the warp meets, and has arrived. -/
theorem Halts.met (h : W.Halts t i j a) (hat : W.AtMeet t i a) : (line (W.pc t i)).2.mask.isSome ∧ ∃ (e : W.E) (j' : Nat) (s : Strength (Rd × Wr)) (v : Val), W.H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full (W.st t i).meets], .rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨s, v, rfl⟩ := hat
  obtain ⟨m, hm⟩ := h.at_
  have hlt := h.lt
  have hr := List.getElem?_eq_getElem hlt
  have N := W.nx hr
  have hm' := (own_of hr).1 hm
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · exfalso
      rw [(N.fails rfl h1).1] at hm'
      rcases j with _ | j
      · rcases m with _ | m <;> simp at hm'
      · simp at hm'
  obtain ⟨pre0, y, ord0, told0, post, h1, -⟩ := Warp.meet_word (fun _ c w μ m h => h c w μ m rfl) (foot W.set hv).choose_spec hm' (List.mem_singleton_self _)
  have hk : (line (W.pc t i)).2.mask.isSome := by
    refine (meets_at hr (l := (env k d t).meet full (W.st t i).meets) (o := ⟨(W.st t i).pc, y⟩) (y := told0.ins) ⟨pre0.length, 0, ?_⟩).1
    rw [h1, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  refine ⟨hk, ?_⟩
  have h4 := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [show line (W.pc t i) = _ from hl] at hk
  rw [hl] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
  obtain ⟨⟨h5, h6⟩, -⟩ := h4.resolve_left (by intro h; rw [h] at hk; cases hk)
  subst h6
  obtain ⟨pre, x, ord, told, rest, h7, h8⟩ := N.shape_any hl hk h5 hv
  have hj : pre.length < j := by
    by_contra hc
    have hlt : j ≤ pre.length := by omega
    rcases Nat.lt_or_eq_of_le hlt with h9 | h9
    · rcases h8 with rfl | ⟨c, rfl⟩
      · simp at h9
      · obtain rfl : j = 0 := by simpa using h9
        rcases h7 with h7 | h7 <;> rw [h7] at hm' <;> rcases m with _ | m <;> simp at hm'
    · subst h9
      rcases h7 with h7 | h7
      · rw [h7, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self] at hm'
        rcases m with _ | _ | m <;> simp [syncEvs, meetEv] at hm'
      · rw [h7, List.getElem?_append_right le_rfl, Nat.sub_self] at hm'
        rcases m with _ | m <;> simp [meetEv] at hm'
  rcases h7 with h7 | h7
  · obtain ⟨e, he⟩ := h.before (j' := pre.length) (m := 1) hj ((own_of hr).2 (by
      rw [h7, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl))
    exact ⟨e, pre.length, _, _, he⟩
  · exfalso
    obtain ⟨j', rfl⟩ : ∃ j', j = pre.length + 1 + j' := ⟨j - pre.length - 1, by omega⟩
    rw [h7, List.getElem?_append_right (by omega), show pre.length + 1 + j' - pre.length = j' + 1 by omega] at hm'
    rcases j' with _ | j'
    · rcases m with _ | m <;> simp at hm'
    · simp at hm'

/-- **Who halts at its warp's meeting has a mate that halts at another wait**, no further than it is itself: at the lines of all lanes the mate has been at most as often. -/
theorem mate_halts (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) : ∀ (n : Nat) {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread}, W.Halts t i j a → W.AtMeet t i a → (W.st t i).meets = n →
    ∃ (u : Thread k) (iu ju : Nat) (au : Access Loc Empty .thread), Mate t u ∧ W.Halts u iu ju au ∧ ¬W.AtMeet u iu au ∧ ∀ K, together K = true → cnt (W.st u) K iu ≤ cnt (W.st t) K i := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t i j a h hat hn
  have hm := (h.met hat).1
  obtain ⟨s, v, rfl⟩ := hat
  rw [hn] at h
  have hC : W.H.Counted (.meet t.1 (wp t) full n) := W.met_counted t.1 (wp t) n
  let A := (Exec.Counted.finite W.he (.meet t.1 (wp t) full n)).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (.meet t.1 (wp t) full n) a := fun a => by simp [A]
  have hlt := h.lacks S hC hA
  -- a mate that has not arrived
  obtain ⟨u, hu, hno⟩ : ∃ u, Mate t u ∧ ∀ e r j s v, W.H.ev e ≠ .own u r j (.acc ⟨[.meet t.1 (wp t) full n], .rmw s .rendezvousArrive none v⟩) := by
    by_contra hcon
    push Not at hcon
    let lane (q : Fin 32) : Thread k := (t.1, ⟨t.2.val / 32 * 32 + q.val, by have := q.isLt; have := t.2.isLt; have := W.set.nthreads; omega⟩)
    have hl : ∀ q, Mate t (lane q) := fun q => ⟨rfl, by change t.2.val / 32 = (t.2.val / 32 * 32 + q.val) / 32; have := q.isLt; omega⟩
    choose ev r j s v he using fun q => hcon (lane q) (hl q)
    have hinj : Function.Injective ev := fun q q' hq => by
      have h1 := he q
      rw [hq, he q'] at h1
      have := congrArg (fun t : Thread k => t.2.val) (Event.own.inj h1).1
      dsimp [lane] at this
      exact Fin.ext (by omega)
    have h1 : Finset.univ.image ev ⊆ A := fun e hm => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm
      exact (hA _).2 ⟨_, _, _, _, _, he q⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨hu1, hu2⟩ := id hu
  have low : ∀ {F}, F ≤ (W.runs u).length → W.Past u F → (W.st u F).meets ≤ (W.st t i).meets := fun {F} hF hp => by
    by_contra hc
    obtain ⟨e, m, j, s, v, -, he⟩ := arrived_at hF hp (n := n) (by omega)
    exact hno e _ j s v (by rw [he, ← hu1, ← hu2])
  rcases S.stands u with ⟨hp, hl⟩ | ⟨iu, ju, au, hh⟩
  · exfalso
    obtain ⟨j0, hj0, T⟩ := behind hu h.lt le_rfl h.past hp hm (low le_rfl hp)
    have h1 := left_by R hp hl
    rw [← T.cnt 5923 outs.2.2.2.1] at h1
    obtain ⟨m, m1, m2, -⟩ := (W.way t).last_visit (n := cnt (W.st t) 5923 j0 - 1) (i := j0) (K := 5923) (by omega)
    have N := W.nx (List.getElem?_eq_getElem (l := W.runs t) (i := m) (by have := h.lt; omega))
    have h2 := N.ended (.inl (by rw [show (W.st t m).pc = 5923 from m2]; exact outs.2.2.2.2))
    have := (W.way t).pc_lt (i := m + 1) (by have := h.lt; omega)
    omega
  · by_cases hat : W.AtMeet u iu au
    · have hle := low hh.lt.le hh.past
      have hne : (W.st u iu).meets ≠ n := fun h1 => by
        obtain ⟨-, e, j', s, v, he⟩ := hh.met hat
        exact hno e _ j' s v (by rw [he, h1, ← hu1, ← hu2])
      obtain ⟨u', iu', ju', au', g1, g2, g3, g4⟩ := ih _ (by omega) hh hat rfl
      exact ⟨u', iu', ju', au', ⟨hu1.trans g1.1, hu2.trans g1.2⟩, g2, g3, fun K hK => (g4 K hK).trans (behind_cnt hu h.lt hh.lt.le h.past hh.past hm hle hK)⟩
    · exact ⟨u, iu, ju, au, hu, hh, hat, fun K hK => behind_cnt hu h.lt hh.lt.le h.past hh.past hm (low hh.lt.le hh.past) hK⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.mate_halts
