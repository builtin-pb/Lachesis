import Kernels.MegaMoeEightGpus.Tasks
import Kernels.MegaMoeEightGpus.Init

/-! # The ring of tasks: a round's wait is there, and holds what follows -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem Way.nth {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {K n : Nat} : ∀ {i}, n < cnt st K i → ∃ j < i, (st j).pc = K ∧ cnt st K j = n
  | 0, h => by simp [cnt] at h
  | i + 1, h => by
    simp only [cnt] at h
    by_cases h1 : n < cnt st K i
    · obtain ⟨j, h2, h3⟩ := T.nth h1; exact ⟨j, by omega, h3⟩
    · by_cases h2 : (st i).pc = K
      · rw [ite_eq_left h2] at h; exact ⟨i, by omega, h2, by omega⟩
      · rw [ite_eq_right h2] at h; omega

/-- A wait loop whose word is there has a step. -/
theorem Nx.wait_valid {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {o : Rd} {sc : Scope} {x : Nat} {a q : Src Nat} {ph : Phase} {hint : Option (Src Nat)} (hl : line s.pc = (none, .waitLoop o sc x a ph q [] x false hint)) {v vq : Nat} {l : List Loc} (h1 : s.val e a = some v) (h2 : e.mbar (.sp .shared) v = some l) (h3 : s.val e q = some vq) : Valid e s r s' := by
  obtain ⟨w, hw⟩ : ∃ w, hint.mapM (s.val e) = some w := by
    cases hint with
    | none => exact ⟨_, rfl⟩
    | some b =>
      obtain ⟨t, -, hv⟩ := N.reads hl b (by simp [Instr.srcs])
      exact ⟨some (t.eval ρ), by simp only [Option.mapM_some, hv]; rfl⟩
  have hx : ∀ n : Nat, iter e s x ([] : LoopBody Nat) n = some (s.set x n) := fun _ => rfl
  have he : ∀ n : Nat, Exits e x false (s.set x n) = (n != 0) := fun n => by
    simp only [Exits, Guard.eval, TState.val, TState.set, ite_true, Option.map_some]
    by_cases h : n = 0 <;> simp [h]
  refine N.takes (N.valid_of hl (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) (bind_eq h1 (bind_eq h2 (bind_eq hw (bind_eq (hx 1) (bind_eq (a := ()) ?_ (bind_eq h3 rfl)))))))
  rw [guard_iff]
  simp [hx, he]

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **What a wait holds**: an update by its thread, or what its thread issues. -/
theorem holds_ {q i0 a : W.E} {t : Thread k} {i j jq ja : Nat} {l : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} {y : Ev Loc} (hq : W.H.ev q = .own t (t, i) jq (.acc ⟨l, .read sm (.wait c) v⟩)) (hi : W.H.ev i0 = .own t (t, j) ja y) (hlt : i < j) (h : a = i0 ∧ (∃ fp s u w v', y = .acc ⟨fp, .rmw s u w v'⟩) ∨ W.H.issueOf a = some i0 ∧ ∃ c, y = .issue c) : W.H.Before q a := by
  have hb : W.H.blocks q = true := by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]
  have hpo := po hq hi (.inl hlt)
  rcases h with ⟨rfl, fp, s, u, w, v', rfl⟩ | ⟨h, c', rfl⟩
  · refine .single (.inl (.inl ⟨.inl hb, hpo, .inr ⟨.inl (by simp [Exec.Writes, Exec.acc?, hi, Op.writes]), .inr (.inl fun h => h.2 (by simp [Exec.Reads, Exec.acc?, hi, Op.reads]))⟩⟩))
  · refine .tail (.single (.inl (.inl ⟨.inl hb, hpo, .inr ⟨.inr (.inr (.inl ⟨a, h⟩)), .inr (.inl fun h' => ?_)⟩⟩))) (.inl (.inr (.inl h)))
    have h1 := h'.1
    unfold Exec.Writes at h1; rw [hi] at h1
    simp [Exec.acc?, hi] at h1

/-- **A lane's `n`-th wait for a task**, for a lane that has come to more. -/
theorem cons_there {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hn : n < rnd W t i) :
    ∃ (jq : Nat) (q : W.E) (v : Val), jq < i ∧ W.pc t jq = (lp t).K ∧ rnd W t jq = n ∧ W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (229728 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity (n / 2 % 2 == 1))) v⟩) := by
  have T := W.way t
  have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  obtain ⟨jq, h1, h2, h3⟩ := T.nth hn
  have h2 : W.pc t jq = (lp t).K := h2
  have h3 : rnd W t jq = n := h3
  have hjl : jq < (W.runs t).length := by omega
  have o := lp1 t
  have p := lp2 t
  obtain ⟨x, a, q, p0, hint, hl, hq⟩ := p.lK
  obtain ⟨hK, -⟩ := p.low
  have hv : Valid (env k t) (W.st t jq) (W.runs t)[jq] (W.st t (jq + 1)) := by
    have N := W.nx (List.getElem?_eq_getElem hjl)
    obtain ⟨s1, s2, -⟩ := o.slot (p := (lp t).K) ⟨p.pK.1, p.pK.2.1, p.pK.2.2.1⟩ (by rw [p.pK.2.2.2, ite_eq_right (lt_irrefl _)]) hjl h2
    rw [ite_eq_right (lt_irrefl _), Nat.sub_zero] at s1 s2
    have hs := p.site
    unfold lpOk at hs
    rw [Bool.and_eq_true, hl] at hs
    have e1 := val hjl (hp.mono h1.le) h2 hK _ _ hs.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hjl (hp.mono h1.le) h2 hK _ _ hq (fun h => h _ (List.mem_singleton.2 rfl))
    have hx : p0 = x := by
      have := lp_ok t (fun L => match (line L.K).2 with | .waitLoop _ _ x _ _ _ _ p0 _ _ => p0 = x | _ => False) ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [hl] at this; exact this
    subst hx
    refine N.wait_valid ((congrArg line h2).trans hl) (l := mb k t.1 (229728 + 8 * (rnd W t jq % 2))) e1 ?_ e2
    rw [s1]
    exact mb_own W.set t (by unfold smBytes; omega) (by omega)
  obtain ⟨u0, u1, hrc⟩ := cons_wait hjl h2 (hp.mono h1.le) (List.getElem?_eq_getElem hjl) hv
  obtain ⟨q', hq'⟩ := hp jq h1 ((own_of (List.getElem?_eq_getElem hjl)).2 (by rw [hrc]; rfl) : ownAt W.X.all t jq 1 0 = some _)
  rw [h3] at hq'
  exact ⟨jq, q', _, h1, h2, h3, hq'⟩

/-- A wait of the scheduler that a later event stands behind is there. -/
theorem sc_waited {t : Thread k} {i j jq n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h1 : jq < i) (hn : W.Awaits t jq n) :
    ∃ (q : W.E) (v : Val), W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (229744 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) v⟩) := by
  have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  have hjl : jq < (W.runs t).length := by omega
  have hv : Valid (env k t) (W.st t jq) (W.runs t)[jq] (W.st t (jq + 1)) := by
    obtain ⟨x, a, q, hint, v, vq, hl, e1, e2, e3, -⟩ := sc_ready hjl hn (hp.mono h1.le)
    exact (W.nx (List.getElem?_eq_getElem hjl)).wait_valid hl e1 e2 e3
  obtain ⟨u0, u1, hrc⟩ := sc_wait hjl hn (hp.mono h1.le) (List.getElem?_eq_getElem hjl) hv
  obtain ⟨q', hq'⟩ := hp jq h1 ((own_of (List.getElem?_eq_getElem hjl)).2 (by rw [hrc]; rfl) : ownAt W.X.all t jq 1 0 = some _)
  exact ⟨q', _, hq'⟩

/-- **The scheduler's wait for the slot of turn `n`**, for a lane that has ended more turns, or stands behind it in this one. -/
theorem sc_there {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hn : n < W.tn t i ∨ n = W.tn t i ∧ within [(1138, 1211), (2626, 2633), (2640, 2784), (2792, 3126), (3133, 3245)] (W.pc t i) = true) :
    ∃ (jq : Nat) (q : W.E) (v : Val), jq < i ∧ W.pc t jq ∈ schedWaits ∧ W.tn t jq = n ∧ W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (229744 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) v⟩) := by
  have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  obtain ⟨jq, h1, h2, h3⟩ : ∃ jq < i, W.pc t jq ∈ schedWaits ∧ W.tn t jq = n := by
    rcases hn with hn | ⟨rfl, hn⟩
    · exact waited_nth hi.le hn
    · exact waited hi.le (by
        obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 hn
        simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
        unfold tlen; omega) hn
  obtain ⟨q, v, h4⟩ := sc_waited he h1 (.inl ⟨h2, h3⟩)
  exact ⟨jq, q, v, h1, h2, h3, h4⟩
end World
end Lachesis.MegaMoeEightGpus
