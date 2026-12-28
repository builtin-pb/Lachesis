import Kernels.GemmListener.GoesGone

/-! # The barriers let the first of their waits go -/

namespace Lachesis.GemmListener.World
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {W : World k d {e // D e}} (R : W.Right) (S : W.Stall G)
  {t u : Thread k} {i j : Nat} {x y : Entry} {b : E}
include R S

/-- **A barrier in shared memory.** -/
theorem Least.wait_goes {o : Nat} {q : Bool} {rd : Rd} {s : Scope} {v : Val} (h : W.Least G t i x j ⟨mb t.1 o, .read (.strong rd s) (.wait (.parity q)) v⟩ b) (ha : x.act = .wait o q rd s) : G.AnswersLast W.H b := by
  have hk := (kind h.mem).2
  rw [ha] at hk
  obtain ⟨w, m, hs, hw, rfl⟩ := hk
  obtain ⟨hok, hb, hv⟩ := W.stay_ok hs
  obtain ⟨j0, y0, e0, D0⟩ := h.do_
  have hself := own_bl W t
  obtain ⟨z, hz, hzl⟩ := W.word R hok (Wd.ok_named hs) D0 hv (by rw [hb]; rfl)
  refine Plan.Rules.parity_answer (m := m) (W.rules R) W.ha hz (Wd.ok_named hs) (fun l => ?_) ⟨t, (t, i), j, mb t.1 o, rd, s, v, h.ev⟩ (fun n hn p hp => ?_) fun hf => ?_
  · rw [hzl l, hw]; simp [Exec.In, Exec.fp, h.ev, Ev.fp]
  · subst hn
    obtain ⟨u, y, F, hlt⟩ := W.stay_fill hs hp
    obtain ⟨i', r, O⟩ := h.over S F.clu F.mem F.does hlt
    obtain ⟨e, i0, hh⟩ := O.hit F.puts
    exact ⟨e, hok, hp, u, i', y, i0, F.seat, hh⟩
  · obtain ⟨i', y, j', y', e', D', hl⟩ := stay_gone R hs h.does hf
    exact h.stays R S D' hl

/-- **A block's own barrier.** -/
theorem Least.bar_goes {id : Fin 16} {n : Nat} {v : Val} {r : Rec} {uu : Val} (h : W.Least G t i x 3 ⟨[.bar t.1 id], .read (.strong .acquire .cta) (.wait (.past uu.phase)) v⟩ b) (ha : x.act = .barSync id n) (hr : (W.runs t)[i]? = some r)
    (h2 : (r.own[2]?).bind (·[0]?) = some (.acc ⟨[.bar t.1 id], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none uu⟩)) : G.AnswersLast W.H b := by
  have hk := (kind h.mem).2
  rw [ha] at hk
  obtain ⟨hw4, hk⟩ := hk
  have w8 : wp t < 8 := W.set.wp_lt t
  have l32 : ln t < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨a, he⟩ := h.done hr (by decide) h2
  -- the arrival of a mate at an entry of the same time, or of an earlier one
  have come {w : Wd} {m p : Nat} (hwd : w.Ok k) (hp : p < (w.mode k).slots) (hpl : w.place = [.bar t.1 id]) (hup : ∀ p, (w.mode k).upd p = .bar (n, none) 0 n 1) {u : Thread k} {y : Entry} (hu : u.1 = t.1) (hm : y ∈ W.prog u) (hy : y.act = .barArr id n ∧ tau k (rk k u.1) (wp u) y < tau k (rk k t.1) (wp t) x ∨ y.act = .barSync id n ∧ tau k (rk k u.1) (wp u) y = tau k (rk k t.1) (wp t) x)
      (hs : w.Seat m p u y) (hl : y.lead = false) : ∃ a, W.bars.arr w m p a := by
    have hd : Does u y := fun h => by rw [hl] at h; cases h
    have fin {i' : Nat} {r' : Rec} (hc : W.Rcd u i' y r') (hf : r'.fails = false ∨ ∃ (n' : Nat) (a : Access Loc Empty .thread), (r'.own[3]?).bind (·[n']?) = some (.acc a)) (hall : ∀ y', (r'.own[2]?).bind (·[0]?) = some y' → ∃ e, W.H.ev e = .own u (u, i') 2 y') : ∃ a, W.bars.arr w m p a := by
      obtain ⟨m', hd⟩ := hc.did
      have h0 := hc.ptr
      obtain ⟨v', hv'⟩ : ∃ v', (r'.own[2]?).bind (·[0]?) = some (.acc ⟨[.bar u.1 id], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none v'⟩) := by
        generalize W.told u i' = q0 at hd h0
        generalize W.told u (i' + 1) = q1 at hd
        rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩ <;> rw [hy] at hd
        · cases hd with
          | barArr => exact ⟨_, rfl⟩
          | loose hp => exact absurd h0 hp
          | bad => rcases hf with hf | ⟨n', a, hf⟩ <;> [cases hf; (simp at hf)]
        · cases hd with
          | barSync => exact ⟨_, rfl⟩
          | loose hp => exact absurd h0 hp
          | bad => rcases hf with hf | ⟨n', a, hf⟩ <;> [cases hf; (simp at hf)]
      obtain ⟨e, he⟩ := hall _ hv'
      rw [← hu] at hpl
      rw [← hpl, ← hup p] at he
      exact ⟨e, hwd, hp, u, i', y, e, hs, .own ⟨hc.tag, he⟩⟩
    rcases hy with ⟨hy, hlt⟩ | ⟨hy, hlt⟩
    · obtain ⟨i', r', O⟩ := h.over S (clu_fin hu) hm hd hlt
      exact fin O.toRcd (.inl O.fine) fun y' hy' => O.all hy'
    · rcases h.reach S (clu_fin hu) hm hd (by unfold rank; omega) with ⟨i', r', O⟩ | ⟨i', j', a', b', H, hrk⟩
      · exact fin O.toRcd (.inl O.fine) fun y' hy' => O.all hy'
      · have hs1 : 1 ≤ sub j' a'.op := by unfold rank at hrk; rw [hlt] at hrk; have : sub 3 (Op.read (.strong .acquire .cta) (.wait (.past uu.phase)) v : Op Empty .thread) = 1 := rfl; dsimp only at hrk; omega
        rcases H.what with ⟨r', n', hc, hn'⟩ | ⟨-, ⟨s, v, rfl⟩, -⟩
        · have h3 : j' = 3 := by
            obtain ⟨m', hd⟩ := hc.did
            have h0 := hc.ptr
            have hbl := blocks_own H.ev H.waits.2.1
            generalize W.told u i' = q0 at hd h0
            generalize W.told u (i' + 1) = q1 at hd
            rw [hy] at hd
            cases hd with
            | barSync =>
              rcases j' with _ | _ | _ | _ | j' <;> rcases n' with _ | _ | n' <;> simp [met] at hn'
              · subst hn'; cases hbl
              · subst hn'; simp [sub] at hs1
              · subst hn'; cases hbl
              · rfl
            | loose hp => exact absurd h0 hp
            | bad => rcases j' with _ | _ | j' <;> rcases n' with _ | _ | n' <;> simp at hn'
          subst h3
          exact fin hc (.inr ⟨_, _, hn'⟩) fun y' hy' => H.done hc.rec_ (by decide) hy'
        · simp [sub] at hs1
  have goal {w : Wd} {m p : Nat} (hn : (w.mode k).named = true) (hwd : w.Ok k) (hp : p < (w.mode k).slots) (hpl : w.place = [.bar t.1 id]) (hup : ∀ p, (w.mode k).upd p = .bar (n, none) 0 n 1) (hs : w.Seat m p t x) (hf : W.bars.Filled w m) : G.AnswersLast W.H b := by
    have harr : W.bars.arr w m p a := by
      have he := he
      rw [← hpl, ← hup p] at he
      exact ⟨hwd, hp, t, i, x, a, hs, .own ⟨h.tag, he⟩⟩
    obtain ⟨z, hz⟩ := (W.rules R).word w ⟨a, .inl ⟨_, _, harr⟩⟩
    refine Plan.Rules.bar_answer (W.rules R) W.ha hz hn (fun l => ?_) harr ⟨t, (t, i), 3, [.bar t.1 id], .acquire, .cta, v, ?_⟩ hf
    · rw [← hz.arr _ ⟨_, _, harr⟩ l]; simp [Exec.In, Exec.fp, he, h.ev, Ev.fp]
    · rw [h.ev]; simp [Exec.rv, acc?, he, Op.mapR, Op.rv?]
  have hS := W.set.steps_pos
  rcases hk with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, v0, hv, i0, hi, m0, hx⟩
  · subst hx
    refine goal (w := .bar t.1 6) (m := 0) (p := 32 * (wp t - 3) + ln t) rfl ⟨t.1.isLt, .inr rfl⟩ (by change _ < 160; omega) rfl (fun _ => rfl) ⟨rfl, .inl ⟨rfl, rfl, by rw [ite_eq_right (by omega)], .inr rfl⟩⟩ fun p hp => ?_
    change p < 160 at hp
    by_cases h0 : p < 32
    · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (W.set.rk_lt t.1) (w := 0) (by decide) h0
      rw [own_bl W t] at h6
      exact come (u := u) (y := op 822 (GemmListener.m0 (wp u) + 2) (.barArr 6 160)) ⟨t.1.isLt, .inr rfl⟩ hp rfl (fun _ => rfl) (Fin.ext h6) (mem_acts.2 (.inr (.inl (by unfold before; rw [ite_eq_left h3]; exact .tail _ (.tail _ (.head _))))))
        (.inl ⟨rfl, by unfold tau phase; simp [op]⟩) ⟨h6, .inl ⟨rfl, rfl, by rw [ite_eq_left h3]; exact h5.symm, .inl rfl⟩⟩ rfl
    · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (W.set.rk_lt t.1) (w := 3 + p / 32) (by omega) (show p % 32 < 32 by omega)
      rw [own_bl W t] at h6
      exact come (u := u) (y := op 1094 (GemmListener.m0 (wp u)) (.barSync 6 160)) ⟨t.1.isLt, .inr rfl⟩ hp rfl (fun _ => rfl) (Fin.ext h6) (mem_acts.2 (.inr (.inl (by unfold before; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact .head _))))
        (.inr ⟨rfl, by unfold tau phase; simp [op]⟩) ⟨h6, .inl ⟨rfl, rfl, by rw [ite_eq_right (by omega)]; omega, .inr rfl⟩⟩ rfl
  · refine goal (w := .bar t.1 1) (m := Wd.lap k x) (p := 32 * (wp t - 4) + ln t) rfl ⟨t.1.isLt, .inl rfl⟩ (by change _ < 128; omega) rfl (fun _ => rfl) ⟨rfl, .inr ⟨rfl, hw4, rfl, ha, rfl⟩⟩ fun p hp => ?_
    change p < 128 at hp
    obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (W.set.rk_lt t.1) (w := 4 + p / 32) (by omega) (show p % 32 < 32 by omega)
    rw [own_bl W t] at h6
    have hu : u.1 = t.1 := Fin.ext h6
    obtain ⟨m, hm⟩ := mem_lap (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v0) (by omega) hi
    subst hx
    exact come ⟨t.1.isLt, .inl rfl⟩ hp rfl (fun _ => rfl) hu (mem_prog h1 hv hm) (.inr ⟨rfl, by
      unfold tau phase local_; simp only [show ¬wp t = 2 by omega, show ¬wp t = 1 by omega, show ¬wp t = 0 by omega, show ¬wp t = 3 by omega, show ¬wp u = 2 by omega, show ¬wp u = 1 by omega, show ¬wp u = 0 by omega, show ¬wp u = 3 by omega, ↓reduceIte]⟩)
      ⟨h6, .inr ⟨rfl, by omega, by omega, rfl, rfl⟩⟩ rfl
end Lachesis.GemmListener.World
