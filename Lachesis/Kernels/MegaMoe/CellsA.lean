import Kernels.MegaMoe.Trap
import Kernels.MegaMoe.HaltW
import Kernels.MegaMoe.OthersB

/-! # The lives of a pair's blocks: what each has done before the opening is over, and that its threads end after it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem no_cancel (W : World k d C) {t : Thread k} {i : Nat} {c : Nat} (hx : (k.prog d).Executes W.runs W.H) : ¬(k.prog d).Cancels W.runs t i c := by
  rintro ⟨r, j, h, -⟩
  obtain ⟨e, he⟩ := hx.own_event h
  obtain ⟨m, n, rc, h1, hr, hx⟩ := own_pos he
  cases h1
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
  exact (valid_of_ev he (by simp) hr).noCancel (W.set.noCancel t) st (List.mem_of_getElem? h1) _ (List.mem_of_getElem? h2)

/-- What is asked of a thread's exit: it is the thread's last event, and every thread of the pair came to the opening's last meeting before it. -/
def LastEv (W : World k d C) (u : Thread k) (z : W.E) : Prop := ∃ i, i + 1 = (W.runs u).length ∧ W.H.ev z = .own u (u, i) 0 .exit ∧
  ∀ t : Thread k, ld t.1 = ld u.1 → ∃ (a : W.E) (it : Nat) (v : Val), W.H.ev a = .own t (t, it) 2 (.acc ⟨[.cround (ld u.1) 1], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none v⟩) ∧ W.H.BasePath a z

theorem exits_of (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) {u : Thread k} (hl : W.pc u (W.runs u).length = len) : ∃ z, W.LastEv u z := by
  have hp : ∀ i, W.Past u i := fun i j _ => W.done_of hx u j
  have h1 := left_by R (hp _) hl
  obtain ⟨m, h2, h3, -⟩ := (W.way u).last_visit (K := 5923) (i := (W.runs u).length) (n := cnt (W.st u) 5923 (W.runs u).length - 1) (by omega)
  have hr := List.getElem?_eq_getElem h2
  have N := W.nx hr
  have h4 : line (W.st u m).pc = (none, .exit) := (congrArg line h3).trans outs.2.2.2.2
  have h5 := N.ended (.inl h4)
  have h6 : m + 1 = (W.runs u).length := by
    by_contra h
    have := (W.way u).pc_lt (i := m + 1) (by omega)
    omega
  obtain ⟨told, pick, h7⟩ := N.took h4 (W.fine_all (R W) hr (W.done_of hx u m))
  have h7 : some ((⟨[[.exit]], []⟩ : Rec), _) = some _ := h7
  have h8 : (W.runs u)[m].own = [[.exit]] := by rw [← (Prod.mk.inj (Option.some.inj h7)).1]
  obtain ⟨z, hz⟩ := W.done_of hx u m ((own_of hr).2 (by rw [h8]; rfl) : ownAt W.runs u m 0 0 = some .exit)
  refine ⟨z, m, h6, hz, fun t ht => ?_⟩
  obtain ⟨a, b, iu, it, v, v', h9, -, -, h10, h11, -, h12⟩ := dawned (u := t) hz (by rw [show W.pc u m = 5923 from h3]; decide) ht
  exact ⟨a, iu, v, h10, h12.trans (path h11 hz (.inl h9) (by simp [Exec.tcgen05, h11]) (by simp [Exec.tcgen05, hz]))⟩

/-- **What holds of each world whose threads' last states are behind the text holds of a run that ended**, if it speaks of the execution only. -/
theorem in_ended (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) (Q : World k d C → Prop) (h : ∀ V : World k d C, (k.prog d).Executes V.runs V.H → (∀ t, V.pc t (V.runs t).length = len) → Q V)
    (inv : ∀ {last st ρ} (T : ∀ t, Tape (env k d t) (W.runs t) (last t) (st t) (ρ t)), Q { W with last := last, st := st, ρ := ρ, tape := T } → Q W) : Q W := by
  have h1 : ∀ t : Thread k, ∃ s, Issues (env k d t) (env k d t).start (W.runs t) s ∧ s.pc = len := fun t => by
    obtain ⟨s, h2, h3⟩ := hd t
    have h3 := h3.resolve_right fun ⟨t', i, h⟩ => W.no_cancel hx h
    refine ⟨s, run_issues h2, ?_⟩
    obtain ⟨st, ρ, T⟩ := W.set.taped t (run_issues h2)
    have hle : len ≤ s.pc := by
      unfold Exited at h3
      rw [List.getElem?_eq_none_iff] at h3
      rw [← W.set.length t]; exact h3
    have := (T.inv le_rfl).1
    rw [T.last] at this
    exact this.resolve_right fun h => by
      obtain ⟨⟨f, stop, h, -⟩, -⟩ := h
      obtain ⟨-, -, -, h, -⟩ := scan_cases h; omega
  let T := fun t => W.set.taped t (h1 t).choose_spec.1
  exact inv (fun t => (T t).choose_spec.choose_spec) (h _ hx fun u => by
    change ((T u).choose _).pc = len
    rw [(T u).choose_spec.choose_spec.last]; exact (h1 u).choose_spec.2)

/-- **In a run that ended every thread has exited.** -/
theorem exits (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) (u : Thread k) : ∃ z, W.LastEv u z :=
  in_ended hx hd (fun V => ∃ z, V.LastEv u z) (fun _ hx' hl => exits_of R hx' (hl u)) fun _ h => h

theorem _root_.Lachesis.MegaMoe.dom119 : domOk 119 [(120, 5930)] = true := by decide +kernel
/-- **Behind line 119 every block of the pair lives**: one of its threads has done something before. -/
theorem born {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 120 ≤ W.pc t i) {c : Nat} (hc : c < 148) (hl : ld c = ld t.1) : ∃ o, W.H.IsThread o ∧ W.H.ctaOf o = c ∧ W.H.Before o e := by
  have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  have T := W.way t
  have h1 := T.dom dom119 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, T.pc_lt hi⟩) (T.pc_lt hi)
  obtain ⟨it, hlt, hpc, -⟩ := T.last_visit (K := 119) (i := i) (n := cnt (W.st t) 119 i - 1) (by omega)
  have hr : (W.runs t)[it]? = some (W.runs t)[it] := List.getElem?_eq_getElem (by omega)
  have N := W.nx hr
  have hl119 : line (W.st t it).pc = (none, .cluWait) := (congrArg line hpc).trans (by decide +kernel)
  have hf := W.all_good hr (by rw [show line (W.pc t it) = _ from hl119]; rfl) (hp it hlt) (hp.mono hlt.le)
  have hv : Valid (env k d t) (W.st t it) (W.runs t)[it] (W.st t (it + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · rw [h1.fail] at hf; cases hf
  obtain ⟨x, told, pick, rest, so, ok, h1, h2⟩ := own_step N hv (by rw [hl119]; rfl)
  rcases h2 with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, h2, -⟩ | ⟨-, -, h2⟩
  · rw [hl119] at h2; cases h2
  · rw [hl119] at h2; cases h2
  rw [W.set.cluSize, show (env k d t).round ((W.st t it).clu / 2) = .cround (ld t.1) ((W.st t it).clu / 2) by change Loc.cround (k.clusters.clu t.1) _ = _; rw [W.set.clu (W.set.cta t)]] at h2
  have h3 : ((W.runs t)[it].own[2]?).bind (·[0]?) = some (Ev.acc ⟨[.cround (ld t.1) ((W.st t it).clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached 1024)) (told.own 2)⟩) := by
    rcases meet_two (by fullmask) h1 with ⟨l2, h3⟩ | h3
    · rw [h3, h2]; rfl
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  obtain ⟨b, hb⟩ := hp it hlt ((own_of hr).2 h3)
  obtain ⟨u, hu, -⟩ := thread W c 0 0 hc (by decide) (by decide)
  obtain ⟨a, iu, sm, v', ha, hbf, -⟩ := round_all hb (u := u) (by rw [hu]; exact hl)
  refine ⟨a, ⟨_, _, _, _, ha⟩, by rw [cta_own ha, hu], hbf.trans (.single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hb, Op.blocks]), po hb he (.inl hlt), .inl (by simp [Exec.acq, Exec.acc?, hb, Op.acq])⟩)))⟩

/-- **What a thread does itself after the opening's first meeting, and in the opening, falls into the life of either block of its pair**, in a run that ended. -/
theorem own_life (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) {e : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (h : W.pc t i = 146) {c : Nat} (hc : c < 148) (hl : ld c = ld t.1) : W.H.InLifetime c e := by
  obtain ⟨o, h1, h2, h3⟩ := born he (by rw [h]; decide) hc hl
  obtain ⟨u, hu, -⟩ := thread W c 0 0 hc (by decide) (by decide)
  obtain ⟨z, m, hm, hz, h4⟩ := W.exits R hx hd u
  obtain ⟨a, it, v, ha, h5⟩ := h4 t (by rw [hu, hl])
  have h6 : W.pc t it = 240 := by
    obtain ⟨i', rc, g1, -, -, -, -, ⟨g2, -⟩ | ⟨-, g2, -⟩, -⟩ := round_arr ha
    · cases g2
    · cases g1; exact g2
  have hlt : i < it := by
    by_contra hc
    have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
    have h7 := (W.way t).pot clu_pot hi.le ((W.way t).pc_lt hi) (a := 2) (by rw [show (W.st t i).pc = 146 from h]; decide)
    have h8 := (W.way t).pot clu_pot (i := it) (by omega) ((W.way t).pc_lt (by omega)) (a := 2) (by rw [show (W.st t it).pc = 240 from h6]; decide)
    have h9 : it ≠ i := fun e => by rw [e, h] at h6; cases h6
    have h10 := weigh_mono (st := W.st t) (w := clus) (by decide) (i := it + 1) (j := i) (by omega)
    rw [weigh_succ, show (W.st t it).pc = 240 from h6, show wt clus 240 = 1 by decide] at h10
    omega
  exact ⟨⟨o, h1, h2, .inr h3⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, hu], .inl ((BaseCause.of_po_acc (po he ha (.inl hlt)) he ha).path h5)⟩
end World
end Lachesis.MegaMoe
