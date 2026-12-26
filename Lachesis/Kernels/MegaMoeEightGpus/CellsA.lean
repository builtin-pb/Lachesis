import Kernels.MegaMoeEightGpus.CellsC
import Kernels.MegaMoeEightGpus.Halt

/-! # The lives of a pair's blocks: what each has done before the opening is over, and that its threads end after it

In a run that ended every thread has its exit, at line 6486. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat}

theorem exit_lines : ((List.range len).all fun p => match (line p).2 with | .exit => Nat.beq p 6486 || Nat.beq p 6502 | _ => true) = true ∧ roleAt 6502 = 0 := by decide +kernel
/-- A thread of the epilogue's first warp that comes to the exit has been at the free, once. -/
theorem at5771_once : ∀ r ∈ [16, 17], ∀ q < tlen, potR (tab [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 4045, 0), (4056, 4577, 0), (4591, 5129, 0), (5143, 5772, 0), (5772, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]) [(5771, 1)] r q = true := tabR_ok (by decide +kernel)

theorem dom119 : domOk 119 [(120, 6503)] = true := by decide +kernel
namespace World
/-- **In a run that ended every thread has exited**, at line 6486. -/
theorem exits (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) (u : Thread k) : ∃ (z : W.E) (n q : Nat), W.H.ev z = .own u (u, n) q .exit ∧ W.pc u n = 6486 := by
  obtain ⟨s, hr, he⟩ := hd u
  have he := he.resolve_right fun ⟨t', i, r, j, h, _⟩ => by
    obtain ⟨e, he⟩ := hx.own_event h
    obtain ⟨n, _, hq, hm⟩ := W.X.own_at he
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨rec, hr, st, hs, hj⟩ := hm
    obtain ⟨z, hz⟩ := W.X.issues t'
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    exact h2.noCancel (W.X.no_cancel t') st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj)
  obtain ⟨z, n, q, hz⟩ := W.X.exits hr (fun i _ _ _ _ h => hx.own_event h) (fun {e t r j} h => ok ⟨e, t, r, j, h⟩) he
  refine ⟨z, n, q, hz, ?_⟩
  obtain ⟨n', m, rc, h1, h2, h3⟩ := own_pos hz
  cases h1
  have hi := in_runs hz
  have hv := valid_of_ev hz (by simp) h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have hc := (W.nx h2).fetch
  have h6 : (line (W.pc u n)).2 = .exit := by
    unfold Valid at hv
    rw [hc] at hv
    obtain ⟨_, _, v⟩ := hv
    by_contra he
    have := step_common (fun a mb cm e => W.X.no_cancel u (line (W.pc u n)).1 a mb cm (e ▸ List.mem_of_getElem? hc)) he v st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
    simp at this
  have h7 := List.all_eq_true.1 exit_lines.1 (W.pc u n) (List.mem_range.2 ((W.way u).pc_lt hi))
  rw [h6] at h7
  simp only [Bool.or_eq_true, Nat.beq_eq] at h7
  refine h7.resolve_right fun h8 => ?_
  have := (fit hi.le (past_of hz) (by omega)).2
  rw [h8, exit_lines.2, Nat.zero_testBit] at this; cases this

/-- **Behind line 119 every block of the pair lives**: one of its threads has done something before. -/
theorem born {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 120 ≤ W.pc t i ∧ W.pc t i < 6503) {c : Nat} (hc : c < 148) (hl : ld c = ld t.1) : ∃ o, W.H.IsThread o ∧ W.H.ctaOf o = (k.κ.val, c) ∧ W.H.Before o e := by
  have hi := in_runs he
  have hp := past_of he
  have T := W.way t
  obtain ⟨it, hlt, hpc, -⟩ := T.since_dom dom119 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) h.2
  have hpc : W.pc t it = 119 := hpc
  have hr : (W.runs t)[it]? = some (W.runs t)[it] := List.getElem?_eq_getElem (by omega)
  have N := W.nx hr
  have hl119 : line (W.st t it).pc = (none, .cluWait) := (congrArg line hpc).trans (by decide +kernel)
  have hf := W.all_good hr (by rw [show line (W.pc t it) = _ from hl119]; rfl) (hp it hlt) (hp.mono hlt.le)
  have hv : Valid (env k t) (W.st t it) (W.runs t)[it] (W.st t (it + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · rw [h1.fail] at hf; cases hf
  obtain ⟨x, told, pick, rest, so, ok, h1, h2⟩ := own_step N hv (by rw [hl119]; rfl)
  rcases h2 with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, h2, -⟩ | ⟨-, -, h2⟩
  · rw [hl119] at h2; cases h2
  · rw [hl119] at h2; cases h2
  rw [W.set.cluSize t, env_round, W.set.clu (W.set.cta t)] at h2
  have h3 : ((W.runs t)[it].own[2]?).bind (·[0]?) = some (Ev.acc ⟨[k.own (.cround (ld t.1) ((W.st t it).clu / 2))], .read (.strong .acquire .cluster) (.wait (.reached 1024)) (told.own 2)⟩) := by
    rcases meet_two h1 with ⟨l2, -, h3⟩ | h3
    · rw [h3, h2]; rfl
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  obtain ⟨b, hb⟩ := hp it hlt ((own_of hr).2 h3)
  obtain ⟨u, hu, -⟩ := thread W c 0 0 hc (by decide) (by decide)
  obtain ⟨a, iu, sm, v', ha, hbf, -⟩ := round_all hb (u := u) (by rw [hu]; exact hl)
  exact ⟨a, ⟨_, _, _, _, ha⟩, by rw [cta_own ha, hu], hbf.trans (.single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hb, Op.blocks]), po hb he (.inl hlt), .inl (by simp [Exec.acq, Exec.acc?, hb, Op.acq])⟩)))⟩

/-- What a thread did itself in the opening falls into the life of either block of its pair. -/
theorem opens (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) : Opens W := fun hd {e t i j b} he h {c} hc hl => by
  obtain ⟨o, h1, h2, h3⟩ := born he (by omega) hc hl
  obtain ⟨u, hu, -⟩ := thread W c 0 0 hc (by decide) (by decide)
  obtain ⟨z, m, q, hz, hpc⟩ := W.exits hx ok hd u
  obtain ⟨w, it, v, h4, h5, h6⟩ := early he h hz (by omega) (by rw [hu, hl])
  exact ⟨⟨o, h1, h2, .inr h3⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, hu], .inl (h6.path (path h5 hz (.inl h4) (by simp [Exec.tcgen05, h5]) (by simp [Exec.tcgen05, hz])))⟩

/-- **In a run that ended all columns are given back.** -/
theorem frees (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) {c : Nat} (hc : c < 148) : W.Freed c := by
  obtain ⟨u, h1, h2, h3⟩ := thread W c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, q, hz, hpc⟩ := W.exits hx ok hd u
  have hm := in_runs hz
  have h7 := potR_at (t := u) (at5771_once _ (by have := rk_lt u; rw [h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hm.le (past_of hz) (a := 1) (by rw [hpc]; decide) (by rw [hpc]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h7
  obtain ⟨i, h8, h9, -⟩ := (W.way u).last_visit (K := 5771) (i := m) (n := cnt (W.st u) 5771 m - 1) (by omega)
  have hi : i < (W.runs u).length := by omega
  have hr := List.getElem?_eq_getElem hi
  have hdn : W.Done u i := W.done_of hx u i
  obtain ⟨a1, a2, a3⟩ := at5771 hr h9
  have hf := W.all_good hr (by rw [show line (W.pc u i) = _ from a1]; rfl) hdn ((past_of hz).mono h8.le)
  have hv : Valid (env k u) (W.st u i) (W.runs u)[i] (W.st u (i + 1)) := by
    rcases (W.nx hr).next with h | h
    · exact h
    · rw [h.fail] at hf; cases hf
  obtain ⟨x, told, pick, rest, ok', k1, k2⟩ := dealloc_rest W.set (W.nx hr) hv a1 a2 a3
  obtain ⟨l2, -, k3⟩ := (meet_two k1).resolve_right fun h => by rw [fails_iff, h] at hf; exact hf [.fail] (by simp) (by simp)
  cases k2 with
  | lane _ h => exact absurd h3 h
  | lead v0 v1 cs m _ hcs hm =>
    rw [h1] at k3 hcs
    obtain ⟨f, hf1⟩ := hdn ((own_of hr).2 (by rw [k3]; rfl) : ownAt W.runs u i 2 0 = some (.acc (freeA k (ld c) (rk u) v0)))
    obtain ⟨f', hf2⟩ := hdn ((own_of hr).2 (by rw [k3]; rfl) : ownAt W.runs u i 2 1 = some (.acc ⟨cs, .rmw .weak (.dealloc (rk u) 0 16) none v1⟩))
    exact ⟨u, i, f, f', v0, v1, cs, h1, h3, h9, hf1, hf2, hcs⟩

/-- **The allocators and the bytes of the hand-over are safe.** -/
theorem alloc_hand (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) : (∀ c < 148, Safe W (k.own (.alloc c 2))) ∧ ∀ c < 148, Safe W (k.own (.hand c)) :=
  ⟨fun c _ => allocator_safe W c fun hd _ hc => frees hx ok hd hc, fun _ hc => hand_safe (opens hx ok) hc⟩
end World
end Lachesis.MegaMoeEightGpus
