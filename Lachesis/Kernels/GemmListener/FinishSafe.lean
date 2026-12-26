import Kernels.GemmListener.WorldAll
import Kernels.GemmListener.FinishRight
import Kernels.GemmListener.Goes

/-! # The kernel is safe -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded}

/-- A thread none of whose records has an event of its own makes as few records as one that is told no at once: nothing that it was told shows. -/
theorem idle_short (h : Setup k d) {t : Thread k} {rs : List Rec} {z : State} (hr : Issues (env k d t) (env k d t).start rs z) (hn : ∀ r ∈ rs, ∀ st ∈ r.own, st = []) : rs.length ≤ bound h 1 := by
  obtain ⟨st, h0, -, hs⟩ := hr.along
  obtain ⟨n, hle, hb⟩ : ∃ n ≤ bound h 1, Sim k d t (fun _ => 0) n (env k d t).start {} _ :=
    ⟨_, Finset.le_sup (f := fun u : Thread k => (follows (t := u) h 1).choose) (Finset.mem_univ t), (follows (t := t) h 1).choose_spec _ ⟨Nat.one_pos, fun v hv => by omega, by decide⟩⟩
  rw [← h0] at hb
  obtain ⟨pre, post, ts, m, q, F, rfl, hl, -, -, h1⟩ := hb.follow hs
  have hle := hl.trans hle
  rcases h1 with ⟨rfl, -⟩ | ⟨r, post, rfl, hx⟩
  · simpa using hle
  exfalso
  have hn := hn r (by simp)
  cases hx with
  | param h o => exact o fun st hst fp v hv => by rw [hn st hst] at hv; cases hv
  | meet | bad | answer => exact absurd (hn _ (.head _)) (List.cons_ne_nil _ _)

theorem safe (h : Setup k d) : (k.prog d).Safe := by
  refine ⟨⟨(Finset.range (k.nctas + 2)).sup (bound h), fun runs hr E G he ha => ?_⟩, ?_⟩
  · obtain ⟨W, R, rfl, rfl, hd, hl, -⟩ := whole h hr he ha
    have hR := right R he
    refine ⟨fun t => ?_, hR.1, fun hc => hR.2 (hd hc)⟩
    by_cases hv : W.Live t
    · exact (hl t).trans (Finset.le_sup (f := bound h) (Finset.mem_range.2 (Nat.lt_succ_of_le (squares_le R _ ⟨t, rfl, hv⟩))))
    · obtain ⟨z, hz⟩ := hr.1 t
      refine (idle_short h hz fun r hr st hst => ?_).trans (Finset.le_sup (f := bound h) (Finset.mem_range.2 (by omega)))
      by_contra hne
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hst
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
      obtain ⟨e, he⟩ := he.own_event (t := t) (i := i) (k := j) (j := n) (x := y) (by simp [ownAt, hi, hj, hn])
      exact hv ⟨t, e, _, _, _, rfl, he⟩
  · rintro ⟨runs, ⟨hm, hs⟩, E, G, D, _, he, hh, hf, hr⟩
    obtain ⟨W, R, S, hb⟩ := stalled h hm hs he hh hf hr
    obtain ⟨b, h1, h2⟩ := goes R S
    exact h2 (hb b h1)

end Lachesis.GemmListener
