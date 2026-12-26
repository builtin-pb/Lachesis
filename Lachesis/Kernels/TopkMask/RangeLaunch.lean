import Kernels.TopkMask.History
import Kernels.TopkMask.Range

/-! # The special registers and the full warps of each launch

The PTX reads just three special registers (K45, K47, K51). Blocks
are numbered in x, as are the 1,024 threads. Every participant in the
full mask exists and waits for the same number of lanes. -/

namespace Lachesis.TopkMask
open Front

theorem sregs : text.program.sregs = [.ctaid .x, .tid .x, .nctaid .x] := by decide +kernel

set_option maxRecDepth 100000 in
theorem zero_bar {guard b n f} (hi : (guard, Instr.bar b n f) ∈ text.program.body) :
    guard = none ∧ b = .imm 0 ∧ n = .imm 0 ∧ f = .sync := by
  have ha : text.program.body.all (fun p => match p.2 with
      | .bar b n f => decide (p.1 = none ∧ b = .imm 0 ∧ n = .imm 0 ∧ f = .sync)
      | _ => true) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ha _ hi)

namespace Call
variable {state j : Nat} {g : Launched} (h : Call state j g)
include h

theorem nthreads : g.ℓ.nthreads = 1024 := by simp [KLaunch.nthreads, PTX.vol, h.block.1]
theorem nctas : g.ℓ.nctas = 3 * groups g.ℓ := by simp [KLaunch.nctas, PTX.vol, h.grid, groups]

end Call

namespace History
variable {S : Launches} (H : History S) (t : S.Thread)

theorem env_tid : (S.prog.env t).tid = t.2.2.val := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem lane : (S.prog.env t).lane.val = t.2.2.val % 32 := by
  simp [Env.lane, env_tid]

theorem meet (m n : Nat) :
    (S.prog.env t).meet m n = (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) m n) := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem bar (b : Fin 16) : (S.prog.env t).bar b = (some t.1.val, .bar t.2.1.val b) := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem thread_inj {u : S.Thread} (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (ht : t.2.2.val = u.2.2.val) : t = u := by
  obtain ⟨κ, c, i⟩ := t
  obtain ⟨κ', c', i'⟩ := u
  change κ = κ' at hk
  subst κ'
  obtain rfl : c = c' := Fin.ext hc
  obtain rfl : i = i' := Fin.ext ht
  rfl

include H

theorem group_thread (κ : Fin S.launches.length) {a c u : Nat}
    (ha : a < groups S.launches[κ].ℓ) (hc : c < 3) (hu : u < 1024) :
    ∃ t : S.Thread, t.1 = κ ∧ t.2.1.val / 3 = a ∧ t.2.1.val % 3 = c ∧ t.2.2.val = u := by
  obtain ⟨_, h⟩ := H.call κ
  have hb : a * 3 + c < S.launches[κ].ℓ.nctas := by rw [h.nctas]; omega
  have ht : u < S.launches[κ].ℓ.nthreads := by rw [h.nthreads]; exact hu
  exact ⟨⟨κ, ⟨_, hb⟩, ⟨_, ht⟩⟩, rfl, (h.group_block ha hc).2.1, (h.group_block ha hc).2.2, rfl⟩

theorem tid : t.2.2.val < 1024 := by
  obtain ⟨_, h⟩ := H.call t.1
  exact lt_of_lt_of_eq t.2.2.isLt h.nthreads

theorem cta : t.2.1.val < 3 * groups S.launches[t.1].ℓ := by
  obtain ⟨_, h⟩ := H.call t.1
  exact lt_of_lt_of_eq t.2.1.isLt h.nctas

theorem initial : (S.prog.env t).start.regs =
    fun r => [t.2.1.val, t.2.2.val, 3 * groups S.launches[t.1].ℓ][r]? := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  have init : (S.prog.env ⟨κ,c,u⟩).start.regs = (S.launches[κ].ℓ.env S.launches[κ].d c u).initial := by
    simp only [Launches.prog]
    split <;> rfl
  rw [init]
  funext r
  have regs := (S.launches[κ].ℓ.kenv S.launches[κ].d c u).initial r
  have sr : S.launches[κ].d.sregs = _ := (congrArg KDecoded.sregs (H.program κ)).trans sregs
  rw [regs, sr]
  rcases r with _ | _ | _ | r
  · change some (c.val % S.launches[κ].ℓ.grid.1) = some c.val
    have hc : c.val < S.launches[κ].ℓ.grid.1 := by
      rw [h.grid_groups.1, ← h.nctas]
      exact c.isLt
    exact congrArg some (Nat.mod_eq_of_lt hc)
  · change some (u.val % S.launches[κ].ℓ.block.1) = some u.val
    rw [h.block.1]
    exact congrArg some (Nat.mod_eq_of_lt (lt_of_lt_of_eq u.isLt h.nthreads))
  · exact congrArg some h.grid_groups.1
  · simp

theorem ctaSize : (S.prog.env t).ctaSize = 1024 := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  simp only [Launches.prog]
  split <;> change 32 * ((S.launches[κ].ℓ.nthreads + 31) / 32) = 1024 <;> rw [h.nthreads]

theorem barCount : (S.prog.env t).barCount 0 true = some 1024 := by
  simp [Env.barCount, H.ctaSize t]

theorem lanes : (S.prog.env t).lanes = full := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  have e : (S.prog.env ⟨κ,c,u⟩).lanes = (S.launches[κ].ℓ.env S.launches[κ].d c u).lanes := by
    simp only [Launches.prog]
    split <;> rfl
  rw [e, KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    have := lt_of_lt_of_eq u.isLt h.nthreads
    exact lt_of_lt_of_eq (by omega) h.nthreads.symm

theorem mates : (S.prog.env t).mates full = List.finRange 32 := by
  rw [Env.mates, H.lanes t]
  decide +kernel

theorem peers : (S.prog.env t).peers full = 32 := by
  rw [Env.peers, H.mates, List.length_finRange]

/-- A shuffle's source lane always has a thread in the same warp. -/
theorem warp_lane (b : Fin 32) : ∃ u : S.Thread, u.1 = t.1 ∧
    u.2.1.val = t.2.1.val ∧ u.2.2.val / 32 = t.2.2.val / 32 ∧ (S.prog.env u).lane = b := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  have hu := lt_of_lt_of_eq u.isLt h.nthreads
  have hb : u.val / 32 * 32 + b.val < S.launches[κ].ℓ.nthreads := by
    exact lt_of_lt_of_eq (by omega) h.nthreads.symm
  refine ⟨⟨κ, c, ⟨_, hb⟩⟩, rfl, rfl, ?_, Fin.ext ?_⟩
  · change (u.val / 32 * 32 + b.val) / 32 = u.val / 32
    omega
  · rw [lane]
    change (u.val / 32 * 32 + b.val) % 32 = b.val
    omega

/-! ## Who writes each word of a row -/

theorem owner (κ : Fin S.launches.length) {r x : Nat} (hr : r < rows S.launches[κ].ℓ)
    (hx : x < vocab S.launches[κ].ℓ) :
    let l := S.launches[κ].ℓ
    ∃ u : S.Thread, u.1 = κ ∧ ∃ i < rounds l, row l (u.2.1.val / 3) i = r ∧
      ∃ n < visits 4 (span l (u.2.1.val % 3)) u.2.2.val, ∃ b < 4,
        u.2.1.val % 3 * chunk l + cursor 4 u.2.2.val n + b = x := by
  obtain ⟨_, h⟩ := H.call κ
  obtain ⟨ha, hi, er⟩ := h.row_cover hr
  obtain ⟨c, hc, u, hu, n, hn, b, hb, ex⟩ := h.visit_cover (.inr rfl) hx
  obtain ⟨v, hv, eg, ec, et⟩ := H.group_thread κ ha hc hu
  refine ⟨v, hv, _, hi, ?_, n, ?_, b, hb, ?_⟩
  · rwa [eg]
  · rwa [ec, et]
  · rwa [ec, et]

/-- Equal row and column force the same thread and dynamic access.
The copy and mask paths use the same visits. -/
theorem owner_unique {u : S.Thread} (hk : t.1 = u.1) {i i' n n' b b' : Nat}
    (hr : row S.launches[t.1].ℓ (t.2.1.val / 3) i = row S.launches[t.1].ℓ (u.2.1.val / 3) i')
    (hn : n < visits 4 (span S.launches[t.1].ℓ (t.2.1.val % 3)) t.2.2.val)
    (hn' : n' < visits 4 (span S.launches[t.1].ℓ (u.2.1.val % 3)) u.2.2.val)
    (hb : b < 4) (hb' : b' < 4)
    (hx : t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 4 t.2.2.val n + b =
      u.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 4 u.2.2.val n' + b') :
    t = u ∧ i = i' ∧ n = n' ∧ b = b' := by
  obtain ⟨_, h⟩ := H.call t.1
  have ht := H.cta t
  have hu := H.cta u
  have he : groups S.launches[u.1].ℓ = groups S.launches[t.1].ℓ :=
    congrArg (fun k : Fin S.launches.length => groups S.launches[k].ℓ) hk.symm
  obtain ⟨hi, ha⟩ := row_inj (by omega) (by omega) hr
  obtain ⟨hc, hl, hm⟩ := h.visit_inj (.inr rfl) (by omega) (by omega)
    (H.tid t) (H.tid u) hn hn' hb hb' hx
  exact ⟨thread_inj t hk (by omega) hl, hi, hm⟩

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.initial
#print axioms Lachesis.TopkMask.History.warp_lane
