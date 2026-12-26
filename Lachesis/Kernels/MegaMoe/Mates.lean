import Kernels.MegaMoe.Stm
import Kernels.MegaMoe.Unison
import Kernels.MegaMoe.Ops
import Kernels.MegaMoe.Reach
import Kernels.MegaMoe.Held

/-! # Who offers what at a meeting -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The last visit to a line that dominates a region: since then the thread is in the region. -/
theorem Way.since_dom {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {H : Nat} {l : List (Nat × Nat)} (ok : domOk H l = true) : ∀ {i}, i ≤ rs.length → within l (st i).pc = true → (st i).pc < len → ∃ j < i, (st j).pc = H ∧ ∀ m, j < m → m ≤ i → within l (st m).pc = true := by
  intro i
  induction i with
  | zero =>
    intro hi h hl
    have := T.dom ok hi h hl; simp [cnt] at this
  | succ i ih =>
    intro hi h hl
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) ((st (i + 1)).pc - a) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, show a + ((st (i + 1)).pc - a) = (st (i + 1)).pc by omega] at this
    have h3 := List.all_eq_true.1 this.2 _ (T.came (by omega) hl).2
    rw [Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h3
    by_cases hH : (st i).pc = H
    · exact ⟨i, by omega, hH, fun m h4 h5 => by rw [show m = i + 1 by omega]; exact h⟩
    · obtain ⟨j, h4, h5, h6⟩ := ih (by omega) (h3.resolve_left hH) (T.pc_lt (by omega))
      refine ⟨j, by omega, h5, fun m h7 h8 => ?_⟩
      by_cases h9 : m = i + 1
      · rw [h9]; exact h
      · exact h6 m h7 (by omega)

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- A thread's lane, and its block's window, in its numbers. -/
theorem ln_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 2 = ln t := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k d t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl

/-- A meeting that went well has its wait. -/
theorem _root_.Lachesis.MegaMoe.meet_wait {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (hμ : i.maskAt e s = full) (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) :
    ∃ sm v, r.own[1]? = some [.acc ⟨[e.meet full s.meets], .read sm (.wait (.reached (e.peers full))) v⟩] := by
  obtain ⟨h7, -⟩ := meet_full (by fullmask) h
  split at h7
  · split at h7 <;> rw [← h7] <;> exact ⟨_, _, rfl⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
    rw [fails_iff, ← h7] at hf
    exact absurd (by simp [StepOut.fail]) (hf [.fail] (by simp [StepOut.fail]))

/-- What a lane hears at a meeting that went well is offered at its own line. -/
theorem _root_.Lachesis.MegaMoe.meet_site {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) {q : Fin 32} {f : Offer} (hq : told.ins q = some f) : f.site = s.pc := by
  have h12 : MeetOk s told.ins = true := by
    by_contra h12
    obtain ⟨_, -, h1, -⟩ := meet_any h
    rw [show MeetOk s told.ins = false by simpa using h12] at h1
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, Option.isSome_none] at h1
    rw [fails_iff, ← h1] at hf
    exact hf [.fail] (by simp [StepOut.fail]) (by simp)
  unfold MeetOk Offers.all at h12
  have := List.all_eq_true.1 h12 q (List.mem_finRange _)
  rw [hq] at this; simpa using this

/-- **Each offer that a lane hears is a mate's at the line it names**, with all that the mate did before. -/
theorem offer_of {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hw : ∃ (k' : Nat) (sm : Strength Rd) (v : Val), rc.own[k']? = some [.acc ⟨[(env k d t).meet full (W.st t i).meets], .read sm (.wait (.reached ((env k d t).peers full))) v⟩]) {l : Loc} {o : Offer} {y : Offers} (hme : MeetR rc l o y)
    {q : Fin 32} {f : Offer} (hq : y q = some f) :
    ∃ (u : Thread k) (i' : Nat) (r' : Rec), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q.val ∧ (W.runs u)[i']? = some r' ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = f.site ∧ ∃ y', MeetR r' l f y' := by
  obtain ⟨k', sm, w1, h3⟩ := hw
  obtain ⟨-, hl2, -⟩ := meets_at hr hme
  rw [W.set.peers, meet_word] at h3
  obtain ⟨b, hb⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.runs t i k' 0 = some _)
  obtain ⟨_, _, _, u, hlane, a', ⟨i', k'', s1, u1, hev, j', o', ins', h'⟩, _⟩ := World.all_joined hb q
  obtain ⟨a1, b1, h1⟩ := id hme
  have hins := (W.met t i a1 b1 _ _ _ ((own_of hr).2 h1) q o').2 ⟨u, i', k'', j', ins', by rw [hl2]; exact h', hlane⟩
  rw [hq] at hins
  cases hins
  obtain ⟨r', hr'⟩ : ∃ r', (W.runs u)[i']? = some r' := by
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'; exact h'.imp fun _ h => h.1
  have hme' : MeetR r' (.meet t.1 (wp t) full (W.st t i).meets) f ins' := ⟨k'', j', (own_of hr').1 h'⟩
  obtain ⟨-, h4, h5, -⟩ := meets_at hr' hme'
  injection h4 with c1 c2 _ c3
  exact ⟨u, i', r', Fin.ext c1.symm, c2.symm, congrArg Fin.val hlane, hr', past_of hev, c3.symm, h5.symm, ins', by rw [hl2]; exact hme'⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.offer_of
