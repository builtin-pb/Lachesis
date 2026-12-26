import Kernels.MegaMoeEightGpus.Unison
import Kernels.MegaMoeEightGpus.Moves
import Kernels.MegaMoeEightGpus.Held

/-! # Who offers what at a meeting -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- A thread's lane, and its block's window, in its numbers. -/
theorem ln_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 2 = ln t := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl

/-- A meeting that went well has its wait. -/
theorem _root_.Lachesis.MegaMoeEightGpus.meet_wait {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) :
    ∃ sm v, r.own[1]? = some [.acc ⟨[e.meet (i.maskAt e s) s.meets], .read sm (.wait (.reached (e.peers (i.maskAt e s)))) v⟩] := by
  obtain ⟨-, h7, -⟩ := meetStep_read h
  dsimp only at h7
  split at h7
  · split at h7 <;> rw [← h7] <;> exact ⟨_, _, rfl⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
    rw [fails_iff, ← h7] at hf
    exact absurd (by simp [StepOut.fail]) (hf [.fail] (by simp [StepOut.fail]))

/-- What a lane hears at a meeting that went well is offered at its own line. -/
theorem _root_.Lachesis.MegaMoeEightGpus.meet_site {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) {q : Fin 32} {f : Offer} (hq : told.ins q = some f) : f.site = s.pc := by
  have h12 : MeetOk s told.ins = true := by
    by_contra h12
    obtain ⟨-, h1, -⟩ := meetStep_read h
    dsimp only at h1
    rw [show MeetOk s told.ins = false by simpa using h12] at h1
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, Option.isSome_none] at h1
    rw [fails_iff, ← h1] at hf
    exact hf [.fail] (by simp [StepOut.fail]) (by simp)
  unfold MeetOk Offers.all at h12
  have := List.all_eq_true.1 h12 q (List.mem_finRange _)
  rw [hq] at this; simpa using this

/-- **Each offer that a lane hears is a mate's at the line it names**, with all that the mate did before. -/
theorem offer_of {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hw : ∃ (k' : Nat) (sm : Strength Rd) (v : Val), rc.own[k']? = some [.acc ⟨[(env k t).meet full (W.st t i).meets], .read sm (.wait (.reached ((env k t).peers full))) v⟩]) {l : Loc} {o : Offer} {y : Offers} (hme : MeetR rc l o y)
    {q : Fin 32} {f : Offer} (hq : y q = some f) :
    ∃ (u : Thread k) (i' : Nat) (r' : Rec), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q.val ∧ (W.runs u)[i']? = some r' ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = f.site ∧ ∃ y', MeetR r' l f y' := by
  obtain ⟨k', sm, w1, h3⟩ := hw
  obtain ⟨-, hl2, -⟩ := meets_at hr hme
  rw [W.set.peers, meet_word] at h3
  obtain ⟨b, hb⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.X.all t i k' 0 = some _)
  obtain ⟨_, _, _, u, hlane, a', ⟨i', k'', s1, u1, hev, j', o', ins', h'⟩, _⟩ := Crew.lane_joined W.set W.later W.he covered W.ha hb q
  obtain ⟨a1, b1, h1⟩ := id hme
  have hins := (W.met t i a1 b1 _ _ _ ((own_of hr).2 h1) q o').2 ⟨u, i', k'', j', ins', by rw [hl2]; exact h', hlane⟩
  rw [hq] at hins
  cases hins
  obtain ⟨r', hr'⟩ : ∃ r', (W.runs u)[i']? = some r' := by
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'; exact h'.imp fun _ h => h.1
  have hme' : MeetR r' (k.own (.meet t.1 (wp t) full (W.st t i).meets)) f ins' := ⟨k'', j', (own_of hr').1 h'⟩
  obtain ⟨-, h4, h5, -⟩ := meets_at hr' hme'
  obtain ⟨c1, c2, -, c3⟩ := Front.Loc.meet.inj (Prod.mk.inj h4).2
  exact ⟨u, i', r', Fin.ext c1.symm, c2.symm, (Setup.lane u).symm.trans (congrArg Fin.val hlane), hr', past_of hev, c3.symm, h5.symm, ins', by rw [hl2]; exact hme'⟩
end World
end Lachesis.MegaMoeEightGpus
