import Kernels.MegaMoeEightGpus.Rounds
import Kernels.MegaMoeEightGpus.Spec
import Kernels.MegaMoeEightGpus.Hits

/-! # What the mates offer a transposed store -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A record whose stages after the meeting have no other meeting has one offer. -/
theorem meet_arg {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (hs : meetStep e s i x ord told pick rest so ok = some (r, s')) (hr : ∀ st ∈ rest, ∀ l o y, Ev.meet l o y ∉ st) {l : Loc} {o : Offer} {y : Offers} (h : MeetR r l o y) : o = ⟨s.pc, x⟩ ∧ y = told.ins := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨st, h4, h5⟩ : ∃ st ∈ r.own, Ev.meet l o y ∈ st := by
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨st, List.mem_of_getElem? h4, List.mem_of_getElem? h5⟩
  have h6 : st ∈ syncEvs e s (i.maskAt e s) x ord told ∨ st = [meetEv e s (i.maskAt e s) x told.ins] ∨ st = [.fail] ∨ st ∈ rest := by
    rcases meet_two hs with ⟨l2, h2, h3⟩ | h3 <;> rw [h3] at h4
    · rcases List.mem_append.1 h4 with h4 | h4
      · exact .inl h4
      · rcases List.mem_append.1 h4 with h4 | h4
        · exact .inr (.inr (.inr h4))
        · rcases h2 with rfl | rfl
          · cases h4
          · exact .inr (.inr (.inl (List.mem_singleton.1 h4)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; tauto
  rcases h6 with h6 | rfl | rfl | h6
  · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl
    · simp only [meetEv, List.mem_cons, Ev.meet.injEq, reduceCtorEq, List.not_mem_nil, or_false] at h5
      exact ⟨h5.2.1, h5.2.2⟩
    · simp at h5
  · simp only [meetEv, List.mem_singleton, Ev.meet.injEq] at h5; exact ⟨h5.2.1, h5.2.2⟩
  · simp at h5
  · exact absurd h5 (hr _ h6 _ _ _)

namespace World

/-- **A lane's offer to a transposed store is its own address at the same line.** -/
theorem stm_offer {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) {n : Nat} {tr : Bool} {a : Src Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .stmatrix n tr a xs)) {told : Told} {v : Nat} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool}
    (hs : meetStep (env k t) (W.st t i) (.stmatrix n tr a xs) v false told pick rest so ok = some (rc, W.st t (i + 1))) {k' : Nat} {x : Ev Loc} {e : W.E} (he : W.H.ev e = .own t (t, i) k' x) (h2 : 2 ≤ k') (hx : x ≠ .fail)
    {q : Nat} {hq : q < 32} {f : Offer} (hf : told.ins ⟨q, hq⟩ = some f) (hsite : f.site = W.pc t i) :
    ∃ (u : Thread k) (i' : Nat), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q ∧ i' < (W.runs u).length ∧ W.Past u i' ∧ W.pc u i' = W.pc t i ∧ (W.st u i').val (env k u) a = some f.arg := by
  have hme := meet_meets hs
  obtain ⟨-, hl2, -⟩ := meets_at hr hme
  -- the returned wait
  obtain ⟨b, w1, hb⟩ : ∃ b w1, W.H.ev b = .own t (t, i) 1 (.acc ⟨[k.own (.meet t.1 (wp t) full (W.st t i).meets)], .read .weak (.wait (.reached 32)) w1⟩) := by
    have h3 : rc.own[1]? = some [.acc ⟨[(env k t).meet full (W.st t i).meets], .read .weak (.wait (.reached ((env k t).peers full))) (told.own 1)⟩] := by
      obtain ⟨i', n', rc', h4, h5, h6⟩ := own_pos he
      cases h4
      obtain rfl := Option.some.inj (hr.symm.trans h5)
      rcases meet_two hs with ⟨l2, h7, h8⟩ | h8
      · rw [h8, (W.nx hr).whole hl rfl]; rfl
      · exfalso
        rw [h8] at h6
        match k', h2, h6 with
        | k' + 2, _, h6 => simp at h6
    rw [W.set.peers, meet_word] at h3
    obtain ⟨b, hb⟩ := W.back he (.inr ⟨rfl, show 1 < k' by omega⟩) ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.X.all t i 1 0 = some _)
    exact ⟨b, _, hb⟩
  obtain ⟨_, _, _, u, hlane, a', ⟨i', k'', s1, u1, hev, j', o', ins', h'⟩, _⟩ := Crew.lane_joined W.set W.later W.he covered W.ha hb ⟨q, hq⟩
  obtain ⟨a1, b1, h1⟩ := hme
  have hins := (W.met t i a1 b1 _ _ _ ((own_of hr).2 h1) ⟨q, hq⟩ o').2 ⟨u, i', k'', j', ins', by rw [hl2]; exact h', hlane⟩
  rw [hf] at hins
  cases hins
  obtain ⟨r', hr'⟩ : ∃ r', (W.runs u)[i']? = some r' := by
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'; exact h'.imp fun _ h => h.1
  have hme' : MeetR r' (k.own (.meet t.1 (wp t) full (W.st t i).meets)) f ins' := ⟨k'', j', (own_of hr').1 h'⟩
  obtain ⟨h3, h4, h5, -, h6⟩ := meets_at hr' hme'
  injection (Prod.mk.inj h4).2 with c1 c2 c3
  have hpc : W.pc u i' = W.pc t i := h5.symm.trans hsite
  have hl' : line (W.pc u i') = (none, .stmatrix n tr a xs) := by rw [hpc]; exact hl
  have hpu : W.Past u i' := past_of hev
  obtain ⟨v', ws, told', pick', rest', so', h7, h8, h9⟩ := (W.nx hr').rec_stm hl' h6
  obtain ⟨h10, -⟩ := meet_arg h8 (fun st hst l o y hm => by
    rcases h9 with rfl | ⟨ls, -, rfl⟩
    · cases hst
    · rw [List.mem_singleton.1 hst] at hm
      obtain ⟨_, -, h⟩ := List.mem_map.1 hm; cases h) hme'
  refine ⟨u, i', Fin.ext c1.symm, c2.symm, (Setup.lane u).symm.trans (congrArg Fin.val hlane), (List.getElem?_eq_some_iff.1 hr').1, hpu, hpc, ?_⟩
  rw [h7, h10]
end World
end Lachesis.MegaMoeEightGpus
