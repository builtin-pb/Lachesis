import Kernels.MegaMoe.OthersT
import Kernels.MegaMoe.Trap
import Kernels.MegaMoe.Scales

/-! # Nobody halts in the opening -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

theorem dom118 : domOk 118 [(119, 5930)] = true ∧ domOk 240 [(241, 5930)] = true ∧ domOk 242 [(243, 5930)] = true := by decide +kernel
theorem open_lines : line 118 = (none, .cluArrive .relaxed) ∧ line 119 = (none, .cluWait) ∧ line 240 = (none, .cluArrive .release) ∧ line 241 = (none, .cluWait) ∧
    (∀ p ∈ standLs, 119 ≤ p) ∧ (∀ p ∈ standLs, p ≠ 119 → p ≠ 146 → 241 ≤ p) ∧ (∀ p ∈ standLs, p < 242 → p = 119 ∨ p = 146 ∨ p = 241) ∧ together 118 = true ∧ together 240 = true ∧ together 146 = true ∧ together 242 = true ∧ (∀ p ∈ standLs, p ≠ 118 ∧ p ≠ 240 ∧ p ≠ 242) := by decide +kernel

namespace World
theorem stands_in (hs : W.Stands t i) : W.pc t i ∈ standLs := by
  obtain ⟨s1, s2⟩ := stand_ls
  rcases hs with h | h
  · have := List.all_eq_true.1 s1 _ (List.mem_range.2 ((W.way t).pc_lt (Stands.lt (.inl h))))
    obtain ⟨_, _, h, hno⟩ := h
    rw [show waitK (line (W.st t i).pc).2 = true from (h.wait hno).1] at this
    simpa [Nat.beq_eq] using this
  · rw [h.2.2]; exact s2
/-- Whoever stands behind a line that all ways pass has been there. -/
theorem stand_dom {l : List (Nat × Nat)} (h : domOk K l = true) (hs : W.Stands t i) (hl : within l (W.pc t i) = true) : 0 < cnt (W.st t) K i :=
  (W.way t).dom h hs.lt.le hl ((W.way t).pc_lt hs.lt)

/-- **Who rests at a line where its warp meets** waits in one of the line's own stages. -/
theorem Halts.own_stage (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) {i0 : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} {rc : Rec} {z : State} (hr : (W.runs t)[i]? = some rc)
    (hμ : i0.maskAt (env k d t) (W.st t i) = full) (hs : meetStep (env k d t) (W.st t i) i0 x ord told pick rest so ok = some (rc, z)) :
    ∃ j', j = j' + 2 ∧ (∃ m : Nat, (rest[j']?).bind (·[m]?) = some (Ev.acc a)) ∧ ∀ q < rest.length, rc.own[q + 2]? = rest[q]? := by
  obtain ⟨m, hm⟩ := h.at_
  replace hm := (own_of hr).1 hm
  have hb := h.blocks
  rcases meet_two (by fullmask) hs with ⟨l2, h1⟩ | h1
  · have up : ∀ q, rc.own[q + 2]? = (rest ++ l2)[q]? := fun q => by rw [h1]; rfl
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := by
      by_contra hc
      have : j = 0 ∨ j = 1 := by by_contra h2; exact hc ⟨j - 2, by omega⟩
      rcases this with rfl | rfl
      · rw [h1] at hm
        rcases m with _ | _ | m <;> simp [syncEvs, meetEv] at hm
        subst hm; cases hb
      · rw [h1] at hm
        rcases m with _ | m <;> simp [syncEvs] at hm
        subst hm
        exact hno ⟨_, _, by rw [meet_word, W.set.peers]⟩
    refine ⟨j', rfl, ?_, fun q hq => by rw [up, List.getElem?_append_left hq]⟩
    rcases meet_stages hs hm with h2 | ⟨-, h2⟩
    · by_cases hj : j' < rest.length
      · exact ⟨m, by rw [up, List.getElem?_append_left hj] at hm; exact hm⟩
      · exfalso
        obtain ⟨h3, -⟩ := meet_full (by fullmask) hs
        have key : rc.own = syncEvs (env k d t) (W.st t i) full x ord told ++ rest ∨ rc.own = syncEvs (env k d t) (W.st t i) full x ord told ++ rest ++ [[.fail]] ∨ rc.own = [[meetEv (env k d t) (W.st t i) full x told.ins], [.fail]] := by
          split at h3 <;> split at h3 <;> first | (rename_i c; cases c; done) | (rw [← h3]; simp [StepOut.fail])
        rcases key with h4 | h4 | h4 <;> rw [h4] at hm
        · rw [List.getElem?_eq_none (by simp [syncEvs]; omega)] at hm; cases hm
        · rw [List.getElem?_append_right (by simp [syncEvs]; omega)] at hm
          cases h5 : j' + 2 - (syncEvs (env k d t) (W.st t i) full x ord told ++ rest).length with
          | zero => rw [h5] at hm; rcases m with _ | m <;> simp at hm
          | succ q => rw [h5] at hm; simp at hm
        · simp at hm
    · exact ⟨m, h2⟩
  · exfalso
    rw [h1] at hm
    rcases j with _ | _ | j <;> rcases m with _ | m <;> simp [meetEv] at hm

theorem clu_nums (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [118, 119, 240, 241]) : (W.st t i).clu = if W.pc t i = 118 then 0 else if W.pc t i = 119 then 1 else if W.pc t i = 240 then 2 else 3 := by
  have h3 := clu_at (W := W) (t := t) hi.le (W.clean hp)
  have h4 : ∀ {a}, tab [(0, 119, 0), (119, 120, 1), (120, 241, 2), (241, 242, 3)] (W.st t i).pc = some a → weigh (W.st t) clus i = a := fun h => (W.way t).pot clu_pot hi.le ((W.way t).pc_lt hi) h
  have key : ∀ p ∈ [118, 119, 240, 241], tab [(0, 119, 0), (119, 120, 1), (120, 241, 2), (241, 242, 3)] p = some ((if p = 118 then 0 else if p = 119 then 1 else if p = 240 then 2 else 3 : Nat) : Int) := by decide
  have := h4 (key _ h)
  rw [this] at h3
  exact_mod_cast h3

/-- A thread that has left a line of the pair's barrier where it arrives has arrived. -/
theorem round_come (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : n = 0 ∧ W.pc t i = 118 ∨ n = 1 ∧ W.pc t i = 240) : ∃ e o x, W.H.ev e = .own t (t, i) 2 (.acc ⟨[.cround (ld t.1) n], .rmw o .rendezvousArrive none x⟩) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨l1, l2, l3, l4, -⟩ := open_lines
  obtain ⟨o, hl⟩ : ∃ o, line (W.st t i).pc = (none, .cluArrive o) := by
    rcases hpc with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨_, (congrArg line h).trans l1⟩
    · exact ⟨_, (congrArg line h).trans l3⟩
  have hm : (line (W.pc t i)).2.mask.isSome := by rw [show line (W.pc t i) = _ from hl]; rfl
  have hf := W.all_good hr hm hd hp
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · rw [h1.fail] at hf; cases hf
  have hc := clu_nums hi hp (by rcases hpc with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide)
  have hn : (env k d t).round ((W.st t i).clu / 2) = .cround (ld t.1) n := by
    change Loc.cround (k.clusters.clu t.1) _ = _
    rw [W.set.clu (W.set.cta t)]
    rcases hpc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [hc, h] <;> rfl
  obtain ⟨x, told, pick, rest, so, ok, h1, h2⟩ := own_step N hv (by rw [hl]; rfl)
  rcases h2 with ⟨_, _, _, _, _, h2, -⟩ | ⟨o', h2, -, h3⟩ | ⟨h2, -⟩
  · rw [hl] at h2; cases h2
  · rcases meet_two (by fullmask) h1 with ⟨l2, h4⟩ | h4
    · obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h4, h3]; rfl) : ownAt W.runs t i 2 0 = some (.acc ⟨[(env k d t).round ((W.st t i).clu / 2)], .rmw (.strong (.relaxed, o') .cluster) .rendezvousArrive none (told.own 2)⟩))
      rw [hn] at he
      exact ⟨e, _, _, he⟩
    · exfalso; rw [fails_iff, h4] at hf; exact hf [.fail] (by simp) (by simp)
  · rw [hl] at h2; cases h2

/-- **Nobody halts at the pair's barrier**, if every thread of the pair has come to it. -/
theorem no_round (S : W.Stopped) (hn : n = 0 ∧ W.pc t i = 119 ∨ n = 1 ∧ W.pc t i = 241) (H : ∀ u : Thread k, ld u.1 = ld t.1 → ∃ F ≤ (W.runs u).length, W.Past u F ∧ 1 ≤ cnt (W.st u) (if n = 0 then 118 else 240) F) : ¬W.Rests t i := by
  classical
  rintro ⟨j, a, h, hno⟩
  have hr := List.getElem?_eq_getElem h.lt
  have N := W.nx hr
  obtain ⟨l1, l2, l3, l4, -⟩ := open_lines
  have hl : line (W.st t i).pc = (none, .cluWait) := by
    rcases hn with ⟨-, h⟩ | ⟨-, h⟩
    · exact (congrArg line h).trans l2
    · exact (congrArg line h).trans l4
  obtain ⟨-, -, rc, hr', hv, -⟩ := h.wait hno
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  have hc := clu_nums h.lt h.past (by rcases hn with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide)
  have hrd : (env k d t).round ((W.st t i).clu / 2) = .cround (ld t.1) n := by
    change Loc.cround (k.clusters.clu t.1) _ = _
    rw [W.set.clu (W.set.cta t)]
    rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [hc, h] <;> rfl
  obtain ⟨x, told, pick, rest, so, ok, h1, h2⟩ := own_step N hv (by rw [hl]; rfl)
  rcases h2 with ⟨_, _, _, _, _, h2, -⟩ | ⟨o', h2, -⟩ | ⟨-, -, h3⟩
  · rw [hl] at h2; cases h2
  · rw [hl] at h2; cases h2
  obtain ⟨j', rfl, ⟨m, hm⟩, -⟩ := h.own_stage hno hr (by fullmask) h1
  rw [h3, hrd, W.set.cluSize] at hm
  obtain rfl : j' = 0 := by rcases j' with _ | j' <;> [rfl; (simp at hm)]
  obtain rfl : m = 0 := by rcases m with _ | m <;> [rfl; (simp at hm)]
  simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hm
  subst hm
  have hC := round_counted W (ld t.1) n
  let A := (Exec.Counted.finite W.he (.cround (ld t.1) n)).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (.cround (ld t.1) n) a := fun a => by simp [A]
  have hlt := h.lacks S hC hA
  have ht := W.set.cta t
  have hld : ld t.1 % 2 = 0 ∧ ld t.1 ≤ t.1.val := by unfold ld; omega
  choose u hu1 hu2 hu3 using fun q : Fin 1024 => W.thread (ld t.1 + q.val / 512) (q.val % 512 / 32) (q.val % 32) (by have := q.isLt; unfold ld at *; omega) (by omega) (by omega)
  have hu : ∀ q, ld (u q).1 = ld t.1 := fun q => by rw [hu1]; have := q.isLt; unfold ld at *; omega
  have arr : ∀ q, ∃ e i o x, W.H.ev e = .own (u q) (u q, i) 2 (.acc ⟨[.cround (ld t.1) n], .rmw o .rendezvousArrive none x⟩) := fun q => by
    obtain ⟨F, h1, h2, h3⟩ := H (u q) (hu q)
    obtain ⟨i', g1, g2, -⟩ := (W.way (u q)).nth (n := 0) h3
    obtain ⟨e, o, x, he⟩ := round_come (n := n) (show i' < (W.runs (u q)).length by omega) (h2 i' g1) (h2.mono g1.le) (by
      rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl ⟨rfl, g2⟩
      · exact .inr ⟨rfl, g2⟩)
    rw [hu q] at he
    exact ⟨e, i', o, x, he⟩
  choose e i' o x he using arr
  have hinj : Function.Injective e := fun q q' hq => by
    have h1 := he q
    rw [hq, he q'] at h1
    have h2 := (Event.own.inj h1).1
    have h3 := hu1 q; have h4 := hu1 q'; have h5 := hu2 q; have h6 := hu2 q'; have h7 := hu3 q; have h8 := hu3 q'
    rw [← h2] at h3 h5 h7
    exact Fin.ext (by have := q.isLt; have := q'.isLt; omega)
  have h1 : Finset.univ.image e ⊆ A := fun y hy => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hA _).2 ⟨_, _, _, _, _, he q⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- Nobody halts at line 119. -/
theorem no_119 (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hpc : W.pc t i = 119) : ¬W.Rests t i := by
  obtain ⟨d1, -, -⟩ := dom118
  obtain ⟨-, -, -, -, o1, -, -, o2, -⟩ := open_lines
  refine no_round (n := 0) S (.inl ⟨rfl, hpc⟩) fun u _ => all_pass (n := 1) S R (P := fun _ => True) (fun _ _ => trivial) o2 (fun {t i} _ hs => ?_) u trivial
  have := o1 _ (stands_in hs)
  exact stand_dom d1 hs (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; have := (W.way t).pc_lt hs.lt; have h9 : len = 5930 := rfl; exact ⟨by omega, by change (W.st t i).pc < _; omega⟩)
end World
end Lachesis.MegaMoe
