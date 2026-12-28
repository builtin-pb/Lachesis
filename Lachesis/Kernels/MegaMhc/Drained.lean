import Kernels.MegaMhc.Polls
import Kernels.MegaMhc.Results

/-! # A counter's word when all who add to it have

A launch whose threads have all left leaves each word that it used at zero (`Ways.ready`). A wait for a word cannot stop the run where each step of its launch that adds to the word is there (`Ways.Asks.no_halt`). And all accesses of a word are morally strong, so none races (`Ways.count_race`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Classical

/-- The last addition of a whole launch leaves zero. -/
theorem Balance.leaves {I : Ids} {E : Type} {G : Exec I E} {ls : List I.Loc} {A : Finset E} {amount : E → Nat} {seat : Nat → Nat → E → Prop} {n : Nat → Nat} (B : Balance G ls A amount seat n) (h : G.Admitted)
    {j p : Nat} {f : E} (hf : seat j p f) (top : ∀ r b, seat j r b → b = f ∨ G.co b f) (all : Whole seat n j fun _ => True) : G.wv f = .num 0 := by
  have T := B.tally
  have inA : ∀ {i p a}, seat i p a → a ∈ A := fun h => (B.mem _).2 ⟨_, _, h⟩
  have mem : ∀ {b}, b ∈ insert f (A.filter (G.co · f)) ↔ b = f ∨ b ∈ A ∧ G.co b f := by simp
  have sub : insert f (A.filter (G.co · f)) ⊆ A := fun b hb => (mem.1 hb).elim (fun e => e ▸ inA hf) (·.1)
  obtain ⟨x, hx⟩ := B.split (j := j) sub (fun a ha i p hp => Nat.le_of_not_lt fun lt => by
    obtain ⟨c, hc, co⟩ := B.earlier lt hf hp _ (B.bound hf)
    obtain rfl := B.unique hc hf
    rcases mem.1 ha with rfl | ⟨-, co'⟩
    · exact h.wf.co_irrefl _ co
    · exact h.wf.co_irrefl _ (T.trans h (inA hf) (inA hf) co co'))
    fun i hi a _ p hp r hr => by
      obtain ⟨c, hc, co⟩ := B.earlier hi hp hf r hr
      exact ⟨c, hc, mem.2 (.inr ⟨inA hc, co⟩)⟩
  have w := B.whole (S := insert f (A.filter (G.co · f))) (i := j) fun a _ p hp r hr => by
    obtain ⟨c, hc, -⟩ := all r hr
    exact ⟨c, hc, mem.2 ((top r c hc).imp_right fun k => ⟨inA hc, k⟩)⟩
  rw [T.written h (inA hf), Nat.zero_add, hx, Nat.mod_eq_zero_of_dvd ((Nat.dvd_mul_right _ _).add w)]

section
variable {S : Launches} {X : Run S} (W : Ways X)
include W

/-- **What only reads a counter's word** is a poll, test or wait, of all of it. -/
theorem Ways.count_poll {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hw : ¬X.H.Writes e) {m : Nat} {l : (sid S).Loc} (hl : l ∈ cntw S m) (hin : X.H.In e l) :
    ∃ (u : Threads S) (i k : Nat) (use : Lachesis.Use .thread) (v : Val), (use = .test zero ∨ use = .wait zero) ∧ X.H.ev e = .own u (u, i) k (.acc ⟨glw ⟨S, u.1⟩ .counters (128 * m) 4, .read (.strong .acquire .gpu) use v⟩) := by
  obtain ⟨v, hv, rfl⟩ := mem_cntw.1 hl
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap (κ := ⟨0, by obtain ⟨u, -⟩ := X.hits hi hm; exact Nat.zero_lt_of_lt u.1.isLt⟩) (b := .counters) hi hm hin
  obtain rfl : wr = false := by cases wr; exacts [rfl, (hw (U.writes.1 rfl)).elim]
  obtain ⟨m', v', -, -, -, c, rfl⟩ := H.counts U.who
  obtain ⟨c', h1, -, h2⟩ := Tag.item_asks (W.tag_ok u U.tag) U.item U.place
  have A : W.Asks u j x it c' := ⟨U.tag, h1, U.item, h2⟩
  obtain ⟨i0, k, z, h3⟩ := U.step.step
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h3
  obtain ⟨w, w', rfl⟩ := A.record hr (Run.here h3)
  obtain ⟨i, k, use, y, hu, h⟩ : ∃ (i k : Nat) (use : Lachesis.Use .thread) (y : Val), (use = .test zero ∨ use = .wait zero) ∧ X.H.ev e = .own u (u, i) k (.acc ⟨glw ⟨S, u.1⟩ .counters (128 * c'.word (W.who u) x.2) 4, .read (.strong .acquire .gpu) use y⟩) := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i0, b, z, h, h0⟩
    · obtain ⟨r', n, hr', hz⟩ := Run.own_pos h
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      rcases k with _ | _ | k <;> [skip; skip; simp at hz] <;> (rcases n with _ | n <;> [skip; simp at hz]) <;> cases hz
      exacts [⟨_, _, _, _, .inl rfl, h⟩, ⟨_, _, _, _, .inr rfl, h⟩]
    · obtain ⟨u', i', n, j', r', b0, z', name, h1, h2, h3, -⟩ := Run.unit_pos h
      rw [h0] at h3
      injection h3 with h3 h6 _ _
      subst h3; cases h6
      obtain rfl := Option.some.inj (hr.symm.trans h1)
      simp at h2
  have hin' := hin
  unfold Exec.In at hin'
  rw [(On.own h).fp] at hin'
  obtain ⟨v'', hv'', h8⟩ := mem_cntw.1 hin'
  simp only [Prod.mk.injEq, Loc.heap.injEq, true_and] at h8
  obtain rfl : c'.word (W.who u) x.2 = m := by omega
  exact ⟨u, i, k, use, y, hu, h⟩

/-- **Whatever is done to a counter's word** is an access of all of it at `.gpu` scope. -/
theorem Ways.count_on {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {m : Nat} {l : (sid S).Loc} (hl : l ∈ cntw S m) (hin : X.H.In e l) : On X m e := by
  by_cases hw : X.H.Writes e
  · obtain ⟨κ, p, h⟩ := W.count_write hi hw hl hin; exact h.on
  · obtain ⟨_, _, _, _, _, -, h⟩ := W.count_poll hi hm hw hl hin; exact .own h

/-- **No race on the counters**, whichever launches' the accesses are. -/
theorem Ways.count_race (o : Nat) : ¬X.H.RaceAt ((none, .heap 0 o) : Loc) := by
  rintro ⟨a, b, wa, mb, ia, ib, la, lb, -, h, -⟩
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap (κ := ⟨0, by obtain ⟨u, -⟩ := X.hits ia (.inr wa); exact Nat.zero_lt_of_lt u.1.isLt⟩) (b := .counters) ia (.inr wa) la
  obtain ⟨m, v, -, hv, rfl, -⟩ := H.counts U.who
  have hl : ((none, .heap 0 (128 * m + v)) : Loc) ∈ cntw S m := mem_cntw.2 ⟨v, hv, rfl⟩
  exact h ((W.count_on ia (.inr wa) hl la).strong (W.count_on ib mb hl lb)).atomic

/-- A launch of which every thread has left has filled every seat. -/
theorem Ways.whole_left {κ : Fin S.launches.length} (h : ∀ u : Threads S, u.1 = κ → X.Left u) {m : Nat} (hm : Tile (rowsAt S κ) m) : Whole (fun κ p e => W.Fills κ m p e) (fun κ => ones (rowsAt S κ) m) κ fun _ => True := by
  intro p hp
  obtain ⟨u, j, a, o, c, rfl, hc, rfl, rfl⟩ := W.filler hm hp
  obtain ⟨e, he, -⟩ := W.left_there (h u rfl) hc
  exact ⟨e, he, trivial⟩

/-- **Every word that a finished launch used ends that launch at zero.** -/
theorem Ways.ready {κ : Fin S.launches.length} (h : ∀ u : Threads S, u.1 = κ → X.Left u) : Ready X.H κ (rowsAt S κ) := by
  rintro off ⟨h1, h2, h3⟩
  have h1 : off < 4194304 := h1
  obtain ⟨m, v, hv, rfl⟩ : ∃ m v, v < 4 ∧ off = 128 * m + v := ⟨off / 128, off % 128, h2, by omega⟩
  have hm : m < 32768 := by omega
  have ht : Tile (rowsAt S κ) m := ⟨by rw [show (128 * m + v) / 128 = m by omega] at h3; exact h3, hm⟩
  have all := W.whole_left h ht
  have B := W.balance hm
  have T := B.tally
  let A := (W.adders m).filter fun e => ∃ p, W.Fills κ m p e
  have hA : ∀ {e}, e ∈ A ↔ ∃ p, W.Fills κ m p e := fun {e} => by simp only [A, Finset.mem_filter, W.mem_adders]; exact ⟨(·.2), fun h => ⟨⟨_, h⟩, h⟩⟩
  have sub : ∀ {e}, e ∈ A → e ∈ W.adders m := fun h => (Finset.mem_filter.1 h).1
  obtain ⟨f, hf, top⟩ := Finset.exists_max_image A (fun e => ((W.adders m).filter (X.H.co · e)).card) (by obtain ⟨e, he, -⟩ := all 0 (Nat.zero_le _); exact ⟨e, hA.2 ⟨0, he⟩⟩)
  obtain ⟨p, F⟩ := hA.1 hf
  have top : ∀ b ∈ A, b = f ∨ X.H.co b f := fun b hb => by
    rcases CountedOver.compare X.ha T.counted (sub hb) (sub hf) with e | e | e
    · exact .inr e
    · exact .inl e
    · exact (not_lt.2 (top b hb) (CountedOver.increasing X.ha T.counted (sub hf) (sub hb) e)).elim
  have z := B.leaves X.ha F (fun r b hb => top b (hA.2 ⟨r, hb⟩)) all
  have hl : ((none, .heap 0 (128 * m + v)) : Loc) ∈ cntw S m := mem_cntw.2 ⟨v, hv, rfl⟩
  have store : ∀ {e : X.E}, X.H.Writes e → (∃ t, X.H.thOf e = some t ∧ X.H.launchOf t = κ) → X.H.In e ((none, .heap 0 (128 * m + v)) : Loc) → e ∈ A := by
    rintro e hw ⟨t, h4, h5⟩ hin
    have hi : ¬X.H.IsInit e := by rintro ⟨_, _, h⟩; simp [Exec.thOf, h] at h4
    obtain ⟨κ', p', F'⟩ := W.count_write hi hw hl hin
    obtain ⟨u, i, red, h6, h7⟩ := F'.add
    have := h7.adds.2.2.2.2.1
    obtain rfl : t = u := Option.some.inj (h4.symm.trans this)
    rw [X.launch] at h5
    exact hA.2 ⟨p', by rw [← h5, h6]; exact F'⟩
  obtain ⟨u, i, red, hu, h7⟩ := F.add
  refine ⟨f, ⟨h7.adds.1.writes, ?_, u, h7.adds.2.2.2.2.1, (X.launch u).trans hu⟩, fun w ⟨h4, h5, h6⟩ => top w (store h4 h6 h5), fun i _ => ?_⟩
  · unfold Exec.In; rw [h7.adds.2.2.2.1]; exact hl
  · rw [z]; simp [Val.part, bits]

variable {W} in
/-- **A wait for a counter does not stop the run** where the steps of its launch that add there are there. -/
theorem Ways.Asks.no_halt {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {c : Which} (h : W.Asks u j x it c) (hs : x.2.tk < 2 ^ 24)
    (all : ∀ (v : Threads S) (j' : Nat) (a : Spot) (o : Nat) (c' : Which), v.1 = u.1 → W.Counting v j' a o c' → c'.word (W.who v) a = c.word (W.who u) x.2 → ∃ e, W.Fills u.1 (c.word (W.who u) x.2) ((W.who v).seat a c') e)
    {k : Nat} {b : Access Loc Empty .thread} : ¬X.Halts u (W.base u j + it.o) k b := by
  intro H
  obtain ⟨n, hn⟩ := H.at_
  have hr := List.getElem?_eq_getElem H.lt
  obtain ⟨v, v', er⟩ := h.record hr H.here
  have hm := h.word_lt
  have hb : b = ⟨glw ⟨S, u.1⟩ .counters (128 * c.word (W.who u) x.2) 4, .read (.strong .acquire .gpu) (.wait zero) v'⟩ := by
    have h1 := H.blocks
    unfold ownAt at hn
    rw [hr, er] at hn
    rcases k with _ | _ | k <;> [skip; skip; simp at hn] <;> (rcases n with _ | n <;> [skip; simp at hn]) <;> cases hn
    · cases h1
    · rfl
  subst hb
  have hk : k = 1 := by
    unfold ownAt at hn
    rw [hr, er] at hn
    rcases k with _ | _ | k <;> [skip; rfl; simp at hn]
    rcases n with _ | n <;> [skip; simp at hn]
    cases hn
  subst hk
  obtain ⟨t0, ht0⟩ := H.before (j' := 0) (m := 0) Nat.one_pos (by unfold ownAt; rw [hr, er]; rfl)
  -- the launches that have touched the word
  have whole : ∀ κ p e, W.Fills κ (c.word (W.who u) x.2) p e → Whole (fun κ p e => W.Fills κ (c.word (W.who u) x.2) p e) (fun κ => ones (rowsAt S κ) (c.word (W.who u) x.2)) κ fun _ => True := by
    intro κ p e F
    obtain ⟨h1, h2, -⟩ := F.bound
    rcases Nat.lt_trichotomy κ u.1.val with lt | rfl | lt
    · exact W.whole_left (κ := ⟨κ, h1⟩) (fun w hw => W.ended (by rw [hw]; exact lt) ht0 h.late.2) h2
    · intro p' hp'
      obtain ⟨w, j', a, o, c', hw, hc, h3, rfl⟩ := W.filler h2 hp'
      obtain ⟨e', he'⟩ := all w j' a o c' hw hc h3
      exact ⟨e', he', trivial⟩
    · obtain ⟨w, i, hw, h3, h4⟩ := F.past
      obtain ⟨i0, k', z, h5⟩ := h3.step
      obtain ⟨e', n', q, h6⟩ := W.ended (u := w) (v := u) (by omega) h5 h4
      obtain ⟨h7, rfl, h8⟩ := Run.all_there h6
      have h9 := H.last h6
      have h10 := H.lt
      obtain rfl : n' = W.base u j + it.o := by omega
      rw [hr, er] at h8; cases h8
  obtain ⟨y, h1, h2⟩ := H.fails
  dsimp only at h1 h2
  rw [glw_byte X] at h1
  obtain ⟨w, j', a, o, c', hw, -, -, hc, -, h3, -⟩ := h.registered hs
  obtain ⟨e', he'⟩ := all w j' a o c' hw hc h3
  obtain rfl := (W.balance hm).settled X.ha ⟨e', W.mem_adders.2 ⟨_, _, he'⟩⟩ whole h1
  simp [Op.answers, Op.withVal, zero_eval] at h2
end
end Lachesis.MegaMhc
