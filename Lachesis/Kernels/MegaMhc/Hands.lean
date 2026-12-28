import Kernels.MegaMhc.Records
import Kernels.MegaMhc.Epochs

/-! # From a warp's lanes to its elected one, and through a line of a leg

A warp's elected lane arrives for all: what a lane did before the warp's barrier is before what the elected lane does after it (`Ways.hands`). In its own leg a thread goes through a proxy fence, a wait for its units or an after-fence (`Ways.proxied`, `Ways.issued`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem items_lt : (Tag.all.all fun t => t.log.items.all fun it => Nat.blt it.o t.log.len) = true := by decide +kernel
theorem Tag.item_lt {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) : it.o < t.log.len := by
  have := List.all_eq_true.1 (List.all_eq_true.1 items_lt t (Tag.mem_all t h)) it hi
  rwa [Nat.blt_eq] at this

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

theorem elected (v : Threads S) : ∃ u, Mate u v ∧ (W.who u).el = true := by
  have hn := (X.setup v.1).nthreads
  have hv := (X.setup v.1).tid v.2
  let l := (Job.ℓ ⟨S, v.1⟩).leader v.2.1 (v.2.2 / 32) full % 32
  have hl : l < 32 := Nat.mod_lt _ (by norm_num)
  refine ⟨⟨v.1, v.2.1, ⟨32 * (v.2.2.val / 32) + l, by change _ < (Job.ℓ ⟨S, v.1⟩).nthreads; omega⟩⟩, ⟨rfl, rfl, by dsimp only; omega⟩, ?_⟩
  rw [W.isEl]
  have e : (32 * (v.2.2.val / 32) + l) / 32 = v.2.2.val / 32 := by omega
  dsimp only
  rw [e, decide_eq_true_eq]
  change l = _
  omega

/-- The turn of a leg. -/
theorem turn_of {u : Threads S} {j i : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (hj : j + (W.who u).skip = 7 + i) (hi : i < (W.who u).turns) (h16 : (W.who u).w < 16) : x.1 = turnTag (W.who u).w (W.who u).el (W.who u).half (decide (i + 1 = (W.who u).turns)) (i % 24) := by
  have h : (W.who u).sched (j + (W.who u).skip) = some x := hx
  rw [hj, Who.sched_turn hi] at h
  rw [← Option.some.inj h]; exact Who.turn_tag hi h16

theorem _root_.Lachesis.MegaMhc.Who.Mate.same {u v : Who} (m : Who.Mate u v) (h2 : 2 ≤ u.w) : u.skip = v.skip ∧ u.turns = v.turns := by
  have e1 := m.late; have e2 := m.w; have e3 := m.b; have e4 := m.prm
  refine ⟨by unfold Who.skip; rw [e1], ?_⟩
  have hr : u.rows = v.rows := by unfold Who.rows; rw [e4]
  have ht : u.iters = v.iters := by unfold Who.iters; rw [e4]
  have hs : u.splits = v.splits := by unfold Who.splits Who.tiles; rw [hr, e3]
  have hk : u.tokens = v.tokens := by unfold Who.tokens Who.token; rw [hr, e2, e3]
  have a : ¬(u.w = 0 ∨ u.w = 1) := by omega
  have b : ¬(v.w = 0 ∨ v.w = 1) := by omega
  unfold Who.turns; rw [ite_eq_right a, ite_eq_right b, e2, hs, ht, hk]

/-- How often a warp has met after a step that is no meeting. -/
theorem meets_past {u : Threads S} {j : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) (hon : it.on = none) (hs : it.stop = false) (hi : W.base u j + it.o < (X.all u).length) (hh : X.Here u (W.base u j + it.o)) :
    (W.st u (W.base u j + it.o + 1)).meets = (W.who u).past (j + (W.who u).skip) + x.1.met it.o := by
  have K := W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le hh)
  have A := (K.item it hit le_rfl hi).at_ (W.coded u) (W.next u hi) hon
  have hm : (lines it.pc).2.mask = none := by unfold Item.stop at hs; simpa using hs
  rw [A.quiet hm]
  have ho : it.o ≤ x.1.log.len := (Tag.item_lt (W.tag_ok u hx) hit).le
  exact W.count u hx ho hi.le (W.paid u _ hi.le hh)

/-- **What a lane did is before what its warp's elected lane does past the warp's next barrier**, at offset `op` of the same turn. -/
theorem hands {v : Threads S} {j i : Nat} {x : Tag × Spot} (hx : W.tag v j = some x) (hj : j + (W.who v).skip = 7 + i) (hi : i < (W.who v).turns) (h2 : 2 ≤ (W.who v).w) (h16 : (W.who v).w < 16) {it : Item} (hit : it ∈ x.1.log.items) (hon : it.on = none) (hs : it.stop = false)
    {e : X.E} {k : Nat} {z : Ev Loc} (he : X.H.ev e = .own v (v, W.base v j + it.o) k z) (c : X.H.Leaves e) {op : Bool → Nat}
    (hp : ∀ h, let t := turnTag (W.who v).w true h (decide (i + 1 = (W.who v).turns)) (i % 24); t.has .pull (op h) = true ∧ x.1.met it.o ≤ t.met (op h)) :
    ∃ u, Mate u v ∧ (W.who u).el = true ∧ (W.who u).w = (W.who v).w ∧ (W.who u).turns = (W.who v).turns ∧ j + (W.who u).skip = 7 + i ∧ ∃ x', W.tag u j = some x' ∧ x'.1 = turnTag (W.who v).w true (W.who u).half (decide (i + 1 = (W.who v).turns)) (i % 24) ∧
      X.Flow (X.H.BasePath e) u (W.base u j + op (W.who u).half + 1) := by
  obtain ⟨u, m, hel⟩ := W.elected v
  have hm := W.who_mate m
  obtain ⟨hk, ht⟩ := hm.same (by rw [← hm.w]; exact h2)
  have hw := hm.w
  have hj' : j + (W.who u).skip = 7 + i := by rw [hk]; exact hj
  have hi' : i < (W.who u).turns := by rw [ht]; exact hi
  have hx' : W.tag u j = some ((W.who u).turn i) := by change (W.who u).sched (j + (W.who u).skip) = _; rw [hj', Who.sched_turn hi']
  have e' := W.turn_of hx' hj' hi' (by rw [← hw]; exact h16)
  rw [hel, ← hw, ht] at e'
  refine ⟨u, m, hel, hw.symm, ht, hj', _, hx', e', fun s i' k' z' hs' hle c' => ?_⟩
  obtain ⟨p1, p2⟩ := hp (W.who u).half
  rw [← e'] at p1 p2
  obtain ⟨it', hit', ho', his⟩ := Tag.has_item p1
  unfold Item.is at his
  rw [Bool.and_eq_true] at his
  replace his := his.2
  split at his <;> first | (cases his; done) | skip
  all_goals first | (rename_i hb _; cases hb; done) | skip
  rename_i n hl
  obtain ⟨r, -, hr, -⟩ := Run.own_pos he
  have hi1 := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨r', -, hr', -⟩ := Run.own_pos hs'
  have hi2 := (List.getElem?_eq_some_iff.1 hr').1
  have hh := (Run.here hs').mono (show W.base u j + op (W.who u).half ≤ i' by omega)
  refine W.pull m hx' hit' hl he hs' (by omega) ?_ c c'
  rw [W.meets_past hx hit hon hs hi1 (Run.here he), ho', W.count u hx' (by rw [← ho']; exact (Tag.item_lt (W.tag_ok u hx') hit').le) (by omega) (W.paid u _ (by omega) hh), Who.past_alike hm (by rw [← hw]; exact h2), hk]
  omega

variable {W}
/-- Past a proxy fence of the shared memory: what reached it. -/
theorem proxied {P : X.E → Prop} {u : Threads S} {j n o : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (h0 : x.1.has .proxy o = true) (F : X.Flow P u n) (hn : n ≤ W.base u j + o) {s : X.E} {i k : Nat} {z : Ev Loc} (hs : X.H.ev s = .own u (u, i) k z) (hi : W.base u j + o < i) :
    ∃ f, X.H.ev f = .own u (u, W.base u j + o) 0 (.fence (.proxy (.sp .shared))) ∧ P f := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos hs
  obtain ⟨f, hf⟩ := W.lit hx h0 rfl (hi.trans (List.getElem?_eq_some_iff.1 hr).1) ((Run.here hs).mono hi)
  exact ⟨f, hf, F hf hn (.inl (by simp [tcgen05, hf]))⟩
/-- Past an after-fence `tcgen05`'s issues, too. -/
theorem issued {P : X.E → Prop} (L : X.Lasts P) {u : Threads S} {j n o : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (h0 : x.1.has .after o = true) (F : X.Flow P u n) (hn : n ≤ W.base u j + o) {s : X.E} {i k : Nat} {z : Ev Loc} (hs : X.H.ev s = .own u (u, i) k z) (hi : W.base u j + o < i) (ht : X.H.tcgen05 s = true) : P s := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos hs
  obtain ⟨f, hf⟩ := W.lit hx h0 rfl (hi.trans (List.getElem?_eq_some_iff.1 hr).1) ((Run.here hs).mono hi)
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  exact L (F hf hn (.inr (by simp [tcAfterFence, hf]))) (CausalPo.base (.of (Prog.po_own hro hf hs (.inl hi)) (.inl (by rw [ht]; simp [tcgen05, hf]))))
end Ways
end Lachesis.MegaMhc
