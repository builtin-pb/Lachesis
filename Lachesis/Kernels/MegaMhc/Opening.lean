import Kernels.MegaMhc.Block

/-! # What a block does before its barrier

Until line 462 every thread keeps to its route, whatever the others do. So the block's warp 3 has allocated the columns and stored where they begin before any thread reads it, at line 466: that a run gives its threads their routes (`Run.ways`) follows. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

/-! ## Before the barrier and after it -/

private theorem flow_ok : ((List.range 4188).all fun p => (Warp.succs p (line p).1 (line p).2).all fun q =>
    (!(Nat.ble p 461 || Nat.ble 4184 p) || Nat.ble q 462 || Nat.ble 4184 q) && (!(Nat.ble 462 p && Nat.ble p 4185) || Nat.ble 463 q && Nat.ble q 4185)) = true := by decide +kernel

section
variable {k : Job} {t : Thread k} (h : Setup k) {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st)
include h T

private theorem flow {i : Nat} (hi : i < rs.length) : (st i).pc < (env k t).code.length ∧ ((st (i + 1)).pc = (env k t).code.length ∨
    ((st i).pc ≤ 461 ∨ 4184 ≤ (st i).pc → (st (i + 1)).pc ≤ 462 ∨ 4184 ≤ (st (i + 1)).pc) ∧ (462 ≤ (st i).pc ∧ (st i).pc ≤ 4185 → 463 ≤ (st (i + 1)).pc ∧ (st (i + 1)).pc ≤ 4185)) := by
  have hn := T.next (List.getElem?_eq_getElem hi)
  obtain ⟨⟨g, i0⟩, hc⟩ := next_line hn
  obtain ⟨hl, hf⟩ := h.coded t _ _ hc
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  refine ⟨hlt, (went hc (lineOk_parts hf).1 hn).1.symm.imp_right fun h1 => ?_⟩
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 flow_ok (st i).pc (List.mem_range.2 (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega))) _ (by rw [← hl]; exact h1)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, Nat.ble_eq, ← Bool.not_eq_true] at h2
  omega

/-- **A thread is at the first 462 lines until it comes to the barrier**, or at its end. -/
theorem early_pc {i : Nat} (hi : i ≤ rs.length) (h0 : crossed st i = 0) : (st i).pc ≤ 462 ∨ 4184 ≤ (st i).pc := by
  induction i with
  | zero => rw [T.start, h.entry]; split <;> simp [tlen]
  | succ i ih =>
    unfold crossed at h0
    have h1 := ih (by omega) (by omega)
    have h2 : ¬meetsAll (st i).pc = true := by intro h2; rw [ite_eq_left h2] at h0; omega
    have h3 : (st i).pc ≠ 462 := fun h3 => h2 (by rw [h3]; rfl)
    obtain ⟨-, h4 | h4⟩ := flow h T (show i < rs.length by omega)
    · rw [h4, h.length]; unfold tlen; split <;> omega
    · exact h4.1 (by omega)

/-- And never after. -/
theorem late_pc {i : Nat} (hi : i ≤ rs.length) (h0 : 0 < crossed st i) : 463 ≤ (st i).pc := by
  suffices h5 : 463 ≤ (st i).pc ∧ (st i).pc ≤ 4185 ∨ (st i).pc = (env k t).code.length by
    rcases h5 with h5 | h5
    · exact h5.1
    · rw [h5, h.length]; unfold tlen; split <;> omega
  induction i with
  | zero => cases h0
  | succ i ih =>
    obtain ⟨h3, h4 | h4⟩ := flow h T (show i < rs.length by omega)
    · exact .inr h4
    · left
      unfold crossed at h0
      by_cases h2 : 0 < crossed st i
      · have h1 := ih (by omega) h2
        have := h.length (t := t); unfold tlen at this
        rcases h1 with h1 | h1
        · exact h4.2 (by omega)
        · omega
      · have h2 : meetsAll (st i).pc = true := by by_contra h5; rw [ite_eq_right h5] at h0; omega
        have h5 : (st i).pc = 462 ∨ (st i).pc = 4179 := by simpa [meetsAll] using h2
        exact h4.2 (by omega)
end

/-! ## Every thread keeps to its route until then -/

private theorem alloc_items : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 53 || (match t with | .first 3 _ => true | _ => false) && it.on.isNone && decide (it.args = [.lit (1024 + 226584), .lit 256]) && t.log.items.all fun it' => !Nat.beq it'.pc 53 || Nat.beq it'.o it.o) = true := by decide +kernel
private theorem load_items : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 466 || it.on.isNone && decide (it.args = [.lit (1024 + 226584)])) = true := by decide +kernel
private theorem alloc_there : ([true, false].all fun b => (Tag.first 3 b).log.items.any fun it => Nat.beq it.pc 53 && Nat.blt it.o (Tag.first 3 b).log.len) = true := by decide +kernel
private theorem go_sites (u : Who) : u.goes.sites[0]? = some 462 := by
  have h : ∀ r v, (Tag.go r v).sites[0]? = some 462 := fun r v => by
    unfold Tag.sites
    repeat' split
    all_goals rfl
  unfold Who.goes
  repeat' split
  all_goals exact h _ _

def Tag.fst : Tag → Bool
  | first .. => true
  | _ => false
theorem Who.fst_at {u : Who} {j : Nat} {x : Tag × Spot} (hx : u.sched j = some x) (hg : x.1.fst = true) : j = 1 := by
  unfold sched at hx
  split at hx
  · cases hx
    have h6 : u.goes.fst ≠ true := by unfold goes; (repeat' split) <;> exact Bool.false_ne_true
    interval_cases j <;> first | rfl | (cases hg; done) | exact absurd hg h6
  split at hx
  · cases hx
    exfalso; revert hg
    unfold turn
    (repeat' split) <;> first | exact Bool.false_ne_true | (dsimp only; (repeat' split) <;> exact Bool.false_ne_true)
  · exfalso
    have : ∀ {n y}, u.gate n = some y → y.1.fst ≠ true := by
      intro n y hy
      cases n with
      | zero => cases hy; dsimp only; split <;> exact Bool.false_ne_true
      | succ n =>
        simp only [gate, round] at hy
        (repeat' split at hy) <;> cases hy <;> first | exact Bool.false_ne_true | (dsimp only; split <;> exact Bool.false_ne_true)
    unfold tail at hx
    split at hx
    · (repeat' split at hx) <;> cases hx <;> first | cases hg | (dsimp only at hg; split at hg <;> cases hg)
    split at hx
    · split at hx
      · cases hx; cases hg
      · exact this hx hg
    · exact this hx hg

namespace Guide
variable {S : Launches} {X : Run S} (W : Guide X)

/-- **As far as the block's barrier a thread keeps to its route.** -/
theorem early (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {u : Threads S} {i : Nat} (hi : i ≤ (X.all u).length) (hh : X.Here u i) (h0 : crossed (W.st u) i = 0) : W.Paid u i := by
  by_contra hne
  have h1 : ¬(W.st u i).meets ≤ (W.who u).past 6 := fun h1 => hne (W.keeps hT _ u (.inr (Nat.le_refl _)) i hi hh h1)
  obtain ⟨i', h2, h3, h4⟩ : ∃ i' < i, (W.st u i').meets ≤ (W.who u).past 6 ∧ (W.who u).past 6 < (W.st u (i' + 1)).meets := by
    clear hne h0 hh hi
    induction i with
    | zero => rw [(W.tape u).start] at h1; exact absurd (Nat.zero_le _) h1
    | succ i ih =>
      by_cases h5 : (W.st u i).meets ≤ (W.who u).past 6
      · exact ⟨i, Nat.lt_succ_self _, h5, by omega⟩
      · obtain ⟨i', h6, h7⟩ := ih h5; exact ⟨i', by omega, h7⟩
  have hi' : i' < (X.all u).length := by omega
  have hp := W.keeps hT _ u (.inr (Nat.le_refl _)) i' hi'.le (hh.mono h2.le) h3
  have h5 := (Warp.next_meets (W.next u hi')).1
  have h6 : ∃ l o ins, Warp.MeetR (X.all u)[i'] l o ins := by by_contra h6; rw [ite_eq_right h6] at h5; omega
  rw [ite_eq_left h6] at h5
  obtain ⟨l, o, ins, h6⟩ := h6
  obtain ⟨j, x, hx, it, hit, -, hI, -, -, h7, h8⟩ := W.meets_in u hi' hp h6
  have hg : (W.who u).sched 6 = some ((W.who u).goes, (W.who u).start) := rfl
  have hs := go_sites (W.who u)
  obtain ⟨h9, h10⟩ := Who.past_in (u := W.who u) (n' := 0) hx hg (List.getElem?_eq_some_iff.1 h7).1 (List.getElem?_eq_some_iff.1 hs).1 (by omega)
  have hx' : (W.who u).sched (j + (W.who u).skip) = some x := hx
  rw [h9, hg] at hx'
  cases hx'
  rw [h10, hs] at h7
  have := crossed_lt (st := W.st u) (by rw [hI.pc, ← Option.some.inj h7]; rfl) h2
  omega

/-- An item of line 53, on whatever route. -/
theorem alloc_item {u : Threads S} {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) (hp : it.pc = 53) :
    j + (W.who u).skip = 1 ∧ (W.who u).w = 3 ∧ it.on = none ∧ it.args = [.lit (1024 + 226584), .lit 256] ∧ ∀ it' ∈ x.1.log.items, it'.pc = 53 → it'.o = it.o := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 alloc_items _ (Tag.mem_all _ (W.tag_ok u h))) it hit
  rw [hp, show Nat.beq 53 53 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
  have h5 : ∃ e, x.1 = .first 3 e := by split at h1 <;> first | exact ⟨_, by assumption⟩ | cases h1
  obtain ⟨e, h5⟩ := h5
  have hx : (W.who u).sched (j + (W.who u).skip) = some x := h
  have h6 := Who.fst_at hx (by rw [h5]; rfl)
  refine ⟨h6, ?_, by simpa using h2, of_decide_eq_true h3, fun it' h7 h8 => ?_⟩
  · rw [h6] at hx
    cases hx
    injection h5 with h5
    have : min (W.who u).w 4 = 3 := h5
    omega
  · have := List.all_eq_true.1 h4 it' h7
    rw [h8] at this
    exact Nat.eq_of_beq_eq_true (by simpa using this)

private theorem line_466 : lines 466 = (none, .ld .weak (.sp .shared) 4 [369] (.disp 368 64 0)) := by decide +kernel
/-- The step of line 466, on whatever route. -/
theorem at_load {u : Threads S} {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) (hpc : it.pc = 466) (hi : W.base u j + it.o < (X.all u).length) (hp : W.Paid u (W.base u j + it.o)) :
    At (S.prog.env u) (W.st u (W.base u j + it.o)) (.ld .weak (.sp .shared) 4 [369] (.disp 368 64 0)) [1024 + 226584] (X.all u)[W.base u j + it.o] (W.st u (W.base u j + it.o + 1)) := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 load_items _ (Tag.mem_all _ (W.tag_ok u h))) it hit
  rw [hpc, show Nat.beq 466 466 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h1
  have A := ((W.leg u h (m := it.o) (by omega) hp).item it hit (Nat.le_refl _) hi).at_ (W.coded u) (W.next u hi) h1.1
  rw [hpc, line_466, h1.2] at A
  exact A

/-- A step that records something is an item of its leg. -/
theorem item_of {u : Threads S} {i : Nat} (hi : i < (X.all u).length) (hp : W.Paid u i) (hne : (X.all u)[i] ≠ ⟨[], []⟩) :
    ∃ j x it, W.tag u j = some x ∧ it ∈ x.1.log.items ∧ i = W.base u j + it.o ∧ it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u i) := by
  obtain ⟨j, x, o, hx, ho, rfl⟩ := W.find u hi hp
  have K := W.leg u hx (m := o) (by omega) hp
  by_cases hit : ∃ it ∈ x.1.log.items, it.o = o
  · obtain ⟨it, h1, rfl⟩ := hit
    exact ⟨j, x, it, hx, h1, rfl, K.item it h1 (Nat.le_refl _) hi⟩
  · have := K.quiet o (Nat.zero_le _) ho (Nat.le_refl _) hi fun it h1 h2 => hit ⟨it, h1, h2⟩
    rw [List.getElem?_eq_getElem hi] at this; exact (hne (Option.some.inj this)).elim

private theorem line_53 : lines 53 = (none, .alloc (.disp 40 32 0) (.reg 41)) := by decide +kernel

/-- **The step of the allocation**: warp 3's, once, and before the barrier. -/
theorem at_alloc {u : Threads S} {i : Nat} (hi : i < (X.all u).length) (hp : W.Paid u i) (hne : (X.all u)[i] ≠ ⟨[], []⟩) (h53 : (W.st u i).pc = 53) :
    ∃ x it, W.tag u (1 - (W.who u).skip) = some x ∧ it ∈ x.1.log.items ∧ i = W.base u (1 - (W.who u).skip) + it.o ∧ it.pc = 53 ∧ (W.who u).w = 3 ∧
      At (S.prog.env u) (W.st u i) (.alloc (.disp 40 32 0) (.reg 41)) [1024 + 226584, 256] (X.all u)[i] (W.st u (i + 1)) := by
  obtain ⟨j, x, it, h1, h2, h3, hI⟩ := W.item_of hi hp hne
  have h4 := hI.pc.symm.trans h53
  obtain ⟨h5, h6, h7, h8, -⟩ := W.alloc_item h1 h2 h4
  obtain rfl : j = 1 - (W.who u).skip := by omega
  refine ⟨x, it, h1, h2, h3, h4, h6, ?_⟩
  have A := hI.at_ (W.coded u) (W.next u hi) h7
  rw [h4, line_53, h8] at A
  exact A

/-- The warp's lanes offer the same there. -/
theorem _root_.Lachesis.MegaMhc.Meets.arg {k : Job} {t : Thread k} {s s' : State} {x : Nat} {ord agree : Bool} {good : Offers → List (List (Ev Loc)) → Prop} {r : StepOut Loc} (M : Meets k t s s' x ord agree good r) (hr : ∀ ins rest, good ins rest → ∀ st ∈ rest, ∀ l o ins', Ev.meet l o ins' ∉ st)
    {l : Loc} {o : Offer} {ins : Offers} (h : Warp.MeetR r l o ins) : o.arg = x := by
  obtain ⟨st, h1, h2⟩ := h.mem
  obtain ⟨-, ins', ⟨-, u, v, rest, rfl, hg⟩ | ⟨-, rfl⟩⟩ := M
  · rcases List.mem_append.1 h1 with h1 | h1
    · simp only [met, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp at h2
      rw [h2.2.1]
    · exact (hr _ _ hg st h1 _ _ _ h2).elim
  · simp only [missed, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> simp at h2
    rw [h2.2.1]

/-- **The allocation goes well**: warp 3's lane 0 is granted eight units and stores where they begin. -/
theorem allocs (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {u : Threads S} {i : Nat} (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) (hp : W.Paid u i) (hne : (X.all u)[i] ≠ ⟨[], []⟩) (h53 : (W.st u i).pc = 53) :
    ∃ ins a b rest v, (X.all u)[i] = ⟨met ⟨S, u.1⟩ u.2 (W.st u i) (Nat.pair 256 (1024 + 226584)) false ins a b ++ (rest ++ [[.acc ⟨[meetOf u (W.st u i).meets], .read .weak (.wait (.reached 33)) v⟩]]), []⟩ ∧ if u.2.2.val % 32 = 0 then Granted ⟨S, u.1⟩ u.2 (W.st u i) 226584 rest else rest = [] := by
  obtain ⟨-, -, -, -, -, -, -, A⟩ := W.at_alloc hi hp hne h53
  have M := At.alloc (X.setup u.1) A (by decide) (by decide)
  have quiet : ∀ {u : Threads S} {i : Nat} (ins : Offers) (rest : List (List (Ev Loc))), (∃ rest' v, rest = rest' ++ [[.acc ⟨[(Job.own ⟨S, u.1⟩ (.meet u.2.1.val (u.2.2.val / 32) full (W.st u i).meets) : Loc)], .read .weak (.wait (.reached 33)) v⟩]] ∧
      if u.2.2.val % 32 = 0 then Granted ⟨S, u.1⟩ u.2 (W.st u i) 226584 rest' else rest' = []) → ∀ st ∈ rest, ∀ l o ins', Ev.meet l o ins' ∉ st := by
    rintro u i ins rest ⟨rest', v, rfl, hg⟩ st hs l o ins' hm
    split at hg
    · obtain ⟨b, l', u', v', w, -, -, -, rfl⟩ := hg
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp at hm
    · subst hg; simp at hs; subst hs; simp at hm
  obtain ⟨ins0, h0⟩ := M.first (X.setup u.1)
  have h1 : Warp.MeetR (X.all u)[i] _ _ ins0 := ⟨0, 0, h0⟩
  have low : (W.st u i).meets ≤ (W.who u).past 6 := by
    obtain ⟨j, x, hx, it, hit, -, hI, -, -, h7, h8⟩ := W.meets_in u hi hp h1
    obtain ⟨h5, -⟩ := W.alloc_item hx (List.mem_filter.1 hit).1 (hI.pc.symm.trans h53)
    have h9 := (List.getElem?_eq_some_iff.1 h7).1
    have h10 : (W.who u).past (j + (W.who u).skip + 1) = (W.who u).past (j + (W.who u).skip) + x.1.sites.length := by
      conv => lhs; unfold Who.past
      rw [show (W.who u).sched (j + (W.who u).skip) = some x from hx]; rfl
    have := (W.who u).past_mono (show j + (W.who u).skip + 1 ≤ 6 by omega)
    omega
  obtain ⟨ins, a, b, rest, h2, rest', v, rfl, h3⟩ := goes_well hi hh hp (fun v m i' hi' hh' he => W.keeps hT _ v (.inr (Nat.le_refl _)) i' hi'.le hh' (by
      rw [he, Who.past_6, (W.who_mate m).w, ← Who.past_6]; exact low)) M fun _ v m i' hi' hp' he l o ins h => by
    obtain ⟨j, x, hx, it, hit, -, hI, -, h6, -, -⟩ := W.meets_in v hi' hp' h
    have h4 := (W.one_line m hi hi' hp hp' h1 h he.symm).1
    have h5 : (W.st v i').pc = 53 := by rw [hI.pc, ← h6, ← h4]; exact h53
    obtain ⟨-, -, -, -, -, -, -, A'⟩ := W.at_alloc hi' hp' (by rintro h7; rw [h7] at h; obtain ⟨_, _, h⟩ := h; simp at h) h5
    exact (At.alloc (X.setup v.1) A' (by decide) (by decide)).arg quiet h
  exact ⟨ins, a, b, rest', v, h2, h3⟩

/-- The place of a record at the barrier's first round. -/
private theorem gate_items : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 462 || t.goes) = true := by decide +kernel

theorem base_mono (u : Threads S) {j j' : Nat} (h : j ≤ j') : W.base u j ≤ W.base u j' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- Warp 3 has allocated before it comes to the barrier. -/
theorem has_alloc {u : Threads S} (hw : (W.who u).w = 3) {g : Nat} (hg : g < (X.all u).length) (hp : W.Paid u g) (hne : (X.all u)[g] ≠ ⟨[], []⟩) (h : (W.st u g).pc = 462) :
    ∃ i < g, ∃ hi : i < (X.all u).length, (W.st u i).pc = 53 ∧ (X.all u)[i] ≠ ⟨[], []⟩ := by
  obtain ⟨j, x, it, h1, h2, rfl, hI⟩ := W.item_of hg hp hne
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 gate_items _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
  rw [hI.pc.symm.trans h, show Nat.beq 462 462 = true from rfl, Bool.not_true, Bool.false_or] at h3
  have h4 := Who.goes_at h1 h3
  have hs : (W.who u).skip ≤ 1 := by unfold Who.skip; split <;> omega
  have hf : (W.who u).sched 1 = some (.first 3 true, (W.who u).start) := by
    change some ((W.who u).early 1, _) = _
    unfold Who.early; rw [hw]; rfl
  have hy : W.tag u (1 - (W.who u).skip) = some (.first 3 true, (W.who u).start) := by unfold tag; rw [show 1 - (W.who u).skip + (W.who u).skip = 1 by omega]; exact hf
  have h5 := List.all_eq_true.1 alloc_there true (by simp)
  obtain ⟨a, h6, h7⟩ := List.any_eq_true.1 h5
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h7
  have h8 := W.base_next u hy
  have h9 := W.base_mono u (show 1 - (W.who u).skip + 1 ≤ j by omega)
  dsimp only at h8
  have hlt : W.base u (1 - (W.who u).skip) + a.o < W.base u j + it.o := by omega
  have hi : W.base u (1 - (W.who u).skip) + a.o < (X.all u).length := by omega
  have hI' := (W.leg u hy (m := a.o) (by omega) (hp.mono hlt.le)).item a h6 (Nat.le_refl _) hi
  refine ⟨_, hlt, hi, hI'.pc.trans h7.1, fun he => ?_⟩
  obtain ⟨-, -, h10, h11, -⟩ := W.alloc_item hy h6 h7.1
  have A := hI'.at_ (W.coded u) (W.next u hi) h10
  rw [h7.1, line_53, h11] at A
  obtain ⟨ins0, h0⟩ := (At.alloc (X.setup u.1) A (by decide) (by decide)).first (X.setup u.1)
  rw [he] at h0; simp at h0

/-- A thread's records at line 53 are one. -/
theorem one_alloc {u : Threads S} {i i' : Nat} (hi : i < (X.all u).length) (hp : W.Paid u i) (hne : (X.all u)[i] ≠ ⟨[], []⟩) (h : (W.st u i).pc = 53)
    (hi' : i' < (X.all u).length) (hp' : W.Paid u i') (hne' : (X.all u)[i'] ≠ ⟨[], []⟩) (h' : (W.st u i').pc = 53) : i = i' := by
  obtain ⟨x, it, h1, h2, h3, h4, -⟩ := W.at_alloc hi hp hne h
  obtain ⟨x', it', h1', h2', h3', h4', -⟩ := W.at_alloc hi' hp' hne' h'
  cases h1.symm.trans h1'
  rw [h3, h3', (W.alloc_item h1 h2 h4).2.2.2.2 it' h2' h4']
end Guide
end Lachesis.MegaMhc
