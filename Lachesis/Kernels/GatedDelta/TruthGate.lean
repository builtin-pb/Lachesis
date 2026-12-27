import Kernels.GatedDelta.TruthHandle

/-! # The way of warp 4 to the first barrier

Every branch on it is decided by the warp's number, so its lanes meet at one line, and the allocation goes well. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

noncomputable def runK (K : Regs) (p : Nat) : Option Regs := match line p with
  | (none, .alu o x xs) => bif (match defsOf x with | [q] => Nat.beq q p | _ => false) &&
      (Nat.blt x regs && !inS (spanOf x) 0 && detOp o && Nat.beq xs.length o.arity && Nat.blt p Site.length && (regsOf xs).all fun x => inS (spanOf x) p)
    then (vals 0 K xs).map fun ns => (x, o.apply ns) :: K else none
  | _ => none
noncomputable def runKs (K : Regs) : List Nat → Option Regs
  | [] => some K
  | p :: ps => (runK K p).bind (runKs · ps)

def gateDefs : List Nat := [78, 100, 111, 127, 143, 152, 164, 185, 202, 216, 231, 245, 261, 277, 292, 306, 320, 333, 347, 357, 360, 2138, 2139, 2142]
def gateK : Regs := [(2307, 0), (2306, 0), (2305, 4), (292, 1), (291, 1), (286, 1), (276, 1), (266, 1), (255, 1), (244, 1), (233, 1), (223, 1), (212, 1), (202, 1), (191, 1), (180, 1), (170, 1), (160, 1), (154, 1), (149, 1), (139, 1), (130, 1), (124, 1), (107, 1), (101, 4)]
theorem gateK_run : runKs [(101, 4)] gateDefs = some gateK := by decide +kernel

/-- The lines on the way. -/
def gateS : List (Nat × Nat) := [(0, 79), (100, 101), (110, 112), (127, 129), (143, 144), (152, 154), (164, 165), (184, 186), (201, 204), (215, 218), (230, 233), (245, 247), (260, 262), (276, 279), (291, 294), (305, 308), (319, 322), (333, 335), (347, 348), (355, 358), (360, 363), (2131, 2147)]
def gateM : List Nat := [69, 72, 73, 356, 2141, 2145, 2147]
def gateC (p : Nat) : Nat := (gateM.filter (Nat.blt · p)).length

noncomputable def gateOk (p : Nat) : Bool := !inS gateS p || match line p with
  | (some (c, b), .bra t) => (gateK.lookup c).any fun v => let q := bif (v != 0) == b then t else p + 1; inS gateS q && Nat.beq (gateC q) (gateC p) && inS (spanOf c) p && Nat.blt p Site.length
  | (none, i) => plain i && ((i.mask.isNone && !gateM.contains p && inS gateS (p + 1) && Nat.beq (gateC (p + 1)) (gateC p)) ||
      (i.mask.isSome && gateM.contains p && (easy i || Nat.beq p 2145) && Nat.beq (gateC (p + 1)) (gateC p + 1) && (inS gateS (p + 1) || Nat.ble 6 (gateC p) && Nat.beq p 2147)))
  | _ => false
theorem gate_ok : (List.range 2148).all gateOk = true := by decide +kernel

namespace History
variable {H : History k d} {t u : Thread k} {n i j : Nat} {r s : Rec}

theorem Known.run (hn : n ≤ (H.runs t).length) : ∀ {ps : List Nat} {K K' : Regs}, runKs K ps = some K' → H.Known t n K → H.Known t n K'
  | [], _, _, h, hK => by cases h; exact hK
  | p :: ps, K, K', h, hK => by
    obtain ⟨K1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine Known.run hn h2 ?_
    unfold runK at h1
    split at h1
    · rename_i o x xs hl
      have one : ∀ b : Bool, (bif b then (vals 0 K xs).map fun ns => (x, o.apply ns) :: K else none) = some K1 → b = true ∧ ∃ ns, vals 0 K xs = some ns ∧ (x, o.apply ns) :: K = K1 := by
        intro b h
        cases b with
        | false => cases h
        | true => exact ⟨rfl, Option.map_eq_some_iff.1 h⟩
      obtain ⟨hs, ns, h3, rfl⟩ := one _ h1
      rw [Bool.and_eq_true] at hs
      refine hK.alu hn p hl ?_ h3 hs.2
      have h4 := hs.1
      generalize defsOf x = l at h4
      rcases l with _ | ⟨q, _ | _⟩ <;> simp at h4
      rw [h4]
    · cases h1

/-- The allocation is warp 4's. -/
theorem at_alloc (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : inS [(2144, 2145)] (H.st t i).pc = true) : wp t = 4 := by
  have K := (kw hn past).alu hn 2142 rfl (by decide +kernel) rfl (by decide +kernel)
  have w := H.wp_lt t
  have key : ∀ x : Fin 12, (AluOp.apply (.setp .ne 32 false) [x.val, 4] = 0 ↔ x.val = 4) := by decide +kernel
  have hlen : Site.length = 7598 := by decide
  refine (H.st_tape t).hold H.setup (I := [(2144, 2145)]) (X := [(2143, 2144)]) (by decide +kernel) [] [] rfl hn (fun _ => wp t = 4) (fun _ h => h) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi (by rw [inS_iff] at hp; simp at hp; omega) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  have := (branch hr hx.1 rfl (K.get hi.le hx.1 2307 rfl (by decide +kernel))).1
  refine (key ⟨wp t, w⟩).1 (by_contra fun h => ?_)
  simp only at h
  rw [hx.2] at this; simp [h] at this

/-- Its operands. -/
theorem alloc_regs (hn : i ≤ (H.runs t).length) (past : H.Past t i) (hp : (H.st t i).pc = 2145) : (H.st t i).regs 2304 = some 1584 ∧ (H.st t i).regs 2308 = some 512 := by
  have K := (((H.known_warp hn past).pick 95 rfl rfl .nil).alu hn 2137 (x := 2304) rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2144 (x := 2308) rfl (by decide +kernel) rfl (by decide +kernel)
  exact ⟨K.get le_rfl hp 2304 (c := 1584) rfl (by decide +kernel), K.get le_rfl hp 2308 (c := 512) rfl (by decide +kernel)⟩

open private allocStep baseZero allCells from Kernels.GatedDelta.MeetAlloc in
/-- What the allocation records. -/
theorem alloc_form (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc = 2145) :
    ∃ (u : Told) (v : Pick) (cs : List Loc), r = Tree.meetRecord t (H.st t i).meets 2145 (Nat.pair 512 (adr 560)) false (ArgOk (Nat.pair 512 (adr 560)) u.ins)
      (Tree.allocTail t (H.st t i).meets u v cs) true u ∧ (ln t = 0 → (32 * v.num 0) % 2 ^ 32 = 0 ∧ ∀ l ∈ cs, ¬Held l) := by
  have T := H.st_tape t
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  obtain ⟨k1, k2⟩ := alloc_regs hn past hp
  have hat : Flow.At (fun _ => True) (H.st t i) 2145 (H.st t i).meets [(2304, 1584), (2308, 512)] := ⟨hp, rfl, (fun x v h => by
    simp only [List.lookup_cons, List.lookup_nil] at h
    split at h
    · rename_i h'; cases h; rw [eq_of_beq h']; exact k1
    · split at h
      · rename_i h'; cases h; rw [eq_of_beq h']; exact k2
      · cases h), trivial⟩
  have hc := T.fetch H.setup hr
  have hl : line 2145 = (none, .alloc (.disp 2304 32 0) (.reg 2308)) := rfl
  rw [hp, hl] at hc
  have st := fun u v => allocStep H.setup (t := t) (a := .disp 2304 32 0) (size := .reg 2308) (by rfl) (by rfl) hat u v
  rcases T.next hr with hv | hf
  · obtain ⟨u, v, hst⟩ := Flow.took (by rw [hp]; exact hc) rfl hv
    rw [st] at hst
    obtain ⟨cs, hcs, hst⟩ := Option.bind_eq_some_iff.1 hst
    refine ⟨u, v, cs, (Walk.meet_result H.setup hat rfl hst).1, fun e => ?_⟩
    rw [ite_eq_left e] at hcs
    obtain ⟨_, -, hcs⟩ := Option.bind_eq_some_iff.1 hcs
    refine ⟨baseZero hcs, fun l hl hh => ?_⟩
    unfold Env.span at hcs
    obtain ⟨_, -, h⟩ := mapM_mem hcs l hl
    rcases held_at H.setup h hh with h | ⟨h | h, -⟩ <;> cases h
  · exfalso
    have can : Can (env k d t) (H.st t i) (.alloc (.disp 2304 32 0) (.reg 2308)) := by
      refine ⟨.all, .all, ?_⟩
      rw [st]
      by_cases e : ln t = 0
      · rw [ite_eq_left e, show (guard _ : Option Unit) = some () from ite_eq_left (by decide), Option.bind_some, show 32 * Pick.all.num 0 = 0 from rfl, allCells, Option.bind_some]
        exact Walk.meet_can rfl
      · rw [ite_eq_right e, Option.bind_some]
        exact Walk.meet_can rfl
    obtain ⟨_, _, hz⟩ := can.valid (by rw [hp]; exact hc) rfl
    exact hf.noStep.2 _ _ hz

/-- A stretch that is not entered was not left. -/
theorem inside {I : List (Nat × Nat)} (hc : closed I [] = true) : ∀ {j : Nat}, j ≤ (H.runs t).length → i ≤ j → (H.st t j).pc < Site.length → inS I (H.st t j).pc = true → inS I (H.st t i).pc = true
  | 0, _, h, _, hp => by rw [Nat.le_zero.1 h]; exact hp
  | j + 1, hj, h, hlt, hp => by
    rcases Nat.lt_or_ge j i with h' | h'
    · rw [show i = j + 1 by omega]; exact hp
    have T := H.st_tape t
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
    refine inside hc (j := j) (by omega) h' (T.lt H.setup hr) ?_
    rcases (T.went H.setup hr).goes with hg | hg
    · exact (closed_in hc (T.lt H.setup hr) hg hp).resolve_right (by simp)
    · rw [hg, H.setup.length t] at hlt; omega

theorem gate_closed : closed [(0, 2147)] [] = true := by decide +kernel

/-- **Warp 4 on its way**: its count is that of its line. -/
theorem gate_count (hw : wp t = 4) (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length →
    (inS gateS (H.st t i).pc = true ∧ (H.st t i).meets = gateC (H.st t i).pc) ∨ (2148 ≤ (H.st t i).pc ∧ 7 ≤ (H.st t i).meets)
  | 0, _, _ => by left; rw [(H.st_tape t).zero]; exact ⟨rfl, rfl⟩
  | i + 1, hi, hlt' => by
    have T := H.st_tape t
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have hlt := T.lt H.setup hr
    have mono := T.mono H.setup (i := i) (j := i + 1) (by omega) (by omega)
    rcases gate_count hw hn past (i := i) (by omega) hlt with ⟨h1, h2⟩ | ⟨h, h'⟩
    swap
    · refine .inr ⟨by_contra fun h3 => ?_, by omega⟩
      have := inside gate_closed (i := i) (j := i + 1) (by omega) (by omega) hlt' (by simp [inS]; omega)
      simp [inS] at this; omega
    have K : H.Known t n gateK := Known.run hn gateK_run (hw ▸ kw hn past)
    have hb : (H.st t i).pc < 2148 := by
      rw [inS_iff] at h1
      obtain ⟨z, hz, h3, h4⟩ := h1
      have : gateS.all (fun z => Nat.blt z.2 2148) = true := by decide
      have := List.all_eq_true.1 this z hz
      rw [Nat.blt_eq] at this; omega
    have ok := List.all_eq_true.1 gate_ok _ (List.mem_range.2 hb)
    unfold gateOk at ok
    rw [h1, Bool.not_true, Bool.false_or] at ok
    split at ok
    · rename_i c b tg hl
      obtain ⟨v, h3, h4⟩ := (Option.any_eq_true _ _).1 ok
      simp only [Bool.and_eq_true, Nat.beq_eq] at h4
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h4
      have hg := K.get (by omega : i ≤ n) rfl c h3 (by rw [Bool.and_eq_true]; exact ⟨h7, h6⟩)
      have hq := (branch hr rfl hl hg).1
      have hm := (T.mute H.setup hr (by rw [hl]; rfl)).1
      left
      rw [hq, hm, h2]
      cases hx : (v != 0) == b <;> simp only [hx, Bool.cond_true, Bool.cond_false, ite_true, ite_false, Bool.false_eq_true] at h4 h5 ⊢ <;> exact ⟨h4, h5.symm⟩
    · rename_i a hl
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at ok
      obtain ⟨h3, h4⟩ := ok
      have hq := T.on' H.setup hr (by rw [hl]; exact h3) hlt'
      rcases h4 with ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ | ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩
      · have hm := (T.mute H.setup hr (by rw [hl]; exact Option.isNone_iff_eq_none.1 h4)).1
        left; rw [hq, hm, h2]; exact ⟨h6, h7.symm⟩
      · have hm : ∃ l o ins, MeetR (H.runs t)[i] l o ins := by
          rcases h6 with h6 | h6
          · exact H.easy_meets hr (by rw [hl]; exact h6)
          · obtain ⟨u, v, cs, h, -⟩ := alloc_form hr (past.mono (by omega)) h6
            rw [h]; exact ⟨_, _, _, 0, 0, Tree.meetRecord_offer ..⟩
        have hm := T.counts H.setup hr hm
        rw [hq, hm, h2]
        rcases h8 with h8 | h8
        · exact .inl ⟨h8, h7.symm⟩
        · right; have := Nat.ble_eq.mp h8.1; omega
    · cases ok

theorem gateC_inj : ∀ p ∈ gateM, ∀ q ∈ gateM, gateC p = gateC q → p = q := by decide

/-- A meeting on the way is at one of its lines. -/
theorem gate_line (h : inS gateS (H.st t i).pc = true) (hm : (line (H.st t i).pc).2.mask.isSome) :
    (H.st t i).pc ∈ gateM ∧ (easy (line (H.st t i).pc).2 = true ∨ (H.st t i).pc = 2145) := by
  have hb : (H.st t i).pc < 2148 := by
    obtain ⟨z, hz, h3, h4⟩ := inS_iff.1 h
    have : gateS.all (fun z => Nat.blt z.2 2148) = true := by decide
    have := List.all_eq_true.1 this z hz
    rw [Nat.blt_eq] at this; omega
  have ok := List.all_eq_true.1 gate_ok _ (List.mem_range.2 hb)
  unfold gateOk at ok
  rw [h, Bool.not_true, Bool.false_or] at ok
  split at ok
  · rename_i hl; rw [hl] at hm; cases hm
  · rename_i a hl
    rw [hl] at hm ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at ok
    rcases ok.2 with h4 | h4
    · have h4 := h4.1.1.1
      simp only at hm h4
      rw [Option.isNone_iff_eq_none.1 h4] at hm; cases hm
    · exact ⟨List.contains_iff_mem.1 h4.1.1.1.2, h4.1.1.2⟩
  · cases ok

/-- **Every meeting of warp 4 on its way goes well.** -/
theorem gate_good (hw : wp t = 4) (hr : (H.runs t)[i]? = some r) (here : H.Here t i) (hp : (H.st t i).pc ≤ 2147) (hm : (line (H.st t i).pc).2.mask.isSome) : r.fails = false := by
  rcases H.whole with all | clean
  swap
  · exact H.clean_of clean hr here
  have past : ∀ (u : Thread k) m, H.Past u m := fun u m _ _ _ _ _ _ _ hz => all hz
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  obtain ⟨h1, h2⟩ := (gate_count hw hn (past t i) le_rfl ((H.st_tape t).lt H.setup hr)).resolve_right (by omega)
  obtain ⟨h3, h4⟩ := gate_line h1 hm
  have small : ∀ p ∈ gateM, gateC p < 7 := by decide
  have off : ∀ {u : Thread k} {j : Nat} {s : Rec} {l o ins}, u.1 = t.1 → wp u = wp t → (H.runs u)[j]? = some s → MeetR s l o ins → (H.st u j).meets = (H.st t i).meets → (H.st u j).pc = (H.st t i).pc := by
    intro u j s l o ins g1 g2 hs hx hc
    have hj := (List.getElem?_eq_some_iff.1 hs).1.le
    have := small _ h3
    obtain ⟨g3, g4⟩ := (gate_count (g2.trans hw) hj (past u j) le_rfl ((H.st_tape u).lt H.setup hs)).resolve_right (by omega)
    have g5 := (gate_line g3 (by rw [(H.offer hs hx).2.2.1]; rfl)).1
    exact gateC_inj _ g5 _ h3 (by omega)
  rcases h4 with h4 | h4
  · exact H.easy_good hr h4 here off
  obtain ⟨u, v, cs, hrec, -⟩ := alloc_form hr (past t i) h4
  rw [h4] at off
  let P : Fin 32 → Offer → Prop := fun _ o => o.site = 2145 ∧ o.arg = Nat.pair 512 (adr 560)
  have hoff : H.OffersAt t (H.st t i).meets P := by
    intro t' i' k' j o ins ho
    obtain ⟨s, hs, hx⟩ := H.got ho
    obtain ⟨h1, h2, h3, h4⟩ := H.offer hs hx
    obtain ⟨e1, e2, -, e3⟩ := Loc.meet.inj h1
    have hp := off (Fin.ext e1.symm) e2.symm hs hx e3.symm
    obtain ⟨k1, k2⟩ := alloc_regs (List.getElem?_eq_some_iff.1 hs).1.le (past t' i') hp
    rw [hp, show line 2145 = (none, .alloc (.disp 2304 32 0) (.reg 2308)) from rfl] at h4
    have h5 := h4 rfl
    simp only [argOf, TState.val, k1, k2, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def, Option.some.injEq] at h5
    exact ⟨h2.trans hp, h5.symm⟩
  have reach : H.Reaches t i (H.st t i).meets := fun hz => here i le_rfl hz
  obtain ⟨h1, h2, h3⟩ := hoff.record (pre := []) reach hr (congrArg StepOut.own hrec) (fun _ _ h => h.1) (fun hx => arg_agrees hx fun _ _ h => h.2)
  rw [hrec, h2, Tree.meetRecord, h1]
  rw [ite_eq_left (by rfl)]
  simp only [StepOut.fails, Tree.allocTail]
  by_cases e : ln t = 0
  · rw [ite_eq_left e]; rfl
  · rw [ite_eq_right e]; rfl

end History
end Lachesis.GatedDelta
