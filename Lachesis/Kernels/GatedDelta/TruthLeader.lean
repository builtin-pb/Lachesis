import Kernels.GatedDelta.TruthRegions
import Kernels.GatedDelta.TruthOutput

/-! # The maps are written by one lane

The loader's lines are warp 9's and the output's are warp 11's. Each elects the same lane at every
election, and that lane alone seeds and edits. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The lane that an election of a whole warp gives. -/
def leads (k : KLaunch) (t : Thread k) : Prop := k.leader t.1 (wp t) full % 32 = ln t

instance (t : Thread k) : Decidable (leads k t) := inferInstanceAs (Decidable (_ = _))

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec} {K : Regs}

theorem elect_q (hr : (H.runs t)[i]? = some r) (hf : r.fails = false) {x q : Nat} {m : Src Nat}
    (hc : line (H.st t i).pc = (none, .elect x q m)) : (H.st t (i + 1)).regs q = some (if leads k t then 1 else 0) := by
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  have hmk := fun h => ((line_pair (T.lt H.setup hr)).1 h).meets
  have hmu := fun h => ((line_pair (T.lt H.setup hr)).2 h).mute
  rw [hc] at hcd hmk hmu
  have hk : m = .imm full := by
    cases ht : together (H.st t i).pc with
    | true => have := hmk ht; simp only [Instr.mask, Option.some.injEq, reduceCtorEq, false_or] at this; exact this.1
    | false => have := hmu ht; simp [Instr.mask] at this
  subst hk
  rcases T.next hr with hv | hn
  · obtain ⟨u, v, hst⟩ := Flow.took hcd rfl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨_, hb, l, hl, hst⟩ := hst
    cases hb
    have he : l = Fin.ofNat 32 (k.leader t.1 (wp t) full) := by
      have h1 : (env k d t).elected full = _ := k.env_elected d t.1 (t := t.2) (by have := H.setup.tid t; have := H.setup.nthreads; omega)
      exact Option.some.inj (hl.symm.trans h1)
    obtain ⟨y, h1, h2, h3⟩ := H.met_step hr hf (by rfl) hst
    cases h1
    rw [h2, he]; simp only [TState.set, ite_true]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]; exact Iff.rfl
  · rw [hn.fail] at hf; cases hf

/-- An election's predicate. -/
theorem Known.elect (hn : n ≤ (H.runs t).length) (well : H.Well t n) (hK : H.Known t n K) (p : Nat) {x q : Nat} {m : Src Nat} (hl : line p = (none, .elect x q m))
    (hd : defsOf q = [p]) (side : (Nat.blt q regs && !inS (spanOf q) 0) = true) : H.Known t n ((q, if leads k t then 1 else 0) :: K) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at side
  refine hK.add hn q _ side.1 (.inl side.2) fun {i r} hi hr hp => ?_
  rw [hd, List.mem_singleton] at hp
  have hs : (line p).2.mask.isSome := by
    have T := H.st_tape t
    have hlt := T.lt H.setup hr
    cases ht : together p with
    | true =>
      have := ((line_pair (p := p) (hp ▸ hlt)).1 ht).meets
      rw [hl] at this ⊢
      simp only [Instr.mask, reduceCtorEq, false_or, Option.some.injEq] at this ⊢; rfl
    | false => have := ((line_pair (p := p) (hp ▸ hlt)).2 ht).mute; rw [hl] at this; simp [Instr.mask] at this
  exact elect_q hr (well i hi r hr (by rw [hp]; exact hs)) (by rw [hp]; exact hl)

/-- Lines entered at a branch that is not taken by who is not elected. -/
theorem led (hn : n ≤ (H.runs t).length) (well : H.Well t n) (p : Nat) {x q q' b e : Nat} {m : Src Nat}
    (h1 : line p = (none, .elect x q m)) (h2 : line (p + 1) = (none, .alu (.not 1) q' [.reg q])) (h3 : line (p + 2) = (some (q', true), .bra b))
    (d1 : defsOf q = [p]) (d2 : defsOf q' = [p + 1]) (hc : closed [(p + 3, e)] [(p + 2, p + 3)] = true)
    (side : (Nat.blt q regs && !inS (spanOf q) 0 && Nat.blt q' regs && !inS (spanOf q') 0 && Nat.blt (p + 2) Site.length && inS (spanOf q) (p + 1) && inS (spanOf q') (p + 2) && !Nat.beq b (p + 3)) = true)
    {i : Nat} (hi : i ≤ n) (hp : inS [(p + 3, e)] (H.st t i).pc = true) (hlt : (H.st t i).pc < Site.length) : leads k t := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at side
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := side
  have K1 := (Known.nil (H := H) (t := t) (n := n)).elect hn well p h1 d1 (by simp [s1, s2])
  have K2 := K1.alu hn (p + 1) (ns := [if leads k t then 1 else 0]) h2 d2 (by simp [vals, opd]) (by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq]
    exact ⟨⟨⟨⟨⟨s3, s4⟩, rfl⟩, rfl⟩, by omega⟩, by simp [regsOf, s6]⟩)
  refine (H.st_tape t).hold H.setup hc [] [] rfl hn (fun _ => leads k t) (fun _ h => h) (fun h => by simp [inS] at h) (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi hlt hp
  simp only [List.mem_singleton, Prod.mk.injEq] at hx
  have hg := K2.get hi.le hx.1 q' (c := AluOp.apply (.not 1) [if leads k t then 1 else 0]) (by simp) (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr s5, s7⟩)
  have := (branch hr hx.1 h3 hg).1
  by_contra hno
  rw [ite_eq_right hno, hx.2] at this
  have s8 := Nat.ne_of_beq_eq_false s8
  rw [show AluOp.apply (.not 1) [0] = 1 by decide] at this
  simp at this; omega

theorem kw (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Known t n [(101, wp t)] := (H.known_warp hn past).pick 101 rfl rfl .nil

/-- The output's lines are warp 11's. -/
theorem at_out (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i ≤ n) (hp : inS [(6426, 7595)] (H.st t i).pc = true) : wp t = 11 := by
  have K := ((kw hn past).alu hn 4602 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 6424 rfl (by decide +kernel) rfl (by decide +kernel)
  have hlen : Site.length = 7598 := by decide
  have w := H.wp_lt t
  have key : ∀ x : Fin 12, (AluOp.apply (.setp .eq 32 false) [x.val, 11] ≠ 0 ↔ x.val = 11) ∧ (AluOp.apply (.setp .ne 32 false) [x.val, 11] = 0 ↔ x.val = 11) := by decide +kernel
  refine (H.st_tape t).hold H.setup (I := [(6426, 7595)]) (X := [(4603, 6426), (6425, 6426)]) (by decide +kernel) [] [] rfl hn (fun _ => wp t = 11) (fun _ h => h) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi (by rw [inS_iff] at hp; simp at hp; omega) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with hx | hx
  · have := (branch hr hx.1 rfl (K.get hi.le hx.1 5678 rfl (by decide +kernel))).1
    refine ((key ⟨wp t, w⟩).1).1 fun h => ?_
    simp only at h
    rw [h, hx.2] at this; simp at this
  · have := (branch hr hx.1 rfl (K.get hi.le hx.1 7306 rfl (by decide +kernel))).1
    refine ((key ⟨wp t, w⟩).2).1 (by_contra fun h => ?_)
    simp only at h
    rw [hx.2] at this; simp [h] at this

/-- The loader's lines are warp 9's. -/
theorem at_loader (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i ≤ n) (hp : inS [(5306, 6423)] (H.st t i).pc = true) : wp t = 9 := by
  have K := (kw hn past).alu hn 4600 rfl (by decide +kernel) rfl (by decide +kernel)
  have hlen : Site.length = 7598 := by decide
  have w := H.wp_lt t
  have key : ∀ x : Fin 12, (AluOp.apply (.setp .eq 32 false) [x.val, 9] ≠ 0 ↔ x.val = 9) := by decide +kernel
  refine (H.st_tape t).hold H.setup (I := [(5306, 6423)]) (X := [(4601, 5306)]) (by decide +kernel) [] [] rfl hn (fun _ => wp t = 9) (fun _ h => h) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi (by rw [inS_iff] at hp; simp at hp; omega) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  have := (branch hr hx.1 rfl (K.get hi.le hx.1 5677 rfl (by decide +kernel))).1
  refine (key ⟨wp t, w⟩).1 fun h => ?_
  simp only at h
  rw [h, hx.2] at this; simp at this

/-- **Seeds and edits are the elected lane's.** -/
theorem leader (hr : (H.runs t)[i]? = some r) (well : H.Well t i) (hp : (H.st t i).pc ∈ seedLines ++ editLines) : leads k t := by
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  have hlt := (H.st_tape t).lt H.setup hr
  have key : ∀ p ∈ seedLines ++ editLines, inS [(5313, 5324)] p = true ∨ inS [(5329, 5340)] p = true ∨ inS [(5345, 5356)] p = true ∨ inS [(5420, 5435)] p = true ∨ inS [(5439, 5454)] p = true ∨ inS [(5458, 5475)] p = true ∨
      inS [(6437, 6448)] p = true ∨ inS [(6508, 6527)] p = true := by decide +kernel
  rcases key _ hp with h | h | h | h | h | h | h | h
  · exact led hn well 5310 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 5326 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 5342 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 5417 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 5436 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 5455 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 6434 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt
  · exact led hn well 6505 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) le_rfl h hlt

end History
end Lachesis.GatedDelta
