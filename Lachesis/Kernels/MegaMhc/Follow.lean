import Kernels.MegaMhc.Engine

/-! # A path along a run

`walk_ok`: a run that comes to a path's first place with registers as the path's bank says finds each item of the path at its step, records nothing at the steps between, and comes to the path's last place, all as far as it goes and as what the path owes up to there is so. -/

namespace Lachesis.MegaMhc
open Front Flow

abbrev Recs (L : Type) := List (StepOut L)

/-- The states of a thread that has issued `rs`. -/
structure Tape {L : Type} (e : Env Nat L) (rs : Recs L) (st : Nat → State) : Prop where
  start : st 0 = e.start
  next : ∀ {i r}, rs[i]? = some r → Next e (st i) r (st (i + 1))

theorem tape_of {L : Type} {e : Env Nat L} : ∀ {rs : Recs L} {s z : State}, RunBy (Next e) s rs z → ∃ st : Nat → State, st 0 = s ∧ st rs.length = z ∧ ∀ i r, rs[i]? = some r → Next e (st i) r (st (i + 1))
  | [], s, _, h => ⟨fun _ => s, rfl, h.symm, by simp⟩
  | r :: rs, s, z, ⟨s1, h1, h2⟩ => by
    obtain ⟨st, h0, hz, h⟩ := tape_of h2
    refine ⟨fun i => i.casesOn s st, rfl, hz, fun i r' hr => ?_⟩
    cases i with
    | zero => cases hr; simpa [h0] using h1
    | succ i => exact h i r' hr

/-- The numbers of a path that begins at step `i0`: the given ones below 1000, and what its steps write. -/
def nums (code : Nat → Line) (st : Nat → State) (i0 : Nat) (low : Valuation) : Valuation := fun v =>
  if v < 1000 then low v else (((code (st (i0 + (v - 1000) / 8)).pc).2.dsts[(v - 1000) % 8]?).bind (st (i0 + (v - 1000) / 8 + 1)).regs).getD 0

/-- What a thread's code is: the text's lines, as `lineOk` has them. -/
def Coded {L : Type} (e : Env Nat L) (code : Nat → Line) : Prop := ∀ p l, e.code[p]? = some l → l = code p ∧ lineOk l = true

section
variable {L : Type} {e : Env Nat L} {rs : Recs L} {st : Nat → State} {code : Nat → Line} {cfg : Cfg} {i0 : Nat} {low : Valuation}

theorem next_line {s s' : State} {r : StepOut L} (h : Next e s r s') : ∃ l, e.code[s.pc]? = some l := by
  rcases h with h | h
  · unfold Valid at h; split at h
    · rename_i g i hc; exact ⟨_, hc⟩
    · cases h
  · cases h with
    | error _ line => exact ⟨_, line⟩
    | unset line => exact ⟨_, line⟩

theorem told_nums {o : Nat} (hd : (code (st (i0 + o)).pc).2.dsts.length ≤ 8) : Told (nums code st i0 low) o (code (st (i0 + o)).pc).2 (st (i0 + o + 1)) := by
  intro k d n hk hn
  have hk8 : k < 8 := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
  unfold nums told
  rw [ite_eq_right (by omega), show (1000 + 8 * o + k - 1000) / 8 = o by omega, show (1000 + 8 * o + k - 1000) % 8 = k by omega, hk]
  exact congrArg (·.getD 0) hn

/-- How far a run has kept to a path, as long as what the path owes before step `m` is so. -/
structure Kept (e : Env Nat L) (rs : Recs L) (st : Nat → State) (code : Nat → Line) (ρ : Valuation) (i0 o m : Nat) (P : Log) : Prop where
  item : ∀ it ∈ P.items, it.o ≤ m → i0 + it.o < rs.length → it.Is e ρ (code it.pc) (st (i0 + it.o))
  quiet : ∀ o', o ≤ o' → o' < P.len → o' ≤ m → i0 + o' < rs.length → (∀ it ∈ P.items, it.o ≠ o') → rs[i0 + o']? = some ⟨[], []⟩
  /-- Where a line comes next, it is an item's or it has a step, at the end of what is issued too. -/
  goes : ∀ o', o ≤ o' → o' < P.len → o' ≤ m → i0 + o' ≤ rs.length → (st (i0 + o')).pc < e.code.length → (∃ it ∈ P.items, it.o = o' ∧ it.Is e ρ (code it.pc) (st (i0 + it.o))) ∨ ∃ r y, Valid e (st (i0 + o')) r y
  last : P.len ≤ m → i0 + P.len ≤ rs.length → (st (i0 + P.len)).pc = P.pc ∧ Has ρ P.bank (st (i0 + P.len)) ∨ (st (i0 + P.len)).pc = e.code.length

/-- A step of a path is an item's, or the line has a step. -/
theorem move_can (hw : e.window = 0) {s : State} {ρ : Valuation} {b b' : Bank} {o q : Nat} {l : Line} (hc : e.code[s.pc]? = some l) (hf : lineOk l = true) (h : Has ρ b s) {is : List Item} {ws : List (Nat × Owe)}
    (hm : move cfg o s.pc b l = some (q, b', is, ws)) : (∃ it ∈ is, it.Is e ρ l s) ∨ ∃ r y, Valid e s r y := by
  obtain ⟨g, i⟩ := l
  unfold move at hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨⟨known, t, pos⟩, hgd, hm⟩ := hm
  have hG : Guard.eval e s g = some (known.getD ((t.eval ρ != 0) == pos)) := by
    cases g with
    | none => cases hgd; rfl
    | some p =>
      obtain ⟨p, pos'⟩ := p
      simp only [Option.map_eq_some_iff] at hgd
      obtain ⟨u, hu, hgd⟩ := hgd
      simp only [Guard.eval, TState.val, h hu, Option.map_some]
      split at hgd <;> cases hgd <;> rfl
  have can (hC : Can e s i) : ∃ r y, Valid e s r y := by
    cases hb : known.getD ((t.eval ρ != 0) == pos) with
    | false => exact ⟨_, _, (skip hc (hG.trans (congrArg some hb))).1⟩
    | true => exact hC.valid hc (hG.trans (congrArg some hb))
  have ofs {ts} (hts : rds b i.srcs = some ts) : Item.Is e ρ (g, i) ⟨o, s.pc, known.elim (some (t, pos)) fun _ => none, ts⟩ s ∨ ∃ r y, Valid e s r y := by
    match known, hG with
    | none, hG => exact .inl ⟨rfl, hG, rds_ok hw h hts⟩
    | some true, hG => exact .inl ⟨rfl, hG, rds_ok hw h hts⟩
    | some false, hG => exact .inr ⟨_, _, (skip hc hG).1⟩
  have it {it : Item} (H : it.Is e ρ (g, i) s ∨ ∃ r y, Valid e s r y) (hi : it ∈ is) : (∃ it ∈ is, it.Is e ρ (g, i) s) ∨ ∃ r y, Valid e s r y := H.imp_left fun H => ⟨it, hi, H⟩
  have halu {op d xs} (hi : i = .alu op d xs) (hts : (rds b xs).isSome) : ∃ r y, Valid e s r y := by
    subst hi; obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1 hts
    exact can (alu_can (lineOk_parts hf).1 (rds_ok hw h hts))
  cases known with
  | none =>
    cases i
    case bra => exact .inr (can ⟨.all, .all, _, _, rfl⟩)
    case alu => simp only [Option.bind_eq_some_iff] at hm; obtain ⟨ts, hts, -⟩ := hm; exact .inr (halu rfl (by rw [hts]; rfl))
    all_goals
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
      obtain ⟨ts, hts, _, -, hm⟩ := hm
      cases hm; exact it (ofs hts) (List.mem_singleton_self _)
  | some a => cases a with
    | false => exact .inr ⟨_, _, (skip hc hG).1⟩
    | true =>
      cases i
      case bra => exact .inr (can ⟨.all, .all, _, _, rfl⟩)
      case alu => simp only [Option.map_eq_some_iff] at hm; obtain ⟨ts, hts, -⟩ := hm; exact .inr (halu rfl (by rw [hts]; rfl))
      case unpack =>
        simp only [Option.map_eq_some_iff] at hm
        obtain ⟨u, hu, -⟩ := hm
        exact .inr (can ⟨.all, .all, _, _, by simp only [Instr.step, rd_ok hw h hu]; rfl⟩)
      all_goals
        simp only [Option.bind_eq_some_iff] at hm
        obtain ⟨ts, hts, hm⟩ := hm
        cases hm; exact it (ofs hts) (List.mem_singleton_self _)

theorem move_o {o pc q : Nat} {b b' : Bank} {l : Line} {is : List Item} {ws : List (Nat × Owe)} (h : move cfg o pc b l = some (q, b', is, ws)) : (∀ it ∈ is, it.o = o) ∧ ∀ w ∈ ws, w.1 = o := by
  obtain ⟨g, i⟩ := l
  unfold move at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨known, t, pos⟩, -, h⟩ := h
  split at h
  · cases h; simp
  · cases h; simp
  · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, h⟩ := h; cases h; simp
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts, -, h⟩ := h
    split at h <;> cases h <;> cases (comp o _ ts).2 <;> simp
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ts, -, _, -, h⟩ := h
    cases hc : (comp o _ ts).2 <;> rw [hc] at h <;> cases h <;> simp
  · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, h⟩ := h; cases h; simp
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ts, -, h⟩ := h
    cases known with
    | some a =>
      cases h
      refine ⟨by simp, fun w hw => ?_⟩
      obtain ⟨⟨d, k⟩, -, h⟩ := List.mem_filterMap.1 hw
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    | none => simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, h⟩ := h; cases h; simp

theorem walk_o : ∀ {f o pc : Nat} {b : Bank} {P : Log}, walk cfg code f o pc b = some P → o < P.len ∧ ∀ it ∈ P.items, o ≤ it.o ∧ it.o < P.len
  | 0, _, _, _, _, h => by cases h
  | f + 1, o, pc, b, P, h => by
    simp only [walk, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, b', is, ws⟩, hm, h⟩ := h
    cases hs : cfg.stop q with
    | true => rw [hs] at h; cases h; exact ⟨Nat.lt_succ_self _, fun it hit => by have := (move_o hm).1 it hit; simp only; omega⟩
    | false =>
      rw [hs] at h
      simp only [Bool.cond_false, Option.map_eq_some_iff] at h
      obtain ⟨R, hR, rfl⟩ := h
      obtain ⟨h1, h2⟩ := walk_o hR
      refine ⟨by simp only; omega, fun it hit => ?_⟩
      rcases List.mem_append.1 hit with hit | hit
      · have := (move_o hm).1 it hit; simp only; omega
      · have := h2 it hit; simp only; omega

theorem walk_ok (T : Tape e rs st) (hw : e.window = 0) (hc : Coded e code) : ∀ {f o pc : Nat} {b : Bank} {P : Log}, walk cfg code f o pc b = some P →
    ((st (i0 + o)).pc = pc ∧ Has (nums code st i0 low) b (st (i0 + o))) → ∀ m, (∀ w ∈ P.owes, w.1 < m → w.2.holds (nums code st i0 low)) → o < P.len ∧ Kept e rs st code (nums code st i0 low) i0 o m P
  | 0, _, _, _, _, h, _, _, _ => by cases h
  | f + 1, o, pc, b, P, h, ⟨hpc, hb⟩, m, how => by
    simp only [walk, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, b', is, ws⟩, hm, h⟩ := h
    subst hpc
    -- the step, where there is one
    have step (hlt : i0 + o < rs.length) : ∃ r, rs[i0 + o]? = some r ∧ Moved e (nums code st i0 low) (code (st (i0 + o)).pc) o q b' is ws (st (i0 + o)) r (st (i0 + o + 1)) := by
      have hr := List.getElem?_eq_getElem hlt
      have hn := T.next hr
      obtain ⟨l, hl⟩ := next_line hn
      obtain ⟨h1, h2⟩ := hc _ _ hl
      refine ⟨_, hr, ?_⟩
      rw [← h1] at hm ⊢
      obtain ⟨g, i⟩ := l
      have := told_nums (low := low) (code := code) (st := st) (i0 := i0) (o := o) (by rw [← h1]; exact (lineOk_parts h2).2.1)
      rw [← h1] at this
      exact move_ok hw hl h2 hb hm hn this
    -- the items of the step, and none where it is quiet
    have here (it) (hit : it ∈ is) (hlt : i0 + it.o < rs.length) (h0 : it.o = o ∨ it.o ≠ o) : it.o = o → it.Is e (nums code st i0 low) (code it.pc) (st (i0 + it.o)) := by
      intro ho; rw [ho] at hlt ⊢
      obtain ⟨r, -, hM⟩ := step hlt
      have := (hM.items it hit).2
      rwa [← this.pc]
    have io := (move_o hm).1
    have at_ (hlt : (st (i0 + o)).pc < e.code.length) : (∃ it ∈ is, it.o = o ∧ it.Is e (nums code st i0 low) (code it.pc) (st (i0 + it.o))) ∨ ∃ r y, Valid e (st (i0 + o)) r y := by
      obtain ⟨h1, h2⟩ := hc _ _ (List.getElem?_eq_getElem hlt)
      rw [← h1] at hm
      refine (move_can hw (List.getElem?_eq_getElem hlt) h2 hb hm).imp_left fun ⟨it, hit, I⟩ => ⟨it, hit, io it hit, ?_⟩
      rw [io it hit, ← I.pc, ← h1]; exact I
    cases hs : cfg.stop q with
    | true =>
      rw [hs] at h; cases h
      refine ⟨Nat.lt_succ_self _, fun it hit _ hlt => here it hit hlt (.inl (io it hit)) (io it hit), fun o' h1 h2 _ hlt hn => ?_, fun o' h1 h2 _ _ hlt => ?_, fun h1 h2 => ?_⟩
      · obtain rfl : o' = o := by simp only at h2; omega
        obtain ⟨r, hr, hM⟩ := step hlt
        rw [hr, hM.quiet (List.eq_nil_iff_forall_not_mem.2 fun it hit => hn it hit (io it hit))]
      · obtain rfl : o' = o := by simp only at h2; omega
        exact at_ hlt
      · obtain ⟨r, hr, hM⟩ := step (by simp only at h2; omega)
        exact hM.on fun w hw => how w hw (by have := (move_o hm).2 w hw; simp only at h1; omega)
    | false =>
      rw [hs] at h
      simp only [Bool.cond_false, Option.map_eq_some_iff] at h
      obtain ⟨R, hR, rfl⟩ := h
      -- where the thread goes on
      by_cases hgo : i0 + o < rs.length ∧ o < m ∧ (st (i0 + o + 1)).pc ≠ e.code.length
      · obtain ⟨hlt, hom, hne⟩ := hgo
        obtain ⟨r, hr, hM⟩ := step hlt
        have h3 := (hM.on fun w hw => how w (List.mem_append_left _ hw) (by have := (move_o hm).2 w hw; omega)).resolve_right hne
        obtain ⟨h4, K⟩ := walk_ok T hw hc (o := o + 1) hR h3 m fun w hw => how w (List.mem_append_right _ hw)
        refine ⟨by simp only; omega, fun it hit ho hlt => ?_, fun o' h1 h2 h2' hlt' hn => ?_, fun o' h1 h2 h2' hlt' hc' => ?_, K.last⟩
        · rcases List.mem_append.1 hit with hit | hit
          · exact here it hit hlt (.inl (io it hit)) (io it hit)
          · exact K.item it hit ho hlt
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · rw [hr, hM.quiet (List.eq_nil_iff_forall_not_mem.2 fun it hit => hn it (List.mem_append_left _ hit) (io it hit))]
          · exact K.quiet o' h1 h2 h2' hlt' fun it hit => hn it (List.mem_append_right _ hit)
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact (at_ hc').imp_left fun ⟨it, hit, H⟩ => ⟨it, List.mem_append_left _ hit, H⟩
          · exact (K.goes o' h1 h2 h2' hlt' hc').imp_left fun ⟨it, hit, H⟩ => ⟨it, List.mem_append_right _ hit, H⟩
      · -- the run is over, or the cut is here
        have hlen := (walk_o hR).1
        have hend : ∀ o', o < o' → o' ≤ m → i0 + o' < rs.length → False := fun o' h1 h2 h3 => by
          refine hgo ⟨by omega, by omega, fun hd => ?_⟩
          obtain ⟨l, hl⟩ := next_line (T.next (List.getElem?_eq_getElem (show i0 + o + 1 < rs.length by omega)))
          rw [hd] at hl; simp at hl
        have hlen' : o < R.len := by omega
        refine ⟨hlen', fun it hit ho hlt => ?_, fun o' h1 h2 h2' hlt' hn => ?_, fun o' h1 h2 h2' hlt' hc' => ?_, fun h1 h2 => ?_⟩
        · rcases List.mem_append.1 hit with hit | hit
          · exact here it hit hlt (.inl (io it hit)) (io it hit)
          · exact (hend _ (by have := (walk_o hR).2 it hit; omega) ho hlt).elim
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · obtain ⟨r, hr, hM⟩ := step hlt'
            rw [hr, hM.quiet (List.eq_nil_iff_forall_not_mem.2 fun it hit => hn it (List.mem_append_left _ hit) (io it hit))]
          · exact (hend _ h1 h2' hlt').elim
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact (at_ hc').imp_left fun ⟨it, hit, H⟩ => ⟨it, List.mem_append_left _ hit, H⟩
          · refine (hgo ⟨by omega, by omega, fun hd => ?_⟩).elim
            rcases Nat.eq_or_lt_of_le (show i0 + o' ≤ rs.length from hlt') with h3 | h3
            · rcases Nat.eq_or_lt_of_le (show o + 1 ≤ o' from h1) with rfl | h4
              · exact absurd hd (by rw [← Nat.add_assoc] at hc'; omega)
              · obtain ⟨l, hl⟩ := next_line (T.next (List.getElem?_eq_getElem (show i0 + o + 1 < rs.length by omega)))
                rw [hd] at hl; simp at hl
            · obtain ⟨l, hl⟩ := next_line (T.next (List.getElem?_eq_getElem (show i0 + o + 1 < rs.length by omega)))
              rw [hd] at hl; simp at hl
        · simp only at h1 h2
          exact (hend (o + 1) (by omega) (by omega) (by omega)).elim
end
end Lachesis.MegaMhc
