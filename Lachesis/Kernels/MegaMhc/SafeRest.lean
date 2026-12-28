import Kernels.MegaMhc.SafeData
import Kernels.MegaMhc.Lines

/-! # What is left of safety: accesses of no place, cancels, initial values and the ends of the threads -/

namespace Lachesis.MegaMhc
open Front Flow Exec

section
variable {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State} {i : Instr Nat} {r : StepOut L}

theorem bytes_ne {sp : Win} {al m n : Nat} {ls : List L} (h : e.bytes sp al m n = some ls) (hm : 0 < m) : ls ≠ [] := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  have := (Front.mapM_getElem? h).1
  rw [List.length_range] at this
  rintro rfl; simp at this; omega
theorem elems_ne {sp : Win} {w m n : Nat} {ls : List (List L)} (h : e.elems sp w m n = some ls) (hw : 0 < w) {fp : List L} (hf : fp ∈ ls) : fp ≠ [] := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := mapM_mem h fp hf
  have := (Front.mapM_getElem? h).1
  rw [List.length_range] at this
  rintro rfl; simp at this; omega

/-- A line of which every access names a byte or a word at least, by its operands' sizes. -/
def sized : Instr Nat → Bool
  | .ld _ _ n .. | .st _ _ n .. | .atom _ _ n .. | .spin _ _ n .. => Nat.blt 0 n
  | .mbInit .. | .arrive .. | .waitLoop .. | .alu .. | .approx .. | .unpack .. | .bra .. | .fence .. | .policy .. | .prefetchMap .. | .groupCommit .. | .asyncWait .. | .exit => true
  | .redAsync _ n _ _ _ none => Nat.blt 0 n
  | .commit _ none => true
  | .bar _ _ .sync | .barWarp .. | .shfl .. | .elect .. | .setmaxnreg | .tcWait .. => true
  | _ => false

theorem sized_took (h : Took e s i r z) (hi : sized i = true) : (∀ un ∈ r.unit, ∀ b ∈ un, b.fp ≠ []) ∧ (i.mask = none → ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp ≠ []) := by
  obtain ⟨told, pick, h⟩ := h
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep e s i' x ord told pick rest so ok = some (r, z) → ∀ un ∈ r.unit, ∀ b ∈ un, b.fp ≠ [] := fun h => by
    obtain ⟨-, rfl, -⟩ := meetStep_read h
    dsimp only
    split_ifs <;> exact nofun
  cases i
  case bar b n f =>
    cases f <;> first | (cases hi; done) | skip
    refine ⟨?_, fun h => by simp [Instr.mask] at h⟩
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at h
    casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption)
  case barWarp | shfl | elect | setmaxnreg | tcWait =>
    refine ⟨?_, fun h => by simp [Instr.mask] at h⟩
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    first | exact mt h | (casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption))
  all_goals first | (cases hi; done) | skip
  case ld | st =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    refine ⟨nofun, fun _ st hst b hb => ?_⟩
    rw [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine elems_ne (by assumption) (Nat.le_of_ble_eq_true hi) ?_
    first | exact List.fst_mem_of_mem_zipIdx h5 | exact (List.of_mem_zip h5).1
  case atom | spin | mbInit | arrive | waitLoop =>
    simp only [Instr.step, Env.mbar, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    refine ⟨nofun, fun _ st hst b hb => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    (try casesm* _ ∨ _) <;> subst_vars <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> first | exact bytes_ne (by assumption) (Nat.le_of_ble_eq_true hi) | exact bytes_ne (by assumption) (by decide)
  case redAsync sem n o a x m =>
    cases m <;> [skip; cases hi]
    simp only [Instr.step, Option.isSome_none, Bool.false_eq_true, ite_false, Option.mapM_none, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    refine ⟨fun un hu b hb => ?_, fun _ st hst b hb => by simp at hst; subst hst; simp at hb⟩
    simp only [List.mem_singleton] at hu; subst hu
    simp at hb; subst hb
    exact bytes_ne (by assumption) (Nat.le_of_ble_eq_true hi)
  case commit m c =>
    cases c <;> [skip; cases hi]
    simp only [Instr.step, Option.mapM_none, Env.dests, Env.mbar, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    refine ⟨fun un hu b hb => ?_, fun _ st hst b hb => by simp at hst; subst hst; simp at hb⟩
    rename_i us hus
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hus
    obtain ⟨_, ⟨fp, h1, rfl⟩, rfl⟩ := hus
    rw [List.mem_singleton] at hu; subst hu
    rw [List.mem_singleton] at hb; subst hb
    exact bytes_ne h1 (by decide)
  all_goals
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    try casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨nofun, fun _ st hst b hb => by simp at hst; try (subst hst; simp at hb)⟩
theorem Item.Is.code {ρ : Valuation} {it : Item} (h : it.Is e ρ (lines it.pc) s) (hc : Coded e lines) (hn : Next e s r z) : e.code[s.pc]? = some ((lines it.pc).1, (lines it.pc).2) := by
  obtain ⟨l, hl⟩ := next_line hn
  obtain ⟨rfl, -⟩ := hc _ _ hl
  rw [hl, h.pc]
theorem sized_next {g : Guard Nat} (hn : Next e s r z) (hl : e.code[s.pc]? = some (g, i)) (hi : sized i = true) : (∀ un ∈ r.unit, ∀ b ∈ un, b.fp ≠ []) ∧ (i.mask = none → ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp ≠ []) := by
  have no : ∀ {b : Access L Empty .thread}, Ev.acc b ∉ [Ev.fail] := by simp
  rcases next_did hn with ⟨R, q, z', g', i', -, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [hl] at h1; cases h1
    obtain ⟨h5, h6⟩ := sized_took h2 hi
    exact ⟨h3 ▸ h5, fun hm st hst b hb => (h4 st hst).elim (fun h => h6 hm st h b hb) fun h => (no (h ▸ hb)).elim⟩
  · exact ⟨by rw [h1]; exact nofun, fun _ st hst b hb => (no (h2 st hst ▸ hb)).elim⟩
end

/-- Each item gives nothing to a unit, or it is a tensor's copy, a product, or the allocator's. -/
private theorem sized_items : (Tag.all.all fun t => t.log.items.all fun it => (match it.place with | some (.fill ..) | some (.save ..) | some (.mma ..) => true | some (.tcSt ..) | some (.tcLd ..) | some .alloc | some .dealloc => (lines it.pc).2.mask.isSome | _ => false) || sized (lines it.pc).2) = true := by decide +kernel

private theorem fill_items : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.fill b ..) => decide (b ∈ inputs) | _ => true) = true := by decide +kernel
variable {S : Launches} {X : Run S} {e : X.E}

/-- **Every access of a thread itself names a place.** -/
theorem Ways.own_place (W : Ways X) {u : Threads S} {i k : Nat} {b : Access Loc Empty .thread} (h : X.H.ev e = .own u (u, i) k (.acc b)) : b.fp ≠ [] := by
  obtain ⟨r, n, hr, h3⟩ := Run.own_pos h
  obtain ⟨hi, hre⟩ := List.getElem?_eq_some_iff.1 hr
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h3
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  have hp := W.paid u i hi.le (Run.here h)
  obtain ⟨j, x, it, hx, hit, rfl, I⟩ := W.item_of hi hp (fun h0 => by rw [← hre, h0] at h1; cases h1)
  have hok := W.tag_ok u hx
  cases hs : it.stop with
  | true =>
    have hm := Item.stop_mem hit hs
    have H : W.Stands u _ j x it := ⟨hx, hm, rfl, I, (x.1.site_at hok hm).1, Guide.count (W := W.toGuide) u hx (W.stops_lt u hx it hm).le hi.le hp⟩
    obtain ⟨pre, r0, y, ord, agree, h4, h5, -, -, ins, ⟨-, p, q, rest, rfl, hS⟩ | ⟨-, rfl⟩⟩ := H.record hi
    · rw [← hre, h4] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · rcases h5 with rfl | ⟨c, rfl⟩
        · cases h1
        · rw [List.mem_singleton] at h1; subst h1; simp at h2
      rcases List.mem_append.1 h1 with h1 | h1
      · simp only [met, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at h2 <;> subst h2 <;> simp
      · exact (hS _ h1).2.2 b h2
    · rw [← hre, h4] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · rcases h5 with rfl | ⟨c, rfl⟩
        · cases h1
        · rw [List.mem_singleton] at h1; subst h1; simp at h2
      · simp only [missed, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at h2
  | false =>
    have hm : (lines it.pc).2.mask = none := by simpa [Item.stop] using hs
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 sized_items x.1 (Tag.mem_all _ hok)) it hit
    rcases Bool.or_eq_true_iff.1 h5 with h5 | h5
    · obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 (List.all_eq_true.1 item_place x.1 (Tag.mem_all _ hok)) it hit)
      have ho : it.on = none := by
        unfold Item.place at hp'; cases h : it.on with
        | none => rfl
        | some => simp [h] at hp'
      have R := place_rec (X.setup u.1) (W.nums hx (Who.at_of (W.fits u).w hx)) (I.at_ (W.coded u) (W.next u hi) ho) (by unfold Item.place at hp'; simpa [ho] using hp')
      rw [hp', hm] at h5
      rw [← hre] at h1
      cases p <;> simp only [Option.isSome_none, Bool.false_eq_true] at h5
      · obtain ⟨_, _, h6⟩ := R; rw [h6] at h1; simp [tileRec] at h1; subst h1; simp at h2
      · obtain ⟨_, _, _, h6⟩ := R; rw [h6] at h1; simp [storeRec] at h1; subst h1; simp at h2
      · obtain ⟨_, _, h6⟩ := R; rw [h6] at h1; simp at h1; subst h1; simp at h2
    · exact (sized_next (W.next u hi) (I.code (W.coded u) (W.next u hi)) h5).2 hm st (hre ▸ h1) b h2

/-- **An access of no place is of data**, and writes a number: a copy of a tile's part beyond its map's end is one. -/
theorem Ways.empties (W : Ways X) (hs : ∀ (κ : Fin S.launches.length) c o, X.H.FedAt (sm ⟨S, κ⟩ c o)) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (h0 : X.H.fp e = []) : X.H.Data e ∧ (X.H.Writes e → (X.H.wv e).owed = false) := by
  obtain ⟨u, j, x, it, p, wr, U, -⟩ := W.touches hi hm
  have num : (∃ n, X.H.wv e = .num n) → (X.H.wv e).owed = false := fun ⟨n, h⟩ => by rw [h]; rfl
  rcases U.step with ⟨k, z, h⟩ | ⟨i0, b, z, h, h'⟩
  · exfalso
    cases z with
    | acc a => exact W.own_place h (by rw [Exec.fp_own h] at h0; exact List.map_eq_nil_iff.1 h0)
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
  · have hb : b.fp = [] := by rw [Exec.fp_unit h] at h0; exact List.map_eq_nil_iff.1 h0
    cases p with
    | fill b' o q y =>
      obtain ⟨h1, D⟩ := U.given rfl h
      have hin : b' ∈ inputs := by
        have h2 := List.all_eq_true.1 (List.all_eq_true.1 fill_items x.1 (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
        rw [U.place] at h2; exact of_decide_eq_true h2
      have wt : X.H.Writes e → wr = true := U.writes.2
      obtain ⟨fp, op⟩ := b
      rcases D with ⟨-, v, rfl⟩ | ⟨s, rfl⟩ | rfl | ⟨-, h2⟩
      · exact ⟨.unit_read h, fun hw => by simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw⟩
      · exact ⟨.copy h, fun hw => by obtain rfl := wt hw; exact num (fill_num hin U h h1 (.inl ⟨s, rfl⟩))⟩
      · exact ⟨.unit_write h, fun hw => by obtain rfl := wt hw; exact num (fill_num hin U h h1 (.inr rfl))⟩
      · dsimp only at h2 hb; rw [hb] at h2; simp [mb] at h2
    | save b' o y =>
      obtain ⟨h1, D⟩ := U.given rfl h
      have wt : X.H.Writes e → wr = true := U.writes.2
      obtain ⟨fp, op⟩ := b
      rcases D with ⟨v, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨.unit_read h, fun hw => by simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw⟩
      · exact ⟨.copy h, fun hw => by obtain rfl := wt hw; exact num (U.number (hs u.1) h rfl h1)⟩
    | mma q r o y acc =>
      obtain ⟨h1, D⟩ := U.given rfl h
      obtain ⟨fp, op⟩ := b
      rcases D with ⟨-, v, rfl⟩ | ⟨-, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, V, rfl⟩
      iterate 3 exact ⟨.unit_read h, fun hw => by simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw⟩
      exact ⟨.unit_write h, fun _ => num ⟨V, by simp [Exec.wv, Exec.acc?, h]⟩⟩
    | tcSt m =>
      obtain ⟨h1, V, D⟩ := U.given rfl h
      obtain ⟨fp, op⟩ := b
      dsimp only at D; subst D
      exact ⟨.unit_write h, fun _ => num ⟨V, by simp [Exec.wv, Exec.acc?, h]⟩⟩
    | tcLd q more =>
      obtain ⟨h1, v, D⟩ := U.given rfl h
      obtain ⟨fp, op⟩ := b
      dsimp only at D; subst D
      exact ⟨.unit_read h, fun hw => by simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw⟩
    | alloc | dealloc =>
      exfalso
      obtain ⟨r, hr, R⟩ := U.record
      obtain ⟨u', i', n, j', r', b0, z', name, g1, g2, g3, -⟩ := Run.unit_pos h
      rw [h'] at g3; cases g3
      obtain rfl := Option.some.inj (hr.symm.trans g1)
      rw [R.1] at g2; cases g2
    | _ =>
      exfalso
      have hok := W.tag_ok _ U.tag
      have h5 := List.all_eq_true.1 (List.all_eq_true.1 sized_items x.1 (Tag.mem_all _ hok)) it U.item
      rw [U.place, Bool.false_or] at h5
      obtain ⟨u', i', n, j', r', b0, z', name, g1, g2, g3, g4, g5, -⟩ := Run.unit_pos h
      rw [h'] at g3; cases g3
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 g1
      obtain ⟨un, g6, g7⟩ := Option.bind_eq_some_iff.1 g2
      have I := (W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hlt.le (Run.here h'))).item it U.item le_rfl hlt
      have := (sized_next (W.next u hlt) (I.code (W.coded u) (W.next u hlt)) h5).1 un (List.mem_of_getElem? g6) b0 (List.mem_of_getElem? g7)
      injection g5 with g5
      exact this (g5 ▸ hb)
end Lachesis.MegaMhc
