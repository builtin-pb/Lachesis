import Kernels.MegaMoe.Full
import Proofs.Kit.AluTotal
import Proofs.Kit.ApproxTotal

/-! # The lines that touch no memory have their step -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Lines of arithmetic, branches, fences and hints. -/
def plainK : Instr Nat → Bool
  | .alu .. | .approx .. | .unpack .. | .bra _ | .fence _ | .exit | .mapa .. | .groupCommit _ | .asyncWait _ | .prefetchMap _ | .policy _ => true
  | _ => false
/-- What they need beside operands that have values. -/
def plainOk (p : Nat) : Bool := match line p with
  | (_, .alu o _ xs) => o.supports AluOp.bounded || fromZero o xs
  | (_, .mapa _ a b) => Nat.ble 24 p && ((rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v (2 ^ 25)) && (rd (bankAt p) b).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v 2
  | (_, .prefetchMap a) => (rd (bankAt p) a).any fun t => match strip t with | .lit n => (List.range 18).any fun i => Nat.beq n (place (4 + i)) | _ => only 0 t && only 1 t && (List.range 18).any fun i => Nat.beq (t.eval fun _ => 0) (place (4 + i))
  | (_, .policy a) => (rd (bankAt p) a).any fun t => only 0 t && only 1 t && cachePolicies.any fun n => Nat.beq (t.eval (fun _ => 0) % 2 ^ 64) n
  | _ => true
theorem plain_ok : ((List.range len).all plainOk) = true := by decide +kernel
/-- A term of no number. -/
theorem closed_eval {ρ : Valuation} {t : Term} (h0 : only 0 t = true) (h1 : only 1 t = true) : t.eval ρ = t.eval fun _ => 0 := by
  have e0 := only_eval (ρ := fun u => if u = 0 then ρ 0 else 0) h0
  have e1 := only_eval (ρ := fun u => if u = 0 then ρ 0 else 0) h1
  exact (only_eval h0).trans (e0.symm.trans e1)

theorem low_there : ((List.range 18).all fun i => ((placed true spots).map (·.1)).any fun n => Nat.beq n (place (4 + i))) = true := by decide +kernel
theorem mem_dec {n : Nat} {l : List Nat} (h : (l.any fun x => Nat.beq x n) = true) : n ∈ l := by
  obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h
  rw [← Nat.eq_of_beq_eq_true h2]; exact h1

namespace World

/-- **A line that touches no memory has its step.** -/
theorem plain_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : plainK (line (W.pc t i)).2 = true) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hok := List.all_eq_true.1 plain_ok _ (List.mem_range.2 N.lt)
  obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
  rw [show line (W.pc t i) = (g, i1) from hl] at h
  unfold plainOk at hok
  rw [hl] at hok
  have hf := (N.parts hl).2.1
  -- the operands' values, the guard's too
  have opv : ∀ a ∈ Guard.srcs g ++ i1.srcs, ∃ v, (W.st t i).val (env k d t) a = some v := fun a ha => by obtain ⟨tm, -, hv⟩ := N.reads hl a ha; exact ⟨_, hv⟩
  have ops : ∀ {xs : List (Src Nat)}, (∀ a ∈ xs, a ∈ i1.srcs) → ∃ vs, xs.mapM ((W.st t i).val (env k d t)) = some vs := fun {xs} hx => Option.isSome_iff_exists.1 (Front.mapM_isSome fun a ha => by obtain ⟨v, hv⟩ := opv a (List.mem_append_right _ (hx a ha)); rw [hv]; rfl)
  suffices hs : ∃ told pick q, i1.step (env k d t) (W.st t i) told pick = some q by
    obtain ⟨told, pick, q, hq⟩ := hs
    refine N.takes ?_
    cases g with
    | none => exact N.valid_of hl hq
    | some c =>
      obtain ⟨c, b⟩ := c
      obtain ⟨v, hv⟩ := opv (.reg c) (by simp [Guard.srcs])
      by_cases hg : ((v != 0) == b) = true
      · refine ⟨q.1, q.2, ?_⟩
        unfold Valid; rw [N.fetch, hl]
        exact ⟨told, pick, by simp only [step, Guard.eval, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some, hg, ite_true]; exact hq⟩
      · refine ⟨⟨[], []⟩, (W.st t i).adv, ?_⟩
        unfold Valid; rw [N.fetch, hl]
        exact ⟨told, pick, by simp only [step, Guard.eval, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some, hg]; rfl⟩
  let told0 : Told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩
  cases i1 with
  | alu o x xs =>
    obtain ⟨vs, hvs⟩ := ops (xs := xs) fun a ha => by simpa [Instr.srcs] using ha
    simp only [formed, Bool.and_eq_true, Nat.beq_eq] at hf
    obtain ⟨n, hn⟩ := gives_some hok hvs
    refine ⟨told0, ⟨fun _ => n, fun _ _ _ => none⟩, (⟨[], []⟩, ((W.st t i).set x n).adv), ?_⟩
    simp only [Instr.step, hvs, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [show guard (xs.length = o.arity ∧ o.gives vs n = true) = (some () : Option Unit) from guard_iff.2 ⟨hf.2, hn⟩]; rfl
  | approx g0 ftz x xs =>
    obtain ⟨vs, hvs⟩ := ops (xs := xs) fun a ha => by simpa [Instr.srcs] using ha
    simp only [formed, Nat.beq_eq] at hf
    refine ⟨told0, ⟨fun _ => 0, fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩⟩, (⟨[], []⟩, ((W.st t i).set x (Float.holds_total g0 ftz vs).choose).adv), ?_⟩
    simp only [Instr.step, hvs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, guard, hf, ite_true]
  | unpack w ds a =>
    obtain ⟨v, hv⟩ := opv a (List.mem_append_right _ (by simp [Instr.srcs]))
    exact ⟨told0, .all, _, bind_eq hv rfl⟩
  | bra q => exact ⟨told0, .all, _, rfl⟩
  | fence f => exact ⟨told0, .all, _, rfl⟩
  | exit => exact ⟨told0, .all, _, rfl⟩
  | groupCommit b => exact ⟨told0, .all, _, rfl⟩
  | asyncWait b => exact ⟨told0, .all, _, rfl⟩
  | mapa x a b =>
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Option.any_eq_true] at hok
    obtain ⟨⟨h24, ta, h1, h2⟩, tb, h3, h4⟩ := hok
    obtain ⟨_, h5, -⟩ := tried hi hp h24 h2
    obtain ⟨_, h6, -⟩ := tried hi hp h24 h4
    rw [blt_dec, decide_eq_true_eq] at h5 h6
    exact ⟨told0, .all, _, bind_eq (rd_ok N.win N.lt32 N.on.2 h1) (bind_eq (rd_ok N.win N.lt32 N.on.2 h3) (bind_eq (W.set.hmap t _ _ h5 h6) rfl))⟩
  | prefetchMap a =>
    obtain ⟨n, hv, j, hj, hn⟩ : ∃ n, (W.st t i).val (env k d t) a = some n ∧ ∃ i ∈ List.range 18, n = place (4 + i) := by
      rw [Option.any_eq_true] at hok
      obtain ⟨tm, h1, h2⟩ := hok
      refine ⟨_, rd_ok N.win N.lt32 N.on.2 h1, ?_⟩
      split at h2
      · rename_i n he
        obtain ⟨i, h3, h4⟩ := List.any_eq_true.1 h2
        rw [beq_dec, decide_eq_true_eq] at h4
        refine ⟨i, h3, ?_⟩
        rw [← strip_eval, he]; exact h4
      · obtain ⟨⟨h5, h6⟩, h2⟩ := by simpa only [Bool.and_eq_true] using h2
        obtain ⟨i, h3, h4⟩ := List.any_eq_true.1 h2
        rw [beq_dec, decide_eq_true_eq] at h4
        exact ⟨i, h3, by rw [← h4]; exact closed_eval h5 h6⟩
    obtain ⟨m, hm⟩ : ∃ m, (place (4 + j), m) ∈ placed C.halves (Arr.addr k) := by
      have h7 : place (4 + j) ∈ (placed C.halves (Arr.addr k)).map (·.1) := by
        rw [placed_keys]
        exact mem_dec (List.all_eq_true.1 low_there j hj)
      obtain ⟨⟨_, m⟩, h8, h9⟩ := List.mem_map.1 h7
      exact ⟨m, by rw [← h9]; exact h8⟩
    refine ⟨told0, .all, (⟨[], []⟩, (W.st t i).adv), ?_⟩
    refine bind_eq hv (bind_eq (a := ()) (guard_iff.2 (.inl ?_)) rfl)
    rw [hn, Setup.tmap (t := t) W.set hm]; rfl
  | policy a =>
    rw [Option.any_eq_true] at hok
    obtain ⟨tm, h1, h2⟩ := hok
    obtain ⟨⟨h5, h6⟩, h2⟩ := by simpa only [Bool.and_eq_true] using h2
    obtain ⟨n, h3, h4⟩ := List.any_eq_true.1 h2
    rw [beq_dec, decide_eq_true_eq] at h4
    refine ⟨told0, .all, (⟨[], []⟩, (W.st t i).adv), ?_⟩
    refine bind_eq (rd_ok N.win N.lt32 N.on.2 h1) (bind_eq (a := ()) (guard_iff.2 ?_) rfl)
    rw [show tm.eval (W.ρ t i) = tm.eval fun _ => 0 from closed_eval h5 h6, h4]
    change (cachePolicies.contains n || _) = true
    rw [List.contains_iff_mem.2 h3]; rfl
  | _ => cases h
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.plain_valid
