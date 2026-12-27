import Kernels.GatedDelta.Code
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Sym
import Proofs.Kit.Ordinary
import Proofs.Kit.Warp.Uniform
import Proofs.Kit.Warp.LaneStep

/-! # One line of the text, whatever the thread is told

A line with a step or one that fails leaves alone what it does not write, gives a number to what it
writes where it reads numbers, and goes to a successor or to the end. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

/-- The forms of the text. -/
def fits : Instr Nat → Bool
  | .alu o _ xs => o.supports AluOp.bounded && Nat.beq xs.length o.arity
  | .approx g _ _ xs => Nat.beq xs.length g.arity
  | .waitLoop _ _ _ _ _ _ body _ _ _ => body.isEmpty
  | .unpack _ ds _ => decide ds.Nodup
  | .bar _ _ f => match f with | .sync => true | _ => false
  | .tcLd _ pk .. => !pk
  | .mmaSync m _ _ _ acc _ ds _ _ _ => Nat.beq m 16 && Nat.beq acc.bits 32 && Nat.beq ds.length 4
  | .ld .. | .st .. | .bra _ | .fence _ | .mbInit .. | .arrive .. | .barWarp _ | .shfl .. | .elect .. | .cpBulk ..
  | .cpAsync .. | .groupCommit _ | .asyncWait _ | .cpArrive .. | .mma .. | .commit .. | .alloc .. | .dealloc .. | .relinquish
  | .tcSt .. | .tcWait _ | .ldmatrix .. | .stmatrix .. | .prefetchMap _ | .tmapReplace .. | .tmapAcquire _ | .policy _
  | .setmaxnreg | .exit => true
  | _ => false

variable {e : Env Nat Loc} {s s' : State} {r : Rec} {p : Nat}

theorem fold_some {α : Type} (k : α → Nat) (v : α → Nat) : ∀ (l : List α) (s : State) (d : Nat),
    (d ∈ l.map k ∨ (s.regs d).isSome) → ((l.foldl (fun t p => t.set (k p) (v p)) s).regs d).isSome
  | [], s, d, h => by simpa using h
  | a :: l, s, d, h => by
    refine fold_some k v l _ d ?_
    by_cases hd : d = k a
    · right; simp [TState.set, hd]
    · rcases h with h | h
      · left; simpa [hd] using h
      · right; simpa [TState.set, hd] using h

theorem meet_some {i : Instr Nat} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {o : Option State}
    (h : meetStep e s i x ord told pick rest o ok = some (r, s')) (ho : ∀ s0, o = some s0 → ∀ d ∈ Instr.dsts i, (s0.regs d).isSome) :
    ∀ d ∈ Instr.dsts i, (s'.regs d).isSome := by
  intro d hd
  rcases Sym.meetStep_frame h with ⟨s0, h0, rfl⟩ | rfl
  · exact ho s0 h0 d hd
  · simp [TState.past, hd]

theorem mapM_len {α β : Type} {f : α → Option β} : ∀ {l : List α} {bs : List β}, l.mapM f = some bs → bs.length = l.length
  | [], bs, h => by cases h; rfl
  | a :: l, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, _, h2, rfl⟩ := h
    simp [mapM_len h2]

theorem took_set {i : Instr Nat} (hf : fits i = true) (ht : Took e s i r s') : ∀ d ∈ Instr.dsts i, (s'.regs d).isSome := by
  obtain ⟨told, pick, hst⟩ := ht
  intro d hd
  cases i <;> simp only [Instr.dsts, List.not_mem_nil, List.mem_singleton, fits, Bool.false_eq_true] at hd hf
  case bar f => cases f <;> simp at hd hf
  case ld =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, _, _, _, rfl⟩ := hst
    exact fold_some _ _ _ _ _ (.inl (by simpa using hd))
  case unpack =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, _, rfl⟩ := hst
    exact fold_some _ _ _ _ _ (.inl (by simpa using hd))
  case alu | arrive | approx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    (try casesm* _ ∧ _, ∃ _, _); subst_vars
    simp [TState.adv, TState.set]
  case waitLoop body _ _ _ =>
    obtain rfl := List.isEmpty_iff.1 hf
    simp only [Instr.step, iter, runBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    (try casesm* _ ∧ _, ∃ _, _); subst_vars
    simp only [List.map_nil, List.mem_singleton] at hd
    simp [TState.adv, TState.set, hd]
  case shfl =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    (try casesm* _ ∧ _, ∃ _, _)
    refine meet_some ‹_› (fun s0 h0 d hd => ?_) d (by simpa [Instr.dsts] using hd)
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h0
    simp only [Instr.dsts, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [TState.set]; split <;> simp_all
  case elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    (try casesm* _ ∧ _, ∃ _, _)
    refine meet_some ‹_› (fun s0 h0 d hd => ?_) d (by simpa [Instr.dsts] using hd)
    cases h0
    simp only [Instr.dsts, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [TState.set]; split <;> simp_all
  case tcLd sh pk ds t o h' =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, ls, hl, ⟨r1, z1⟩, hm, rfl, rfl⟩ := hst
    refine meet_some hm (fun s0 h0 d hd => ?_) d hd
    cases h0
    have hlen := tcCells_length hl
    obtain rfl : pk = false := by simpa using hf
    refine fold_some _ _ _ _ _ (.inl ?_)
    rw [show List.map (fun p : Nat × Nat => p.1) _ = _ from List.map_fst_zip (by simp [tcPack, hlen])]
    exact hd
  case ldmatrix =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨_, -, _, -, hst⟩ := hst
    refine meet_some hst (fun s0 h0 d hd => ?_) d hd
    split at h0 <;> cases h0
    exact fold_some _ _ _ _ _ (.inl (by simpa [Instr.dsts] using hd))
  case mmaSync m k a b acc sat ds as_ bs cs =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hf
    obtain ⟨⟨rfl, hb⟩, hl⟩ := hf
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨_, -, _, -, _, -, _, -, hst⟩ := hst
    refine meet_some hst (fun s0 h0 d hd => ?_) d hd
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 h0
    obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 hw
    have h4 : es.length = 4 := by unfold mmaSyncOuts at he; rw [mapM_len he]; rfl
    refine fold_some _ _ _ _ _ (.inl ?_)
    rw [show List.map (fun p : Nat × Nat => p.1) _ = _ from List.map_fst_zip ?_]
    · exact hd
    · match es, h4 with
      | [_, _, _, _], _ => rw [hb, hl]; exact le_of_eq rfl

def plain : Instr Nat → Bool
  | .bra _ | .exit | .trap => false
  | _ => true

theorem took_frame {i : Instr Nat} (hf : fits i = true) (hp : plain i = true) (ht : Took e s i r s') :
    (s'.pc = s.pc + 1 ∨ s'.pc = e.code.length ∧ i.holds = true) ∧ ∀ x ∉ Instr.dsts i, s'.regs x = s.regs x := by
  obtain ⟨told, pick, hst⟩ := ht
  by_cases ha : (∃ w a f v, i = .tmapReplace w a f v) ∨ ∃ a, i = .tmapAcquire a
  · rcases ha with ⟨w, a, f, v, rfl⟩ | ⟨a, rfl⟩ <;>
    · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      casesm* _ ∧ _, ∃ _, _; subst_vars
      exact ⟨.inl rfl, fun _ _ => rfl⟩
  · have hw : Sym.writes i = some (Instr.dsts i) := by
      cases i <;> simp only [plain, fits, Bool.false_eq_true] at hp hf <;> first | rfl | exact absurd (.inl ⟨_, _, _, _, rfl⟩) ha | exact absurd (.inr ⟨_, rfl⟩) ha
    rcases Sym.step_frame hw hst with ⟨h1, h2⟩ | ⟨h, h1, h2⟩
    · exact ⟨.inl h1, h2⟩
    · exact ⟨.inr ⟨h1, h⟩, h2⟩

/-- A guard, whose register has a number, holds or not. -/
theorem guard_some {g : Guard Nat} (hg : ∀ a ∈ Guard.srcs g, (s.val e a).isSome) : ∃ b, g.eval e s = some b := by
  cases g with
  | none => exact ⟨_, rfl⟩
  | some c =>
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hg (.reg c.1) (by simp [Guard.srcs]))
    exact ⟨_, by simp only [Guard.eval, hn]; rfl⟩

/-- **One line of the text**, whose operands are numbers. -/
structure Went (e : Env Nat Loc) (s : State) (r : Rec) (s' : State) (g : Guard Nat) (i : Instr Nat) : Prop where
  keep : ∀ x ∉ Instr.dsts i, s'.regs x = s.regs x
  set : (g = none ∨ Instr.dsts i = []) → ∀ x ∈ Instr.dsts i, (s'.regs x).isSome
  goes : s'.pc ∈ succs s.pc g i ∨ s'.pc = e.code.length

theorem went {g : Guard Nat} {i : Instr Nat} (hc : e.code[s.pc]? = some (g, i)) (hf : fits i = true)
    (hs : ∀ a ∈ Guard.srcs g ++ i.srcs, (s.val e a).isSome) (hn : Next e s r s') : Went e s r s' g i := by
  rcases hn with hv | hn
  · obtain ⟨b, hb⟩ := guard_some (g := g) fun a ha => hs a (List.mem_append_left _ ha)
    cases b with
    | false =>
      obtain ⟨-, rfl⟩ := (Flow.skip hc hb).2 _ _ hv
      refine ⟨fun _ _ => rfl, fun h => ?_, .inl ?_⟩
      · rcases h with rfl | h
        · cases hb
        · rw [h]; intro x hx; cases hx
      · cases g with
        | none => cases hb
        | some c => cases i <;> simp [succs, TState.adv]
    | true =>
      have ht := Flow.took hc hb hv
      by_cases hp : plain i = true
      · obtain ⟨h1, h2⟩ := took_frame hf hp ht
        refine ⟨h2, fun _ => took_set hf ht, h1.imp (fun h => ?_) And.left⟩
        rw [h]; cases i <;> simp [plain, fits] at hp hf <;> simp [succs]
      · obtain ⟨told, pick, hst⟩ := ht
        cases i <;> simp [plain, fits] at hp hf
        · cases hst
          exact ⟨fun _ _ => rfl, fun _ x hx => (by cases hx), .inl (by simp only [succs]; split <;> simp)⟩
        · cases hst
          exact ⟨fun _ _ => rfl, fun _ x hx => (by cases hx), .inr rfl⟩
  · obtain ⟨-, hu, hr⟩ := hn.of_set hc hs
    have hpc : s'.pc = if i.holds then e.code.length else s.pc + 1 := by rw [hu]
    refine ⟨fun x hx => by have := hr x; rwa [ite_eq_right hx] at this, fun _ x hx => by have := hr x; rwa [ite_eq_left hx] at this, ?_⟩
    by_cases hh : i.holds = true
    · rw [ite_eq_left hh] at hpc; exact .inr hpc
    · rw [ite_eq_right hh] at hpc
      left; rw [hpc]
      cases g with
      | some c => cases i <;> simp [succs]
      | none =>
        have silent : ¬Can e s i := fun hcan => by
          obtain ⟨r, z, hz⟩ := hcan.valid hc rfl
          exact hn.noStep.2 r z hz
        cases i <;> simp [succs, fits, Instr.holds] at hf hh ⊢
        all_goals exact (silent ⟨.all, .all, _, _, rfl⟩).elim

/-- An arithmetic line whose operands are numbers computes them. -/
theorem alu_step {o : AluOp} {d : Nat} {xs : List (Src Nat)} {ns : List Nat} (hc : e.code[s.pc]? = some (none, .alu o d xs))
    (hl : Nat.beq xs.length o.arity = true) (hd : detOp o = true) (hx : xs.mapM (s.val e) = some ns) (hn : Next e s r s') :
    s'.regs d = some (o.apply ns) := by
  have hl' : xs.length = o.arity := by simpa using hl
  rcases hn with h | h
  · obtain ⟨_, _, h⟩ := Flow.took hc rfl h
    simp only [Instr.step, hx, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, ⟨-, hg⟩, -, rfl⟩ := h
    simp only [AluOp.gives, detOp_unspec hd, beq_iff_eq] at hg
    simp [TState.adv, TState.set, hg]
  · exfalso
    refine h.noStep.2 ⟨[], []⟩ (s.set d (o.apply ns)).adv ?_
    unfold Valid; rw [hc]
    exact ⟨.all, .all (o.apply ns), by simp [step, Guard.eval, Instr.step, hx, hl', guard, AluOp.gives, detOp_unspec hd]⟩

/-- A branch on a register that holds a number. -/
theorem bra_step {q c v : Nat} {b : Bool} (hc : e.code[s.pc]? = some (some (c, b), .bra q)) (hv : s.regs c = some v) (hn : Next e s r s') :
    s'.pc = (if (v != 0) == b then q else s.pc + 1) ∧ s'.regs = s.regs := by
  have hs : ∀ r z, Valid e s r z → z.pc = (if (v != 0) == b then q else s.pc + 1) ∧ z.regs = s.regs := fun r z h => by
    unfold Valid at h; rw [hc] at h
    obtain ⟨_, _, h⟩ := h
    simp only [step, Guard.eval, TState.val, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    cases h0 : (v != 0) == b <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h <;> rw [← h.2] <;> simp [TState.adv]
  rcases hn with h | h
  · exact hs _ _ h
  · exfalso
    refine h.noStep.2 ⟨[], []⟩ (if (v != 0) == b then { s with pc := q } else s.adv) ?_
    unfold Valid; rw [hc]
    refine ⟨.all, .all, ?_⟩
    simp only [step, Guard.eval, TState.val, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases h0 : (v != 0) == b <;> simp [Instr.step]

end Lachesis.GatedDelta
