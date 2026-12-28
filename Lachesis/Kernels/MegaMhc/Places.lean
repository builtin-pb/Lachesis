import Kernels.MegaMhc.Base
import Kernels.MegaMhc.Caps
import Kernels.MegaMhc.Ways

/-! # Who touches the words of a block

Only the lines that the marks name write a byte of an mbarrier word, and only the waits ask one (`Item.marks`, `Item.asks`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Warp

set_option maxRecDepth 100000

/-- `n` bytes from such an address on lie off the words, addresses 227328 to 227608. -/
def Form.spares (n : Nat) : Form → Bool
  | .num c X => Nat.ble (c + X + n) 227328 || Nat.ble 227608 c
  | .lin _ b m c X => (List.range (b + 1)).all fun y => let a := (m * y + c) % 2 ^ 32; Nat.blt (a + X) (2 ^ 32) && (Nat.ble (a + X + n) 227328 || Nat.ble 227608 a)
  | .any => false

theorem Form.spares_ok {f : Form} {n x o : Nat} {R : Nat → Option Nat} (h : f.spares n = true) (hf : f.Of R x) (h1 : x ≤ 1024 + o) (h2 : 1024 + o < x + n) : ¬(226304 ≤ o ∧ o < 226584) := by
  cases f with
  | any => cases h
  | num c X =>
    simp only [spares, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨h3, h4⟩ := hf; omega
  | lin v b m c X =>
    obtain ⟨y, h3, z, h4, -, rfl⟩ := hf
    have h5 := List.all_eq_true.1 h y (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h5
    obtain ⟨h5, h6⟩ := h5
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show z < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
    omega

/-- What an item writes is its mark's word, or off the words. -/
noncomputable def Item.placed (it : Item) : Bool :=
  let A := alive it.pc
  let i := (line it.pc).2
  (aims (fun a => (srcForm A a).bind Form.fixed) i).all fun (a, n) => (srcForm A a).elim false fun f => f.spares n || ((i.srcs.zip it.args).any fun (b, t) => decide (b = a) && (t.cap most).elim false fun c => Nat.ble (c + n) 227328) || Nat.beq n 8 && it.mark.elim false fun m => (i.srcs.zip it.args).any fun (b, t) => decide (b = a) && match t with | .lit x => Nat.beq x m.a | _ => false

/-- A line that asks a word has a mark. -/
noncomputable def Item.askable (it : Item) : Bool := match (lines it.pc).2 with
  | .waitLoop .. => it.mark.isSome
  | .spin _ (.sp .global) .. => true
  | .spin .. => false
  | .alloc .. => Nat.beq it.pc 53
  | _ => true

theorem placed_all : (Tag.all.all fun t => t.log.items.all fun it => it.placed && it.askable) = true := by decide +kernel
theorem alloc_item : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 53 || decide (it.on = none ∧ it.args = [.lit 227608, .lit 256] )) = true := by decide +kernel

theorem Tag.item_ok {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) : it.placed = true ∧ it.askable = true ∧ (it.pc = 53 → it.on = none ∧ it.args = [.lit 227608, .lit 256]) := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 placed_all t (Tag.mem_all t h)) it hi
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 alloc_item t (Tag.mem_all t h)) it hi
  rw [Bool.and_eq_true] at h1
  refine ⟨h1.1, h1.2, fun e => ?_⟩
  rw [e] at h2
  exact of_decide_eq_true h2

section
variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L}
theorem val_fill {R : Nat → Option Nat} (hR : ∀ d n, s.regs d = some n → R d = some n) {a : Src Nat} {n : Nat} (h : s.val e a = some n) : TState.val e { s with regs := R } a = some n := by
  induction a generalizing n with
  | reg d => exact hR _ _ h
  | _ => first | exact h | (simp only [TState.val, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢; grind)

/-- What a line's record is, whether the line fails or not: that of a step whose registers hold no less, and failures. -/
theorem next_did (hn : Next e s r s') : (∃ (R : Nat → Option Nat) (q : StepOut L) (z : State) (g : Guard Nat) (i : Instr Nat), (∀ d n, s.regs d = some n → R d = some n) ∧ e.code[s.pc]? = some (g, i) ∧ Took e { s with regs := R } i q z ∧ r.unit = q.unit ∧ ∀ st ∈ r.own, st ∈ q.own ∨ st = [.fail]) ∨ r.unit = [] ∧ ∀ st ∈ r.own, st = [.fail] := by
  have key : ∀ {R : Nat → Option Nat} {q : StepOut L} {z : State}, (∀ d n, s.regs d = some n → R d = some n) → Valid e { s with regs := R } q z → (∃ (g : Guard Nat) (i : Instr Nat), e.code[s.pc]? = some (g, i) ∧ Took e { s with regs := R } i q z) ∨ q = ⟨[], []⟩ := by
    intro R q z hR hv
    unfold Valid at hv; dsimp only at hv
    split at hv
    swap
    · cases hv
    rename_i g i0 hc
    obtain ⟨told, pick, hst⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨g0, -, hst⟩ := hst
    cases g0 with
    | false => cases hst; exact .inr rfl
    | true => exact .inl ⟨g, i0, hc, told, pick, by simpa using hst⟩
  rcases hn with hv | hv
  · rcases key (R := s.regs) (fun _ _ h => h) hv with ⟨g, i, h1, h2⟩ | rfl
    · exact .inl ⟨s.regs, r, s', g, i, fun _ _ h => h, h1, h2, rfl, fun _ h => .inl h⟩
    · exact .inr ⟨rfl, nofun⟩
  · cases hv with
    | error => exact .inr ⟨rfl, fun st h => by simpa [StepOut.fail] using h⟩
    | @unset _ _ q z _ _ _ _ fill does _ =>
      rcases key fill does with ⟨g, i, h1, h2⟩ | rfl
      · exact .inl ⟨_, q, z, g, i, fill, h1, h2, rfl, fun st h => by simpa [StepOut.fail] using h⟩
      · exact .inr ⟨rfl, fun st h => by simpa [StepOut.fail] using h⟩
end

/-- Whether a record's own reads ask a byte's object, or wait at it. -/
def Asks (r : StepOut Loc) (l : Loc) : Prop := ∃ st ∈ r.own, ∃ b, Ev.acc b ∈ st ∧ b.op.writes = false ∧ (b.op.obj = true ∨ b.op.blocks = true) ∧ l ∈ b.fp

variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {r : StepOut Loc} {i : Instr Nat}
include h

theorem away_asks (ha : away i = true) (ht : Took (env k t) s i r s') {c o : Nat} : ¬Asks r (sm k c o) := by
  obtain ⟨told, pick, ht⟩ := ht
  rw [← away_step ha] at ht
  have hm : ∀ m n, (off (env k t)).meet m n ≠ sm k c o := fun m n => by rw [show (off (env k t)).meet m n = (env k t).meet m n from rfl, env_meet]; simp [sm]
  obtain ⟨hu, pre, sync, post, e, hs, h1, h2⟩ := instr_fp (env := off (env k t)) (h.pair t) ht (h.no_multi (t := t))
  have key : ∀ {sy la b}, Beside (Placed (off (env k t)) i) (off (env k t)) s (i.maskAt (off (env k t)) s) sy la (.acc b) → sm k c o ∉ b.fp := by
    intro sy la b hb hl
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact no_placed h (hb _ hl)
    · rw [hb, List.mem_singleton] at hl; exact hm _ _ hl.symm
  rintro ⟨st, hst, b, hb, -, -, hl⟩
  rw [e] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact key (h1 st hst _ hb) hl
    · rcases hs with rfl | ⟨x, ord, told, rfl⟩
      · cases hst
      · cases ord <;> simp [syncEvs, meetEv] at hst <;> rcases hst with rfl | rfl <;> simp at hb <;> subst hb <;> simp at hl <;> exact hm _ _ hl.symm
  · exact key (h2 st hst _ hb) hl

/-- Of the lines that name shared memory only a wait loop asks. -/
theorem asks_wait (ha : aimed i = true) (hsp : ∀ a b c d e f g j, i = .spin a b c d e f g j → b = .sp .global) (hw : ∀ a b c d e f g j q p, i ≠ .waitLoop a b c d e f g j q p) (ht : Took (env k t) s i r s') {c o : Nat} : ¬Asks r (sm k c o) := by
  intro hm
  obtain ⟨st, hst, b, hb, h1, h2, hl⟩ := hm
  unfold aimed at ha
  split at ha
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, _, -, rfl, -⟩ := ht
    rw [List.mem_singleton] at hst; subst hst
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
    rcases h2 with h2 | h2 <;> cases h2
  · obtain rfl := hsp _ _ _ _ _ _ _ _ rfl
    obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, ls, hls, _, -, _, -, rfl, -⟩ := ht
    have : sm k c o ∈ ls := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> rw [List.mem_singleton] at hb <;> cases hb <;> exact hl
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
    obtain ⟨_, -, hls⟩ := hls
    obtain ⟨_, -, hls⟩ := mapM_mem hls _ this
    exact h.elsewhere (.inl rfl) hls
  · exact hw _ _ _ _ _ _ _ _ _ _ rfl
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, ss, hss, _, -, _, -, us, hus, rfl, -⟩ := ht
    simp at hst; subst hst; simp at hb
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, rfl, -⟩ := ht
    rw [List.mem_singleton] at hst; subst hst
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e; cases h1
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, _, -, rfl, -⟩ := ht
    rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at hb; cases hb; cases h1
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, _, -, rfl, -⟩ := ht
    rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at hb; cases hb; cases h1
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, _, -, _, -, rfl, -⟩ := ht
    rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at hb; cases hb; cases h1
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Env.dests, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.mapM_none, Option.map_none] at ht
    obtain ⟨x, hx, _, rfl, _, -, us, hus, rfl, -⟩ := ht
    simp at hst; subst hst; simp at hb
  · obtain ⟨told, pick, ht⟩ := ht
    obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own ht
    rw [own] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
    · rw [hf st hst, List.mem_singleton] at hb; cases hb
  · obtain ⟨told, pick, ht⟩ := ht
    obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own ht
    rw [own] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
    · rw [hf st hst, List.mem_singleton] at hb; cases hb
  · exact away_asks h ha ht ⟨st, hst, b, hb, h1, h2, hl⟩

/-- The allocation touches of the array the bytes at address 227608 alone. -/
theorem alloc_far {a a1 : Src Nat} (A : At (env k t) s (.alloc a a1) [1024 + 226584, 256] r s') : r.unit = [] ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ c o, sm k c o ∈ b.fp → 226584 ≤ o := by
  obtain ⟨-, ins, ⟨-, u, v, rest, rfl, rest', w, rfl, hG⟩ | ⟨-, rfl⟩⟩ := A.alloc h (by decide) (by decide)
  · refine ⟨rfl, fun st hst b hb c o hl => ?_⟩
    simp only [met, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with (rfl | rfl) | hst | rfl
    · simp at hb; subst hb; simp [sm] at hl
    · simp at hb; subst hb; simp [sm] at hl
    · split at hG
      · obtain ⟨b0, l, u, v, w, hs, -, -, rfl⟩ := hG
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl <;> (simp only [List.mem_singleton] at hb; cases hb)
        · simp [sm] at hl
        · obtain ⟨_, -, hl⟩ := mapM_mem hs _ hl
          exact (h.elsewhere (.inr rfl) hl).elim
        · obtain ⟨j, -, e⟩ := List.mem_map.1 hl
          have := (sm_inj.1 e).2.2; omega
        · simp [sm] at hl
      · subst hG; cases hst
    · simp at hb; subst hb; simp [sm] at hl
  · refine ⟨rfl, fun st hst b hb c o hl => ?_⟩
    simp only [missed, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp at hb
end Lachesis.MegaMhc
