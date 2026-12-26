import Proofs.Kit.LemSync
import Mathlib.Tactic.FinCases

/-! # `bar.sync` publication for every lane of two warps, over the thread relation `Valid s r s'`

program and claims over the one event type. One CTA of 64
threads, two warps. Every lane stores 1 to its own 4-byte slot, then `bar.sync 0`, then loads the slot of its partner in
the other warp (`%tid.x xor 32`) and of its neighbour in its own warp (`%tid.x xor 1`); a slot's address is `4*%tid.x`
(`slot` at address 0), so the partner's is that address xor 128 and the neighbour's that address xor 4:

```
                           (each thread moves its index into %r5)
shl.b32 %r4, %r5, 2;       st.shared.u32 [%r4], 1;
bar.sync 0;
xor.b32 %r0, %r4, 128;     ld.shared.u32 %r1, [%r0];
xor.b32 %r2, %r4, 4;       ld.shared.u32 %r3, [%r2];
```

Every admitted execution of every complete run of the program is race-free, and every lane's two loads read 1 (so
`%r1` and `%r3` end 1): each lane's store before the barrier is published to every lane after it (S:7273–7274,
S:26712–26716), the other warp's included. Addresses are bytes (`locate`): slot `k`'s byte `i` at `4k + i`; the `shl`
computes the byte address, which word-index addresses left out. Each lane's arrival at the barrier's word weighs one
(its warp holds all 32 lanes, `weight`), so the CTA's 64 arrivals, weighing its count, all join the first phase, and
each synchronizes with every lane's wait for it (`LemSync.bar_sync`). What an event of an execution
is, is read off its name (`Prog.name_cases`), and the events the proof follows are found by their names. -/

namespace Lachesis.Pub

open Lachesis.Exec

/-- The program's locations: the 64 slots' bytes, each CTA barrier's word and each meeting instance of each warp (one
location each). -/
inductive Loc
  | slot (k : Nat) (i : Fin 4)
  | barrier (b : BarId)
  | meet (w k : Nat)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.slot 0 0⟩

/-- The byte address `n` names where it is aligned to `al` (S:5611–5614): slot `n / 4`'s byte `n % 4`. -/
def locate (al n : Nat) : Option Loc :=
  if n % al ≠ 0 then none else if n < 256 then some (.slot (n / 4) ⟨n % 4, Nat.mod_lt _ (by decide)⟩) else none

/-- Slot `k`'s bytes, in order of significance. -/
def slot4 (k : Nat) : List Loc := [.slot k 0, .slot k 1, .slot k 2, .slot k 3]

/-- `%r0`–`%r4`, and `%r5`, which holds the thread index. -/
abbrev Reg := Fin 6

/-- Lane `t`'s code: a move of its thread index followed by the publication test. -/
def code (t : Nat) : List (Instr Reg) :=
  [.alu .mov 5 [.imm t], .alu (.shl 32) 4 [.reg 5, .imm 2], .st .weak (.sp .shared) 4 (.reg 4) [.imm 1],
   .bar (.imm 0) (.imm 0) .sync, .alu (.xor 32) 0 [.reg 4, .imm 128], .ld .weak (.sp .shared) 4 [1] (.reg 0),
   .alu (.xor 32) 2 [.reg 4, .imm 4], .ld .weak (.sp .shared) 4 [3] (.reg 2), .exit]

def env (t : Fin 64) : Env Reg Loc :=
  { code := (code t).map (none, ·), tid := t, locate := fun _ => locate, round := fun _ => default, wgLanes := 2 ^ 64 - 1,
    ctaSize := 64, cluSize := 64, leader := fun _ => 0, policy := cachePolicies.contains, bar := .barrier, meet := fun _ => .meet (t / 32) }

/-- Initial values: the slots hold leftover contents (S:4177–4179); a CTA barrier its first phase, and a meeting
instance, no arrivals. -/
def init : Loc → Val
  | .slot _ _ => .leftover
  | .barrier _ => .bar ⟨[], 0, (0, none), 0⟩
  | .meet .. => .arrived 0

def P : Prog (Fin 64) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init, space := fun _ => .shared, home := fun _ => (),
    answer := fun _ => none }

/-! ## The thread half: a lane's records, read off its run -/

/-- Lane `t`'s records; `i`: its warp's rendezvous (the instance it meets, what its arrival and its wait at the
instance's word read); `u`, `w`: what its barrier arrival (weighing one of the CTA's 64) and its wait for the phase
it joined read; `v1`, `v3`: what its loads read. -/
def recs (t : Nat) (i : Told) (u w v1 v3 : Val) : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[], []⟩,
   ⟨[[.acc ⟨(slot4 t), .write .weak 1⟩]], []⟩,
   ⟨[[.meet (.meet (t / 32) 0) { site := 3 } i.ins,
      .acc ⟨[.meet (t / 32) 0], .rmw .weak .rendezvousArrive none (i.own 0)⟩],
     [.acc ⟨[.meet (t / 32) 0], .read .weak (.wait (.reached 32)) (i.own 1)⟩],
     [.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 64 1) none u⟩],
     [.acc ⟨[.barrier 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩]], []⟩,
   ⟨[], []⟩,
   ⟨[[.acc ⟨(slot4 (t ^^^ 32)), .read .weak .ret v1⟩]], []⟩,
   ⟨[], []⟩,
   ⟨[[.acc ⟨(slot4 (t ^^^ 1)), .read .weak .ret v3⟩]], []⟩,
   ⟨[[.exit]], []⟩]

/-- The addresses a lane computes: its slot's, its partner's and its neighbour's, each four times a lane. -/
theorem addr_ok : ∀ t : Fin 64, (t.val <<< 2) % 4294967296 = 4 * t.val ∧
    ((4 * t.val) ^^^ 128) % 4294967296 = 4 * (t.val ^^^ 32) ∧ t.val ^^^ 32 < 64 ∧
    ((4 * t.val) ^^^ 4) % 4294967296 = 4 * (t.val ^^^ 1) ∧ t.val ^^^ 1 < 64 := by decide

/-- A slot's four bytes, read off `locate`. -/
theorem bytes_slot₀ : ∀ k : Fin 64, (env 0).bytes (.sp .shared) 4 4 (4 * k.val) = some (slot4 k) := by decide

/-- What a word access of slot `k`'s address reaches. -/
theorem bytes_slot {t : Fin 64} {n k : Nat} {l : List Loc} (h : (env t).bytes (.sp .shared) 4 4 n = some l)
    (hn : n = 4 * k) (hk : k < 64) : l = slot4 k := by
  subst hn
  exact Option.some.inj (h.symm.trans (bytes_slot₀ ⟨k, hk⟩))

/-- Each lane's warp holds its 32 lanes, so each instance counts 32 participants (`Env.peers`), decided lane by lane. -/
theorem peers (t : Fin 64) : (env t).peers full = 32 := by revert t; decide

/-- Each lane's arrival at the barrier weighs one: its warp holds all 32 lanes, so the lowest adds `33 - 32`. -/
theorem weight_one : ∀ t : Fin 64, weight (env t) = 1 := by decide

theorem thread {t : Fin 64} {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env t) (env t).start rs s)
    (hx : Exited (env t) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ i u w v1 v3 n1 n3, rs = recs t i u w v1 v3 ∧ Loaded 4 v1 n1 ∧ Loaded 4 v3 n3 ∧
      s.regs 1 = some n1 ∧ s.regs 3 = some n3 := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := addr_ok t
  obtain ⟨r, rs, hrs, s1, h1, g0⟩ := run_cons g0 hx (by rfl); subst hrs
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_slot hl (k := t)
    (by simp [TState.num, TState.val, TState.set, TState.adv, env, Env.start, AluOp.apply, x0]) t.isLt
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨i, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g5⟩ := run_cons g4 hx (by rfl); subst hrs; clear g4
  obtain ⟨l, v1, n1, rfl, hl, hn1, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_slot hl (k := t ^^^ 32)
    (by simp [TState.num, TState.val, TState.set, TState.adv, env, Env.start, AluOp.apply, x0, x1]) x2
  obtain ⟨r, rs, hrs, s1, h1, g6⟩ := run_cons g5 hx (by rfl); subst hrs; clear g5
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g7⟩ := run_cons g6 hx (by rfl); subst hrs; clear g6
  obtain ⟨l, v3, n3, rfl, hl, hn3, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_slot hl (k := t ^^^ 1)
    (by simp [TState.num, TState.val, TState.set, TState.adv, env, Env.start, AluOp.apply, x0, x3]) x4
  obtain ⟨r, rs, hrs, s1, h1, g8⟩ := run_cons g7 hx (by rfl); subst hrs; clear g7
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, rfl⟩ := run_exited g8 (by rfl)
  refine ⟨i, u, w, v1, v3, n1, n3, ?_, hn1, hn3, by simp [TState.set, TState.adv], by simp [TState.set, TState.adv]⟩
  simp only [syncEvs, meetEv, peers, weight_one] <;> rfl

/-! ## The memory half -/

def runsX (i : Fin 64 → Told) (u w v1 v3 : Fin 64 → Val) : Fin 64 → List (StepOut Loc) :=
  fun t => recs t (i t) (u t) (w t) (v1 t) (v3 t)

/-- No record starts a unit. -/
theorem no_unit {ins : Fin 64 → Told} {u w v1 v3 : Fin 64 → Val} (t : Fin 64) (i : Nat) (r : StepOut Loc)
    (h : (runsX ins u w v1 v3 t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsX ins u w v1 v3 t, r.unit = [] := by simp [runsX, recs]
  exact this r (List.mem_of_getElem? h)

/-- The events a lane has, by record, stage and place: its store, its meeting, its arrival and wait at its warp's
instance, its arrival and wait at the barrier's word, its two loads and its exit. -/
theorem shape {ins : Fin 64 → Told} {u w v1 v3 : Fin 64 → Val} {t : Fin 64} {i k j : Nat} {y : Ev Loc}
    (h : ownAt (runsX ins u w v1 v3) t i k j = some y) :
    (i = 2 ∧ k = 0 ∧ j = 0) ∨ (i = 3 ∧ k = 0 ∧ j = 0) ∨ (i = 3 ∧ k = 0 ∧ j = 1) ∨ (i = 3 ∧ k = 1 ∧ j = 0) ∨
      (i = 3 ∧ k = 2 ∧ j = 0) ∨ (i = 3 ∧ k = 3 ∧ j = 0) ∨ (i = 5 ∧ k = 0 ∧ j = 0) ∨ (i = 7 ∧ k = 0 ∧ j = 0) ∨
      (i = 8 ∧ k = 0 ∧ j = 0) := by
  unfold ownAt at h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;>
    simp [runsX, recs] at h ⊢

/-- Two slots sharing a byte are one slot. -/
theorem slot4_inj {k k' : Nat} {l : Loc} (h : l ∈ slot4 k) (h' : l ∈ slot4 k') : k = k' := by
  simp only [slot4, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with h' | h' | h' | h' <;> cases h' <;> rfl

section
variable {E : Type} {G : Exec (ids (Fin 64) Unit Unit Loc) E} {name : E → Name (Fin 64) Loc} {ins : Fin 64 → Told}
  {u w v1 v3 : Fin 64 → Val} (hn : ∀ e, P.evAt (runsX ins u w v1 v3) (name e) = some ((G.ev e).mapE name))
include hn

/-- A lane's events, by name. -/
theorem own_cases {e : E} (hi : ¬G.IsInit e) : ∃ t : Fin 64, name e = .own t 2 0 0 ∨ name e = .own t 3 0 0 ∨
    name e = .own t 3 0 1 ∨ name e = .own t 3 1 0 ∨ name e = .own t 3 2 0 ∨ name e = .own t 3 3 0 ∨
    name e = .own t 5 0 0 ∨ name e = .own t 7 0 0 ∨ name e = .own t 8 0 0 := by
  rcases Prog.name_cases hn no_unit e with ⟨l', -, he⟩ | ⟨t, i, k, j, y, hne, hy, -⟩
  · exact (hi ⟨l', _, he⟩).elim
  refine ⟨t, ?_⟩
  rcases shape hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hne]

/-- An initial value is its location's. -/
theorem init_wv {e : E} (hi : G.IsInit e) {l : Loc} (hl : G.In e l) : G.wv e = init l := by
  obtain ⟨l', v', he'⟩ := hi
  rcases Prog.name_cases hn no_unit e with ⟨l0, -, he⟩ | ⟨t, i, k, j, y, -, -, he⟩
  · simp only [Exec.In, Exec.fp, Ev.fp, he, List.mem_singleton] at hl
    subst hl; simp [Exec.wv, he, Exec.acc?]; rfl
  · rw [he] at he'; cases he'

/-- The writes: initial values, the lanes' stores and their arrivals at their warp's instance and at the barrier's word. -/
theorem writer {e : E} (hw : G.Writes e) :
    G.IsInit e ∨ (∃ t : Fin 64, name e = .own t 2 0 0) ∨ (∃ t : Fin 64, name e = .own t 3 0 1) ∨
      ∃ t : Fin 64, name e = .own t 3 2 0 := by
  by_cases hi : G.IsInit e
  · exact .inl hi
  obtain ⟨t, h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3⟩ := own_cases hn hi
  · exact .inr (.inl ⟨t, h3⟩)
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl] at hw
  · exact .inr (.inr (.inl ⟨t, h3⟩))
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact .inr (.inr (.inr ⟨t, h3⟩))
  all_goals simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw

/-- The barrier's word is one location: what touches it touches nothing else. -/
theorem round_one : ∀ e l', G.In e (.barrier 0) → G.In e l' → l' = .barrier 0 := by
  intro e l' h1 h2
  by_cases hi : G.IsInit e
  · obtain ⟨l', v', he'⟩ := hi
    rcases Prog.name_cases hn no_unit e with ⟨l0, -, he⟩ | ⟨t, i, k, j, y, -, -, he⟩
    · simp only [Exec.In, Exec.fp, Ev.fp, he, List.mem_singleton] at h1 h2; rw [h2, h1]
    · rw [he] at he'; cases he'
  · obtain ⟨t, h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3⟩ := own_cases hn hi <;>
      simp [Exec.In, Exec.fp, Ev.fp, Prog.ev_own hn h3 rfl, slot4] at h1 h2 ⊢ <;> exact h2

variable (hinj : Function.Injective name) (hcov : ∀ n, (P.evAt (runsX ins u w v1 v3) n).isSome → ∃ e, name e = n)
  (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (h : G.Admitted)
include hinj hcov h

/-- Every lane's arrival synchronizes with every lane's wait (`bar_sync`): the barrier word's writes are its initial
value, its first phase, and the 64 arrivals, each weighing one of the count 64, and each wait is for the phase its
lane's arrival joined. -/
theorem wait_sync {a b : E} {t t' : Fin 64} (ha : name a = .own t' 3 2 0) (hb : name b = .own t 3 3 0) :
    G.Sync a b := by
  classical
  choose arr harr using fun t : Fin 64 => hcov (.own t 3 2 0) rfl
  have earr : ∀ t, G.ev (arr t) = .own t (t, 3) 2 (.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 64 1) none (u t)⟩) :=
    fun t => Prog.ev_own hn (harr t) rfl
  have eb := Prog.ev_own hn hb rfl
  have hu : u t = G.rv (arr t) := by simp [Exec.rv, earr t, Op.rv?, Exec.acc?]
  rw [hu] at eb
  have hw : ∀ w', G.Writes w' → G.In w' (.barrier 0) → G.IsInit w' ∨ w' ∈ Finset.univ.image arr :=
    fun w' hw' hl => by
      rcases writer hn hw' with hi | ⟨t, h3⟩ | ⟨t, h3⟩ | ⟨t, h3⟩
      · exact .inl hi
      · simp [Exec.In, Exec.fp, Ev.fp, Prog.ev_own hn h3 rfl, slot4] at hl
      · simp [Exec.In, Exec.fp, Ev.fp, Prog.ev_own hn h3 rfl] at hl
      · exact .inr (Finset.mem_image.2 ⟨t, Finset.mem_univ _, hinj (h3.trans (harr t).symm) ▸ rfl⟩)
  obtain rfl := hinj (ha.trans (harr t').symm)
  refine LemSync.bar_sync (q := 0) (n := 64) (wt := fun _ => 1) h (round_one hn) hw (fun a ha => ?_)
    (fun w hi hl => by rw [init_wv hn hi hl]; rfl) ?_ (fun _ _ => Nat.one_pos) eb
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Subsingleton.elim _ _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (by simp [Exec.rel, earr, Op.rel, Exec.acc?])
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨_, _, _, _, _, earr t⟩
  · simpa using Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin 64)).card ≤ 64)

include hro

/-- Lane `t'`'s store is causally before what lane `t` does after the barrier. -/
theorem store_cause {a b : E} {t t' : Fin 64} {i k : Nat} {y : Ev Loc} (ha : name a = .own t' 2 0 0)
    (eb : G.ev b = .own t (t, i) k y) (hi : 3 < i) (hd : G.tcgen05 b = false)
    (ny : ∀ fp v, y ≠ .acc ⟨fp, .nc v⟩ := by simp) : G.Cause a b := by
  obtain ⟨ar, har⟩ := hcov (.own t' 3 2 0) rfl
  obtain ⟨wt, hwt⟩ := hcov (.own t 3 3 0) rfl
  have ea := Prog.ev_own hn ha rfl
  have ear := Prog.ev_own hn har rfl
  have ewt := Prog.ev_own hn hwt rfl
  exact h.base_cause
    ((CausalPo.base (.of (Prog.po_own hro ea ear (.inl (by decide)))
        (by simp [Exec.tcgen05, Exec.tcAfterFence, ea, ear]))).trans
      ((Sync.base (wait_sync hn hinj hcov h har hwt) (not_restrictedFence_acc ear) (not_restrictedFence_acc ewt)).trans
        (CausalPo.base (CausalPo.ordinary (Prog.po_own hro ewt eb (.inl hi))
          (by simp [Exec.tcgen05, ewt]) hd)))) (proxy_own ea) (proxy_own eb ny)

/-- A load of slot `k` after the barrier reads lane `k`'s store: each of its bytes, the leftover contents being
overwritten before it. -/
theorem load_reads (hsp : G.space = P.space) {b : E} {t : Fin 64} {i k : Nat} {v : Val} (hk : k < 64)
    (eb : G.ev b = .own t (t, i) 0 (.acc ⟨(slot4 k), .read .weak .ret v⟩)) (hi : 3 < i) : v = .num 1 := by
  obtain ⟨s, hs⟩ := hcov (.own ⟨k, hk⟩ 2 0 0) rfl
  have es := Prog.ev_own hn hs rfl
  have hr : G.Reads b := by simp [Exec.Reads, Exec.acc?, eb, Op.reads]
  have hd : G.tcgen05 b = false := by simp [Exec.tcgen05, eb]
  have hsb : s ≠ b := by
    rintro rfl; rw [es] at eb
    simp only [Event.own.injEq, Prod.mk.injEq] at eb
    omega
  have hall : ∀ l, G.In b l → G.rf s l b := fun l hl => by
    obtain ⟨wr, hrf⟩ := h.wf.rf_total b l hr hl
    obtain ⟨hww, -, hwl, -⟩ := h.wf.rf_wf wr l b hrf
    have hlk : l ∈ slot4 k := by simpa [Exec.In, Exec.fp, Ev.fp, eb] using hl
    rcases writer hn hww with hi' | ⟨t', h3⟩ | ⟨t', h3⟩ | ⟨t', h3⟩
    · exact (h.no_read_init hrf hi' (x := s) (by simp [Exec.Writes, Exec.acc?, es, Op.writes])
        (by simpa [Exec.In, Exec.fp, Ev.fp, es] using hlk) (not_init_own es) hsb
        (store_cause hn hinj hcov hro h hs eb hi hd)).elim
    · have e3 := Prog.ev_own hn h3 rfl
      have hlt : l ∈ slot4 t' := by simpa [Exec.In, Exec.fp, Ev.fp, e3] using hwl
      obtain rfl : t' = ⟨k, hk⟩ := Fin.ext (slot4_inj hlt hlk)
      obtain rfl := hinj (h3.trans hs.symm)
      exact hrf
    · have e3 := Prog.ev_own hn h3 rfl
      simp only [Exec.In, Exec.fp, Ev.fp, e3, List.mem_singleton] at hwl
      subst hwl; simp [slot4] at hlk
    · have e3 := Prog.ev_own hn h3 rfl
      simp only [Exec.In, Exec.fp, Ev.fp, e3, List.mem_singleton] at hwl
      subst hwl; simp [slot4] at hlk
  have := h.rv_eq hr hall (by simp [Exec.fp, Ev.fp, es, eb])
    (.inr ⟨1, 8, by simp [Exec.wv, es, Exec.acc?], fun _ _ => by simp [hsp, P, Space.bits],
      by simp [Exec.fp, Ev.fp, eb, slot4]⟩)
  simpa [Exec.rv, Exec.wv, eb, es, Op.rv?, Exec.acc?] using this

set_option maxHeartbeats 1000000 in
theorem race_free : ¬G.Race := by
  rintro ⟨l, a, b, hw, mb, ia, ib, hla, hlb, hu, hat, hab, hba, -⟩
  have hne := Exec.ne_of_conflict hw ia hu hat
  obtain ⟨ta, ha⟩ := own_cases hn ia
  obtain ⟨tb, hb⟩ := own_cases hn ib
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb <;>
    have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;>
    simp only [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, Exec.In, Exec.fp, Ev.fp, ea, eb, Op.reads, Op.rv?, Option.isSome,
      Op.writes, Bool.false_eq_true, or_false, false_or, or_self, List.mem_singleton, Op.mapR, Option.any_some, Option.any_none] at mb hla hlb hw
  all_goals first
    | exact hne (hinj (by rw [ha, hb, Fin.ext (slot4_inj hla hlb)]))
    | exact hat (AtomicWith.of_obj ea eb rfl rfl)
    | exact hab (store_cause hn hinj hcov hro h ha eb (by decide) (by simp [Exec.tcgen05, eb]))
    | (subst hla; simp [slot4] at hlb; done)
    | (subst hlb; simp [slot4] at hla; done)
    | (subst hla; rw [(Loc.meet.inj hlb).1] at ea; exact hat (AtomicWith.of_obj ea eb rfl rfl))

end

/-- **`bar.sync` publication for every lane of two warps.** Every admitted execution of every complete run of the
program, no line of it having failed, is race-free, and every lane's loads of its partner's slot in the other warp and
its neighbour's in its own warp read 1, so its `%r1` and `%r3` end 1. -/
theorem publication {runs : Fin 64 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 64) Unit Unit Loc) E} (hx : P.Executes runs G) (ok : ¬G.Failed) (h : G.Admitted) :
    ¬G.Race ∧ ∀ t s, Run (P.env t) (P.env t).start (runs t) s → Exited (P.env t) s →
      s.regs 1 = some 1 ∧ s.regs 3 = some 1 := by
  have quiet := hx.quiet ok
  have ht := fun t => (hc.run (Prog.not_cancels fun _ => rfl) t).choose_spec
  choose ins u w v1 v3 n1 n3 hr hn1 hn3 hs1 hs3 using fun t => thread (ht t).1 (ht t).2 (quiet t)
  have hrX : runs = runsX ins u w v1 v3 := funext hr
  subst hrX
  obtain ⟨name, hinj, hcov, hn, hro, -, -, hsp, -⟩ := hx
  refine ⟨race_free hn hinj hcov hro h, fun t s hrun hx => ?_⟩
  obtain ⟨i', u', w', a, b, m1, m3, hr', hm1, hm3, hs1', hs3'⟩ := thread hrun hx (quiet t)
  have ha : a = v1 t := by
    have := congrArg (fun rs : List (StepOut Loc) => ownAt (fun _ : Fin 64 => rs) t 5 0 0) hr'
    simpa [ownAt, runsX, recs] using this.symm
  have hb : b = v3 t := by
    have := congrArg (fun rs : List (StepOut Loc) => ownAt (fun _ : Fin 64 => rs) t 7 0 0) hr'
    simpa [ownAt, runsX, recs] using this.symm
  subst ha hb
  obtain ⟨-, -, x2, -, x4⟩ := addr_ok t
  obtain ⟨e1, he1⟩ := hcov (.own t 5 0 0) rfl
  obtain ⟨e3, he3⟩ := hcov (.own t 7 0 0) rfl
  have l1 := load_reads hn hinj hcov hro h hsp x2 (Prog.ev_own hn he1 rfl) (by decide)
  have l3 := load_reads hn hinj hcov hro h hsp x4 (Prog.ev_own hn he3 rfl) (by decide)
  rw [l1] at hm1; rw [l3] at hm3
  simp only [Loaded] at hm1 hm3
  exact ⟨hs1'.trans (congrArg some hm1), hs3'.trans (congrArg some hm3)⟩

#print axioms publication

end Lachesis.Pub
