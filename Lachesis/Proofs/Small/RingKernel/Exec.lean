import Proofs.Small.RingKernel.Events
import Proofs.Kit.Round
import Proofs.Kit.Shape
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Warp.Later

/-!
# The ring kernel's executions: each slot a `Ring`

In an execution of runs of every thread of a launch (`Prog.Executes`), each event is an initial value or a thread's
event of its position's shape (`ev_shape`, `RingKernel.shape`). The words: `full[w]` is touched by thread 0's
`init` and arrivals and by the readers' tests and waits, `empty[w]` by thread 0's `init`, tests and waits and by the
readers' arrivals (`touch_full`, `touch_empty`). So slot `w` is a `Ring` (`Proofs/Kit/Phase.lean`): thread 0 the
producer, the readers the consumers, round `m` use `m / 2` of slot `m % 2` (`ring`), once an access has passed the
barrier (`inits_ev`: the barrier's word is an `Exec.BarWord`, `bar_word`, whose wait saw thread 0 arrive after its
`init`s, `BarWord.arrived`). These, up to `ring` and the parameters' loads (`param_n`), ask only an execution of the runs as far as its
events go (`Prog.ExecutesUpTo`), so they hold in a hang's execution of the events done (`Ends.lean`).

What follows, in every admitted execution:
* **The output** (complete runs): round `m`'s load reads round `m`'s store (`load_val`: `Ring.fill` orders the store
  before it, `Ring.free` every later store of the slot after it, `read_between`), the parameters' loads their
  arguments (`param_n` by `plain_src`; `param_p`, past failed lines too, as no step writes a parameter's byte), so each reader stores the sum (`output_of`), the one write of its
  word, since every write of an allocation's byte is a reader's store through the pointer plus `4·%tid.x`
  (`global_store`), so coherence-last (`output`).
* **No fault** (runs stopped anywhere, `fault_free`): accesses are staged around the barrier (`stage_pre`, `stage_bar`,
  `stage_post`); a slot's store and load are ordered (`slot_order`, `fill_cause`), readers' stores are to distinct
  words (`store_ls`), so no race (`no_race`); every location is CTA 0's (`no_lifetime`); a load reads no leftover bytes
  (`no_leftover`); every mbarrier update is a ring's arrival (`no_window`); every access is defined on what it read,
  no plain write overwrites an object's state, no byte is `.local` (`valid`); no `ld.global.nc` (`no_nc`); no Tensor
  Memory is held (`no_leak`).

**Launches left out.** The statements take `KLaunch.line 1 B`, one CTA of a 1-D block, with `2 ≤ B`: at `B = 1` the
`empty` count `%ntid.x - 1` is 0, outside `mbCount`'s range. `no_fault` and `defined` ask the pointer's premises (`hA`,
`hp`, `ho`, `hal`: `B` 4-byte-aligned words inside an allocation) of every launch, and so does `output`, whose words
are the allocation's; with a pointer outside an allocation, across its end or misaligned, a reader's store has no
bytes and its thread is stuck, and whether such a launch's executions fault otherwise is not proved here.
-/

namespace Lachesis

open Lachesis.Exec

namespace RingKernel

open Lachesis.Front

set_option linter.unusedSectionVars false

/-- A reader's parity of use `u`, as `Role` states it. -/
theorem par1 (u : Nat) : (u % 2 == 1) = ((u + 1) % 2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h, Nat.add_mod]

/-- A word's first byte. -/
theorem byte_mb (nm : String) (w : Nat) : Loc.byte nm (some (0, none)) (8 * w) ∈ mb nm w := by
  simp only [mb, List.mem_map, List.mem_range]; exact ⟨0, by norm_num, rfl⟩

/-- Two accesses of one footprint have the same footprint. -/
theorem samefp {B p n : Nat} {allocs : List Alloc} {E : Type} {X : Exec (ids (Th B p n allocs) Nat Nat Loc) E}
    {a b : E} {t t' : Th B p n allocs} {r r' : Th B p n allocs × Nat} {k k' : Nat} {fp : List Loc} {x y : Op Empty .thread}
    (ha : X.ev a = .own t r k (.acc ⟨fp, x⟩)) (hb : X.ev b = .own t' r' k' (.acc ⟨fp, y⟩)) : X.SameFp a b :=
  fun l => by simp [Exec.In, Exec.fp, ha, hb, Ev.fp]

/-! ## A thread's events at the words -/

section Touch

variable {d : KDecoded} {B p n : Nat} {allocs : List Alloc}

theorem env_wl (th : Th B p n allocs) :
    wl ((launch B p n allocs).env d th.1 th.2) = .meet th.1 (th.2 / 32) 0 := rfl
theorem env_rl (th : Th B p n allocs) : rl ((launch B p n allocs).env d th.1 th.2) = .bar th.1 0 := rfl

/-- **What touches `full[w]`**: thread 0's `init` and arrivals of rounds `m ≡ w`; a reader's test and wait of such a
round. -/
theorem touch_full {th : Th B p n allocs} {i k j : Nat} {x : Ev Loc} {l : Loc} {w : Nat}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j x) (hl : l ∈ x.fp) (hw : l ∈ mb "full" w) :
    ((th.2 : Nat) = 0 ∧ ((i = 7 + w ∧ k = 0 ∧ x = .acc ⟨(mb "full" w), .fresh c1⟩) ∨
      ∃ m v, m % 2 = w ∧ i = 30 + 18 * m ∧ k = 0 ∧
        x = .acc ⟨(mb "full" w), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) ∨
    ((th.2 : Nat) ≠ 0 ∧ ∃ m sq cd v, m % 2 = w ∧ i = 19 + 18 * m ∧
      x = .acc ⟨(mb "full" w), .read (.strong sq .cta) cd v⟩) := by
  simp only [mb, List.mem_map, List.mem_range] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  rcases hs with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨h0, rfl, -, w', hw', ⟨rfl, rfl⟩ | ⟨rfl, c, hc, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, -, -, ls, nn, rfl, hls⟩ | rfl
  all_goals simp only [Ev.fp, p0, p1, mb, sl, env_wl, env_rl, List.mem_map, List.mem_range, List.mem_singleton,
    Loc.byte.injEq, reduceCtorEq, false_and, and_false, exists_false, List.not_mem_nil] at hl
  all_goals try (exfalso; simp at hl; done)
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : w' = w := by omega
    exact .inl ⟨h0, .inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inl ⟨h0, .inr ⟨m, v, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inr ⟨h0, m, _, _, v, rfl, rfl, rfl⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inr ⟨h0, m, _, _, v, rfl, rfl, rfl⟩
  · exfalso
    rcases hls with rfl | ⟨a, ha⟩
    · simp at hl
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ ha _ hl
      simp at h
/-- **What touches `empty[w]`**: thread 0's `init` and its tests and waits of rounds `m ≡ w`; a reader's arrival of
such a round. -/
theorem touch_empty {th : Th B p n allocs} {i k j : Nat} {x : Ev Loc} {l : Loc} {w : Nat}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j x) (hl : l ∈ x.fp) (hw : l ∈ mb "empty" w) :
    ((th.2 : Nat) = 0 ∧ ((i = 9 + w ∧ k = 0 ∧ ∃ c, mbCount (B - 1) = some c ∧ x = .acc ⟨(mb "empty" w), .fresh c⟩) ∨
      ∃ m sq cd v, m % 2 = w ∧ i = 24 + 18 * m ∧ x = .acc ⟨(mb "empty" w), .read (.strong sq .cta) cd v⟩)) ∨
    ((th.2 : Nat) ≠ 0 ∧ ∃ m v, m % 2 = w ∧ i = 26 + 18 * m ∧ k = 0 ∧
      x = .acc ⟨(mb "empty" w), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩) := by
  simp only [mb, List.mem_map, List.mem_range] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  rcases hs with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨h0, rfl, -, w', hw', ⟨rfl, rfl⟩ | ⟨rfl, c, hc, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, -, -, ls, nn, rfl, hls⟩ | rfl
  all_goals simp only [Ev.fp, p0, p1, mb, sl, env_wl, env_rl, List.mem_map, List.mem_range, List.mem_singleton,
    Loc.byte.injEq, reduceCtorEq, false_and, and_false, exists_false, List.not_mem_nil] at hl
  all_goals try (exfalso; simp at hl; done)
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : w' = w := by omega
    exact .inl ⟨h0, .inl ⟨rfl, rfl, c, hc, rfl⟩⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inl ⟨h0, .inr ⟨m, _, _, v, rfl, rfl, rfl⟩⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inl ⟨h0, .inr ⟨m, _, _, v, rfl, rfl, rfl⟩⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inr ⟨h0, m, v, rfl, rfl, rfl, rfl⟩
  · exfalso
    rcases hls with rfl | ⟨a, ha⟩
    · simp at hl
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ ha _ hl
      simp at h

/-- The records of an annotated thread start no unit. -/
theorem units {t B : Nat} {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A t B env s rs) :
    ∀ r ∈ rs, r.unit = [] := by
  have hpR : ∀ m a, ∀ r ∈ pR m a, r.unit = [] := by intro m a; simp [pR, e, wt, stS, arr]
  have hcR : ∀ m a, ∀ r ∈ cR m a, r.unit = [] := by intro m a; simp [cR, e, wt, ldP, arr]
  have hrounds : ∀ {α : Type} {f : Nat → α → List (StepOut Loc)}, (∀ m a, ∀ r ∈ f m a, r.unit = []) →
      ∀ xs, ∀ r ∈ rounds f xs, r.unit = [] := by
    intro α f hf xs r hr
    simp only [rounds, List.mem_flatMap] at hr
    obtain ⟨q, -, hq⟩ := hr
    exact hf _ _ r hq
  have hpre : ∀ v0 v1 c, ∀ r ∈ pre t v0 v1 c, r.unit = [] := by
    intro v0 v1 c; unfold pre; split <;> simp [e, ldP, ini]
  intro r hr
  rcases prefix_of hA with ⟨v0, v1, q, c, -, -, ⟨i, rfl⟩ | ⟨i, u0, w0, u, w, xs, ys, ls, -, hpf⟩⟩
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hpre v0 v1 c r hr
    · rfl
  · have hr' := hpf.subset hr
    simp only [recs, base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with (hr' | rfl | rfl | rfl | rfl) | hr'
    · exact hpre v0 v1 c r hr'
    any_goals rfl
    split at hr'
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with hr' | rfl | rfl | rfl
      · exact hrounds hpR xs r hr'
      all_goals rfl
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with hr' | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrounds hcR ys r hr'
      all_goals rfl

/-- An access's index in its stage: 1 for the barrier's warp arrival, else 0. -/
theorem shape_acc_j' {env : Env Reg Loc} {B t i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (h : Shape env B t i k j (.acc ⟨fp, a⟩)) : j = if i = pl t ∧ k = 0 then 1 else 0 := by
  simp only [Shape] at h
  rcases h with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, w, hw, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ |
    ⟨-, -, -, ins, h⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ |
    ⟨-, rfl, m, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ |
    ⟨ht, rfl, m, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ | ⟨ht, hi, rfl, rfl, -⟩ | h
  all_goals first | cases h | (simp [pl]; done) | (simp only [pl] at *; split_ifs <;> simp_all <;> omega)

/-- **What writes a byte of no shared variable**: a reader's store through its pointer, after its barrier. -/
theorem touch_plain {th : Th B p n allocs} {i k j : Nat} {fp : List Loc} {a : Op Empty .thread} {l : Loc}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j (.acc ⟨fp, a⟩)) (hl : l ∈ fp)
    (hpl : l.ByteAt none) (hw : a.writes = true) : (th.2 : Nat) ≠ 0 ∧ pl th.2 < i := by
  rcases hs with ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨h0, rfl, -, w', hw', ⟨rfl, h⟩ | ⟨rfl, c, hc, h⟩⟩ |
    ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨-, -, -, u, h⟩ | ⟨-, -, -, q₁, w1, h⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, h⟩ | ⟨rfl, rfl, v, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, v, h⟩⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, h⟩ | ⟨rfl, rfl, v, h⟩ | ⟨rfl, rfl, v, h⟩ | ⟨rfl, rfl, v, h⟩⟩ |
    ⟨h0, hi, -, -, ls, nn, h, hls⟩ | h
  all_goals simp only [Ev.acc.injEq, Access.mk.injEq, reduceCtorEq] at h
  all_goals try (obtain ⟨rfl, rfl⟩ := h)
  all_goals try (simp [Op.writes] at hw; done)
  all_goals first
    | exact ⟨h0, hi⟩
    | simp only [Ev.fp, mb, sl, env_wl, env_rl, List.mem_singleton, List.mem_map] at hl
      first
      | obtain ⟨_, _, rfl⟩ := hl; simp at hpl
      | subst l; simp at hpl

/-- **What touches `slot[w]`**: thread 0's store of a round `m ≡ w`, a reader's load of such a round. -/
theorem touch_slot {th : Th B p n allocs} {i k j : Nat} {x : Ev Loc} {l : Loc} {w : Nat}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j x) (hl : l ∈ x.fp) (hw : l ∈ sl w) :
    ((th.2 : Nat) = 0 ∧ ∃ m, m % 2 = w ∧ i = 27 + 18 * m ∧ k = 0 ∧ x = .acc ⟨(sl w), .write .weak (m % 2 ^ 32)⟩) ∨
    ((th.2 : Nat) ≠ 0 ∧ ∃ m v, m % 2 = w ∧ i = 22 + 18 * m ∧ k = 0 ∧ x = .acc ⟨(sl w), .read .weak .ret v⟩) := by
  simp only [sl, List.mem_map, List.mem_range] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  rcases hs with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨h0, rfl, -, w', hw', ⟨rfl, rfl⟩ | ⟨rfl, c, hc, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, -, -, ls, nn, rfl, hls⟩ | rfl
  all_goals simp only [Ev.fp, p0, p1, mb, sl, env_wl, env_rl, List.mem_map, List.mem_range, List.mem_singleton,
    Loc.byte.injEq, reduceCtorEq, false_and, and_false, exists_false, List.not_mem_nil] at hl
  all_goals try (exfalso; simp at hl; done)
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inl ⟨h0, m, rfl, rfl, rfl, rfl⟩
  · obtain ⟨a, ha, -, hab⟩ := hl
    obtain rfl : m % 2 = w := by omega
    exact .inr ⟨h0, m, v, rfl, rfl, rfl, rfl⟩
  · exfalso
    rcases hls with rfl | ⟨a, ha⟩
    · simp at hl
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ ha _ hl
      simp at h

/-- Barrier 0's word in CTA 0. -/
abbrev R : Loc := .bar 0 0

theorem env_R (th : Th B p n allocs) : rl ((launch B p n allocs).env d th.1 th.2) = R ∧
    ((launch B p n allocs).env d th.1 th.2).ctaSize = 32 * ((B + 31) / 32) := by
  have := th_cta th
  simp [rl, KLaunch.env, Front.threadEnv, KLaunch.nthreads, KLaunch.line, this]

/-- **What touches the barrier's word**: a thread's arrival, of its weight at the CTA's count, and its wait for a
phase, at its barrier record. -/
theorem touch_R {th : Th B p n allocs} {i k j : Nat} {x : Ev Loc}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j x) (hl : R ∈ x.fp) :
    i = pl th.2 ∧ ((k = 2 ∧ ∃ u, x = .acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B p n allocs).env d th.1 th.2))) none u⟩) ∨
      (k = 3 ∧ ∃ q w, x = .acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past q)) w⟩)) := by
  obtain ⟨hR, hS⟩ := env_R (d := d) th
  rcases hs with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨h0, rfl, -, w', hw', ⟨rfl, rfl⟩ | ⟨rfl, c, hc, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨rfl, rfl, -, u, rfl⟩ | ⟨rfl, rfl, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, -, -, ls, nn, rfl, hls⟩ | rfl
  all_goals simp only [Ev.fp, p0, p1, mb, sl, env_wl, List.mem_map, List.mem_range, List.mem_singleton,
    reduceCtorEq, false_and, and_false, exists_false, List.not_mem_nil] at hl
  · rw [hR, hS]; exact ⟨rfl, .inl ⟨rfl, u, rfl⟩⟩
  · rw [hR]; exact ⟨rfl, .inr ⟨rfl, q₁, w1, rfl⟩⟩
  · exfalso
    rcases hls with rfl | ⟨a, ha⟩
    · simp at hl
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ ha _ hl
      simp [R, env_wl] at h

/-- **What touches a warp's barrier word**: a thread of the warp's meeting, arrival and wait at its barrier. -/
theorem touch_W {th th' : Th B p n allocs} {i k j : Nat} {x : Ev Loc}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j x)
    (hl : wl ((launch B p n allocs).env d th'.1 th'.2) ∈ x.fp) :
    i = pl th.2 ∧ ((∃ o ins, x = .meet (wl ((launch B p n allocs).env d th.1 th.2)) o ins) ∨
      (k = 0 ∧ ∃ u, x = .acc ⟨[wl ((launch B p n allocs).env d th.1 th.2)], .rmw .weak .rendezvousArrive none u⟩) ∨
      ∃ w, x = .acc ⟨[wl ((launch B p n allocs).env d th.1 th.2)],
        .read .weak (.wait (.reached ((launch B p n allocs).env d th.1 th.2).peers)) w⟩) := by
  rcases hs with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨h0, -, -, w', hw', ⟨-, rfl⟩ | ⟨-, c, hc, rfl⟩⟩ |
    ⟨hi, -, -, ins, rfl⟩ | ⟨hi, rfl, -, u0, rfl⟩ | ⟨hi, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨h0, -, -, -, ls, nn, rfl, hls⟩ | rfl
  all_goals simp only [Ev.fp, p0, p1, mb, sl, env_wl, env_rl, List.mem_map, List.mem_range, List.mem_singleton,
    reduceCtorEq, false_and, and_false, exists_false, List.not_mem_nil] at hl
  · exact ⟨hi, .inl ⟨_, _, rfl⟩⟩
  · exact ⟨hi, .inr (.inl ⟨rfl, _, rfl⟩)⟩
  · exact ⟨hi, .inr (.inr ⟨_, rfl⟩)⟩
  · exfalso
    rcases hls with rfl | ⟨a, ha⟩
    · simp at hl
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ ha _ hl
      simp [R, env_wl] at h

/-- **A thread's accesses before its barrier**: a parameter's load, or thread 0's `init` of an mbarrier. -/
theorem stage_pre {th : Th B p n allocs} {i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j (.acc ⟨fp, a⟩)) (hi : i < pl th.2) :
    ((fp = p0 ∨ fp = p1) ∧ a.writes = false) ∨
      ((th.2 : Nat) = 0 ∧ ∃ nm w c, (nm = "full" ∨ nm = "empty") ∧ fp = mb nm w ∧ a = .fresh c) := by
  have hpl : 7 ≤ pl th.2 ∧ pl th.2 ≤ 11 := by unfold pl; split <;> omega
  rcases hs with ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨h0, -, -, w, -, ⟨-, h⟩ | ⟨-, c, -, h⟩⟩ |
    ⟨-, -, -, ins, h⟩ | ⟨rfl, -, -, u0, h⟩ | ⟨rfl, -, -, w0, h⟩ | ⟨rfl, -, -, u, h⟩ | ⟨rfl, -, -, q₁, w1, h⟩ |
    ⟨h0, -, m, ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩ | ⟨rfl, -, h⟩ | ⟨rfl, -, v, h⟩⟩ |
    ⟨h0, -, m, ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩⟩ |
    ⟨h0, hi', -, -, ls, nn, h, -⟩ | h
  all_goals simp only [Ev.acc.injEq, Access.mk.injEq, reduceCtorEq] at h
  all_goals try (exfalso; omega)
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨.inl rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨.inr rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨h0, _, _, _, .inl rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨h0, _, _, _, .inr rfl, rfl, rfl⟩

/-- **A thread's accesses at its barrier**: objects' operations on its warp's word or the barrier's. -/
theorem stage_bar {th : Th B p n allocs} {i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j (.acc ⟨fp, a⟩)) (hi : i = pl th.2) :
    (fp = [wl ((launch B p n allocs).env d th.1 th.2)] ∨ fp = [R]) ∧ a.obj = true := by
  obtain ⟨hR, -⟩ := env_R (d := d) th
  rcases hs with ⟨rfl, -, -, v, h⟩ | ⟨rfl, -, -, v, h⟩ | ⟨h0, -, -, w, hw, ⟨rfl, h⟩ | ⟨rfl, c, -, h⟩⟩ |
    ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨-, -, -, u, h⟩ | ⟨-, -, -, q₁, w1, h⟩ |
    ⟨h0, -, m, ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩ | ⟨rfl, -, h⟩ | ⟨rfl, -, v, h⟩⟩ |
    ⟨h0, -, m, ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩ | ⟨rfl, -, v, h⟩⟩ |
    ⟨h0, hi', -, -, ls, nn, h, -⟩ | h
  all_goals simp only [Ev.acc.injEq, Access.mk.injEq, reduceCtorEq] at h
  all_goals try (exfalso; omega)
  all_goals try (exfalso; simp only [pl] at hi; split_ifs at hi <;> omega)
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact ⟨.inl rfl, rfl⟩
  · exact ⟨.inl rfl, rfl⟩
  · exact ⟨.inr (by rw [hR]), rfl⟩
  · exact ⟨.inr (by rw [hR]), rfl⟩

/-- **A thread's accesses after its barrier**: a strong `.cta` access of an mbarrier, an access of a slot, or a
reader's store of bytes of no shared variable. -/
theorem stage_post {th : Th B p n allocs} {i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j (.acc ⟨fp, a⟩)) (hi : pl th.2 < i) :
    (∃ nm w, (nm = "full" ∨ nm = "empty") ∧ fp = mb nm w ∧ a.scope? = some .cta) ∨ (∃ w, fp = sl w) ∨
      ((th.2 : Nat) ≠ 0 ∧ (∃ nn, a = .write .weak nn) ∧ ∀ l ∈ fp, l.ByteAt none) := by
  have hpl : 7 ≤ pl th.2 := by unfold pl; split <;> omega
  rcases hs with ⟨rfl, -, -, v, h⟩ | ⟨rfl, -, -, v, h⟩ | ⟨h0, -, -, w, hw, ⟨rfl, h⟩ | ⟨rfl, c, -, h⟩⟩ |
    ⟨-, -, -, ins, h⟩ | ⟨rfl, -, -, u0, h⟩ | ⟨rfl, -, -, w0, h⟩ | ⟨rfl, -, -, u, h⟩ | ⟨rfl, -, -, q₁, w1, h⟩ |
    ⟨h0, -, m, ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, h⟩ | ⟨-, -, v, h⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩⟩ |
    ⟨h0, -, -, -, ls, nn, h, hls⟩ | h
  all_goals simp only [Ev.acc.injEq, Access.mk.injEq, reduceCtorEq] at h
  all_goals try (exfalso; first | omega | (simp only [pl, h0] at hi; simp at hi; omega))
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact .inl ⟨_, _, .inr rfl, rfl, rfl⟩
  · exact .inl ⟨_, _, .inr rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inl ⟨_, _, .inl rfl, rfl, rfl⟩
  · exact .inl ⟨_, _, .inl rfl, rfl, rfl⟩
  · exact .inl ⟨_, _, .inl rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inl ⟨_, _, .inr rfl, rfl, rfl⟩
  · refine .inr (.inr ⟨h0, ⟨_, rfl⟩, fun l hl => ?_⟩)
    rcases hls with rfl | ⟨ad, had⟩
    · simp at hl
    · exact KLaunch.bytes_plain _ _ _ _ _ _ _ had _ hl

/-- **Every access is to CTA 0's location** (`Loc.home`): a parameter's, a shared variable's, a barrier word of CTA
0, or a byte of no variable. -/
theorem home_acc {th : Th B p n allocs} {i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j (.acc ⟨fp, a⟩)) {l : Loc} (hl : l ∈ fp) :
    Loc.home l = 0 := by
  have h1 : (th.1 : Nat) = 0 := by have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega
  rcases Nat.lt_trichotomy i (pl th.2) with hi | hi | hi
  · rcases stage_pre hs hi with ⟨rfl | rfl, -⟩ | ⟨-, nm, w, c, -, rfl, -⟩
    all_goals simp [p0, p1, mb] at hl
    all_goals obtain ⟨j, -, rfl⟩ := hl
    all_goals rfl
  · rcases (stage_bar hs hi).1 with rfl | rfl
    · simp only [List.mem_singleton] at hl; subst hl; rw [env_wl]; exact h1
    · simp only [List.mem_singleton] at hl; subst hl; rfl
  · rcases stage_post hs hi with ⟨nm, w, -, rfl, -⟩ | ⟨w, rfl⟩ | ⟨-, -, hb⟩
    · simp [mb] at hl; obtain ⟨j, -, rfl⟩ := hl; rfl
    · simp [sl] at hl; obtain ⟨j, -, rfl⟩ := hl; rfl
    · exact Loc.home_gridByte (hb l hl)

/-- **No access is to a `.local` byte**: a parameter's, a shared variable's, a barrier word, or a global byte. -/
theorem space_acc {th : Th B p n allocs} {i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hs : Shape ((launch B p n allocs).env d th.1 th.2) B th.2 i k j (.acc ⟨fp, a⟩)) {l : Loc} (hl : l ∈ fp) :
    d.V.spaceOf l ≠ .local := by
  have hnone : ∀ nm b, d.V.spaceOf (.byte nm none b) ≠ .local := fun nm b => by
    simp only [Vars.spaceOf]; split <;> simp
  rcases Nat.lt_trichotomy i (pl th.2) with hi | hi | hi
  · rcases stage_pre hs hi with ⟨rfl | rfl, -⟩ | ⟨-, nm, w, c, -, rfl, -⟩
    all_goals simp [p0, p1, mb] at hl
    all_goals obtain ⟨j, -, rfl⟩ := hl
    all_goals first | exact hnone _ _ | simp [Vars.spaceOf]
  · rcases (stage_bar hs hi).1 with rfl | rfl
    · simp only [List.mem_singleton] at hl; subst hl; simp [env_wl, Vars.spaceOf]
    · simp only [List.mem_singleton] at hl; subst hl; simp [Vars.spaceOf]
  · rcases stage_post hs hi with ⟨nm, w, -, rfl, -⟩ | ⟨w, rfl⟩ | ⟨-, -, hb⟩
    · simp [mb] at hl; obtain ⟨j, -, rfl⟩ := hl; simp [Vars.spaceOf]
    · simp [sl] at hl; obtain ⟨j, -, rfl⟩ := hl; simp [Vars.spaceOf]
    · rcases d.V.spaceOf_gridByte (hb l hl) with h | h <;> simp [h]

/-- A record writes no byte of no shared variable (`none`: an allocation's or a parameter's). -/
def NoGlobal (r : StepOut Loc) : Prop :=
  ∀ st ∈ r.own, ∀ x ∈ st, ∀ fp a, x = .acc ⟨fp, a⟩ → a.writes → ∀ l, l.ByteAt none → l ∉ fp

/-- No record before a reader's store writes a byte of no shared variable. -/
theorem no_global (th : Th B p n allocs) (v0 v1 : Val) (c : MbCount) (i : Offers) (u0 w0 u w : Val)
    (xs : List (Val × Val × Val)) (ys : List (Val × Val × Val × Nat × Val)) :
    (∀ r ∈ base th.2 v0 v1 c ((launch B p n allocs).env d th.1 th.2) i u0 w0 u w, NoGlobal r) ∧
      (∀ r ∈ rounds pR xs, NoGlobal r) ∧ (∀ r ∈ rounds cR ys, NoGlobal r) ∧ NoGlobal e ∧ NoGlobal ex := by
  simp only [NoGlobal, List.forall_mem_append, List.forall_mem_cons, rounds, List.forall_mem_flatMap, base, pre, pR,
    cR]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals (try split_ifs) <;> simp [e, ldP, ini, bar, wt, arr, stS, ex, mb, sl, Op.writes, env_wl, env_rl,
    List.mem_map, and_imp, forall_exists_index]
  all_goals repeat' first | constructor | intro
  all_goals subst_vars; simp_all

end Touch

/-! ## The ring's parts, read off an execution -/

section Parts

variable {B p n : Nat} {allocs : List Alloc} {E : Type} (X : Exec (ids (Th B p n allocs) Nat Nat Loc) E)

/-- The readers. -/
abbrev Rd (B p n : Nat) (allocs : List Alloc) := {t : Th B p n allocs // (t.2 : Nat) ≠ 0}

/-- Thread 0's arrival on `full[w]`, of a round `m ≡ w`. -/
def ArrF (w : Nat) (a : E) : Prop := ∃ t : Th B p n allocs, (t.2 : Nat) = 0 ∧ ∃ m v, m % 2 = w ∧
  X.ev a = .own t (t, 30 + 18 * m) 0 (.acc ⟨(mb "full" w), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)

/-- A reader's arrival on `empty[w]`, of a round `m ≡ w`. -/
def ArrE (w : Nat) (a : E) : Prop := ∃ t : Th B p n allocs, (t.2 : Nat) ≠ 0 ∧ ∃ m v, m % 2 = w ∧
  X.ev a = .own t (t, 26 + 18 * m) 0
    (.acc ⟨(mb "empty" w), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)

/-- An event's use, read off its record `i` as `(i - 18) / 36`: `m / 2` for round `m`'s waits (records `21 + 18·m`,
`26 + 18·m`) and arrivals (`28 + 18·m`, `32 + 18·m`), the events the ring numbers. -/
def useOf (a : E) : Nat := match X.ev a with
  | .own _ r _ _ => (r.2 - 18) / 36
  | _ => 0

/-- Thread 0's wait of use `u` on `empty[w]` (round `2u + w`). -/
def waitE (w : Nat) (_ : Unit) (u : Nat) (q : E) : Prop := ∃ t : Th B p n allocs, (t.2 : Nat) = 0 ∧ ∃ v,
  X.ev q = .own t (t, 24 + 18 * (2 * u + w)) 1
    (.acc ⟨(mb "empty" w), .read (.strong .acquire .cta) (.wait (.parity ((u + 0) % 2 == 0))) v⟩)

/-- A reader's wait of use `u` on `full[w]` (round `2u + w`). -/
def waitF (w : Nat) (k : Rd B p n allocs) (u : Nat) (q : E) : Prop := ∃ v,
  X.ev q = .own k.1 (k.1, 19 + 18 * (2 * u + w)) 1
    (.acc ⟨(mb "full" w), .read (.strong .acquire .cta) (.wait (.parity ((u + 1) % 2 == 0))) v⟩)

/-- An event's reader (`dflt` for an event of no reader). -/
def reader (dflt : Rd B p n allocs) (a : E) : Rd B p n allocs := match X.thOf a with
  | some t => if h : (t.2 : Nat) ≠ 0 then ⟨t, h⟩ else dflt
  | none => dflt

theorem reader_own {dflt : Rd B p n allocs} {a : E} {t : Th B p n allocs} {r : Th B p n allocs × Nat} {k : Nat}
    {x : Ev Loc} (h : X.ev a = .own t r k x) (ht : (t.2 : Nat) ≠ 0) : reader X dflt a = ⟨t, ht⟩ := by
  simp [reader, Exec.thOf, h, ht]

theorem useOf_own {a : E} {t : Th B p n allocs} {r : Th B p n allocs × Nat} {k : Nat} {x : Ev Loc}
    (h : X.ev a = .own t r k x) : useOf X a = (r.2 - 18) / 36 := by
  simp [useOf, h]

/-- The readers number `B - 1`. -/
theorem card_rd (hB : 1 ≤ B) : Fintype.card (Rd B p n allocs) = B - 1 := by
  have h1 : Fintype.card {x : Th B p n allocs // (x.2 : Nat) = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), rfl⟩,
      fun y => Subtype.ext (KLaunch.line_th_eq y.2)⟩
  rw [Fintype.card_subtype_compl, h1, Fintype.card_prod]
  simp [KLaunch.nctas, KLaunch.nthreads, KLaunch.line]

end Parts

/-- **Round `m`'s record `r`** in records of rounds between others. -/
theorem get_rounds {α : Type} {f : Nat → α → List (StepOut Loc)} {K : Nat} (hK : ∀ m a, (f m a).length = K)
    {bs tl : List (StepOut Loc)} {xs : List α} {m : Nat} {a : α} (ha : xs[m]? = some a) {r : Nat} (hr : r < K) :
    (bs ++ rounds f xs ++ tl)[bs.length + (K * m + r)]? = (f m a)[r]? := by
  have hm : m < xs.length := (List.getElem?_eq_some_iff.1 ha).1
  have h1 : K * m + r < (rounds f xs).length := by
    rw [rounds_length hK]
    calc K * m + r < K * (m + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ K * xs.length := Nat.mul_le_mul_left _ hm
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left h1, rounds_get hK ha hr]

/-- The first parameter's bytes start as the pointer. -/
theorem init_p0 {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc} :
    ∀ j l, p0[j]? = some l → (launch B p n allocs).init d l = .num (p / 256 ^ j % 256) :=
  KLaunch.init_locs (q := { name := "ring_param_0", space := .param, base := 262144, size := 8, align := 8 }) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])

/-- The second parameter's bytes start as the number of rounds. -/
theorem init_p1 {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc} :
    ∀ j l, p1[j]? = some l → (launch B p n allocs).init d l = .num (n / 256 ^ j % 256) :=
  KLaunch.init_locs (q := { name := "ring_param_1", space := .param, base := 524288, size := 4, align := 4 }) (k := 4)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])

/-- **The producer's store of round `m`**, where its records reach it. -/
theorem prod_store_rec {B : Nat} {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A 0 B env s rs)
    {m : Nat} (hm : 27 + 18 * m < rs.length) : rs[27 + 18 * m]? = some (stS (sl (m % 2)) (m % 2 ^ 32)) := by
  obtain ⟨v0, v1, q, c, -, -, ⟨i, rfl⟩ | ⟨i, u0, w0, u, w, xs, ys, ls, -, hpre⟩⟩ := prefix_of hA
  · exfalso; simp [pre] at hm; omega
  · have hlen := hpre.length_le
    simp only [recs, ↓reduceIte, List.length_append, base_length, rounds_length pR_length] at hlen
    simp [pl] at hlen
    obtain ⟨a, ha⟩ : ∃ a, xs[m]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [prefix_get hpre hm]
    have hidx : 27 + 18 * m = (base 0 v0 v1 c env i u0 w0 u w).length + (18 * m + 12) := by
      rw [base_length]; simp [pl]; omega
    simp only [recs, ↓reduceIte, hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [rounds_length pR_length]; omega), rounds_get pR_length ha (by norm_num)]
    rfl

/-- A byte's initial value is no object's state: a number, or leftover contents. -/
theorem init_byte (ℓ : KLaunch) (d : KDecoded) (nm : String) (q : Option (Nat × Option Nat)) (b : Nat) :
    (ℓ.init d (.byte nm q b)).obj = false := by
  cases q <;> simp only [KLaunch.init, Loc.init] <;> repeat' split
  all_goals rfl

/-! ## An execution's events -/

section Exec

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
  (hB2 : 2 ≤ B) (hB : B ≤ 1024) {runs : Th B p n allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B p n allocs).prog d).env th) (((launch B p n allocs).prog d).env th).start
    (runs th) s)
  {E : Type} {X : Exec (ids (Th B p n allocs) Nat Nat Loc) E}
include hd hB2 hB hrun

/-- Every thread's records are annotated. -/
theorem th_A (th : Th B p n allocs) : ∃ s, A th.2 B ((launch B p n allocs).env d th.1 th.2) s (runs th) := by
  obtain ⟨s, g⟩ := hrun th
  exact ⟨s, ((th_annot hd hB2 hB th).run g).1⟩

/-- No record starts a unit. -/
theorem th_units : ∀ (t : Th B p n allocs) (i : Nat) (r : StepOut Loc), (runs t)[i]? = some r → r.unit = [] := by
  intro t i r hr
  obtain ⟨s, hA⟩ := th_A hd hB2 hB hrun t
  exact units hA r (List.mem_of_getElem? hr)

/-- **What each event of the runs is**, by its position (`shape`, `shape_acc_j'`). -/
theorem ev_shape : EvShape (fun (t : Th B p n allocs) i k j x =>
    Shape ((launch B p n allocs).env d t.1 t.2) B t.2 i k j x) runs where
  shape t i k j x h := let ⟨_, hA⟩ := th_A hd hB2 hB hrun t; shape hA (ownAt_mem h)
  index h h' := (shape_acc_j' h).trans (shape_acc_j' h').symm

section UpTo

variable (hx : ((launch B p n allocs).prog d).ExecutesUpTo runs X)
include hx

/-- **Thread 0's wait of round `m`**, before any later event of its thread. -/
theorem prod_wait_ev {t : Th B p n allocs} (ht : (t.2 : Nat) = 0) {m : Nat} {e : E} {i k : Nat} {x : Ev Loc}
    (he : X.ev e = .own t (t, i) k x) (hlt : 24 + 18 * m < i) :
    ∃ q v, X.ev q = .own t (t, 24 + 18 * m) 1
      (.acc ⟨(mb "empty" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 0))) v⟩) := by
  obtain ⟨s, hA⟩ := th_A hd hB2 hB hrun t
  rw [ht] at hA
  obtain ⟨v, w, hr⟩ := prod_rec hA (lt_trans hlt (hx.own_lt he))
  obtain ⟨q, hq⟩ := hx.own_event (th_units hd hB2 hB hrun) he (.inl hlt) (k' := 1) (j' := 0)
    (fp := mb "empty" (m % 2)) (a := .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 0))) w)
    (by simp [ownAt, hr, wt]) rfl rfl
  exact ⟨q, w, hq⟩

/-- **A reader's wait of round `m`**, before any later event of its thread. -/
theorem cons_wait_ev {t : Th B p n allocs} (ht : (t.2 : Nat) ≠ 0) {m : Nat} {e : E} {i k : Nat} {x : Ev Loc}
    (he : X.ev e = .own t (t, i) k x) (hlt : 19 + 18 * m < i) :
    ∃ q v, X.ev q = .own t (t, 19 + 18 * m) 1
      (.acc ⟨(mb "full" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 1))) v⟩) := by
  obtain ⟨s, hA⟩ := th_A hd hB2 hB hrun t
  obtain ⟨v, w, hr⟩ := cons_rec hA ht (lt_trans hlt (hx.own_lt he))
  obtain ⟨q, hq⟩ := hx.own_event (th_units hd hB2 hB hrun) he (.inl hlt) (k' := 1) (j' := 0)
    (fp := mb "full" (m % 2)) (a := .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 1))) w)
    (by simp [ownAt, hr, wt]) rfl rfl
  exact ⟨q, w, hq⟩

/-- **What touches `full[w]`**, in an execution (`touch_full`). -/
theorem at_full {e : E} {l : Loc} {w : Nat} (hl : X.In e l) (hw : l ∈ mb "full" w) :
    X.IsInit e ∨ ∃ (t : Th B p n allocs) (i k : Nat) (x : Ev Loc), X.ev e = .own t (t, i) k x ∧
      (((t.2 : Nat) = 0 ∧ ((i = 7 + w ∧ k = 0 ∧ x = .acc ⟨(mb "full" w), .fresh c1⟩) ∨
        ∃ m v, m % 2 = w ∧ i = 30 + 18 * m ∧ k = 0 ∧
          x = .acc ⟨(mb "full" w), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) ∨
      ((t.2 : Nat) ≠ 0 ∧ ∃ m sq cd v, m % 2 = w ∧ i = 19 + 18 * m ∧
        x = .acc ⟨(mb "full" w), .read (.strong sq .cta) cd v⟩)) := by
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · exact .inl ⟨_, _, h⟩
  · exact .inr ⟨t, i, k, x, h, touch_full hsh (by simpa [Exec.In, Exec.fp, h] using hl) hw⟩

/-- **What touches `empty[w]`**, in an execution (`touch_empty`). -/
theorem at_empty {e : E} {l : Loc} {w : Nat} (hl : X.In e l) (hw : l ∈ mb "empty" w) :
    X.IsInit e ∨ ∃ (t : Th B p n allocs) (i k : Nat) (x : Ev Loc), X.ev e = .own t (t, i) k x ∧
      (((t.2 : Nat) = 0 ∧ ((i = 9 + w ∧ k = 0 ∧ ∃ c, mbCount (B - 1) = some c ∧
          x = .acc ⟨(mb "empty" w), .fresh c⟩) ∨
        ∃ m sq cd v, m % 2 = w ∧ i = 24 + 18 * m ∧ x = .acc ⟨(mb "empty" w), .read (.strong sq .cta) cd v⟩)) ∨
      ((t.2 : Nat) ≠ 0 ∧ ∃ m v, m % 2 = w ∧ i = 26 + 18 * m ∧ k = 0 ∧
        x = .acc ⟨(mb "empty" w), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) := by
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · exact .inl ⟨_, _, h⟩
  · exact .inr ⟨t, i, k, x, h, touch_empty hsh (by simpa [Exec.In, Exec.fp, h] using hl) hw⟩

/-- Two strong `.cta` accesses of one footprint in the launch's one CTA are morally strong. -/
theorem strong_cta {a b : E} {t t' : Th B p n allocs} {r r' : Th B p n allocs × Nat} {k k' : Nat} {fp : List Loc}
    {x y : Op Empty .thread} (ha : X.ev a = .own t r k (.acc ⟨fp, x⟩)) (hb : X.ev b = .own t' r' k' (.acc ⟨fp, y⟩))
    (hxs : x.scope? = some .cta) (hys : y.scope? = some .cta) : X.MorallyStrong a b :=
  MorallyStrong.of_cta ha hb (by rw [hx.own_cta ha, hx.own_cta hb, KLaunch.one_cta, KLaunch.one_cta])
    (by simp [hxs]) (by simp [hys])

/-! ## The barrier -/

/-- **What touches the barrier's word**, in an execution: its initial value, a thread's arrival and wait. -/
theorem at_R {e : E} (hl : X.In e R) : (∃ v, X.ev e = .init R v) ∨ ∃ t : Th B p n allocs,
    (∃ u, X.ev e = .own t (t, pl t.2) 2 (.acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B p n allocs).env d t.1 t.2))) none u⟩)) ∨
    (∃ q w, X.ev e = .own t (t, pl t.2) 3 (.acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past q)) w⟩)) := by
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · have : R = l' := by simpa [Exec.In, Exec.fp, h] using hl
    subst this; exact .inl ⟨_, h⟩
  · obtain ⟨rfl, ⟨rfl, u, rfl⟩ | ⟨rfl, q, w, rfl⟩⟩ := touch_R hsh (by simpa [Exec.In, Exec.fp, h] using hl)
    · exact .inr ⟨t, .inl ⟨u, h⟩⟩
    · exact .inr ⟨t, .inr ⟨q, w, h⟩⟩

omit hd hB2 hB hrun hx in
theorem th_card : Fintype.card (Th B p n allocs) = B := by simp [KLaunch.nctas, KLaunch.nthreads, KLaunch.line]

/-- Every thread is CTA 0's. -/
theorem cta_zero (t : Th B p n allocs) : X.cta t = 0 := by
  obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t

/-- A thread's arrival at the barrier's word (`Exec.Arrives`) is its barrier record's third stage (`at_R`). -/
theorem arr_R {t : Th B p n allocs} {a : E}
    (ha : X.Arrives R 0 (32 * ((B + 31) / 32)) (weight ((launch B p n allocs).env d t.1 t.2)) t a) :
    ∃ u, X.ev a = .own t (t, pl t.2) 2 (.acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B p n allocs).env d t.1 t.2))) none u⟩) := by
  obtain ⟨r, k, u, h⟩ := ha
  rcases at_R hd hB2 hB hrun hx (BarWord.arr_ev ⟨r, k, u, h⟩).2.2.1 with ⟨v, h'⟩ | ⟨t', ⟨u', h'⟩ | ⟨q, w', h'⟩⟩ <;>
    rw [h] at h'
  · cases h'
  · obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj h'; exact ⟨u, h⟩
  · simp at h'

/-- **The barrier's word** (`Exec.BarWord`): its initial value is the first phase with no arrival, and every other
event at it is a thread's arrival at its barrier's record, one per thread (`EvShape.acc_unique`), of its weight at the CTA's
count, or its wait for a phase (`at_R`); the CTA's weights sum to the count (`KLaunch.line_one_weight_sum`). -/
theorem bar_word :
    X.BarWord R 0 0 (32 * ((B + 31) / 32)) (fun t => weight ((launch B p n allocs).env d t.1 t.2)) (fun _ => 0) := by
  refine ⟨?_, fun e he hi => ?_, ⟨1, fun _ _ _ => Nat.one_pos⟩, fun t a a' ha ha' _ => ?_,
    fun _ _ _ h => absurd h (lt_irrefl 0), fun _ _ => weight_pos _, ?_⟩
  · rintro w ⟨l', v, h⟩ hl'
    have : R = l' := by simpa [Exec.In, Exec.fp, h] using hl'
    subst this
    simp [Exec.wv, h, hx.initial_value h, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · rcases at_R hd hB2 hB hrun hx he with ⟨v, h⟩ | ⟨t, ⟨u, h⟩ | ⟨q, w, h⟩⟩
    · exact absurd ⟨_, _, h⟩ hi
    · exact ⟨t, cta_zero hd hB2 hB hrun hx t, .inl ⟨_, _, _, h⟩⟩
    · exact ⟨t, cta_zero hd hB2 hB hrun hx t, .inr ⟨q, _, _, _, h⟩⟩
  · obtain ⟨u, h⟩ := arr_R hd hB2 hB hrun hx ha
    obtain ⟨u', h'⟩ := arr_R hd hB2 hB hrun hx ha'
    exact (ev_shape hd hB2 hB hrun).acc_unique hx h h'
  · simp only [cta_zero hd hB2 hB hrun hx, eq_self, Finset.filter_true]; exact KLaunch.line_one_weight_sum

/-- **Every thread event is ordinary**: the kernel has no `tcgen05` instruction (`Shape`). -/
theorem own_plain {e : E} {t : Th B p n allocs} {r : Th B p n allocs × Nat} {k : Nat} {x : Ev Loc}
    (he : X.ev e = .own t r k x) : X.tcgen05 e = false := by
  obtain ⟨i, j, -, hsh⟩ := (ev_shape hd hB2 hB hrun).own hx he
  simp only [Shape] at hsh
  casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals (subst x; simp [Exec.tcgen05, he])

/-- **The barrier orders thread 0's accesses before it before every reader's after it**: the reader's wait saw every
thread arrive (`BarWord.arrived`), thread 0 among them after its accesses (`BarWord.publish`). -/
theorem bar_cause (hadm : X.Admitted) {a b : E} {t0 t : Th B p n allocs} {i k i' k' : Nat} {fp fp' : List Loc}
    {x y : Op Empty .thread} (ha : X.ev a = .own t0 (t0, i) k (.acc ⟨fp, x⟩)) (hi : i < pl t0.2)
    (hb : X.ev b = .own t (t, i') k' (.acc ⟨fp', y⟩)) (hi' : pl t.2 < i') : X.Cause a b := by
  classical
  have hlt := hx.own_lt hb
  obtain ⟨s, hA⟩ := th_A hd hB2 hB hrun t
  obtain ⟨ins, u0, w0, u, w, hr⟩ := bar_rec hA (by omega)
  obtain ⟨hR, hS⟩ := env_R (d := d) t
  obtain ⟨bw, hbw⟩ := hx.own_event (th_units hd hB2 hB hrun) hb (.inl hi') (k' := 3) (j' := 0)
    (fp := [R]) (a := .read (.strong .acquire .cta) (.wait (.past u.phase)) w) (by simp [ownAt, hr, bar, hR]) rfl rfl
  have hW := bar_word hd hB2 hB hrun hx
  obtain ⟨a0, ha0, -⟩ := hW.arrived hadm ⟨_, _, _, hbw⟩ t0 (cta_zero hd hB2 hB hrun hx t0)
  obtain ⟨u', ha0e⟩ := arr_R hd hB2 hB hrun hx ha0
  have plain {e : E} {t : Th B p n allocs} {r k x} (he : X.ev e = .own t r k x) := own_plain hd hB2 hB hrun hx he
  exact hW.publish hadm ha0 ⟨_, _, _, hbw⟩ (Nat.zero_le _)
    (hx.access_order ha ha0e (.inl hi) ((plain ha).trans (plain ha0e).symm) (hn := Exec.not_allocator (plain ha)))
    (hx.access_order hbw hb (.inl hi') ((plain hbw).trans (plain hb).symm) (hn := Exec.not_allocator (plain hbw))) (proxy_own ha) (proxy_own hb)

/-- **A load before the barrier of a byte of no shared variable reads its initial value**: every other write of such a
byte is a reader's store after its barrier (`touch_plain`), which the load is caused before (`bar_cause`). -/
theorem plain_src (hadm : X.Admitted) {r : E} {t : Th B p n allocs} {i : Nat} (hi : i < pl t.2) {fp : List Loc}
    {v : Val} (hr : X.ev r = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩))
    (hfp : ∀ l ∈ fp, l.ByteAt none) : ∀ w l, X.rf w l r → X.IsInit w := by
  intro w l hrf
  by_contra hwi
  obtain ⟨hw, -, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
  have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hrl
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx (th_units hd hB2 hB hrun) w with ⟨l', h⟩ | ⟨t', i', k', j', x, h, hsh⟩
  · exact hwi ⟨_, _, h⟩
  cases x with
  | acc a =>
    obtain ⟨fp', a⟩ := a
    have hwa : a.writes = true := by simpa [Exec.Writes, Exec.acc?, h] using hw
    have hl' : l ∈ fp' := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hwl
    obtain ⟨-, hi'⟩ := touch_plain hsh hl' (hfp l hl) hwa
    exact hadm.not_cause_rf hrf (not_nc_acc hr)
      (bar_cause hd hB2 hB hrun hx hadm hr hi h hi')
  | _ => simp [Exec.Writes, Exec.acc?, h] at hw

/-- **Thread 0's `init`s cause every read of their words**: its own later accesses by program order, a reader's by
the barrier (`bar_cause`). -/
theorem inits_cause (hadm : X.Admitted) {w : Nat} (hw : w < 2) {iF iE : E} {t0 : Th B p n allocs} {cE : MbCount}
    (hiF : X.ev iF = .own t0 (t0, 7 + w) 0 (.acc ⟨(mb "full" w), .fresh c1⟩))
    (hiE : X.ev iE = .own t0 (t0, 9 + w) 0 (.acc ⟨(mb "empty" w), .fresh cE⟩)) :
    ∀ i0, i0 = iF ∨ i0 = iE → ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.Cause i0 b := by
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hbF : X.In iF (.byte "full" (some (0, none)) (8 * w)) := by simp [Exec.In, Exec.fp, hiF, Ev.fp]; exact byte_mb _ _
  have hbE : X.In iE (.byte "empty" (some (0, none)) (8 * w)) := by simp [Exec.In, Exec.fp, hiE, Ev.fp]; exact byte_mb _ _
  have ht0 : (t0.2 : Nat) = 0 := by
    rcases at_full hd hB2 hB hrun hx hbF (byte_mb "full" w) with hi | ⟨t, i, k, x, he, h⟩
    · exact absurd hi (not_init_own hiF)
    rw [hiF] at he
    obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj he
    rcases h with ⟨ht, -⟩ | ⟨-, m, sq, cd, v, -, -, hx'⟩
    · exact ht
    · cases (Access.mk.inj (Ev.acc.inj hx')).2
  rintro i0 (rfl | rfl) b hb hbl hbi
  · rcases at_full hd hB2 hB hrun hx ((hbl _).2 hbF) (byte_mb "full" w) with hi | ⟨t, i, k, x, he, h⟩
    · exact absurd hi hbi
    rcases h with ⟨ht, ⟨rfl, rfl, rfl⟩ | ⟨m, v, hm, rfl, rfl, rfl⟩⟩ | ⟨ht, m, sq, cd, v, hm, rfl, rfl⟩
    · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hb
    · obtain rfl := KLaunch.line_th_eq (ht.trans ht0.symm)
      exact cause_of_po hro hiF he (.inl (by omega))
    · exact bar_cause hd hB2 hB hrun hx hadm hiF (by simp [pl, ht0]; omega) he (by simp [pl, ht]; omega)
  · rcases at_empty hd hB2 hB hrun hx ((hbl _).2 hbE) (byte_mb "empty" w) with hi | ⟨t, i, k, x, he, h⟩
    · exact absurd hi hbi
    rcases h with ⟨ht, ⟨rfl, rfl, c, -, rfl⟩ | ⟨m, sq, cd, v, hm, rfl, rfl⟩⟩ | ⟨ht, m, v, hm, rfl, rfl, rfl⟩
    · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hb
    · obtain rfl := KLaunch.line_th_eq (ht.trans ht0.symm)
      exact cause_of_po hro hiE he (.inl (by omega))
    · exact bar_cause hd hB2 hB hrun hx hadm hiE (by simp [pl, ht0]; omega) he (by simp [pl, ht]; omega)

/-- **Each slot is a `Ring`**, in every admitted execution of runs stopped anywhere where thread 0 made its `init`s of
the slot's words (which cause every read of them, `inits_cause`): `full[w]` an `MbWord` of count 1 whose arrivals are thread 0's
(`ArrF`), `empty[w]` one of count `B - 1` whose arrivals are the readers' (`ArrE`); thread 0 arrives on `full[w]` in
use `u` (round `2u + w`) after its wait of use `u` on `empty[w]`, each reader on `empty[w]` after its wait of use `u`
on `full[w]`. -/
theorem ring (hadm : X.Admitted) {w : Nat} (hw : w < 2) {iF iE : E} {t0 : Th B p n allocs} {cE : MbCount}
    (hiF : X.ev iF = .own t0 (t0, 7 + w) 0 (.acc ⟨(mb "full" w), .fresh c1⟩))
    (hiE : X.ev iE = .own t0 (t0, 9 + w) 0 (.acc ⟨(mb "empty" w), .fresh cE⟩)) (dflt : Rd B p n allocs) :
    ∃ AF AE : Finset E, (∀ a, a ∈ AF ↔ ArrF X w a) ∧ (∀ a, a ∈ AE ↔ ArrE X w a) ∧
      Ring X AF AE iF iE c1 cE (fun _ => ()) (reader X dflt) (useOf X) (waitE X w) (waitF X w) := by
  classical
  have hfirst := inits_cause hd hB2 hB hrun hx hadm hw hiF hiE
  -- thread 0 and the readers' count
  have hE0 : (t0.2 : Nat) = 0 ∧ cE.1 = B - 1 := by
    rcases at_empty hd hB2 hB hrun hx (e := iE) (by simp [Exec.In, Exec.fp, hiE, Ev.fp]; exact byte_mb _ _)
        (byte_mb "empty" w) with hi | ⟨t, i, k, x, he, h⟩
    · exact absurd hi (not_init_own hiE)
    rw [hiE] at he
    obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h2
    rcases h with ⟨ht, ⟨-, -, c, hc, hx'⟩ | ⟨m, sq, cd, v, -, -, hx'⟩⟩ | ⟨ht, m, v, -, hi, -⟩
    · simp only [Ev.acc.injEq, Access.mk.injEq, Op.fresh.injEq, true_and] at hx'
      subst hx'
      simp only [mbCount] at hc; split_ifs at hc; cases hc; exact ⟨ht, rfl⟩
    · cases (Access.mk.inj (Ev.acc.inj hx')).2
    · omega
  obtain ⟨ht0, hcE⟩ := hE0
  have hfin : ∀ Q : E → Prop, (∀ a, Q a → ∃ t r k x, X.ev a = .own t r k x) → ∃ S : Finset E, ∀ a, a ∈ S ↔ Q a :=
    fun Q hQ => ⟨(hx.finite_own hQ).toFinset, fun a => by simp⟩
  obtain ⟨AF, hAF⟩ := hfin (ArrF X w) fun a ⟨t, _, m, v, _, he⟩ => ⟨_, _, _, _, he⟩
  obtain ⟨AE, hAE⟩ := hfin (ArrE X w) fun a ⟨t, _, m, v, _, he⟩ => ⟨_, _, _, _, he⟩
  have hlF : ∀ l, X.In iF l → l ∈ mb "full" w := fun l h => by simpa [Exec.In, Exec.fp, hiF, Ev.fp] using h
  have hlE : ∀ l, X.In iE l → l ∈ mb "empty" w := fun l h => by simpa [Exec.In, Exec.fp, hiE, Ev.fp] using h
  have hbF : X.In iF (.byte "full" (some (0, none)) (8 * w)) := by simp [Exec.In, Exec.fp, hiF, Ev.fp]; exact byte_mb _ _
  have hbE : X.In iE (.byte "empty" (some (0, none)) (8 * w)) := by simp [Exec.In, Exec.fp, hiE, Ev.fp]; exact byte_mb _ _
  refine ⟨AF, AE, hAF, hAE, ⟨⟨?_, ⟨_, _, _, _, hiF⟩, ⟨_, hbF⟩, hfirst iF (.inl rfl), ?_⟩, ?_⟩,
    ⟨⟨?_, ⟨_, _, _, _, hiE⟩, ⟨_, hbE⟩, hfirst iE (.inr rfl), ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, le_refl _⟩⟩
  -- full: its writes
  · rintro b hb ⟨l, hl1, hl2⟩
    rcases at_full hd hB2 hB hrun hx hl1 (hlF l hl2) with hi | ⟨t, i, k, x, he, h⟩
    · exact .inl hi
    rcases h with ⟨ht, ⟨rfl, rfl, rfl⟩ | ⟨m, v, hm, rfl, rfl, rfl⟩⟩ | ⟨ht, m, sq, cd, v, hm, rfl, rfl⟩
    · obtain rfl := KLaunch.line_th_eq (ht.trans ht0.symm)
      exact .inr (.inl ((ev_shape hd hB2 hB hrun).acc_unique hx he hiF))
    · exact .inr (.inr ((hAF b).2 ⟨t, ht, m, v, hm, he⟩))
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hb
  -- full: its arrivals morally strong with its reads
  · intro a ha b hb hbl hbi
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAF a).1 ha
    rcases at_full hd hB2 hB hrun hx ((hbl _).2 hbF) (byte_mb "full" w) with hi | ⟨t', i, k, x, he, h⟩
    · exact absurd hi hbi
    rcases h with ⟨ht', ⟨rfl, rfl, rfl⟩ | ⟨m', v', hm', rfl, rfl, rfl⟩⟩ | ⟨ht', m', sq, cd, v', hm', rfl, rfl⟩
    · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hb
    · exact strong_cta hd hB2 hB hrun hx hea he rfl rfl
    · exact strong_cta hd hB2 hB hrun hx hea he rfl rfl
  -- full: its arrivals arrive
  · intro a ha
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAF a).1 ha
    exact LemSync.arrival hea (samefp hea hiF)
  -- empty: its writes
  · rintro b hb ⟨l, hl1, hl2⟩
    rcases at_empty hd hB2 hB hrun hx hl1 (hlE l hl2) with hi | ⟨t, i, k, x, he, h⟩
    · exact .inl hi
    rcases h with ⟨ht, ⟨rfl, rfl, c, -, rfl⟩ | ⟨m, sq, cd, v, hm, rfl, rfl⟩⟩ | ⟨ht, m, v, hm, rfl, rfl, rfl⟩
    · obtain rfl := KLaunch.line_th_eq (ht.trans ht0.symm)
      exact .inr (.inl ((ev_shape hd hB2 hB hrun).acc_unique hx he hiE))
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hb
    · exact .inr (.inr ((hAE b).2 ⟨t, ht, m, v, hm, he⟩))
  -- empty: its arrivals morally strong with its reads
  · intro a ha b hb hbl hbi
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAE a).1 ha
    rcases at_empty hd hB2 hB hrun hx ((hbl _).2 hbE) (byte_mb "empty" w) with hi | ⟨t', i, k, x, he, h⟩
    · exact absurd hi hbi
    rcases h with ⟨ht', ⟨rfl, rfl, c, -, rfl⟩ | ⟨m', sq, cd, v', hm', rfl, rfl⟩⟩ | ⟨ht', m', v', hm', rfl, rfl, rfl⟩
    · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hb
    · exact strong_cta hd hB2 hB hrun hx hea he rfl rfl
    · exact strong_cta hd hB2 hB hrun hx hea he rfl rfl
  -- empty: its arrivals arrive
  · intro a ha
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAE a).1 ha
    exact LemSync.arrival hea (samefp hea hiE)
  -- the producer: one, count 1
  · simp [c1]
  · rintro a ha b hb - hu
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAF a).1 ha
    obtain ⟨t', ht', m', v', hm', heb⟩ := (hAF b).1 hb
    rw [useOf_own X hea, useOf_own X heb] at hu
    simp only at hu
    obtain rfl : m = m' := by omega
    obtain rfl := KLaunch.line_th_eq (ht.trans ht'.symm)
    exact (ev_shape hd hB2 hB hrun).acc_unique hx hea heb
  · intro a ha
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAF a).1 ha
    simp [Exec.rel, hea, Op.rel, Exec.acc?]
  · intro a ha
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAF a).1 ha
    have hlt := hx.own_lt hea
    obtain ⟨q, v', hq⟩ := prod_wait_ev hd hB2 hB hrun hx ht (m := m) hea (by omega)
    refine ⟨q, ⟨t, ht, v', ?_⟩, hx.access_order hq hea (.inl (by omega))⟩
    rw [useOf_own X hea]
    simp only
    rw [show (30 + 18 * m - 18) / 36 = m / 2 by omega, show 2 * (m / 2) + w = m by omega, ← hm]
    exact hq
  · rintro k u q ⟨t, ht, v, hq⟩
    have hlt := hx.own_lt hq
    obtain ⟨q', v', hq'⟩ := prod_wait_ev hd hB2 hB hrun hx ht (m := 2 * u + w) hq (by omega)
    refine ⟨q', ⟨t, ht, v', ?_⟩, hx.access_order hq' hq (.inl (by omega))⟩
    rw [show (2 * u + w) % 2 = w by omega, show (2 * u + w) / 2 = u by omega] at hq'
    exact hq'
  · rintro k u q q' ⟨t, ht, v, hq⟩ ⟨t', ht', v', hq'⟩
    obtain rfl := KLaunch.line_th_eq (ht.trans ht'.symm)
    exact (ev_shape hd hB2 hB hrun).acc_unique hx hq hq'
  · rintro k u q ⟨t, ht, v, hq⟩
    exact ⟨⟨_, _, _, _, _, _, hq⟩, samefp hq hiE, by simp [Exec.acq, hq, Op.acq, Exec.acc?]⟩
  -- the readers: `B - 1` of them
  · rw [card_rd (by omega), hcE]
  · intro a ha b hb hwho hu
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAE a).1 ha
    obtain ⟨t', ht', m', v', hm', heb⟩ := (hAE b).1 hb
    rw [reader_own X hea ht, reader_own X heb ht'] at hwho
    obtain rfl : t = t' := congrArg Subtype.val hwho
    rw [useOf_own X hea, useOf_own X heb] at hu
    simp only at hu
    obtain rfl : m = m' := by omega
    exact (ev_shape hd hB2 hB hrun).acc_unique hx hea heb
  · intro a ha
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAE a).1 ha
    simp [Exec.rel, hea, Op.rel, Exec.acc?]
  · intro a ha
    obtain ⟨t, ht, m, v, hm, hea⟩ := (hAE a).1 ha
    have hlt := hx.own_lt hea
    obtain ⟨q, v', hq⟩ := cons_wait_ev hd hB2 hB hrun hx ht (m := m) hea (by omega)
    refine ⟨q, ?_, hx.access_order hq hea (.inl (by omega))⟩
    rw [reader_own X hea ht, useOf_own X hea]
    refine ⟨v', ?_⟩
    simp only
    rw [show (26 + 18 * m - 18) / 36 = m / 2 by omega, show 2 * (m / 2) + w = m by omega, ← hm, ← par1]
    exact hq
  · rintro ⟨t, ht⟩ u q ⟨v, hq⟩
    have hlt : 19 + 18 * (2 * (u + 1) + w) < (runs t).length := hx.own_lt hq
    obtain ⟨q', v', hq'⟩ := cons_wait_ev hd hB2 hB hrun hx ht (m := 2 * u + w) hq (by omega)
    refine ⟨q', ⟨v', ?_⟩, hx.access_order hq' hq (.inl (by omega))⟩
    rw [show (2 * u + w) % 2 = w by omega, show (2 * u + w) / 2 = u by omega, par1] at hq'
    exact hq'
  · rintro k u q q' ⟨v, hq⟩ ⟨v', hq'⟩
    exact (ev_shape hd hB2 hB hrun).acc_unique hx hq hq'
  · rintro k u q ⟨v, hq⟩
    exact ⟨⟨_, _, _, _, _, _, hq⟩, samefp hq hiF, by simp [Exec.acq, hq, Op.acq, Exec.acc?]⟩

/-- **The number of rounds is the argument's**: a thread's load of the second parameter returns its argument
(`plain_src`, `load_of_inits`). -/
theorem param_n (hadm : X.Admitted) {r : E} {t : Th B p n allocs}
    {v : Val} {N : Nat} (hr : X.ev r = .own t (t, 1) 0 (.acc ⟨p1, .read .weak .ret v⟩)) (hN : Loaded 4 v N) :
    N = n % 2 ^ 32 := by
  have hsrc := plain_src hd hB2 hB hrun hx hadm (by unfold pl; split <;> omega) hr fun l hl => by
    simp only [p1, List.mem_map, List.mem_range] at hl; obtain ⟨j, -, rfl⟩ := hl; exact rfl
  obtain ⟨y, rfl, hy2⟩ := load_of_inits hx hadm hr (init_p1 hd) hsrc
  simp only [Loaded] at hN
  have h4 : p1.length = 4 := rfl
  rw [h4] at hy2
  rw [hN, show (2 : Nat) ^ (8 * 4) = 256 ^ 4 by norm_num, hy2]

/-- **A thread's arrival at a warp's word** is its barrier record's first access (`touch_W`). -/
theorem arrival_at {th t : Th B p n allocs} {r k s u} {a : E}
    (h : X.ev a = .own t r k (.acc ⟨[wl ((launch B p n allocs).env d th.1 th.2)], .rmw s .rendezvousArrive none u⟩)) :
    r = (t, pl t.2) ∧ k = 0 := by
  obtain ⟨i, j, rfl, hsh⟩ := (ev_shape hd hB2 hB hrun).own hx h
  obtain ⟨rfl, ⟨o, ins, hm⟩ | ⟨rfl, -⟩ | ⟨w, hw⟩⟩ := touch_W hsh (th' := th) (by simp [Ev.fp])
  · cases hm
  · exact ⟨rfl, rfl⟩
  · simp at hw

/-- **A warp's barrier word is counted** (`Exec.Counted`): its initial value counts no arrival, and every other event at
it is a thread's meeting, arrival or wait there (`touch_W`). -/
theorem word_counted (th : Th B p n allocs) : X.Counted (wl ((launch B p n allocs).env d th.1 th.2)) where
  init := by
    rintro w ⟨l', v, h⟩ hl'
    obtain rfl : wl ((launch B p n allocs).env d th.1 th.2) = l' := by simpa [Exec.In, Exec.fp, h] using hl'
    simp [Exec.wv, h, hx.initial_value h, KLaunch.prog, KLaunch.init, Loc.init, env_wl, Exec.acc?]
  acc e he hi := by
    rcases (ev_shape hd hB2 hB hrun).ev_cases hx (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
    · exact absurd ⟨_, _, h⟩ hi
    have he' : wl ((launch B p n allocs).env d th.1 th.2) ∈ x.fp := by simpa [Exec.In, Exec.fp, h] using he
    obtain ⟨-, hxs⟩ := touch_W hsh he'
    have hl : wl ((launch B p n allocs).env d th.1 th.2) = wl ((launch B p n allocs).env d t.1 t.2) := by
      rcases hxs with ⟨o, ins, rfl⟩ | ⟨-, u, rfl⟩ | ⟨w, rfl⟩ <;> simpa [Ev.fp] using he'
    rw [← hl] at hxs
    rcases hxs with ⟨o, ins, rfl⟩ | ⟨-, u, rfl⟩ | ⟨w, rfl⟩
    · exact .inr (.inl ⟨_, _, _, _, _, h⟩)
    · exact .inl ⟨_, _, _, _, _, h⟩
    · exact .inr (.inr ⟨_, _, _, _, _, _, h⟩)

end UpTo

variable (hx : ((launch B p n allocs).prog d).Executes runs X)
include hx

/-! ## The output, in complete runs -/

omit hd hB2 hB hrun hx in
/-- A reader's sum, where its `m`-th load read `m`. -/
theorem sum_range {ys : List (Val × Val × Val × Nat × Val)}
    (h : ∀ m (y : Val × Val × Val × Nat × Val), ys[m]? = some y → y.2.2.2.1 = m) :
    sum ys = (List.range ys.length).sum := by
  induction ys using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    rw [sum_snoc, List.length_append, List.length_singleton, List.range_succ, List.sum_append,
      ih fun m y' hy => h m y' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy),
      h ys.length y (by simp)]
    simp

omit hx in
/-- **A complete run's records**: thread 0's every round and its exit; a reader's every round, its store of its sum and
its exit. -/
theorem th_done (hc : ((launch B p n allocs).prog d).Complete runs) (t : Th B p n allocs) :
    ∃ v0 v1 q N c i u0 w0 u w xs ys, Loaded 8 v0 q ∧ Loaded 4 v1 N ∧ mbCount (B - 1) = some c ∧
      (((t.2 : Nat) = 0 ∧ xs.length = N % 2 ^ 32 ∧
        runs t = base t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w ++ rounds pR xs ++ [e, e, ex]) ∨
       ((t.2 : Nat) ≠ 0 ∧ ∃ ls, ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧
        ((launch B p n allocs).env d t.1 t.2).bytes (.sp .global) 4 4 ((q + 4 * t.2) % 2 ^ 64) = some ls ∧
        runs t = base t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w ++ rounds cR ys ++
          [e, e, e, e, e, stS ls (sum ys % 2 ^ 32), ex])) := by
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) t
  obtain ⟨hle, v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, hl1, hcnt, hann⟩ := ((th_annot hd hB2 hB t).run g).1
  have hlen : (((launch B p n allocs).prog d).env t).code.length = 57 := by
    show ((launch B p n allocs).env d t.1 t.2).code.length = 57
    rw [(KLaunch.kenv (launch B p n allocs) d t.1 t.2).code_is (KDecoded.is_of decoded hd)]; simp [body_length]
  have h59 : s.pc = 57 := by have := List.getElem?_eq_none_iff.1 hxs; omega
  rw [h59] at hann
  simp only [ann] at hann
  obtain ⟨-, ⟨h0, hx0, hr⟩ | ⟨h0, ls, hy, hl, hls, hr⟩⟩ := hann
  · exact ⟨v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, hl1, hcnt, .inl ⟨h0, hx0, hr⟩⟩
  · exact ⟨v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, hl1, hcnt, .inr ⟨h0, ls, hy, hl, hls, hr⟩⟩

omit hB2 hB hrun in
/-- **The pointer is the argument's**, in an admitted execution of records issued past failed lines too
(`Prog.Later`): a thread's load of the first parameter returns it, as no step writes a parameter's byte
(`Warp.param_reads`). -/
theorem param_p (hL : ∀ th, Prog.Later (((launch B p n allocs).prog d).env th)
      (((launch B p n allocs).prog d).env th).start (runs th))
    (hadm : X.Admitted) (hp64 : p < 2 ^ 64) {r : E} {t : Th B p n allocs} {v : Val} {q : Nat}
    (hr : X.ev r = .own t (t, 0) 0 (.acc ⟨p0, .read .weak .ret v⟩)) (hq : Loaded 8 v q) : q = p := by
  have hD := KDecoded.is_of decoded hd
  have hsrc : ∀ w l, X.rf w l r → X.IsInit w := fun w l hrf => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1
      (show l ∈ p0 by simpa [Exec.In, Exec.fp, Ev.fp, hr] using (hadm.wf.rf_wf w l r hrf).2.2.2)
    refine Warp.param_reads (by have h := names; rw [hd] at h; exact of_decide_eq_true (Option.some.inj h))
      (by rw [hD.body]; decide) hL hx.upTo hadm ?_ hrf
    rw [hx.space]
    exact Warp.param_space (v := params[0]) (by rw [hD.params]; simp [params]) j
  obtain ⟨y, rfl, hy2⟩ := load_of_inits hx.upTo hadm hr (init_p0 hd) hsrc
  simp only [Loaded] at hq
  have h8 : p0.length = 8 := rfl
  rw [h8, show (256 : Nat) ^ 8 = 2 ^ (8 * 8) by norm_num, Nat.mod_eq_of_lt (show p < 2 ^ (8 * 8) by simpa using hp64)]
    at hy2
  rw [hq, hy2]

/-- **What touches `slot[w]`**, in an execution (`touch_slot`). -/
theorem at_sl {e : E} {l : Loc} {w : Nat} (hl : X.In e l) (hw : l ∈ sl w) :
    X.IsInit e ∨ ∃ (t : Th B p n allocs) (i k : Nat) (x : Ev Loc), X.ev e = .own t (t, i) k x ∧
      (((t.2 : Nat) = 0 ∧ ∃ m, m % 2 = w ∧ i = 27 + 18 * m ∧ k = 0 ∧ x = .acc ⟨(sl w), .write .weak (m % 2 ^ 32)⟩) ∨
      ((t.2 : Nat) ≠ 0 ∧ ∃ m v, m % 2 = w ∧ i = 22 + 18 * m ∧ k = 0 ∧ x = .acc ⟨(sl w), .read .weak .ret v⟩)) := by
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · exact .inl ⟨_, _, h⟩
  · exact .inr ⟨t, i, k, x, h, touch_slot hsh (by simpa [Exec.In, Exec.fp, h] using hl) hw⟩

/-- A one-event record's event. -/
theorem ev_of_rec {t : Th B p n allocs} {i : Nat} {x : Ev Loc} (h : (runs t)[i]? = some ⟨[[x]], []⟩) :
    ∃ e, X.ev e = .own t (t, i) 0 x :=
  hx.own_event (ownAt_of_mem (mem_positions h))

/-- **Each round's load reads the producer's store of that round**, in an admitted execution of complete runs: the store is before the load (`Ring.fill`), every other store of
the slot before the store (program order) or after the load (`Ring.free`), so `read_between`. -/
theorem load_val (hadm : X.Admitted) (hc : ((launch B p n allocs).prog d).Complete runs) {t : Th B p n allocs}
    (ht : (t.2 : Nat) ≠ 0) {m : Nat} (hm : m < n % 2 ^ 32) {ld : E} {v : Val}
    (hld : X.ev ld = .own t (t, 22 + 18 * m) 0 (.acc ⟨(sl (m % 2)), .read .weak .ret v⟩)) : v = .num m := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  -- thread 0's complete records
  obtain ⟨t0, ht0⟩ : ∃ t0 : Th B p n allocs, (t0.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), rfl⟩
  obtain ⟨v0, v1, q0, N, c, i, u0, w0, u, w, xs, ys, -, hl1, hcnt, ⟨-, hxs, hr0⟩ | ⟨h, -⟩⟩ :=
    th_done hd hB2 hB hrun hc t0
  swap; · exact absurd ht0 h
  rw [ht0] at hr0
  obtain ⟨r1, hr1⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 1) (x := .acc ⟨p1, .read .weak .ret v1⟩)
    (by rw [hr0]; rfl)
  have hN := param_n hd hB2 hB hrun hx.upTo hadm hr1 hl1
  rw [hN, Nat.mod_mod] at hxs
  obtain ⟨a, ha⟩ : ∃ a, xs[m]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hb0 : (base 0 v0 v1 c ((launch B p n allocs).env d t0.1 0) i u0 w0 u w).length = 15 := by
    rw [base_length]; rfl
  have get0 : ∀ r < 18, (runs t0)[15 + (18 * m + r)]? = (pR m a)[r]? := fun r hr => by
    rw [hr0, ← hb0]; exact get_rounds pR_length ha hr
  obtain ⟨st, hst⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 27 + 18 * m)
    (x := .acc ⟨(sl (m % 2)), .write .weak (m % 2 ^ 32)⟩)
    (by rw [show 27 + 18 * m = 15 + (18 * m + 12) by omega, get0 12 (by norm_num)]; rfl)
  obtain ⟨a1, ha1⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 30 + 18 * m)
    (x := .acc ⟨(mb "full" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) a.2.2⟩)
    (by rw [show 30 + 18 * m = 15 + (18 * m + 15) by omega, get0 15 (by norm_num)]; rfl)
  obtain ⟨iF, hiF⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 7 + m % 2) (x := .acc ⟨(mb "full" (m % 2)), .fresh c1⟩)
    (by rw [hr0]; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, base, pre, ini])
  obtain ⟨iE, hiE⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 9 + m % 2) (x := .acc ⟨(mb "empty" (m % 2)), .fresh c⟩)
    (by rw [hr0]; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, base, pre, ini])
  -- the reader's wait and arrive of round `m`
  have hlt := hx.upTo.own_lt hld
  obtain ⟨q, vq, hq⟩ := cons_wait_ev hd hB2 hB hrun hx.upTo ht (m := m) hld (by omega)
  obtain ⟨v0', v1', q', N', c', i', u0', w0', u', w', xs', ys', -, hl1', -, ⟨h, -⟩ | ⟨-, ls, hys, -, -, hr⟩⟩ :=
    th_done hd hB2 hB hrun hc t
  · exact absurd h ht
  obtain ⟨y, hy⟩ : ∃ y, ys'[m]? = some y := by
    obtain ⟨r1', hr1'⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 1) (x := .acc ⟨p1, .read .weak .ret v1'⟩)
      (by rw [hr]; simp [base, pre, ldP])
    have hN' := param_n hd hB2 hB hrun hx.upTo hadm hr1' hl1'
    rw [hN', Nat.mod_mod] at hys
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hb1 : (base t.2 v0' v1' c' ((launch B p n allocs).env d t.1 t.2) i' u0' w0' u' w').length = 11 := by
    rw [base_length]; simp [pl, ht]
  obtain ⟨ae, hae⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 26 + 18 * m)
    (x := .acc ⟨(mb "empty" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) y.2.2.2.2⟩)
    (by rw [hr, show 26 + 18 * m = 11 + (18 * m + 15) by omega, ← hb1, get_rounds cR_length hy (by norm_num)]; rfl)
  -- slot `m % 2`'s ring
  obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw2 hiF hiE ⟨t, ht⟩
  have hfill : X.BasePath st ld := by
    refine hR.fill hadm ((hAF a1).2 ⟨t0, ht0, m, _, rfl, ha1⟩) (k := ⟨t, ht⟩) (q := q) ⟨vq, ?_⟩
      (hx.access_order hst ha1 (.inl (by omega))) (hx.access_order hq hld (.inl (by omega)))
    rw [useOf_own X ha1]
    simp only
    rw [show (30 + 18 * m - 18) / 36 = m / 2 by omega, show 2 * (m / 2) + m % 2 = m by omega, ← par1]
    exact hq
  have hcause : X.Cause st ld := hadm.base_cause hfill (proxy_own hst) (proxy_own hld)
  have hne : st ≠ ld := by rintro rfl; rw [hst] at hld; simp at hld
  obtain ⟨-, hv⟩ := read_between hadm (by simp [Exec.Reads, Exec.acc?, hld, Op.reads]) (not_init_own hld)
    (not_nc_acc hld) (by simp [Exec.Writes, Exec.acc?, hst, Op.writes]) (not_init_own hst)
    (by simp [Exec.fp, hst, hld, Ev.fp]) hcause hne (by
      rintro w' hw' ⟨l, hl1, hl2⟩ hwi hne1 -
      rcases at_sl hd hB2 hB hrun hx hl1 (by simpa [Exec.In, Exec.fp, hld, Ev.fp] using hl2) with
        hi | ⟨t', i'', k, x, he, ⟨ht', m', hm', rfl, rfl, rfl⟩ | ⟨ht', m', v', hm', rfl, rfl, rfl⟩⟩
      · exact absurd hi hwi
      · obtain rfl := KLaunch.line_th_eq (ht0.trans ht'.symm)
        rcases Nat.lt_trichotomy m' m with hlt' | rfl | hgt
        · exact .inl (cause_of_po hro he hst (.inl (by omega)))
        · exact absurd ((ev_shape hd hB2 hB hrun).acc_unique hx.upTo he hst) hne1
        · -- a later use of the slot: after the reader's arrive (`Ring.free`)
          have hlt0 := hx.upTo.own_lt he
          obtain ⟨q', vq', hq'⟩ := prod_wait_ev hd hB2 hB hrun hx.upTo ht0 (m := m + 2) he (by omega)
          refine .inr (hadm.base_cause (hR.free hadm ((hAE ae).2 ⟨t, ht, m, _, rfl, hae⟩) (k := ()) (q := q')
            ⟨t0, ht0, vq', ?_⟩ (hx.access_order hld hae (.inl (by omega)))
            (hx.access_order hq' he (.inl (by omega)))) (proxy_own hld) (proxy_own he))
          rw [useOf_own X hae]
          simp only
          rw [show 2 * ((26 + 18 * m - 18) / 36 + 1) + m % 2 = m + 2 by omega,
            show (26 + 18 * m - 18) / 36 + 1 + 0 = (m + 2) / 2 by omega, show (m + 2) % 2 = m % 2 by omega] at *
          exact hq'
      · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw')
  have hv' := hv (.inr ⟨m % 2 ^ 32, 8, by simp [Exec.wv, hst, Exec.acc?], fun l hl => by
      obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx
      simp only [Exec.fp, hld, Ev.fp, sl, List.mem_map] at hl
      obtain ⟨_, _, rfl⟩ := hl
      rw [hsp]; rfl,
    by simpa [Exec.fp, hld, Ev.fp, sl] using Nat.mod_lt m (by decide : 0 < 2 ^ 32)⟩)
  simp only [Exec.rv, Exec.wv, hld, hst, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hv'
  rw [hv', Nat.mod_eq_of_lt (by omega)]

/-- **The output**, in an admitted execution of complete runs: every reader stores the sum of the `n` rounds' values
`0 … n - 1` (`n` the second argument, as a `.u32`), modulo `2^32` (`load_val`, `sum_range`), to the bytes of the pointer
(the first argument, `param_p`) plus `4·%tid.x`. -/
theorem output_of (hadm : X.Admitted) (hp64 : p < 2 ^ 64) (hc : ((launch B p n allocs).prog d).Complete runs)
    {t : Th B p n allocs} (ht : (t.2 : Nat) ≠ 0) : ∃ st ls, X.ev st = .own t (t, 16 + 18 * (n % 2 ^ 32)) 0
      (.acc ⟨ls, .write .weak ((List.range (n % 2 ^ 32)).sum % 2 ^ 32)⟩) ∧
      ((launch B p n allocs).env d t.1 t.2).bytes (.sp .global) 4 4 ((p + 4 * t.2) % 2 ^ 64) = some ls := by
  obtain ⟨v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, hl1, -, ⟨h, -⟩ | ⟨-, ls, hys, hload, hls, hr⟩⟩ :=
    th_done hd hB2 hB hrun hc t
  · exact absurd h ht
  obtain ⟨r0, hr0⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 0) (x := .acc ⟨p0, .read .weak .ret v0⟩)
    (by rw [hr]; simp [base, pre, ldP])
  rw [param_p hd hx (Prog.runs_later hrun) hadm hp64 hr0 hl0] at hls
  obtain ⟨r1, hr1⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 1) (x := .acc ⟨p1, .read .weak .ret v1⟩)
    (by rw [hr]; simp [base, pre, ldP])
  rw [param_n hd hB2 hB hrun hx.upTo hadm hr1 hl1, Nat.mod_mod] at hys
  have hb1 : (base t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w).length = 11 := by
    rw [base_length]; simp [pl, ht]
  have hsum : sum ys = (List.range (n % 2 ^ 32)).sum := by
    rw [← hys]
    refine sum_range fun m y hy => ?_
    have hm : m < ys.length := (List.getElem?_eq_some_iff.1 hy).1
    obtain ⟨ld, hld⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 22 + 18 * m)
      (x := .acc ⟨(sl (m % 2)), .read .weak .ret y.2.2.1⟩)
      (by rw [hr, show 22 + 18 * m =
        (base t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w).length + (18 * m + 11) by omega,
        get_rounds cR_length hy (by norm_num)]; rfl)
    have hv := load_val hd hB2 hB hrun hx hadm hc ht (by omega) hld
    have hL := hload y (List.mem_of_getElem? hy)
    rw [hv] at hL
    simp only [Loaded] at hL
    rw [hL]; exact Nat.mod_eq_of_lt (by omega)
  have hidx : 16 + 18 * (n % 2 ^ 32) =
      (base t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w ++ rounds cR ys).length + 5 := by
    rw [List.length_append, hb1, rounds_length cR_length, hys]; omega
  obtain ⟨st, hst⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 16 + 18 * (n % 2 ^ 32))
    (x := .acc ⟨ls, .write .weak (sum ys % 2 ^ 32)⟩)
    (by rw [hr, hidx, List.getElem?_append_right (by omega)]; simp [stS])
  exact ⟨st, ls, by rw [hst, hsum], hls⟩

/-- **A write of a byte of no shared variable** (an allocation's) is a reader's store of its sum through the pointer
plus `4·%tid.x`: its record's one event. -/
theorem global_store (hadm : X.Admitted) (hp64 : p < 2 ^ 64) (hc : ((launch B p n allocs).prog d).Complete runs)
    {w : E} {l : Loc} (hw : X.Writes w) (hwi : ¬X.IsInit w) (hb : l.ByteAt none) (hl : X.In w l) :
    ∃ (t : Th B p n allocs) (ls : List Loc) (v : Nat),
      (runs t)[16 + 18 * (n % 2 ^ 32)]? = some ⟨[[.acc ⟨ls, .write .weak v⟩]], []⟩ ∧
      X.ev w = .own t (t, 16 + 18 * (n % 2 ^ 32)) 0 (.acc ⟨ls, .write .weak v⟩) ∧
      ((launch B p n allocs).env d t.1 t.2).bytes (.sp .global) 4 4 ((p + 4 * t.2) % 2 ^ 64) = some ls := by
  obtain ⟨name, -, -, hn, -⟩ := id hx
  rcases Prog.event_cases hn (th_units hd hB2 hB hrun) w with ⟨l, -, h⟩ | ⟨t, i, k, j, x, hm, -, h⟩
  · exact absurd ⟨l, _, h⟩ hwi
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hm
  obtain ⟨r, i', hr, st, k', hst, x', j', hx', rfl, rfl, rfl, rfl⟩ := hm
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx'
  have hno : NoGlobal r → False := by
    intro hr'
    cases x' with
    | acc a =>
      obtain ⟨fp, a⟩ := a
      exact hr' st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hx') fp a rfl
        (by simpa [Exec.Writes, Exec.acc?, h] using hw) l hb (by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl)
    | _ => simp [Exec.Writes, Exec.acc?, h] at hw
  obtain ⟨v0, v1, q, N, c, ins, u0, w0, u, w', xs, ys, hl0, hl1, -, ⟨-, -, hrs⟩ | ⟨ht, ls, hys, -, hls, hrs⟩⟩ :=
    th_done hd hB2 hB hrun hc t
  all_goals obtain ⟨hb, hp, hc', he, hex⟩ := no_global (d := d) t v0 v1 c ins u0 w0 u w' xs ys
  · have hmem := List.mem_of_getElem? hr
    rw [hrs] at hmem
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h1 | h1) | rfl | rfl | rfl
    · exact (hno (hb r h1)).elim
    · exact (hno (hp r h1)).elim
    all_goals first | exact (hno he).elim | exact (hno hex).elim
  obtain ⟨r1, hr1⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 1) (x := .acc ⟨p1, .read .weak .ret v1⟩)
    (by rw [hrs]; simp [base, pre, ldP])
  have hN := param_n hd hB2 hB hrun hx.upTo hadm hr1 hl1
  have hlen : (base t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) ins u0 w0 u w' ++ rounds cR ys).length =
      11 + 18 * ys.length := by
    rw [List.length_append, base_length, rounds_length cR_length]; simp [pl, ht]
  rw [hrs] at hr
  rcases Nat.lt_or_ge i' (11 + 18 * ys.length) with hlt | hge
  · rw [List.getElem?_append_left (by omega)] at hr
    have hmem := List.mem_of_getElem? hr
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h1
    · exact (hno (hb r h1)).elim
    · exact (hno (hc' r h1)).elim
  obtain ⟨q', rfl⟩ : ∃ q', i' = 11 + 18 * ys.length + q' := ⟨i' - (11 + 18 * ys.length), by omega⟩
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left] at hr
  have hq7 : q' < 7 := by simpa using (List.getElem?_eq_some_iff.1 hr).1
  interval_cases q' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr <;>
    subst hr
  all_goals try exact (hno he).elim
  all_goals try exact (hno hex).elim
  -- the store
  have hk : k' = 0 := by have := (List.getElem?_eq_some_iff.1 hst).1; simp [stS] at this; omega
  subst hk
  simp only [stS, List.getElem?_cons_zero, Option.some.injEq] at hst
  subst hst
  have hj : j' = 0 := by have := (List.getElem?_eq_some_iff.1 hx').1; simp at this; omega
  subst hj
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hx'
  subst hx'
  obtain ⟨r0, hr0⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 0) (x := .acc ⟨p0, .read .weak .ret v0⟩)
    (by rw [hrs]; simp [base, pre, ldP])
  rw [param_p hd hx (Prog.runs_later hrun) hadm hp64 hr0 hl0] at hls
  have hi : 11 + 18 * ys.length + 5 = 16 + 18 * (n % 2 ^ 32) := by rw [hys, hN]; omega
  rw [hi] at h
  refine ⟨t, ls, _, ?_, h, hls⟩
  rw [hrs, ← hi, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]; rfl

/-! ## No race, in runs stopped anywhere -/

/-- **Thread 0's `init`s, where an access passed its barrier**: its thread's wait for the round saw thread 0 arrive
(`BarWord.arrived`), after its `init`s. -/
theorem inits_ev (hadm : X.Admitted) {e : E} {t : Th B p n allocs} {i k : Nat} {x : Ev Loc}
    (he : X.ev e = .own t (t, i) k x) (hi : pl t.2 < i) {w : Nat} (hw : w < 2) :
    ∃ (t0 : Th B p n allocs) (iF iE : E) (cE : MbCount),
      X.ev iF = .own t0 (t0, 7 + w) 0 (.acc ⟨(mb "full" w), .fresh c1⟩) ∧
      X.ev iE = .own t0 (t0, 9 + w) 0 (.acc ⟨(mb "empty" w), .fresh cE⟩) := by
  have hlt := hx.upTo.own_lt he
  obtain ⟨s, hA⟩ := th_A hd hB2 hB hrun t
  obtain ⟨ins, u0, w0, u, w', hr⟩ := bar_rec hA (by omega)
  obtain ⟨hR, -⟩ := env_R (d := d) t
  obtain ⟨bw, hbw⟩ := hx.own_event (t := t) (i := pl t.2) (k := 3) (j := 0)
    (x := .acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past u.phase)) w'⟩) (by simp [ownAt, hr, bar, hR])
  obtain ⟨t0, ht0⟩ : ∃ t0 : Th B p n allocs, (t0.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), rfl⟩
  obtain ⟨a0, ha0, -⟩ := (bar_word hd hB2 hB hrun hx.upTo).arrived hadm ⟨_, _, _, hbw⟩ t0
    (cta_zero hd hB2 hB hrun hx.upTo t0)
  have hl0 : pl t0.2 < (runs t0).length := by
    obtain ⟨u', ha0e⟩ := arr_R hd hB2 hB hrun hx.upTo ha0
    exact hx.upTo.own_lt ha0e
  obtain ⟨s0, hA0⟩ := th_A hd hB2 hB hrun t0
  rw [ht0] at hA0 hl0
  obtain ⟨h9, cE, -, h11⟩ := init_rec hA0 hw (by simp [pl] at hl0; omega)
  obtain ⟨iF, hiF⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 7 + w) (x := .acc ⟨(mb "full" w), .fresh c1⟩)
    (by rw [h9]; rfl)
  obtain ⟨iE, hiE⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 9 + w) (x := .acc ⟨(mb "empty" w), .fresh cE⟩)
    (by rw [h11]; rfl)
  exact ⟨t0, iF, iE, cE, hiF, hiE⟩

/-- **A slot's store is caused before a reader's load of its round or a later one**, in an admitted execution of runs
stopped anywhere: thread 0's store of round `m'` is before its arrive of round `m'`, which the reader's wait of round
`m'` follows (`Ring.arrived_full`, `Ring.fill`). -/
theorem fill_cause (hadm : X.Admitted) {st ld : E} {t0 t : Th B p n allocs} {w m' m : Nat} {v : Val}
    (ht0 : (t0.2 : Nat) = 0) (hm' : m' % 2 = w)
    (hst : X.ev st = .own t0 (t0, 27 + 18 * m') 0 (.acc ⟨(sl w), .write .weak (m' % 2 ^ 32)⟩))
    (ht : (t.2 : Nat) ≠ 0) (hm : m % 2 = w) (hld : X.ev ld = .own t (t, 22 + 18 * m) 0 (.acc ⟨(sl w), .read .weak .ret v⟩))
    (hle : m' ≤ m) : X.Cause st ld := by
  classical
  subst hm
  have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨t0', iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm hld (by unfold pl; split <;> omega) hw2
  obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw2 hiF hiE ⟨t, ht⟩
  have hlt := hx.upTo.own_lt hld
  obtain ⟨q, vq, hq⟩ := cons_wait_ev hd hB2 hB hrun hx.upTo ht (m := m') hld (by omega)
  have hqF : waitF X (m % 2) ⟨t, ht⟩ (m' / 2) q := ⟨vq, by
    rw [show 2 * (m' / 2) + m % 2 = m' by omega, ← par1, ← hm']; exact hq⟩
  obtain ⟨a1, ha1, -, hua⟩ := Exec.Ring.arrived_full hadm hR hqF () (le_refl _)
  obtain ⟨t0'', ht0'', m'', va, hm'', ha1e⟩ := (hAF a1).1 ha1
  have hu1 := hua
  rw [useOf_own X ha1e] at hu1
  simp only at hu1
  obtain rfl := KLaunch.line_th_eq (ht0''.trans ht0.symm)
  obtain rfl : m'' = m' := by omega
  exact hadm.base_cause (hR.fill hadm ha1 (k := ⟨t, ht⟩) (q := q) (by rw [hua]; exact hqF)
    (hx.access_order hst ha1e (.inl (by omega))) (hx.access_order hq hld (.inl (by omega)))) (proxy_own hst) (proxy_own hld)

/-- **A slot's store and load are ordered**, in an admitted execution of runs stopped anywhere: thread 0's store of
round `m'` is caused before a reader's load of a round `m ≥ m'` of the slot (`fill_cause`), and after its load of a round
`m < m'` (`Ring.free`, through the reader's arrive of round `m`, which thread 0's wait of round `m + 2` follows:
`Ring.arrived_empty`). -/
theorem slot_order (hadm : X.Admitted) {st ld : E} {t0 t : Th B p n allocs} {w m' m : Nat} {v : Val}
    (ht0 : (t0.2 : Nat) = 0) (hm' : m' % 2 = w)
    (hst : X.ev st = .own t0 (t0, 27 + 18 * m') 0 (.acc ⟨(sl w), .write .weak (m' % 2 ^ 32)⟩))
    (ht : (t.2 : Nat) ≠ 0) (hm : m % 2 = w) (hld : X.ev ld = .own t (t, 22 + 18 * m) 0 (.acc ⟨(sl w), .read .weak .ret v⟩)) :
    X.Cause st ld ∨ X.Cause ld st := by
  classical
  subst hm
  have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨t0', iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm hld (by unfold pl; split <;> omega) hw2
  obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw2 hiF hiE ⟨t, ht⟩
  have hlt := hx.upTo.own_lt hld
  have hlt0 := hx.upTo.own_lt hst
  rcases Nat.lt_or_ge m m' with hgt | hle
  · -- a later round's store: after the reader's arrive of round `m`
    right
    obtain ⟨q', vq', hq'⟩ := prod_wait_ev hd hB2 hB hrun hx.upTo ht0 (m := m + 2) hst (by omega)
    rw [show (m + 2) % 2 = m % 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega] at hq'
    have hqE : waitE X (m % 2) () (m / 2 + 1) q' := ⟨t0, ht0, vq', by
      rw [show 2 * (m / 2 + 1) + m % 2 = m + 2 by omega]; exact hq'⟩
    obtain ⟨a2, ha2, hwho, hua⟩ := Exec.Ring.arrived_empty hadm hR hqE ⟨t, ht⟩ (le_refl (m / 2))
    obtain ⟨t'', ht'', m'', va, hm'', ha2e⟩ := (hAE a2).1 ha2
    rw [reader_own X ha2e ht''] at hwho
    obtain rfl : t'' = t := congrArg Subtype.val hwho
    have hu2 := hua
    rw [useOf_own X ha2e] at hu2
    simp only at hu2
    obtain rfl : m'' = m := by omega
    exact hadm.base_cause (hR.free hadm ha2 (k := ()) (q := q') (by rw [hua]; exact hqE)
      (hx.access_order hld ha2e (.inl (by omega))) (hx.access_order hq' hst (.inl (by omega)))) (proxy_own hld) (proxy_own hst)
  · -- an earlier or the same round's store: before thread 0's arrive of its round
    exact .inl (fill_cause hd hB2 hB hrun hx hadm ht0 hm' hst ht rfl hld hle)

/-- **A reader's store's bytes**, in an admitted execution: a write of a byte of no shared variable is a reader's
store, to the bytes of the pointer plus `4·%tid.x` (`store_rec`, `param_p`). -/
theorem store_ls (hadm : X.Admitted) (hp64 : p < 2 ^ 64) {e : E} {t : Th B p n allocs} {i k : Nat} {ls : List Loc}
    {nn : Nat} (he : X.ev e = .own t (t, i) k (.acc ⟨ls, .write .weak nn⟩)) {l : Loc} (hl : l ∈ ls)
    (hpl : l.ByteAt none) :
    ((launch B p n allocs).env d t.1 t.2).bytes (.sp .global) 4 4 ((p + 4 * t.2) % 2 ^ 64) = some ls := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨n', j, h', -, ho⟩ := Prog.own_name hn he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h'
  obtain ⟨s, hA⟩ := th_A hd hB2 hB hrun t
  obtain ⟨v0, q, hq, hr2, hb⟩ := store_rec hA (ownAt_mem ho) hl hpl
  obtain ⟨r, hr⟩ := ev_of_rec hd hB2 hB hrun hx (t := t) (i := 0) (x := .acc ⟨p0, .read .weak .ret v0⟩)
    (by rw [hr2]; rfl)
  rwa [param_p hd hx (Prog.runs_later hrun) hadm hp64 hr hq] at hb

/-- **No race**, in every admitted execution of runs stopped anywhere, of a launch the contract admits whose pointer
names `B` aligned words inside an allocation: a thread's accesses are ordered by program order; an access before a
thread's barrier is caused before every access after one (`bar_cause`); the barrier's accesses are objects'
operations on one word; the mbarriers' accesses after the barrier are strong at the CTA; a slot's store and load are
ordered by the ring (`slot_order`); readers store to different words (`store_ls`); a parameter's bytes are only read
and an `init`'s are no parameter's. -/
theorem no_race (hadm : X.Admitted) (hℓ : (launch B p n allocs).Admits d) {a off : Nat} {A' : Alloc}
    (hA : allocs[a]? = some A') (hp : p = A'.base + off) (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) :
    ¬X.Race := by
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hD := KDecoded.is_of decoded hd
  have hbelow : p + 4 * B ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, hbelow, -⟩ := hℓ
    have := hbelow A' (List.mem_of_getElem? hA); omega
  -- a reader's store's bytes: its word of the allocation
  have hword : ∀ {e : E} {t : Th B p n allocs} {i k : Nat} {ls : List Loc} {nn : Nat},
      X.ev e = .own t (t, i) k (.acc ⟨ls, .write .weak nn⟩) → ∀ l ∈ ls, l.ByteAt none →
      ∃ j < 4, l = .heap a (off + 4 * t.2 + j) := by
    intro e t i k ls nn he l hl hpl
    have hb := store_ls hd hB2 hB hrun hx hadm (by omega) he hl hpl
    have htB : (t.2 : Nat) < B := by have := t.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
    rw [Nat.mod_eq_of_lt (by omega), KLaunch.elem_bytes hD hℓ hA (show p + 4 * t.2 = A'.base + (off + 4 * t.2) by omega)
      (by omega) (by omega) (by decide) t.1 t.2] at hb
    obtain rfl := Option.some.inj hb
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    exact ⟨j, hj, rfl⟩
  -- both accesses are threads'
  have hacc : ∀ e, X.IsMemOp e → ¬X.IsInit e → ∃ (t : Th B p n allocs) (i k j : Nat) (fp : List Loc) (a : Op Empty .thread),
      X.ev e = .own t (t, i) k (.acc ⟨fp, a⟩) ∧ Shape ((launch B p n allocs).env d t.1 t.2) B t.2 i k j (.acc ⟨fp, a⟩) := by
    intro e hm hi
    rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
    · exact absurd ⟨_, _, h⟩ hi
    · cases x with
      | acc a => obtain ⟨fp, a⟩ := a; exact ⟨t, i, k, j, fp, a, h, hsh⟩
      | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
  rintro ⟨l, e1, e2, hwr, hm2, hi1, hi2, hl1, hl2, hu, hat, hc1, hc2, -⟩
  have hne := Exec.ne_of_conflict hi1 hu hat
  obtain ⟨t1, i1, k1, j1, fp1, a1, h1, hs1⟩ := hacc e1 (.inr hwr) hi1
  obtain ⟨t2, i2, k2, j2, fp2, a2, h2, hs2⟩ := hacc e2 hm2 hi2
  have hl1' : l ∈ fp1 := by simpa [Exec.In, Exec.fp, h1, Ev.fp] using hl1
  have hl2' : l ∈ fp2 := by simpa [Exec.In, Exec.fp, h2, Ev.fp] using hl2
  -- one thread's: program order
  by_cases htt : t1 = t2
  · subst htt
    rcases Nat.lt_trichotomy i1 i2 with h | rfl | h
    · exact hc1 (cause_of_po hro h1 h2 (.inl h))
    · rcases Nat.lt_trichotomy k1 k2 with hk | rfl | hk
      · exact hc1 (cause_of_po hro h1 h2 (.inr ⟨rfl, hk⟩))
      · exact hne ((ev_shape hd hB2 hB hrun).acc_unique hx.upTo h1 h2)
      · exact hc2 (cause_of_po hro h2 h1 (.inr ⟨rfl, hk⟩))
    · exact hc2 (cause_of_po hro h2 h1 (.inl h))
  rcases Nat.lt_trichotomy i1 (pl t1.2) with hp1 | hp1 | hp1 <;>
  rcases Nat.lt_trichotomy i2 (pl t2.2) with hp2 | hp2 | hp2
  · -- both before their barriers: a write there is thread 0's `init`, the other a reader's parameter load
    rcases stage_pre hs1 hp1 with ⟨hf1, hw1⟩ | ⟨ht1, nm1, w1, c1', hnm1, rfl, rfl⟩ <;>
    rcases stage_pre hs2 hp2 with ⟨hf2, hw2⟩ | ⟨ht2, nm2, w2, c2', hnm2, rfl, rfl⟩
    · simp [Exec.Writes, Exec.acc?, h1, hw1] at hwr
    · rcases hf1 with rfl | rfl <;> simp only [p0, p1, List.mem_map, List.mem_range] at hl1' <;>
        obtain ⟨j, -, rfl⟩ := hl1' <;> simp [mb] at hl2'
    · rcases hf2 with rfl | rfl <;> simp only [p0, p1, List.mem_map, List.mem_range] at hl2' <;>
        obtain ⟨j, -, rfl⟩ := hl2' <;> simp [mb] at hl1'
    · exact htt (KLaunch.line_th_eq (ht1.trans ht2.symm))
  · obtain ⟨hf2, -⟩ := stage_bar hs2 hp2
    rcases hf2 with rfl | rfl <;> rw [List.mem_singleton] at hl2' <;> subst hl2' <;>
    rcases stage_pre hs1 hp1 with ⟨hf1 | hf1, -⟩ | ⟨-, nm1, w1, c1', -, rfl, -⟩ <;> (try subst hf1) <;>
      simp [p0, p1, mb, env_wl] at hl1'
  · exact hc1 (bar_cause hd hB2 hB hrun hx.upTo hadm h1 hp1 h2 hp2)
  · obtain ⟨hf1, -⟩ := stage_bar hs1 hp1
    rcases hf1 with rfl | rfl <;> rw [List.mem_singleton] at hl1' <;> subst hl1' <;>
    rcases stage_pre hs2 hp2 with ⟨hf2 | hf2, -⟩ | ⟨-, nm2, w2, c2', -, rfl, -⟩ <;> (try subst hf2) <;>
      simp [p0, p1, mb, env_wl] at hl2'
  · -- both at their barriers: objects' operations on one word
    obtain ⟨hf1, ho1⟩ := stage_bar hs1 hp1
    obtain ⟨hf2, ho2⟩ := stage_bar hs2 hp2
    have e1 : fp1 = [l] := by rcases hf1 with rfl | rfl <;> rw [List.mem_singleton] at hl1' <;> rw [hl1']
    have e2 : fp2 = [l] := by rcases hf2 with rfl | rfl <;> rw [List.mem_singleton] at hl2' <;> rw [hl2']
    subst e1 e2
    exact hat (AtomicWith.of_obj h1 h2 ho1 ho2)
  · obtain ⟨hf1, -⟩ := stage_bar hs1 hp1
    rcases hf1 with rfl | rfl <;> rw [List.mem_singleton] at hl1' <;> subst hl1' <;>
    rcases stage_post hs2 hp2 with ⟨nm2, w2, -, rfl, -⟩ | ⟨w2, rfl⟩ | ⟨-, -, hpl2⟩
    all_goals first
      | (simp [mb, sl, env_wl] at hl2'; done)
      | (have hh := hpl2 _ hl2'; simp [env_wl, R] at hh)
  · exact hc2 (bar_cause hd hB2 hB hrun hx.upTo hadm h2 hp2 h1 hp1)
  · obtain ⟨hf2, -⟩ := stage_bar hs2 hp2
    rcases hf2 with rfl | rfl <;> rw [List.mem_singleton] at hl2' <;> subst hl2' <;>
    rcases stage_post hs1 hp1 with ⟨nm1, w1, -, rfl, -⟩ | ⟨w1, rfl⟩ | ⟨-, -, hpl1⟩
    all_goals first
      | (simp [mb, sl, env_wl] at hl1'; done)
      | (have hh := hpl1 _ hl1'; simp [env_wl, R] at hh)
  · -- both after their barriers
    rcases stage_post hs1 hp1 with ⟨nm1, w1, hnm1, rfl, hsc1⟩ | ⟨w1, rfl⟩ | ⟨ht1, hw1, hpl1⟩ <;>
    rcases stage_post hs2 hp2 with ⟨nm2, w2, hnm2, rfl, hsc2⟩ | ⟨w2, rfl⟩ | ⟨ht2, hw2, hpl2⟩
    · -- an mbarrier's: strong at the CTA
      have he : mb nm1 w1 = mb nm2 w2 := by
        simp only [mb, List.mem_map, List.mem_range] at hl1' hl2'
        obtain ⟨j, hj, rfl⟩ := hl1'
        obtain ⟨j', hj', he⟩ := hl2'
        simp only [Loc.byte.injEq] at he
        obtain ⟨rfl, -, he⟩ := he
        obtain rfl : w1 = w2 := by omega
        rfl
      rw [he] at h1
      exact hat (strong_cta hd hB2 hB hrun hx.upTo h1 h2 hsc1 hsc2).atomic
    · simp only [mb, sl, List.mem_map, List.mem_range] at hl1' hl2'
      obtain ⟨j, -, rfl⟩ := hl1'
      obtain ⟨j', -, he⟩ := hl2'
      simp only [Loc.byte.injEq] at he
      rcases hnm1 with rfl | rfl <;> simp at he
    · have h := hpl2 _ hl2'
      simp only [mb, List.mem_map] at hl1'
      obtain ⟨_, _, rfl⟩ := hl1'
      simp at h
    · simp only [mb, sl, List.mem_map, List.mem_range] at hl1' hl2'
      obtain ⟨j, -, rfl⟩ := hl2'
      obtain ⟨j', -, he⟩ := hl1'
      simp only [Loc.byte.injEq] at he
      rcases hnm2 with rfl | rfl <;> simp at he
    · -- a slot's: the ring orders its store and load
      have hw : w1 = w2 := by
        simp only [sl, List.mem_map, List.mem_range] at hl1' hl2'
        obtain ⟨j, hj, rfl⟩ := hl1'
        obtain ⟨j', hj', he⟩ := hl2'
        simp only [Loc.byte.injEq] at he
        omega
      subst hw
      rcases touch_slot hs1 (by simpa [Ev.fp] using hl1') (by simpa [Ev.fp] using hl1') with
        ⟨ht1, m1, hm1, rfl, rfl, he1⟩ | ⟨ht1, m1, v1, hm1, rfl, rfl, he1⟩ <;>
      rcases touch_slot hs2 (by simpa [Ev.fp] using hl2') (by simpa [Ev.fp] using hl2') with
        ⟨ht2, m2, hm2, rfl, rfl, he2⟩ | ⟨ht2, m2, v2, hm2, rfl, rfl, he2⟩ <;>
      simp only [Ev.acc.injEq, Access.mk.injEq] at he1 he2 <;> obtain ⟨-, rfl⟩ := he1 <;> obtain ⟨-, rfl⟩ := he2
      · exact htt (KLaunch.line_th_eq (ht1.trans ht2.symm))
      · rcases slot_order hd hB2 hB hrun hx hadm ht1 hm1 h1 ht2 hm2 h2 with h | h
        · exact hc1 h
        · exact hc2 h
      · rcases slot_order hd hB2 hB hrun hx hadm ht2 hm2 h2 ht1 hm1 h1 with h | h
        · exact hc2 h
        · exact hc1 h
      · simp [Exec.Writes, Exec.acc?, h1, Op.writes] at hwr
    · have h := hpl2 _ hl2'
      simp only [sl, List.mem_map] at hl1'
      obtain ⟨_, _, rfl⟩ := hl1'
      simp at h
    · have h := hpl1 _ hl1'
      simp only [mb, List.mem_map] at hl2'
      obtain ⟨_, _, rfl⟩ := hl2'
      simp at h
    · have h := hpl1 _ hl1'
      simp only [sl, List.mem_map] at hl2'
      obtain ⟨_, _, rfl⟩ := hl2'
      simp at h
    · -- two readers' stores: different words
      obtain ⟨nn1, rfl⟩ := hw1
      obtain ⟨nn2, rfl⟩ := hw2
      obtain ⟨j, hj, rfl⟩ := hword h1 l hl1' (hpl1 _ hl1')
      obtain ⟨j', hj', he⟩ := hword h2 _ hl2' (hpl2 _ hl2')
      simp only [Loc.heap.injEq] at he
      exact htt (KLaunch.line_th_eq (by omega))

/-- **No `ld.global.nc`**: the kernel has none (`Shape`). -/
theorem no_nc {e : E} {t : Th B p n allocs} {r : Th B p n allocs × Nat} {k : Nat} {fp : List Loc} {v : Val}
    (h : X.ev e = .own t r k (.acc ⟨fp, .nc v⟩)) : False := by
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l, h'⟩ | ⟨t', i, k', j, x, h', hsh⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'
    obtain ⟨-, -, -, rfl⟩ := Event.own.inj h'
    simp [Shape] at hsh

/-- **No access outside its CTA's lifetime**: there is one CTA, and every access is to CTA 0's locations
(`home_acc`). -/
theorem no_lifetime (hc : ∀ y l, ¬X.CancelIn y l) : ¬X.OutsideLifetime := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, -, hhome, -⟩ := hx'
  rintro ⟨y, l, hr, -⟩
  have remote := hr.resolve_right (hc y l)
  have hi := remote.not_init
  obtain ⟨hm, hl, -, hor⟩ := remote
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) y with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · exact hi ⟨_, _, h⟩
  cases x with
  | acc a =>
    obtain ⟨fp, a⟩ := a
    by_cases hnc : ∃ v, a = .nc v
    · obtain ⟨v, rfl⟩ := hnc; exact no_nc hd hB2 hB hrun hx h
    have hl' : l ∈ fp := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl
    exact hor (by simp [Exec.originCta, h, (hx.own_cta h).trans (KLaunch.one_cta _), hhome, KLaunch.prog,
      home_acc hsh hl'])
  | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.acc?, Exec.Writes, h] at hm

/-- **No update outside its phase window**: the mbarrier updates are the slots' arrivals (`ArrF`, `ArrE`), each after
the `init`s of its slot (`inits_ev`), so each slot's `Ring` sees them (`Ring.no_window`'s `Ring.seen`). -/
theorem no_window (hadm : X.Admitted) : ¬X.UnwaitedPhase := by
  classical
  rintro ⟨e, hu, hph, hno⟩
  let dflt : Rd B p n allocs :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨1, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), by simp⟩
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hu
  rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, w, -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u', rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩⟩ |
    ⟨-, -, -, -, ls, nn, rfl, -⟩ | rfl
  all_goals simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hu
  · -- thread 0's arrive on `full[m % 2]`
    have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    obtain ⟨t0, iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm h (by unfold pl; split <;> omega) hw2
    obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw2 hiF hiE dflt
    exact hno (hR.seen hadm e (.inl ((hAF e).2 ⟨t, h0, m, v, rfl, h⟩)) hph)
  · -- a reader's arrive on `empty[m % 2]`
    have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    obtain ⟨t0, iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm h (by unfold pl; split <;> omega) hw2
    obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw2 hiF hiE ⟨t, h0⟩
    exact hno (hR.seen hadm e (.inr ((hAE e).2 ⟨t, h0, m, v, rfl, h⟩)) hph)

/-- **No read of leftover contents**: a parameter's load reads its initial value (`plain_src`), the argument's byte;
a reader's load of `slot[m % 2]` reads a store of the slot, never its leftover initial bytes, since thread 0's store
of round `m` is caused before it (`fill_cause`, through the arrive the reader's wait follows, `Ring.arrived_full`;
`Admitted.no_read_init`); every other read is an object's operation. -/
theorem no_leftover (hadm : X.Admitted) (i : E) : ¬X.ReadsLeftover i := by
  classical
  rintro ⟨hobj, w, l, hrf, hwv⟩
  obtain ⟨hw, hr, hwl, hil⟩ := hadm.wf.rf_wf w l i hrf
  have hi := hr.not_init
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) i with ⟨l', h⟩ | ⟨t, i', k, j, x, h, hsh⟩
  · exact hi ⟨_, _, h⟩
  rcases hsh with ⟨rfl, rfl, -, v, rfl⟩ | ⟨rfl, rfl, -, v, rfl⟩ | ⟨-, -, -, w', -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u', rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨-, -, -, -, ls, nn, rfl, -⟩ | rfl
  all_goals first
    | (simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr; done)
    | (simp [Exec.obj, h, Op.obj, Upd.obj, Cond.obj, Exec.acc?] at hobj; done)
    | skip
  · -- the pointer's load: the argument's bytes
    have hl' : l ∈ p0 := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hil
    obtain ⟨l0, v0, hw0⟩ := plain_src hd hB2 hB hrun hx.upTo hadm (by unfold pl; split <;> omega) h
      (fun l hl => by simp [p0] at hl; obtain ⟨j, -, rfl⟩ := hl; exact rfl) w l hrf
    have hll : l = l0 := by simpa [Exec.In, Exec.fp, hw0] using hwl
    subst hll
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl'
    simp [Exec.wv, hw0, hx.initial_value hw0, KLaunch.prog, init_p0 hd j l hj, Exec.acc?] at hwv
  · -- the number of rounds' load: the argument's bytes
    have hl' : l ∈ p1 := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hil
    obtain ⟨l0, v0, hw0⟩ := plain_src hd hB2 hB hrun hx.upTo hadm (by unfold pl; split <;> omega) h
      (fun l hl => by simp [p1] at hl; obtain ⟨j, -, rfl⟩ := hl; exact rfl) w l hrf
    have hll : l = l0 := by simpa [Exec.In, Exec.fp, hw0] using hwl
    subst hll
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl'
    simp [Exec.wv, hw0, hx.initial_value hw0, KLaunch.prog, init_p1 hd j l hj, Exec.acc?] at hwv
  · -- a reader's load of `slot[m % 2]`
    have hl' : l ∈ sl (m % 2) := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hil
    by_cases hwi : X.IsInit w
    · have hlt := hx.upTo.own_lt h
      have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      obtain ⟨t0', iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm h (by unfold pl; split <;> omega) hw2
      obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw2 hiF hiE ⟨t, h0⟩
      obtain ⟨q, vq, hq⟩ := cons_wait_ev hd hB2 hB hrun hx.upTo h0 (m := m) h (by omega)
      have hqF : waitF X (m % 2) ⟨t, h0⟩ (m / 2) q := ⟨vq, by
        rw [show 2 * (m / 2) + m % 2 = m by omega, ← par1]; exact hq⟩
      obtain ⟨a1, ha1, -, hua⟩ := Exec.Ring.arrived_full hadm hR hqF () (le_refl _)
      obtain ⟨t0, ht0, m'', va, hm'', ha1e⟩ := (hAF a1).1 ha1
      have hu1 := hua
      rw [useOf_own X ha1e] at hu1
      simp only at hu1
      obtain rfl : m = m'' := by omega
      have hl0 := hx.upTo.own_lt ha1e
      obtain ⟨s0, hA0⟩ := th_A hd hB2 hB hrun t0
      rw [ht0] at hA0
      obtain ⟨st, hst⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 27 + 18 * m)
        (x := .acc ⟨(sl (m % 2)), .write .weak (m % 2 ^ 32)⟩) (prod_store_rec hA0 (by omega))
      refine hadm.no_read_init hrf (not_nc_acc h) hwi (x := st)
        (by simp [Exec.Writes, Exec.acc?, hst, Op.writes]) (by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hl')
        (not_init_own hst) (fun e => ?_) (fill_cause hd hB2 hB hrun hx hadm ht0 rfl hst h0 rfl h (le_refl m))
      subst e; rw [hst] at h; simp at h
    · rcases at_sl hd hB2 hB hrun hx hwl hl' with hi' | ⟨t', i'', k', x', h', ⟨-, m', -, -, -, rfl⟩ |
        ⟨-, m', v', -, -, -, rfl⟩⟩
      · exact hwi hi'
      · simp [Exec.wv, h', Exec.acc?] at hwv
      · simp [Exec.Writes, Exec.acc?, h', Op.writes] at hw

/-- **A warp's barrier word's reads return an arrival count** (`Exec.Counted.rv_arrived`). -/
theorem word_rv (hadm : X.Admitted) {l : Loc}
    (hl : ∃ th : Th B p n allocs, l = wl ((launch B p n allocs).env d th.1 th.2)) {b : E} (hb : X.Reads b)
    (hbi : ¬X.IsInit b) (hbl : X.In b l) : ∃ k, X.rv b = .arrived k := by
  classical
  obtain ⟨th, rfl⟩ := hl
  obtain ⟨A, hA, -⟩ := arrivals (fun t a => ∃ r k s u, X.ev a = .own t r k (.acc ⟨[wl ((launch B p n allocs).env d th.1 th.2)], .rmw s .rendezvousArrive none u⟩))
    fun _ _ _ ⟨_, _, _, _, h⟩ ⟨_, _, _, _, h'⟩ => by
    obtain ⟨rfl, rfl⟩ := arrival_at hd hB2 hB hrun hx.upTo h
    obtain ⟨rfl, rfl⟩ := arrival_at hd hB2 hB hrun hx.upTo h'
    exact (ev_shape hd hB2 hB hrun).acc_unique hx.upTo h h'
  exact (word_counted hd hB2 hB hrun hx.upTo th).rv_arrived hadm hA hb hbl

/-- The barrier's word's reads return a state its arrivals are defined on (`Exec.BarWord.rv_bar`). -/
theorem bar_word_rv (hadm : X.Admitted) {b : E} (hb : X.Reads b) (hbi : ¬X.IsInit b) (hbl : X.In b R) :
    ∃ s, X.rv b = .bar s ∧ (s.arrived = 0 ∨ s.form = (0, none)) :=
  (bar_word hd hB2 hB hrun hx.upTo).rv_bar hadm hb hbl

/-- **An mbarrier's reads return its state** (`mb_read`), past the barrier: the slot's word is an `MbWord` of its
`Ring` (`ring`, after thread 0's `init`s, `inits_ev`). -/
theorem mb_rv (hadm : X.Admitted) {q : E} {t : Th B p n allocs} {i k : Nat} {nm : String} {w : Nat} {a : Op Empty .thread}
    (hq : X.ev q = .own t (t, i) k (.acc ⟨(mb nm w), a⟩)) (hnc : ∀ v, a ≠ .nc v) (hnm : nm = "full" ∨ nm = "empty")
    (hi : pl t.2 < i) (hw : w < 2) (hr : X.Reads q) : ∃ c N, 0 < c ∧ X.rv q = .mbar (MbState.after c N) := by
  classical
  obtain ⟨t0, iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm hq hi hw
  let dflt : Rd B p n allocs :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨1, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), by simp⟩
  obtain ⟨AF, AE, -, -, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hw hiF hiE dflt
  rcases hnm with rfl | rfl
  · obtain ⟨N, hN, -⟩ := mb_read hadm hR.full hr (samefp hq hiF) (not_init_own hq) (not_nc_acc hq hnc)
    exact ⟨_, N, c1.2.1, hN⟩
  · obtain ⟨N, hN, -⟩ := mb_read hadm hR.empty hr (samefp hq hiE) (not_init_own hq) (not_nc_acc hq hnc)
    exact ⟨_, N, cE.2.1, hN⟩

/-- **No Tensor Memory held**: the launch's allocator state is the initial one, all free; no other write writes an
allocator state (a barrier's arrival writes a count, `word_rv`; an `init` and an arrive an mbarrier's state,
`mb_rv`). -/
theorem no_leak (hadm : X.Admitted) : ¬X.Leak := by
  rintro ⟨w, hwv, -⟩
  have hw := Exec.writes_of_owed hwv
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) w with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · simp only [Exec.wv, h, Exec.acc?, Op.mapR] at hwv
    exact Bool.false_ne_true ((KLaunch.init_owed _ _ _).symm.trans hwv)
  have hpl : 7 ≤ pl t.2 ∧ pl t.2 ≤ 11 := by unfold pl; split <;> omega
  rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, w', -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨rfl, -, v, rfl⟩⟩ |
    ⟨-, -, -, -, ls, nn, rfl, -⟩ | rfl
  all_goals try (simp [Exec.wv, h, Exec.acc?, Val.owed] at hwv; done)
  all_goals try (simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw; done)
  · -- a warp's arrival reads a count
    obtain ⟨c, hc⟩ := word_rv hd hB2 hB hrun hx hadm ⟨t, rfl⟩ (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
      (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp])
    simp [Exec.rv, h, Op.rv?, Exec.acc?] at hc; subst hc; simp [Exec.wv, h, Upd.eval, Exec.acc?, Val.owed] at hwv
  · -- the barrier's arrival reads a barrier state
    obtain ⟨st, hk, -⟩ := bar_word_rv hd hB2 hB hrun hx hadm (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
      (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp, (env_R (d := d) t).1])
    simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk
    simp only [Exec.wv, h, Upd.eval, Exec.acc?, Op.mapR] at hwv
    exact Bool.false_ne_true ((Val.owed_getD_bar _ _).symm.trans hwv)
  · -- thread 0's arrive reads `full`'s state
    obtain ⟨c, N, hc, hrv⟩ := mb_rv hd hB2 hB hrun hx hadm h (by simp) (.inl rfl) (by omega) (Nat.mod_lt _ (by norm_num))
      (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
    simp [Exec.rv, h, Op.rv?, Exec.acc?] at hrv; subst hrv
    simp [Exec.wv, h, Upd.eval, c1, MbState.after_succ hc, Exec.acc?, Val.owed] at hwv
  · -- a reader's arrive reads `empty`'s state
    obtain ⟨c, N, hc, hrv⟩ := mb_rv hd hB2 hB hrun hx hadm h (by simp) (.inr rfl) (by omega) (Nat.mod_lt _ (by norm_num))
      (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
    simp [Exec.rv, h, Op.rv?, Exec.acc?] at hrv; subst hrv
    simp [Exec.wv, h, Upd.eval, c1, MbState.after_succ hc, Exec.acc?, Val.owed] at hwv

/-- **A write of an object's state to a byte** is thread 0's `init` or an arrive, of `full` or `empty`: the byte is
one of theirs (a byte's initial value is none, `init_byte`). -/
theorem obj_byte {w : E} {l : Loc} (hw : X.Writes w) (hwl : X.In w l) (hobj : (X.wv w).obj = true)
    (hb : ∃ q, l.ByteAt q) : ∃ nm v, (nm = "full" ∨ nm = "empty") ∧ l ∈ mb nm v := by
  obtain ⟨q, hq⟩ := hb
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) w with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · have : l = l' := by simpa [Exec.In, Exec.fp, h] using hwl
    subst this
    simp [Exec.wv, h, KLaunch.prog, KLaunch.init_byte_obj (launch B p n allocs) d hq, Exec.acc?] at hobj
  have hl : l ∈ x.fp := by simpa [Exec.In, Exec.fp, h] using hwl
  rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, w', -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨-, -, -, -, ls, nn, rfl, -⟩ | rfl
  all_goals try (simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw; done)
  all_goals try (simp [Exec.wv, h, Val.obj, Exec.acc?] at hobj; done)
  all_goals try (simp [Ev.fp, env_wl, env_rl, List.mem_map] at hl; done)
  all_goals try (simp only [Ev.fp, env_wl, env_rl, List.mem_singleton] at hl
                 subst l; simp at hq; done)
  · exact ⟨_, _, .inl rfl, hl⟩
  · exact ⟨_, _, .inr rfl, hl⟩
  · exact ⟨_, _, .inl rfl, hl⟩
  · exact ⟨_, _, .inr rfl, hl⟩

/-- **An `mbarrier.init`** is thread 0's, before its barrier: of `full[v]` at record `7 + v`, or of `empty[v]` at
record `9 + v`. -/
theorem fresh_cases {e : E} {t : Th B p n allocs} {i k : Nat} {fp : List Loc} {c : MbCount}
    (he : X.ev e = .own t (t, i) k (.acc ⟨fp, .fresh c⟩)) :
    (t.2 : Nat) = 0 ∧ k = 0 ∧ ∃ v < 2, (fp = mb "full" v ∧ i = 7 + v) ∨ (fp = mb "empty" v ∧ i = 9 + v) := by
  obtain ⟨i', j, h', hsh⟩ := (ev_shape hd hB2 hB hrun).own hx.upTo he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h'
  rcases hsh with ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨h0, hk, -, w', hw', ⟨hi, h⟩ | ⟨hi, c', -, h⟩⟩ |
    ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨-, -, -, u, h⟩ | ⟨-, -, -, q₁, w1, h⟩ |
    ⟨h0, -, m, ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, h⟩ | ⟨-, -, v, h⟩⟩ |
    ⟨h0, -, m, ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩⟩ |
    ⟨-, -, -, -, ls, nn, h, -⟩ | h
  all_goals simp only [Ev.acc.injEq, Access.mk.injEq, Op.fresh.injEq, reduceCtorEq, and_false, false_and] at h
  · exact ⟨h0, hk, w', hw', .inl ⟨h.1, hi⟩⟩
  · exact ⟨h0, hk, w', hw', .inr ⟨h.1, hi⟩⟩

/-- **What precedes an mbarrier's `init` in coherence** is its bytes' initial values: the arrivals on its word
follow the `init` (`MbWord.init_co`, of the slot's `Ring`). -/
theorem before_init (hadm : X.Admitted) {w i0 : E} {t : Th B p n allocs} {i k : Nat} {fp : List Loc}
    {c : MbCount} (hi0 : X.ev i0 = .own t (t, i) k (.acc ⟨fp, .fresh c⟩)) (hco : X.co w i0) : X.IsInit w := by
  classical
  by_contra hwi
  obtain ⟨hw, -, l, hwl, hil⟩ := hadm.wf.co_wf w i0 hco
  have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hil
  obtain ⟨h0, rfl, v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fresh_cases hd hB2 hB hrun hx hi0
  · rcases at_full hd hB2 hB hrun hx.upTo hwl hl with hi' | ⟨t', i', k', x, h, ⟨ht', ⟨rfl, rfl, rfl⟩ |
      ⟨m, va, hm, rfl, rfl, rfl⟩⟩ | ⟨-, m, sq, cd, va, -, -, rfl⟩⟩
    · exact hwi hi'
    · obtain rfl := KLaunch.line_th_eq (ht'.trans h0.symm)
      obtain rfl := (ev_shape hd hB2 hB hrun).acc_unique hx.upTo h hi0
      exact hadm.wf.co_irrefl _ hco
    · obtain ⟨t0, iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm h (by unfold pl; split <;> omega) hv
      let dflt : Rd B p n allocs :=
        ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨1, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), by simp⟩
      obtain ⟨AF, AE, hAF, -, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hv hiF hiE dflt
      have hco' := Exec.MbWord.init_co hadm hR.full ((hAF w).2 ⟨t', ht', m, va, hm, h⟩)
      obtain ⟨h00, -, -⟩ := fresh_cases hd hB2 hB hrun hx hiF
      obtain rfl := KLaunch.line_th_eq (h00.trans h0.symm)
      obtain rfl := (ev_shape hd hB2 hB hrun).acc_unique hx.upTo hiF hi0
      exact hadm.co_cycle hco hco'
    · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · rcases at_empty hd hB2 hB hrun hx.upTo hwl hl with hi' | ⟨t', i', k', x, h, ⟨ht', ⟨rfl, rfl, c', -, rfl⟩ |
      ⟨m, sq, cd, va, -, rfl, rfl⟩⟩ | ⟨ht', m, va, hm, rfl, rfl, rfl⟩⟩
    · exact hwi hi'
    · obtain rfl := KLaunch.line_th_eq (ht'.trans h0.symm)
      obtain rfl := (ev_shape hd hB2 hB hrun).acc_unique hx.upTo h hi0
      exact hadm.wf.co_irrefl _ hco
    · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
    · obtain ⟨t0, iF, iE, cE, hiF, hiE⟩ := inits_ev hd hB2 hB hrun hx hadm h (by unfold pl; split <;> omega) hv
      obtain ⟨AF, AE, -, hAE, hR⟩ := ring hd hB2 hB hrun hx.upTo hadm hv hiF hiE ⟨t', ht'⟩
      have hco' := Exec.MbWord.init_co hadm hR.empty ((hAE w).2 ⟨t', ht', m, va, hm, h⟩)
      obtain ⟨h00, -, -⟩ := fresh_cases hd hB2 hB hrun hx hiE
      obtain rfl := KLaunch.line_th_eq (h00.trans h0.symm)
      obtain rfl := (ev_shape hd hB2 hB hrun).acc_unique hx.upTo hiE hi0
      exact hadm.co_cycle hco hco'

/-- **Every access within its definition**: a load of a parameter or a slot returns a number (no object's state is
written to their bytes, `obj_byte`); a test, wait or arrive of an mbarrier reads its state (`mb_rv`), on which a
parity and an arrival are defined (`MbState.after_succ`); a barrier's arrival and wait read a count (`word_rv`); no
unit, no `ld.global.nc`; a plain write overwrites an object's state nowhere: thread 0's `init` of an mbarrier
overwrites only its bytes' initial values (`before_init`), a store a byte no object's state is written to; no byte is
`.local` (`space_acc`). -/
theorem valid (hadm : X.Admitted) : ¬X.Invalid := by
  classical
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx'
  -- a load of bytes no object's state is written to returns a number
  have hnum : ∀ (r : E) (fp : List Loc), X.Reads r → ¬X.IsInit r → X.fp r = fp →
      (∀ l ∈ fp, (∃ q, l.ByteAt q) ∧ ∀ nm v, (nm = "full" ∨ nm = "empty") → l ∉ mb nm v) →
      ∃ n, X.rv r = .num n := by
    intro r fp hr hi hfp hfp'
    refine (hadm.wf.rv_wf r hr).number fun w l hrf => ?_
    obtain ⟨hw, -, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
    have hl : l ∈ fp := by simpa [Exec.In, hfp] using hrl
    by_contra hob
    obtain ⟨nm, v, hnm, hmb⟩ := obj_byte hd hB2 hB hrun hx hw hwl (by simpa using hob) (hfp' l hl).1
    exact (hfp' l hl).2 nm v hnm hmb
  rintro (⟨e, a, ha, hdef⟩ | ⟨w, w', hco, -, hobj, hrw'⟩ | ⟨e, l, hst, hin, hloc⟩)
  · rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
    · simp [Exec.acc?, h] at ha
    have hpl : 7 ≤ pl t.2 ∧ pl t.2 ≤ 11 := by unfold pl; split <;> omega
    have hw2 : ∀ m, m % 2 < 2 := fun m => Nat.mod_lt _ (by norm_num)
    rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, w', -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
      ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
      ⟨h0, -, m, ⟨rfl, -, v, rfl⟩ | ⟨rfl, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, v, rfl⟩⟩ |
      ⟨h0, -, m, ⟨rfl, -, v, rfl⟩ | ⟨rfl, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨rfl, -, v, rfl⟩⟩ |
      ⟨-, -, -, -, ls, nn, rfl, -⟩ | rfl
    all_goals simp [Exec.acc?, h] at ha
    all_goals subst ha
    all_goals try (simp [Op.defined] at hdef; done)
    · -- the pointer's load
      obtain ⟨nn, hnn⟩ := hnum e p0 (by simp [Exec.Reads, Exec.acc?, h, Op.reads]) (not_init_own h)
        (by simp [Exec.fp, h, Ev.fp]) fun l hl => by
          simp only [p0, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl
          exact ⟨⟨_, rfl⟩, fun nm v _ hm => by simp [mb] at hm⟩
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hnn; subst hnn; simp [Op.defined, Val.obj] at hdef
    · -- the number of rounds' load
      obtain ⟨nn, hnn⟩ := hnum e p1 (by simp [Exec.Reads, Exec.acc?, h, Op.reads]) (not_init_own h)
        (by simp [Exec.fp, h, Ev.fp]) fun l hl => by
          simp only [p1, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl
          exact ⟨⟨_, rfl⟩, fun nm v _ hm => by simp [mb] at hm⟩
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hnn; subst hnn; simp [Op.defined, Val.obj] at hdef
    · -- the warp's arrival
      obtain ⟨c, hc⟩ := word_rv hd hB2 hB hrun hx hadm ⟨t, rfl⟩ (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp])
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hc; subst hc; simp [Op.defined, Upd.eval] at hdef
    · -- the warp's wait
      obtain ⟨c, hc⟩ := word_rv hd hB2 hB hrun hx hadm ⟨t, rfl⟩ (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp])
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hc; subst hc; simp [Op.defined, Cond.eval] at hdef
    · -- the barrier's arrival
      obtain ⟨st, hk, hst⟩ := bar_word_rv hd hB2 hB hrun hx hadm (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp, (env_R (d := d) t).1])
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk
      simp [Op.defined, Upd.eval, BarState.arrive, hst, (env_R (d := d) t).2] at hdef
    · -- the barrier's wait
      obtain ⟨st, hk, -⟩ := bar_word_rv hd hB2 hB hrun hx hadm (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp, (env_R (d := d) t).1])
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Cond.eval] at hdef
    all_goals try
      (obtain ⟨c, N, hc, hrv⟩ := mb_rv hd hB2 hB hrun hx hadm h (by simp) (.inl rfl) (by omega) (hw2 m)
        (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
       simp [Exec.rv, h, Op.rv?, Exec.acc?] at hrv; subst hrv
       simp [Op.defined, Cond.eval, Upd.eval, c1, MbState.after_succ hc] at hdef; done)
    all_goals try
      (obtain ⟨c, N, hc, hrv⟩ := mb_rv hd hB2 hB hrun hx hadm h (by simp) (.inr rfl) (by omega) (hw2 m)
        (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
       simp [Exec.rv, h, Op.rv?, Exec.acc?] at hrv; subst hrv
       simp [Op.defined, Cond.eval, Upd.eval, c1, MbState.after_succ hc] at hdef; done)
    · -- a reader's load of a slot
      obtain ⟨nn, hnn⟩ := hnum e (sl (m % 2)) (by simp [Exec.Reads, Exec.acc?, h, Op.reads]) (not_init_own h)
        (by simp [Exec.fp, h, Ev.fp]) fun l hl => by
          simp only [sl, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl
          exact ⟨⟨_, rfl⟩, fun nm v hnm hm => by rcases hnm with rfl | rfl <;> simp [mb] at hm⟩
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hnn; subst hnn; simp [Op.defined, Val.obj] at hdef
  · -- a plain write after an object's state: thread 0's `init`, the producer's store, a reader's
    obtain ⟨hw, hw', l, hwl, hwl'⟩ := hadm.wf.co_wf w w' hco
    rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) w' with ⟨l', h'⟩ | ⟨t, i, k, j, x, h', hsh⟩
    · exact hadm.co_cycle hco (hadm.wf.co_init w' w ⟨_, _, h'⟩ hw ⟨l, hwl', hwl⟩
        (fun e => by subst e; exact hadm.wf.co_irrefl _ hco))
    rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, w'', -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
      ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q₁, w1, rfl⟩ |
      ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
      ⟨h0, -, m, ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
      ⟨-, -, -, -, ls, nn, rfl, hls⟩ | rfl
    all_goals try (simp [Exec.Writes, Exec.acc?, h', Op.writes] at hw'; done)
    all_goals try (simp [Exec.Reads, Exec.acc?, h', Op.reads] at hrw'; done)
    all_goals try
      (obtain ⟨l0, v0, hw0⟩ := before_init hd hB2 hB hrun hx hadm h' hco
       have hll : l = l0 := by simpa [Exec.In, Exec.fp, hw0] using hwl
       subst hll
       have hl' := hwl'
       simp only [Exec.In, Exec.fp, h', Ev.fp, mb, List.mem_map] at hl'; obtain ⟨j, -, rfl⟩ := hl'
       simp [Exec.wv, hw0, hx.initial_value hw0, KLaunch.prog, init_byte, Exec.acc?] at hobj; done)
    · -- the producer's store: of a slot's bytes
      have hl' : l ∈ sl (m % 2) := by simpa [Exec.In, Exec.fp, h', Ev.fp] using hwl'
      simp only [sl, List.mem_map] at hl'; obtain ⟨j, -, rfl⟩ := hl'
      obtain ⟨nm, v, hnm, hmb⟩ := obj_byte hd hB2 hB hrun hx hw hwl hobj ⟨_, rfl⟩
      rcases hnm with rfl | rfl <;> simp [mb] at hmb
    · -- a reader's store: of bytes of no shared variable
      have hl' : l ∈ ls := by simpa [Exec.In, Exec.fp, h', Ev.fp] using hwl'
      rcases hls with rfl | ⟨ad, had⟩
      · simp at hl'
      have hb := KLaunch.bytes_plain _ _ _ _ _ _ _ had _ hl'
      obtain ⟨nm, v, hnm, hmb⟩ := obj_byte hd hB2 hB hrun hx hw hwl hobj ⟨none, hb⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hmb
      simp at hb
  · -- no `.local` byte
    rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
    · simp [Exec.strong, Exec.scope?, h, Exec.acc?] at hst
    cases x with
    | acc a =>
      obtain ⟨fp, a⟩ := a
      exact space_acc hsh (by simpa [Exec.In, Exec.fp, h, Ev.fp] using hin) (by simpa [hsp, KLaunch.prog] using hloc)
    | _ => first | (simp [Exec.strong, Exec.scope?, h, Exec.acc?] at hst; done) | simp [Shape] at hsh

/-- **The ring has no fault**, in every admitted execution of runs of its threads stopped anywhere, for a pointer
naming `B` 4-byte-aligned words inside an allocation: no race, no access outside its CTA's lifetime, no read of
leftover contents, no phase window, nothing invalid, no `ld.global.nc` of written data, no Tensor Memory held. -/
theorem fault_free (hadm : X.Admitted) (hℓ : (launch B p n allocs).Admits d) {a off : Nat} {A' : Alloc}
    (hA : allocs[a]? = some A') (hp : p = A'.base + off) (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) :
    ¬X.Faulty :=
  Exec.not_faulty (no_race hd hB2 hB hrun hx hadm hℓ hA hp ho hal) (no_leftover hd hB2 hB hrun hx hadm)
    (no_window hd hB2 hB hrun hx hadm) (valid hd hB2 hB hrun hx hadm)
    (by rintro ⟨_, _, ⟨_, _, _, _, _, h⟩, -⟩; exact no_nc hd hB2 hB hrun hx h)
    (hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)
    (no_lifetime hd hB2 hB hrun hx (hx.noCancelIn ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)) (no_leak hd hB2 hB hrun hx hadm)

end Exec

/-! ## The kernel's theorems, for every launch the contract admits -/

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
  (hℓ : (launch B p n allocs).Admits d) (hB2 : 2 ≤ B)
include hd hℓ hB2

omit hB2 in
/-- The arguments fit their parameters: the pointer 8 bytes, the number of rounds 4. -/
theorem args_fit : p < 2 ^ 64 ∧ n < 2 ^ 32 := by
  obtain ⟨-, -, -, hargs, -⟩ := hℓ
  have h0 := hargs { name := "ring_param_0", space := .param, base := 262144, size := 8, align := 8 } p
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])
  have h1 := hargs { name := "ring_param_1", space := .param, base := 524288, size := 4, align := 4 } n
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- **The output**, for every launch `no_fault` covers and every number of rounds `n`: in every admitted execution of
complete runs, for every thread `t` whose `%tid.x` is at least 1, word `t` (the pointer plus `4·t`) has exactly one
write that is not an initial one, of the sum of the values `0 … n - 1` stored in the rounds, modulo `2^32`
(`output_of`), and that write is coherence-last among the word's writes (`global_store`: every other write of an
allocation's byte is another reader's, of its own word). The statement names no thread as the write's and says
nothing of word 0. -/
theorem output {runs : Th B p n allocs → List (StepOut Loc)} (hc : ((launch B p n allocs).prog d).Complete runs)
    {E : Type} {X : Exec (ids (Th B p n allocs) Nat Nat Loc) E} (hx : ((launch B p n allocs).prog d).Executes runs X)
    (hadm : X.Admitted) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A') (hp : p = A'.base + off)
    (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) (t : Th B p n allocs) (ht : (t.2 : Nat) ≠ 0) :
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧
      X.fp st = (List.range 4).map (fun j => .heap a (off + 4 * t.2 + j)) ∧
      X.wv st = .num ((List.range n).sum % 2 ^ 32) ∧ (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  obtain ⟨hp64, hn⟩ := args_fit hd hℓ
  have hrun : ∀ th, ∃ s, Run (((launch B p n allocs).prog d).env th) (((launch B p n allocs).prog d).env th).start
      (runs th) s := hc.valid
  have hbelow : p + 4 * B ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, hbelow, -⟩ := hℓ
    have := hbelow A' (List.mem_of_getElem? hA); omega
  have hword : ∀ t' : Th B p n allocs, ((launch B p n allocs).env d t'.1 t'.2).bytes (.sp .global) 4 4
      ((p + 4 * t'.2) % 2 ^ 64) = some ((List.range 4).map fun j => .heap a (off + 4 * t'.2 + j)) :=
    fun t' => by
      have htB := KLaunch.tid_lt t'.2
      rw [Nat.mod_eq_of_lt (by omega)]
      exact KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ hA (p := p + 4 * t'.2) (off := off + 4 * t'.2)
        (by omega) (by omega) (by omega) (by norm_num) t'.1 t'.2
  obtain ⟨st, ls, hst, hls⟩ := output_of hd hB2 hB hrun hx hadm hp64 hc ht
  rw [Nat.mod_eq_of_lt hn] at hst
  rw [hword t] at hls
  obtain rfl := Option.some.inj hls
  have hwr : X.Writes st := by simp [Exec.Writes, Exec.acc?, hst, Op.writes]
  have honly : ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
    rintro w hw hwi ⟨l, hl, hl'⟩
    obtain ⟨jj, hjj, rfl⟩ := List.mem_map.1 (show l ∈ (List.range 4).map
      (fun j => Loc.heap a (off + 4 * t.2 + j)) by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hl')
    obtain ⟨t', ls', v', -, hev', hls'⟩ := global_store hd hB2 hB hrun hx hadm hp64 hc hw hwi (l := .heap a _) rfl hl
    rw [hword t'] at hls'
    obtain rfl := Option.some.inj hls'
    have hl3 := hl
    simp only [Exec.In, Exec.fp, hev', Ev.fp, List.mem_map, List.mem_range, Loc.heap.injEq, true_and] at hl3
    obtain ⟨j2, hj2, he⟩ := hl3
    have hjj' := List.mem_range.1 hjj
    obtain rfl := KLaunch.line_th_eq (show (t'.2 : Nat) = t.2 by omega)
    rw [Nat.mod_eq_of_lt hn] at hev'
    exact (ev_shape hd hB2 hB hrun).acc_unique hx.upTo hev' hst
  refine ⟨st, hwr, not_init_own hst, by simp [Exec.fp, hst, Ev.fp], by simp [Exec.wv, hst, Exec.acc?], ?_, honly⟩
  exact LemLast.co_last hadm hwr (not_init_own hst) fun w hw hl hiw hne => absurd (honly w hw hiw hl) hne

/-- **Nothing is stuck**, for every 1-D launch of one CTA of at least 2 threads the contract admits whose pointer names
`B` 4-byte-aligned words inside an allocation, and every `n`: no admitted execution of runs of its threads, with
records issued past failed lines, their meetings reading the instances read off them (`Prog.Met`), leaves a thread
where no step is valid (`¬Prog.Undefined`). Take the stuck lane with the fewest meetings: its meetings' instances hold
only the runs' records (`Prog.Stuck.prefix_meetings`). At the barrier a failed meeting needs an offer at another line,
which `Met` excludes (`Prog.Met.all`); a reader's store's address is the pointer (`param_p`) plus `4·%tid.x`, a word
of the allocation. -/
theorem defined {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A') (hp : p = A'.base + off)
    (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) : ¬((launch B p n allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, hmet, -, E, X, hx, hadm⟩
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hD := KDecoded.is_of decoded hd
  have hbelow : p + 4 * B ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, hbelow, -⟩ := hℓ
    have := hbelow A' (List.mem_of_getElem? hA); omega
  have hrun : ∀ th, ∃ s, Run (((launch B p n allocs).prog d).env th) (((launch B p n allocs).prog d).env th).start
      (runs th) s := fun th => let ⟨s, _, h, _⟩ := hb th; ⟨s, h⟩
  have hpre : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hb th; ⟨tl, he.symm⟩
  -- the lowest stuck lane meets only the runs' records (`Prog.Stuck.prefix_meetings`)
  obtain ⟨th, s, hs, ⟨hxs, hns⟩, hmin⟩ := Prog.Stuck.prefix_meetings (P := (launch B p n allocs).prog d)
    hstuck hb fun _ _ _ _ h => (Loc.meet.inj h).2.2
  have hAs := (th_annot hd hB2 hB th).inv.run hs
  have hins : (Offers.all (fun _ => some ({ site := 11, arg := 0 } : Offer)) (·.site == 11) = true ∧ Offers.all (fun _ => some ({ site := 11, arg := 0 } : Offer)) (·.arg == 0) = true) := by decide
  have htB : (th.2 : Nat) < B := by have := th.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
  refine (fun ⟨r, s', hv, _⟩ => hns r s' hv) (th_progress hd hB2 hB th (fun _ => .num 0)
    (.num 0, .num 0) (.num 0) _ hins (.num 0) (.num 0) (.num 0) (.num 0) hAs hxs (fun hpc => ?_) (fun hpc => ?_))
  · -- a failed meeting's instance offers line 13 everywhere (`Met`)
    by_contra hf
    obtain ⟨-, v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, -, -, -, hA13⟩ := hAs
    rw [hpc] at hA13
    simp only [ann] at hA13
    obtain ⟨-, -, -, -, -, ⟨hf', -⟩ | ⟨-, i', hi, hrs⟩⟩ := hA13
    · exact hf hf'
    · have hm := ownAt_of_mem (mem_positions (rs := runs th) (i := pl th.2)
        (x := .meet (wl ((launch B p n allocs).env d th.1 th.2)) { site := 11, arg := 0 } i')
        (by rw [hrs]; unfold pre pl; split <;> simp [bad]))
      have hoff : ∀ t' i'' k' j' o y, ownAt issued t' i'' k' j' = some (.meet (wl ((launch B p n allocs).env d th.1 th.2)) o y) →
          o = { site := 11, arg := 0 } := fun t' i'' k' j' o y hy => by
        obtain ⟨s'', hA'⟩ := th_A hd hB2 hB hrun t'
        have hsh := shape hA' (ownAt_mem ((ownAt_prefix hpre).2 (hmin _ _ _ _ _ _ hm _ _ _ _ _ _ hy) hy))
        simp only [Shape] at hsh
        rcases hsh with ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨-, -, -, w', -, ⟨-, h⟩ | ⟨-, c', -, h⟩⟩ |
          ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨-, -, -, u, h⟩ | ⟨-, -, -, q, w, h⟩ |
          ⟨-, -, m, ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, h⟩ | ⟨-, -, v, h⟩⟩ |
          ⟨-, -, m, ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, -, v, h⟩⟩ | ⟨-, -, -, -, ls, nn, h, -⟩ | h
        all_goals first | cases h | (simp only [Ev.meet.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl)
      have h1 := hmet.all ((ownAt_prefix hpre).1 hm) (p := (·.site == 11)) fun _ _ _ _ _ _ hy => by
        simp [hoff _ _ _ _ _ _ hy]
      have h2 := hmet.all ((ownAt_prefix hpre).1 hm) (p := (·.arg == 0)) fun _ _ _ _ _ _ hy => by
        simp [hoff _ _ _ _ _ _ hy]
      rw [h1, h2] at hi; cases hi
  · -- the store's address: the pointer plus `4·%tid.x`
    obtain ⟨-, v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, -, -, hA56⟩ := hAs
    rw [hpc] at hA56
    simp only [ann] at hA56
    obtain ⟨-, -, h22, -, -, -, hrs⟩ := hA56
    obtain ⟨r, hr⟩ := hx.own_event ((ownAt_prefix hpre).1 (ownAt_of_mem (mem_positions (rs := runs th) (i := 0)
      (x := .acc ⟨p0, .read .weak .ret v0⟩) (by rw [hrs]; simp [base, pre, ldP]))))
    have hq := param_p hd hx (fun th => let ⟨_, _, h, he, ht⟩ := hb th; Prog.issued_later h he ht) hadm (by omega) hr hl0
    rw [num_disp h22, Nat.mod_mod, hq, Nat.mod_eq_of_lt (by omega),
      KLaunch.elem_bytes hD hℓ hA (show p + 4 * th.2 = A'.base + (off + 4 * th.2) by omega) (by omega) (by omega)
        (by decide) th.1 th.2]
    rfl

/-- **No fault**, for every 1-D launch of one CTA of at least 2 threads the contract admits whose pointer names `B`
4-byte-aligned words inside an allocation, and every `n`: no admitted execution of runs of its threads stopped anywhere
(each thread's run from its start) is faulty (`Exec.Faulty`, `fault_free`). -/
theorem no_fault {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A') (hp : p = A'.base + off)
    (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) {runs : Th B p n allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch B p n allocs).prog d).env th) (((launch B p n allocs).prog d).env th).start
      (runs th) s)
    {E : Type} {X : Exec (ids (Th B p n allocs) Nat Nat Loc) E} (hx : ((launch B p n allocs).prog d).Executes runs X)
    (hadm : X.Admitted) : ¬X.Faulty :=
  fault_free hd hB2 (KLaunch.line_shape hℓ).2.2.2 hrun hx hadm hℓ hA hp ho hal

#print axioms ring

end Thm

end Lachesis.RingKernel
