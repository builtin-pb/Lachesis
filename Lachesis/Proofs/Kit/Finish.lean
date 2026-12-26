import Proofs.Kit.Phased

/-!
# Kernel proofs: a barrier kernel's finished run and its admitted execution

**The question.** For a code whose threads all meet at `bar.sync 0` (`Phased.lean`), what must a kernel's author give so
that runs meeting their instances (`Prog.Met`) and an admitted execution of them exist?

**The answer: phased runs whose byte loads return what the round order gives.** The author gives each thread one run in
rounds (`Phased`: every thread of CTA `c` makes `M c` barriers, its warp's `m`-th at line `site c w m`), its barrier
records reading what the round order gives (`Canon`), and shows that every read of bytes returns, in that order, what
its sources wrote (`Exec.Returns`). The rest is proved once, for every launch and every such code (`realizable`): the
execution is the kit's `Real.X` at the **round order** (`rank`: a thread's event by its record's round, then its part of
the round, data before the barrier's four stages, then its thread, then its position). Every arrival of a round then
precedes its waits, so an arrival reads its warp's count of the lanes ranked before it and its CTA's word after the
arrivals ranked before it (`pre`, the threads' weights toward the count), a wait every participant's: its warp's count,
its round's phase completed (`bar`); each warp's instance holds every lane's offer (`Prog.Met`), and the rank follows
program order (`rank_po`).
That the runs are complete is the author's (`Prog.Complete`), from the same progress.

**What the author proves is the kernel's own**: its runs (progress picking each load's value and the barrier's `bar`;
`ph_data` and `ph_bar` phase them) and its loads' values: the write ranked last before the load (`returns_last`), or its
initial bytes (`Real.rf_init`). Values cannot come for free: progress "from any
contents of memory" is false for every kernel that loads an address (a parameter read as anything names no allocation,
and the store through it has no step), so the round order's last write, per load, is the least the author can say.

**A broken copy's race** is its own finished run's: where every access of bytes is weak, two accesses of one byte by
different threads, of one round or of two CTAs, one a write, race at the round order (`race`), since causality reaches
no other thread's data access of the same or a later round, nor one of another CTA (`unordered`: a round's wait acquires
only arrivals ranked before it, of its round or earlier, an observation from a weak access stays in its thread).

**Left out.** A hand-off within a round (a load returning a write of its own round by a thread of a later slot, such as
a spin on a flag set before the next barrier): its execution at the round order is not admitted, since the load does not
return the write the round order ranks last (`hret` fails). A stall (threads of one CTA making different numbers of
barriers, D-EX): its hang needs an admitted execution of the events done (`Exec.HangAt`), which is general (`Real.On` of
the events done, `Real.performs`, admitted by `Real.On.admitted`; a wait fails on its word's last write done,
`Real.waits_fail`), and the counts of a round some thread never reaches, which are still the copy's own. What `Phased`
excludes: a barrier other than every thread's `bar.sync 0`, an mbarrier, an atomic, a fence, a warp collective, a vector
access, a unit, and another CTA's shared memory (`Ev.Data`). `Canon` stays a premise although a barrier step's next
state does not read its values: the author's progress takes them anyway.

**The strongest alternative, a scheduler on the whole machine** (every thread's steps interleaved over a memory and
barrier counters; TensorLean's operational semantics is its own model and needs no realization): here it would be a
second description of the model (memory as a map, a barrier as a counter) proved admitted step by step, its progress a
global invariant over all threads at once. The round order is one schedule that every barrier kernel without a hand-off
within a round admits, stated once as a rank of the model's own execution, so the author's facts stay per thread and per
load; a hand-off needs a finer rank, not a machine. tx-verify replays a barrier ledger recorded in its execution
(`Progress/BarPhased.lean`), a primitive this model has not: a CTA's barrier is its word, its waits answer by the phases
the rank gives.
-/

namespace Lachesis

open Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

namespace Finish

/-! ## A one-CTA barrier's states in `%tid.x` order -/

/-- The CTA barrier's state thread `t`'s arrival reads in a one-CTA line launch whose arrivals come in `%tid.x`
order: phase 0, the weights of the threads before it, at the count named 0, the omitted one (`BarState.arrive`). -/
def barRead (d : KDecoded) (B D : Nat) (args : List Nat) (allocs : List Alloc) (t : Nat) : Val :=
  .bar ⟨[], ∑ t' ∈ Finset.univ.filter
      (fun t' : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads => (t'.2 : Nat) < t),
    weight ((KLaunch.line 1 B D args allocs).env d t'.1 t'.2), (0, none), 0⟩

/-- **The barrier's state along its arrivals** (`barRead`): thread `t`'s arrival takes the state it reads to
the next thread's, or, the last, completes phase 0, the CTA's weights summing to its count
(`KLaunch.line_one_weight_sum`). -/
theorem bar_next {d : KDecoded} {B D : Nat} {args : List Nat} {allocs : List Alloc}
    (t : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads) :
    (Upd.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((KLaunch.line 1 B D args allocs).env d t.1 t.2))).eval (barRead d B D args allocs t.2) =
      some (if (t.2 : Nat) + 1 = B then .bar ⟨[0], 0, (0, none), 0⟩ else barRead d B D args allocs (t.2 + 1)) := by
  have ht := KLaunch.tid_lt t.2
  -- the weights below `t' + 1`: those below `t'` and `t'`'s; all of them at most the count
  have hsucc : ∀ t' : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads,
      ∑ x ∈ Finset.univ.filter (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads =>
        (x.2 : Nat) < t'.2 + 1), weight ((KLaunch.line 1 B D args allocs).env d x.1 x.2) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads =>
        (x.2 : Nat) < t'.2), weight ((KLaunch.line 1 B D args allocs).env d x.1 x.2) +
        weight ((KLaunch.line 1 B D args allocs).env d t'.1 t'.2) := by
    intro t'
    rw [show Finset.univ.filter (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads =>
        (x.2 : Nat) < t'.2 + 1) = insert t' (Finset.univ.filter
          (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads => (x.2 : Nat) < t'.2)) by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact .inr h
        · exact .inl (KLaunch.line_th_eq h)
      · rintro (rfl | h) <;> omega,
      Finset.sum_insert (by simp), add_comm]
  have hle : ∀ t' : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads,
      ∑ x ∈ Finset.univ.filter (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads =>
        (x.2 : Nat) < t'.2 + 1), weight ((KLaunch.line 1 B D args allocs).env d x.1 x.2) ≤ 32 * ((B + 31) / 32) := fun t' =>
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans KLaunch.line_one_weight_sum.le
  have hst := hsucc t
  simp only [barRead, Upd.eval, BarState.arrive, eq_self_iff_true, or_true, ↓reduceIte, Option.elim_none, ite_self,
    List.nil_append, Option.map_some, Nat.zero_add, Option.some.injEq]
  by_cases hlast : (t.2 : Nat) + 1 = B
  · have hall : ∑ x ∈ Finset.univ.filter (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads =>
        (x.2 : Nat) < t.2 + 1), weight ((KLaunch.line 1 B D args allocs).env d x.1 x.2) = 32 * ((B + 31) / 32) := by
      rw [Finset.filter_true_of_mem (fun x _ => by have := KLaunch.tid_lt x.2; omega)]; exact KLaunch.line_one_weight_sum
    rw [if_pos (by omega), if_pos hlast]
  · have h' := hsucc (KLaunch.th B D args allocs (t.2 + 1) (by omega))
    have h'' := hle (KLaunch.th B D args allocs (t.2 + 1) (by omega))
    have hpos := weight_pos ((KLaunch.line 1 B D args allocs).env d (KLaunch.th B D args allocs (t.2 + 1) (by omega)).1
      (KLaunch.th B D args allocs (t.2 + 1) (by omega)).2)
    simp only [KLaunch.th] at h' h'' hpos
    have hlt : ¬32 * ((B + 31) / 32) ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin (KLaunch.line 1 B D args allocs).nctas × Fin (KLaunch.line 1 B D args allocs).nthreads =>
          (x.2 : Nat) < t.2), weight ((KLaunch.line 1 B D args allocs).env d x.1 x.2) +
          weight ((KLaunch.line 1 B D args allocs).env d t.1 t.2) := by
      rw [← hst]
      intro hle
      have h3 := h''
      rw [h'] at h3
      exact absurd (lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) h3)) (lt_irrefl _)
    rw [if_neg hlt, if_neg hlast, hst]

/-! ## Phased records at a launch's words (`Phased.recs`) -/

section Phased

variable {ℓ : KLaunch} {d : KDecoded} {site : Nat → Nat} {c t M : Nat} {rs : List (StepOut Loc)}

/-- A launch thread's barrier words: its warp's instance word and its CTA's barrier word. -/
theorem env_meet (ℓ : KLaunch) (d : KDecoded) (c t : Nat) (a : Nat) :
    (ℓ.env d c t).meet full a = .meet c (t / 32) full a := rfl
theorem env_bar (ℓ : KLaunch) (d : KDecoded) (c t : Nat) (b : BarId) : (ℓ.env d c t).bar b = .bar c b := rfl

/-- **A phased record**: data, or the barrier record of its round. -/
theorem ph_cases (h : Phased (ℓ.env d c t) c site M rs) {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r) :
    r.Data c ∨ ∃ ins u0 w0 u w, r = barRec (ℓ.env d c t) (rnd rs i) (site (rnd rs i)) ins u0 w0 u w :=
  (h.recs fun _ _ _ _ _ _ => rfl).2 i r hr

/-- As many rounds as barriers made. -/
theorem ph_rnd_length (h : Phased (ℓ.env d c t) c site M rs) : rnd rs rs.length = M := by
  rw [Phased.rnd_length]; exact (h.recs fun _ _ _ _ _ _ => rfl).1

/-- **Every round's barrier record is there**, in records making `M` barriers. -/
theorem ph_bar_at (h : Phased (ℓ.env d c t) c site M rs) {m : Nat} (hm : m < M) :
    ∃ i ins u0 w0 u w, rs[i]? = some (barRec (ℓ.env d c t) m (site m) ins u0 w0 u w) ∧ rnd rs i = m := by
  obtain ⟨i, -, r, hr, hb, rfl⟩ := Phased.bar_of_lt (rs := rs) (i := rs.length) (by rw [ph_rnd_length h]; exact hm)
  rcases ph_cases h hr with hd | ⟨ins, u0, w0, u, w, rfl⟩
  · rw [hd.isBar] at hb; cases hb
  · exact ⟨i, ins, u0, w0, u, w, hr, rfl⟩

/-- **Data records appended keep records phased**: an author's runs are phased by `Phased.bar` and this. -/
theorem ph_data {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {m : Nat} {rs : List (StepOut Loc)}
    (h : Phased env c site m rs) : ∀ {tl : List (StepOut Loc)}, (∀ r ∈ tl, r.Data c) → Phased env c site m (rs ++ tl)
  | [], _ => by simpa using h
  | r :: tl, hd => by simpa using ph_data (h.data (hd r (by simp))) (tl := tl) fun r' hr' => hd r' (by simp [hr'])

/-- A barrier record and data records appended. -/
theorem ph_bar {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {m : Nat} {rs : List (StepOut Loc)}
    (h : Phased env c site m rs) {i : Offers} {u0 w0 u w : Val} {tl : List (StepOut Loc)} (htl : ∀ r ∈ tl, r.Data c) :
    Phased env c site (m + 1) (rs ++ barRec env m (site m) i u0 w0 u w :: tl) := by
  simpa using ph_data (h.bar (ins := i) (u0 := u0) (w0 := w0) (u := u) (w := w)) htl

/-- A barrier record's round is below the barriers made. -/
theorem ph_rnd_bar (h : Phased (ℓ.env d c t) c site M rs) {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r)
    (hb : r.isBar = true) : rnd rs i < M := by
  have := Phased.rnd_lt hr hb (List.getElem?_eq_some_iff.1 hr).1; rwa [ph_rnd_length h] at this

end Phased

/-! ## The round order -/

/-- The encoding of a key: round, part, slot, record, stage, event. -/
def enc (N S a p s i k j : Nat) : Nat := ((((a * N + p) * S + s) * N + i) * N + k) * N + j

/-- The lexicographic order of keys. -/
def Lex (a p s i k j a' p' s' i' k' j' : Nat) : Prop :=
  a < a' ∨ (a = a' ∧ (p < p' ∨ (p = p' ∧ (s < s' ∨ (s = s' ∧ (i < i' ∨ (i = i' ∧ (k < k' ∨ (k = k' ∧ j < j')))))))))

open Real (mix_lt) in
theorem enc_lt {N S a p s i k j a' p' s' i' k' j' : Nat} (hp : p < N) (hs : s < S) (hi : i < N) (hk : k < N)
    (hj : j < N) (h : Lex a p s i k j a' p' s' i' k' j') : enc N S a p s i k j < enc N S a' p' s' i' k' j' := by
  unfold enc Lex at *
  apply mix_lt hj; rcases h with h | ⟨rfl, h⟩
  · left; apply mix_lt hk; left; apply mix_lt hi; left; apply mix_lt hs; left; exact mix_lt hp (.inl h)
  rcases h with h | ⟨rfl, h⟩
  · left; apply mix_lt hk; left; apply mix_lt hi; left; apply mix_lt hs; left; exact mix_lt hp (.inr ⟨rfl, h⟩)
  rcases h with h | ⟨rfl, h⟩
  · left; apply mix_lt hk; left; apply mix_lt hi; left; exact mix_lt hs (.inr ⟨rfl, h⟩)
  rcases h with h | ⟨rfl, h⟩
  · left; apply mix_lt hk; left; exact mix_lt hi (.inr ⟨rfl, h⟩)
  rcases h with h | ⟨rfl, h⟩
  · left; exact mix_lt hk (.inr ⟨rfl, h⟩)
  exact .inr ⟨rfl, h⟩

/-- Keys are ordered one way, equal, or the other way. -/
theorem lex_total (a p s i k j a' p' s' i' k' j' : Nat) : Lex a p s i k j a' p' s' i' k' j' ∨
    (a = a' ∧ p = p' ∧ s = s' ∧ i = i' ∧ k = k' ∧ j = j') ∨ Lex a' p' s' i' k' j' a p s i k j := by
  unfold Lex
  rcases Nat.lt_trichotomy a a' with h | rfl | h
  · exact .inl (.inl h)
  rcases Nat.lt_trichotomy p p' with h | rfl | h
  · exact .inl (.inr ⟨rfl, .inl h⟩)
  rcases Nat.lt_trichotomy s s' with h | rfl | h
  · exact .inl (.inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩)
  rcases Nat.lt_trichotomy i i' with h | rfl | h
  · exact .inl (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩⟩)
  rcases Nat.lt_trichotomy k k' with h | rfl | h
  · exact .inl (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩⟩⟩)
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · exact .inl (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, h⟩⟩⟩⟩⟩)
  · exact .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  all_goals first
    | exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, h⟩⟩⟩⟩⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩⟩⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inl h⟩))
    | exact .inr (.inr (.inl h))

/-- Of one round and part, the order is the slot's, where one slot holds one record there. -/
theorem lex_slot {a p s i k j s' i' : Nat} (h : s = s' → i = i') : Lex a p s i k j a p s' i' k j ↔ s < s' := by
  unfold Lex
  refine ⟨?_, fun hs => .inr ⟨rfl, .inr ⟨rfl, .inl hs⟩⟩⟩
  rintro (h1 | ⟨-, h1 | ⟨-, h1 | ⟨hs, h1 | ⟨-, h1 | ⟨-, h1⟩⟩⟩⟩⟩) <;> first | exact h1 | omega

/-- Of one part, stage and event, the order is the round's, then the slot's, where one slot holds one record of a
round. -/
theorem lex_round {a p s i k j a' s' i' : Nat} (h : a = a' → s = s' → i = i') :
    Lex a p s i k j a' p s' i' k j ↔ a < a' ∨ a = a' ∧ s < s' := by
  unfold Lex
  refine ⟨?_, fun h1 => h1.elim .inl fun ⟨ha, hs⟩ => .inr ⟨ha, .inr ⟨rfl, .inl hs⟩⟩⟩
  rintro (h1 | ⟨ha, h1 | ⟨-, h1 | ⟨hs, h1 | ⟨-, h1 | ⟨-, h1⟩⟩⟩⟩⟩)
  · exact .inl h1
  · omega
  · exact .inr ⟨ha, h1⟩
  · have := h ha hs; omega
  · omega
  · omega

/-- Indices of rounds of `T` arrivals each compare as their round, then their place in it. -/
theorem key_lt {T m q m' q' : Nat} (hq : q < T) (hq' : q' < T) :
    m * T + q < m' * T + q' ↔ m < m' ∨ m = m' ∧ q < q' := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy m m' with h1 | rfl | h1
    · exact .inl h1
    · exact .inr ⟨rfl, by omega⟩
    · have : (m' + 1) * T ≤ m * T := Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at this; omega
  · rintro (h1 | ⟨rfl, h1⟩)
    · have : (m + 1) * T ≤ m' * T := Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at this; omega
    · omega

theorem key_div {T m q : Nat} (hq : q < T) : (m * T + q) / T = m := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < T), Nat.div_eq_of_lt hq, Nat.zero_add]

theorem key_mod {T m q : Nat} (hq : q < T) : (m * T + q) % T = q := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem key_bound {T m q M : Nat} (hq : q < T) (hm : m < M) : m * T + q < M * T := by
  have : (m + 1) * T ≤ M * T := Nat.mul_le_mul_right _ hm
  rw [Nat.succ_mul] at this; omega

/-- **The order of encoded keys is the keys' order.** -/
theorem lex_of_enc {N S a p s i k j a' p' s' i' k' j' : Nat} (hp' : p' < N) (hs' : s' < S) (hi' : i' < N)
    (hk' : k' < N) (hj' : j' < N) (h : enc N S a p s i k j < enc N S a' p' s' i' k' j') :
    Lex a p s i k j a' p' s' i' k' j' := by
  rcases lex_total a p s i k j a' p' s' i' k' j' with hl | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | hl
  · exact hl
  · omega
  · have := enc_lt (N := N) (S := S) hp' hs' hi' hk' hj' hl; omega

theorem enc_inj {N S a p s i k j a' p' s' i' k' j' : Nat} (hp : p < N) (hs : s < S) (hi : i < N) (hk : k < N)
    (hj : j < N) (hp' : p' < N) (hs' : s' < S) (hi' : i' < N) (hk' : k' < N) (hj' : j' < N)
    (h : enc N S a p s i k j = enc N S a' p' s' i' k' j') : a = a' ∧ p = p' ∧ s = s' ∧ i = i' ∧ k = k' ∧ j = j' := by
  rcases lex_total a p s i k j a' p' s' i' k' j' with hl | he | hl
  · exact absurd h (Nat.ne_of_lt (enc_lt hp hs hi hk hj hl))
  · exact he
  · exact absurd h.symm (Nat.ne_of_lt (enc_lt hp' hs' hi' hk' hj' hl))

section Rank

variable {ℓ : KLaunch} (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))

/-- A thread's slot: its CTA, then its `%tid`. -/
def slot (th : Fin ℓ.nctas × Fin ℓ.nthreads) : Nat := th.1.val * ℓ.nthreads + th.2.val

theorem slot_lt (th : Fin ℓ.nctas × Fin ℓ.nthreads) : slot th < ℓ.nctas * ℓ.nthreads := by
  have h1 := th.1.isLt; have h2 := th.2.isLt; unfold slot
  have : (th.1.val + 1) * ℓ.nthreads ≤ ℓ.nctas * ℓ.nthreads := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem slot_inj {th th' : Fin ℓ.nctas × Fin ℓ.nthreads} (h : slot th = slot th') : th = th' := by
  obtain ⟨h1, h2⟩ := Real.digit th.2.isLt th'.2.isLt h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- **The threads' order by slot** (`Real.keyRank`'s order of the threads). -/
def ord (th : Fin ℓ.nctas × Fin ℓ.nthreads) : Fin (Fintype.card (Fin ℓ.nctas × Fin ℓ.nthreads)) :=
  ⟨slot th, by simpa [Fintype.card_prod] using slot_lt th⟩

theorem ord_inj : Function.Injective (ord (ℓ := ℓ)) := fun _ _ h => slot_inj (Fin.ext_iff.1 h)

/-- The part of the round of stage `k` of record `i`: a data record's 0, a barrier record's stage `k` at `k + 1`. -/
def part (rs : List (StepOut Loc)) (i k : Nat) : Nat := if (rs[i]?.map StepOut.isBar) = some true then k + 1 else 0

/-- A bound on every thread's records, stages and events. -/
noncomputable def Nb (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) : Nat :=
  2 + ((Finset.univ : Finset (Fin ℓ.nctas × Fin ℓ.nthreads)).toList.map fun t => (runs t).length + Real.M runs).sum

/-- **The round order**: the initial values first, then a thread's event by its record's round, its part of the round,
its thread, its position. -/
noncomputable def rank (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) (e : Real.Node runs) : Nat := match e.1 with
  | .own t i k j => 1 + enc (Nb runs) (ℓ.nctas * ℓ.nthreads) (rnd (runs t) i) (part (runs t) i k) (slot t) i k j
  | .init _ => 0
  | .unit .. => 1

/-- An event's digits are below their bounds. -/
theorem digits {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j : Nat} {x : Ev Loc} (h : ownAt runs t i k j = some x) :
    part (runs t) i k < Nb runs ∧ i < Nb runs ∧ k < Nb runs ∧ j < Nb runs := by
  obtain ⟨hk, hj⟩ := Real.bound (ownAt_mem h)
  have hi : i < (runs t).length := by
    unfold ownAt at h; cases hr : (runs t)[i]? with
    | none => simp [hr] at h
    | some r => exact (List.getElem?_eq_some_iff.1 hr).1
  have hle : (runs t).length + Real.M runs ≤
      ((Finset.univ : Finset (Fin ℓ.nctas × Fin ℓ.nthreads)).toList.map fun t => (runs t).length + Real.M runs).sum :=
    Real.le_sum (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ t)))
  have : part (runs t) i k ≤ k + 1 := by unfold part; split <;> omega
  unfold Nb; omega

theorem rank_own {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j : Nat} (h : Real.Good runs (.own t i k j)) :
    rank runs ⟨.own t i k j, h⟩ =
      1 + enc (Nb runs) (ℓ.nctas * ℓ.nthreads) (rnd (runs t) i) (part (runs t) i k) (slot t) i k j := rfl

/-- **Ranks compare as keys.** -/
theorem rank_lt {t t' : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j i' k' j' : Nat} {x x' : Ev Loc}
    (h : Real.Good runs (.own t i k j)) (h' : Real.Good runs (.own t' i' k' j')) (hx : ownAt runs t i k j = some x)
    (hx' : ownAt runs t' i' k' j' = some x') :
    rank runs ⟨.own t i k j, h⟩ < rank runs ⟨.own t' i' k' j', h'⟩ ↔
      Lex (rnd (runs t) i) (part (runs t) i k) (slot t) i k j (rnd (runs t') i') (part (runs t') i' k') (slot t') i' k' j' := by
  obtain ⟨hp, hi, hk, hj⟩ := digits runs hx
  obtain ⟨hp', hi', hk', hj'⟩ := digits runs hx'
  rw [rank_own, rank_own]
  constructor
  · intro hl; exact lex_of_enc hp' (slot_lt t') hi' hk' hj' (by omega)
  · intro hl; have := enc_lt hp (slot_lt t) hi hk hj hl; omega

end Rank

/-! ## The barrier's records as the round order reads them -/

section Bar

variable (ℓ : KLaunch) (d : KDecoded) (site : Nat → Nat → Nat → Nat)

/-- A launch's threads. -/
abbrev Th : Type := Fin ℓ.nctas × Fin ℓ.nthreads

/-- Thread `th`'s warp's word at round `m` (`Env.meet`), and its CTA's barrier word (`Env.bar`). -/
def W (th : Th ℓ) (m : Nat) : Loc := .meet th.1 (th.2 / 32) full m
def R (th : Th ℓ) : Loc := .bar th.1 0

/-- The weights of CTA `c`'s threads below `q` (`weight`). -/
def below (c q : Nat) : Nat := ∑ q' ∈ Finset.range q, weight (ℓ.env d c q')

/-- **The CTA's barrier word as the round order reads it**: its state once round `m`'s arrivals of CTA `c`'s threads
below `q` are made, in `%tid` order (`BarState.arrive`, the count omitted, 0, at the CTA's threads, `Phased.weight_sum`):
phase `m`, each result 0 (a `bar.sync`'s), and their weights toward the count. -/
def pre (c m q : Nat) : BarState := ⟨List.replicate m 0, below ℓ d c q, (0, none), 0⟩

/-- **Thread `th`'s barrier record of round `m` as the round order reads it**: at its warp's line of the round
(`site` of its CTA, its warp and the round), its warp's instance, the arrivals of its lower lanes at its warp's word,
the CTA's word once its lower threads of the round arrived (`pre`), and at the waits every participant's arrival: at the
CTA's word, round `m`'s phase completed. -/
def bar (th : Th ℓ) (m : Nat) : StepOut Loc :=
  barRec (ℓ.env d th.1 th.2) m (site th.1 (th.2 / 32) m) (KLaunch.lineIns (site th.1 (th.2 / 32) m) ℓ.nthreads (th.2 / 32))
    (.arrived (th.2 % 32))
    (.arrived ((ℓ.env d th.1 th.2).peers full)) (.bar (pre ℓ d th.1 m th.2)) (.bar ⟨List.replicate (m + 1) 0, 0, (0, none), 0⟩)

/-- **The runs' barrier records read what the round order gives.** -/
def Canon (runs : Th ℓ → List (StepOut Loc)) : Prop :=
  ∀ th m c i u0 w0 u w, barRec (ℓ.env d th.1 th.2) m c i u0 w0 u w ∈ runs th →
    barRec (ℓ.env d th.1 th.2) m c i u0 w0 u w = bar ℓ d site th m

variable {ℓ d site}

theorem pre_phase {c m q : Nat} : (pre ℓ d c m q).phase = m := by simp [pre, BarState.phase]

theorem below_succ {c q : Nat} : below ℓ d c (q + 1) = below ℓ d c q + weight (ℓ.env d c q) :=
  Finset.sum_range_succ _ _

theorem below_lt {c q q' : Nat} (h : q < q') : below ℓ d c q < below ℓ d c q' := by
  induction h with
  | refl => rw [below_succ]; have := weight_pos (ℓ.env d c q); omega
  | step _ ih => rw [below_succ]; omega

/-- A CTA's threads weigh its count (`weight_sum`). -/
theorem below_all (c : Nat) : below ℓ d c ℓ.nthreads = 32 * ((ℓ.nthreads + 31) / 32) := by
  rw [← weight_sum (ℓ := ℓ) (d := d) c, Fin.sum_univ_eq_sum_range (fun q => weight (ℓ.env d c q))]; rfl

/-- **An arrival in the round order**: thread `q`'s of round `m` takes the CTA's word from `pre … m q` to the state at
the next index (`m * nthreads + q + 1`): the next thread's of the round, or, its last, the next round's start. -/
theorem arrive_pre {c m q : Nat} (hq : q < ℓ.nthreads) :
    (pre ℓ d c m q).arrive (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d c q)) =
      some (pre ℓ d c ((m * ℓ.nthreads + q + 1) / ℓ.nthreads) ((m * ℓ.nthreads + q + 1) % ℓ.nthreads)) := by
  have hall := below_all (ℓ := ℓ) (d := d) c
  simp only [BarState.arrive, pre, eq_self_iff_true, or_true, ite_true, Option.elim_none, ite_self, ← below_succ]
  rcases Nat.lt_or_ge (q + 1) ℓ.nthreads with hlt | hge
  · rw [show m * ℓ.nthreads + q + 1 = m * ℓ.nthreads + (q + 1) by omega, key_div hlt, key_mod hlt,
      if_neg (by have := below_lt (ℓ := ℓ) (d := d) (c := c) hlt; omega)]
    simp only [Option.some.injEq, BarState.mk.injEq, true_and]
    by_cases h : below ℓ d c q = 0 <;> simp [h]
  · have he : q + 1 = ℓ.nthreads := by omega
    have hT : 0 < ℓ.nthreads := by omega
    rw [show m * ℓ.nthreads + q + 1 = (m + 1) * ℓ.nthreads + 0 by rw [Nat.succ_mul]; omega, key_div hT, key_mod hT,
      if_pos (by simp only [he, hall, le_refl])]
    simp [below, List.replicate_succ']

/-- **What an event of phased runs is**: a data event, or one of its round's barrier record's five. -/
theorem ev_cases {M : Nat → Nat} {runs : Th ℓ → List (StepOut Loc)}
    (hph : ∀ th : Th ℓ, Phased (ℓ.env d th.1 th.2) th.1 (site th.1 (th.2 / 32)) (M th.1) (runs th))
    (hcan : Canon ℓ d site runs)
    {t : Th ℓ} {i k j : Nat} {x : Ev Loc} (hx : ownAt runs t i k j = some x) :
    (part (runs t) i k = 0 ∧ k = 0 ∧ j = 0 ∧ x.Data t.1) ∨
    ((runs t)[i]? = some (bar ℓ d site t (rnd (runs t) i)) ∧ rnd (runs t) i < M t.1 ∧ part (runs t) i k = k + 1 ∧
      ((k = 0 ∧ j = 0 ∧ x = .meet (W ℓ t (rnd (runs t) i)) { site := site t.1 (t.2 / 32) (rnd (runs t) i), arg := 0 }
          (KLaunch.lineIns (site t.1 (t.2 / 32) (rnd (runs t) i)) ℓ.nthreads (t.2 / 32))) ∨
       (k = 0 ∧ j = 1 ∧ x = .acc ⟨[W ℓ t (rnd (runs t) i)], .rmw .weak .rendezvousArrive none (.arrived (t.2 % 32))⟩) ∨
       (k = 1 ∧ j = 0 ∧ x = .acc ⟨[W ℓ t (rnd (runs t) i)], .read .weak (.wait (.reached ((ℓ.env d t.1 t.2).peers full)))
          (.arrived ((ℓ.env d t.1 t.2).peers full))⟩) ∨
       (k = 2 ∧ j = 0 ∧ x = .acc ⟨[R ℓ t], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none (.bar (pre ℓ d t.1 (rnd (runs t) i) t.2))⟩) ∨
       (k = 3 ∧ j = 0 ∧ x = .acc ⟨[R ℓ t], .read (.strong .acquire .cta) (.wait (.past (rnd (runs t) i))) (.bar ⟨List.replicate (rnd (runs t) i + 1) 0, 0, (0, none), 0⟩)⟩))) := by
  unfold ownAt at hx
  cases hr : (runs t)[i]? with
  | none => simp [hr] at hx
  | some r =>
    rw [hr] at hx
    simp only [Option.bind_some] at hx
    rcases ph_cases (hph t) hr with hd | ⟨ins', u0, w0, u, w, rfl⟩
    · left
      have hb := hd.isBar
      have hp : part (runs t) i k = 0 := by simp [part, hr, hb]
      obtain ⟨-, h0 | ⟨y, hy, hyd⟩⟩ := hd
      · simp [h0] at hx
      · rw [hy] at hx
        rcases k with _ | k <;> rcases j with _ | j <;> simp at hx
        exact ⟨hp, rfl, rfl, hx ▸ hyd⟩
    · right
      have hc := hcan t _ _ _ _ _ _ _ (List.mem_of_getElem? hr)
      rw [hc] at hr hx
      refine ⟨by rw [hc], ph_rnd_bar (hph t) hr rfl, by simp [part, hr, bar, Phased.launch_bar], ?_⟩
      simp only [bar, barRec] at hx
      rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp at hx <;> subst hx <;>
        simp [W, R, KLaunch.env, Front.threadEnv, Val.phase, pre_phase]

end Bar

/-- **The source of a read of an arrival word**: where the word's writes are its initial value `F 0` and arrivals,
an arrival of index `q` holding `F (q + 1)` and ranked as its index, and the arrivals of index below `n0` are the ones
ranked before the read, the read reads `F n0`. -/
theorem count_src {Th' Cta Clu L R' : Type} [DecidableEq Th'] [Fintype Th'] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th' Cta Clu L R'}
    {runs : Th' → List (StepOut L)} {ρ : Real.Node runs → Nat} {l : L} {r w : Real.Node runs} {n0 : Nat}
    (F : Nat → Val) (idx : Real.Node runs → Nat) (hrf : (Real.X P runs ρ).rf w l r)
    (hw : ∀ w, (Real.X P runs ρ).Writes w → (Real.X P runs ρ).In w l →
      ((Real.X P runs ρ).IsInit w ∧ ρ w = 0 ∧ (Real.X P runs ρ).wv w = F 0) ∨
      (¬(Real.X P runs ρ).IsInit w ∧ (Real.X P runs ρ).wv w = F (idx w + 1) ∧ (ρ w < ρ r ↔ idx w < n0) ∧
        0 < ρ w))
    (hex : ∀ q < n0, ∃ w, (Real.X P runs ρ).Writes w ∧ (Real.X P runs ρ).In w l ∧ ¬(Real.X P runs ρ).IsInit w ∧
      idx w = q)
    (hmono : ∀ w w', (Real.X P runs ρ).Writes w → (Real.X P runs ρ).In w l → ¬(Real.X P runs ρ).IsInit w →
      (Real.X P runs ρ).Writes w' → (Real.X P runs ρ).In w' l → ¬(Real.X P runs ρ).IsInit w' → idx w < idx w' →
      ρ w < ρ w') :
    (Real.X P runs ρ).wv w = F n0 := by
  obtain ⟨-, -, -, hww, hwl, hlt, hmax⟩ := hrf
  have hnot : ∀ w, (Real.X P runs ρ).Writes w → (Real.X P runs ρ).In w l → ¬(Real.X P runs ρ).IsInit w →
      (Real.X P runs ρ).wv w = F (idx w + 1) ∧ (ρ w < ρ r ↔ idx w < n0) ∧ 0 < ρ w := fun w h1 h2 h3 =>
    ((hw w h1 h2).resolve_left fun h => h3 h.1).2
  by_cases hi : (Real.X P runs ρ).IsInit w
  · obtain ⟨-, h0, hv⟩ := (hw w hww hwl).resolve_right fun h => h.1 hi
    rw [hv]; suffices h : 0 = n0 by rw [h]
    by_contra hne
    obtain ⟨w1, h1, h2, h3, h4⟩ := hex (n0 - 1) (by omega)
    obtain ⟨-, hb, hp⟩ := hnot w1 h1 h2 h3
    have := hmax w1 h1 h2 (hb.2 (by omega)); omega
  · obtain ⟨hv, hb, -⟩ := hnot w hww hwl hi
    rw [hv]; suffices h : idx w + 1 = n0 by rw [h]
    have hq := hb.1 hlt
    by_contra hne
    obtain ⟨w1, h1, h2, h3, h4⟩ := hex (n0 - 1) (by omega)
    obtain ⟨-, hb1, -⟩ := hnot w1 h1 h2 h3
    have e1 := hmax w1 h1 h2 (hb1.2 (by omega))
    have e2 := hmono w w1 hww hwl hi h1 h2 h3 (by omega)
    omega

/-- A read of an object's state every source of which holds `v`, and which has a source, returns `v`
(`Real.returns_obj`). -/
theorem returns_obj {I : Ids} [I.One] {E : Type} {G : Exec I E} {src : E → I.Loc → Prop} {fp : List I.Loc} {v : Val}
    (hv : ∀ w l, src w l → G.wv w = v) (hobj : v.obj = true) {l₀ : I.Loc} (h₀ : ∃ w, src w l₀) : G.Returns src fp v := by
  obtain ⟨w₀, hw₀⟩ := h₀
  rw [← hv w₀ l₀ hw₀] at hobj ⊢; exact Real.returns_obj hw₀ hobj

/-! ## The execution at the round order -/

/-- An arrival's index at its warp's word, its lane; at its CTA's word, the arrivals the round order makes there
before it: every thread's of each earlier round, then its round's of the threads below its `%tid`. -/
def idxW {ℓ : KLaunch} {runs : Th ℓ → List (StepOut Loc)} (e : Real.Node runs) : Nat := match e.1 with
  | .own t _ _ _ => (t.2 : Nat) % 32
  | _ => 0
def idxR {ℓ : KLaunch} {runs : Th ℓ → List (StepOut Loc)} (e : Real.Node runs) : Nat := match e.1 with
  | .own t i _ _ => rnd (runs t) i * ℓ.nthreads + t.2
  | _ => 0

section Exec

variable {ℓ : KLaunch} {d : KDecoded} {site : Nat → Nat → Nat → Nat} {M : Nat → Nat} {runs : Th ℓ → List (StepOut Loc)}
  (hph : ∀ th : Th ℓ, Phased (ℓ.env d th.1 th.2) th.1 (site th.1 (th.2 / 32)) (M th.1) (runs th))
  (hcan : Canon ℓ d site runs)
include hph hcan

set_option quotPrecheck false in
local notation "𝕏" => Real.X (ℓ.prog d) runs (rank runs)

/-- Phased records start no unit. -/
theorem units : ∀ t, ∀ r ∈ runs t, r.unit = [] := by
  intro t r hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  rcases ph_cases (hph t) hi with ⟨h, -⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact h
  · rfl

/-- Program order within a thread is the round order's. -/
theorem po_lex {t : Th ℓ} {i k j i' k' j' : Nat} {x x' : Ev Loc} (hx : ownAt runs t i k j = some x)
    (hx' : ownAt runs t i' k' j' = some x') (hor : i < i' ∨ (i = i' ∧ k < k')) :
    Lex (rnd (runs t) i) (part (runs t) i k) (slot t) i k j (rnd (runs t) i') (part (runs t) i' k') (slot t) i' k' j' := by
  rcases hor with hlt | ⟨rfl, hlt⟩
  · have hm := Phased.rnd_mono (runs t) hlt.le
    rcases ev_cases hph hcan hx with ⟨hpa, -, -, -⟩ | ⟨hra, -, hpa, -⟩
    · unfold Lex; omega
    · have := Phased.rnd_lt hra (Phased.launch_bar ..) hlt; unfold Lex; omega
  · rcases ev_cases hph hcan hx with ⟨hpa, hka, -, -⟩ | ⟨hra, -, hpa, -⟩ <;>
      rcases ev_cases hph hcan hx' with ⟨hpb, hkb, -, -⟩ | ⟨hrb, -, hpb, -⟩ <;> unfold Lex <;> omega

/-- **The round order follows program order.** -/
theorem rank_po : ∀ a b, (𝕏).po a b → rank runs a < rank runs b := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨t, r, r', k, k', x, y, hea, heb, hor⟩
  cases a with
  | unit _ _ _ => exact absurd ha (Real.not_unit (units hph hcan))
  | init l => cases hea
  | own ta ia ka ja =>
    cases b with
    | unit _ _ _ => exact absurd hb (Real.not_unit (units hph hcan))
    | init l => cases heb
    | own tb ib kb jb =>
      obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨xb, hxb⟩ := Option.isSome_iff_exists.1 hb
      rw [Real.ev_own ha hxa] at hea; rw [Real.ev_own hb hxb] at heb
      simp only [Event.own.injEq] at hea heb
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hea
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heb
      have hor' : ia < ib ∨ (ia = ib ∧ ka < kb) := by simpa [Real.X, Real.On, Real.G0] using hor
      exact (rank_lt runs ha hb hxa hxb).2 (po_lex hph hcan hxa hxb hor')

/-- **The round order tells events apart.** -/
theorem rank_ne : ∀ a b, (𝕏).Overlap a b → a ≠ b → rank runs a ≠ rank runs b := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨l, hla, hlb⟩ hne heq
  cases a with
  | unit _ _ _ => exact absurd ha (Real.not_unit (units hph hcan))
  | init la =>
    cases b with
    | unit _ _ _ => exact absurd hb (Real.not_unit (units hph hcan))
    | init lb => obtain rfl := Real.fp_init hla; obtain rfl := Real.fp_init hlb; exact hne rfl
    | own _ _ _ _ => simp only [rank] at heq; omega
  | own t i k j =>
    cases b with
    | unit _ _ _ => exact absurd hb (Real.not_unit (units hph hcan))
    | init lb => simp only [rank] at heq; omega
    | own t' i' k' j' =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨hp, hi, hk, hj⟩ := digits runs hx
      obtain ⟨hp', hi', hk', hj'⟩ := digits runs hx'
      rw [rank_own, rank_own] at heq
      obtain ⟨-, -, hs, rfl, rfl, rfl⟩ := enc_inj (a := rnd (runs t) i) (a' := rnd (runs t') i') hp (slot_lt t) hi hk hj
        hp' (slot_lt t') hi' hk' hj' (by omega)
      obtain rfl := slot_inj hs
      exact hne rfl

omit hph hcan in
theorem rank_pos : ∀ e, ¬(𝕏).IsInit e → 0 < rank runs e := by
  rintro ⟨n, h⟩ hi
  cases n with
  | init l => exact absurd ⟨l, _, rfl⟩ hi
  | own _ _ _ _ => simp only [rank]; omega
  | unit _ _ _ => exact Nat.one_pos

/-- No event is a `fence.sc`. -/
theorem no_sc : ∀ e, ¬(𝕏).ScFence e := by
  rintro ⟨n, h⟩ ⟨t, r, k, sc, hf⟩
  cases n with
  | init l => cases hf
  | unit _ _ _ => exact absurd h (Real.not_unit (units hph hcan))
  | own t i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    rw [Real.ev_own h hx] at hf
    simp only [Event.own.injEq] at hf
    obtain ⟨-, -, -, rfl⟩ := hf
    rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨-, -, -, ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩⟩
    · exact hd
    all_goals cases h'

/-- **Every wait answers**: it reads every participant's arrival. -/
theorem exit_conds : (𝕏).WaitsSatisfied := by
  rintro ⟨n, h⟩ a ha hbl
  cases n with
  | init l => cases ha
  | unit _ _ _ => exact absurd h (Real.not_unit (units hph hcan))
  | own t i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    have hev := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) h hx
    rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨-, -, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
    · exfalso
      cases x with
      | acc a' =>
        obtain ⟨fp, a'⟩ := a'
        simp [Exec.acc?, hev] at ha <;> subst ha
        rcases hd.2 with ⟨s, v, rfl⟩ | ⟨s, v, rfl⟩ | ⟨v, rfl⟩ <;> simp [Op.blocks] at hbl
      | _ => simp [Exec.acc?, hev] at ha
    all_goals (simp [Exec.acc?, hev] at ha <;> subst ha)
    all_goals simp [Op.blocks, Op.answers, Cond.eval] at hbl ⊢

/-- **The runs meet their instances** (`Prog.Met`): round `m`'s instance at a warp holds the offer of each lane its CTA
holds there, the round's line. -/
theorem met : (ℓ.prog d).Met runs := by
  intro t i k j l x y hx q o
  rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨-, hm, -, ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩⟩
  · exact (hd : False).elim
  rotate_left
  · cases h'
  · cases h'
  · cases h'
  · cases h'
  obtain ⟨rfl, rfl, rfl⟩ := Ev.meet.inj h'
  constructor
  · intro hq
    simp only [KLaunch.lineIns] at hq
    split at hq
    · rename_i hlt
      obtain rfl := Option.some.inj hq
      let t' : Th ℓ := (t.1, ⟨32 * (t.2 / 32) + q, hlt⟩)
      obtain ⟨i', ins', u0, w0, u, w, hr', hrnd'⟩ := ph_bar_at (hph t') hm
      have hr'' : (runs t')[i']? = some (bar ℓ d site t' (rnd (runs t) i)) := by
        rw [hr', hcan t' _ _ _ _ _ _ _ (List.mem_of_getElem? hr')]
      refine ⟨t', i', 0, 0, KLaunch.lineIns (site t.1 (t.2 / 32) (rnd (runs t) i)) ℓ.nthreads ((t'.2 : Nat) / 32), ?_, ?_⟩
      · have h32 : (32 * ((t.2 : Nat) / 32) + q) / 32 = t.2 / 32 := by omega
        simp [ownAt, hr'', bar, barRec, W, KLaunch.env, Front.threadEnv, t', h32]
      · simp [KLaunch.prog, Env.lane, KLaunch.env, Front.threadEnv, t', Fin.ext_iff]
    · cases hq
  · rintro ⟨t', i', k', j', y', hx', hl⟩
    rcases ev_cases hph hcan hx' with ⟨-, -, -, hd⟩ | ⟨-, -, -, ⟨-, -, h''⟩ | ⟨-, -, h''⟩ | ⟨-, -, h''⟩ | ⟨-, -, h''⟩ | ⟨-, -, h''⟩⟩
    · exact (hd : False).elim
    rotate_left
    · cases h''
    · cases h''
    · cases h''
    · cases h''
    simp only [Ev.meet.injEq, W, Loc.meet.injEq] at h''
    obtain ⟨⟨h1, h2, -, h3⟩, rfl, -⟩ := h''
    have hlane : (t'.2 : Nat) % 32 = q := by simpa [KLaunch.prog, Env.lane, KLaunch.env, Front.threadEnv, Fin.ext_iff] using hl
    have := t'.2.isLt
    simp only [KLaunch.lineIns]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h3, h1, h2]

/-- Thread `t`'s barrier record of round `m` holds its arrivals at its warp's word and at its CTA's. -/
theorem warr {t : Th ℓ} {i m : Nat} (hr : (runs t)[i]? = some (bar ℓ d site t m)) :
    ownAt runs t i 0 1 = some (.acc ⟨[W ℓ t m], .rmw .weak .rendezvousArrive none (.arrived (t.2 % 32))⟩) := by
  simp [ownAt, hr, bar, barRec, W, KLaunch.env, Front.threadEnv]

theorem rarr {t : Th ℓ} {i m : Nat} (hr : (runs t)[i]? = some (bar ℓ d site t m)) :
    ownAt runs t i 2 0 = some (.acc ⟨[R ℓ t], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none (.bar (pre ℓ d t.1 m t.2))⟩) := by
  simp [ownAt, hr, bar, barRec, R, KLaunch.env, Front.threadEnv]

/-- Every thread's barrier record of every round below its CTA's `M`. -/
theorem bar_node (t : Th ℓ) {m : Nat} (hm : m < M t.1) :
    ∃ i, (runs t)[i]? = some (bar ℓ d site t m) ∧ rnd (runs t) i = m := by
  obtain ⟨i, ins', u0, w0, u, w, hr, hrnd⟩ := ph_bar_at (hph t) hm
  exact ⟨i, by rw [hr, hcan t _ _ _ _ _ _ _ (List.mem_of_getElem? hr)], hrnd⟩

/-- **What writes a warp's word**: its initial value, or a lane's arrival at its round's barrier. -/
theorem write_W {t : Th ℓ} {m : Nat} {w : Real.Node runs} (hw : (𝕏).Writes w) (hl : (𝕏).In w (W ℓ t m)) :
    ((𝕏).IsInit w ∧ rank runs w = 0 ∧ (𝕏).wv w = .arrived 0) ∨
    ∃ t' i' h, w = ⟨.own t' i' 0 1, h⟩ ∧ (t'.1 : Nat) = t.1 ∧ (t'.2 : Nat) / 32 = t.2 / 32 ∧
      (runs t')[i']? = some (bar ℓ d site t' m) ∧ rnd (runs t') i' = m := by
  obtain ⟨n, hn⟩ := w
  cases n with
  | unit _ _ _ => exact absurd hn (Real.not_unit (units hph hcan))
  | init l0 =>
    obtain rfl := Real.fp_init hl
    exact .inl ⟨⟨_, _, rfl⟩, rfl, by simp [Exec.wv, Real.X, Real.On, Real.G0, Real.ev, KLaunch.prog, KLaunch.init, Loc.init, W, Exec.acc?]⟩
  | own t' i' k' j' =>
    right
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    have hev := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) hn hx
    have hin : W ℓ t m ∈ x.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨hr, -, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨p, hp⟩ := hd.bytes _ hin; simp [W, R] at hp
    · simp [Exec.Writes, Exec.acc?, hev] at hw
    · simp only [Ev.fp, List.mem_singleton, W, Loc.meet.injEq] at hin
      obtain ⟨h1, h2, -, h3⟩ := hin
      exact ⟨t', i', hn, rfl, h1.symm, h2.symm, h3 ▸ hr, h3.symm⟩
    · simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw
    · simp [Ev.fp, W, R] at hin
    · simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw

/-- **What writes the CTA's word**: its initial value, or a thread's arrival there, at some round. -/
theorem write_R {t : Th ℓ} {w : Real.Node runs} (hw : (𝕏).Writes w) (hl : (𝕏).In w (R ℓ t)) :
    ((𝕏).IsInit w ∧ rank runs w = 0 ∧ (𝕏).wv w = .bar ⟨[], 0, (0, none), 0⟩) ∨
    ∃ t' i' h, w = ⟨.own t' i' 2 0, h⟩ ∧ (t'.1 : Nat) = t.1 ∧
      (runs t')[i']? = some (bar ℓ d site t' (rnd (runs t') i')) ∧ rnd (runs t') i' < M t'.1 := by
  obtain ⟨n, hn⟩ := w
  cases n with
  | unit _ _ _ => exact absurd hn (Real.not_unit (units hph hcan))
  | init l0 =>
    obtain rfl := Real.fp_init hl
    exact .inl ⟨⟨_, _, rfl⟩, rfl, by simp [Exec.wv, Real.X, Real.On, Real.G0, Real.ev, KLaunch.prog, KLaunch.init, Loc.init, R, Exec.acc?]⟩
  | own t' i' k' j' =>
    right
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    have hev := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) hn hx
    have hin : R ℓ t ∈ x.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨hr, hm, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨p, hp⟩ := hd.bytes _ hin; simp [W, R] at hp
    · simp [Exec.Writes, Exec.acc?, hev] at hw
    · simp [Ev.fp, W, R] at hin
    · simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw
    · simp only [Ev.fp, List.mem_singleton, R, Loc.bar.injEq] at hin
      exact ⟨t', i', hn, rfl, hin.1.symm, hr, hm⟩
    · simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw

/-- The arrival of lane `q` of a warp at its word, where the CTA holds it. -/
theorem W_hex {t : Th ℓ} {m q : Nat} (hm : m < M t.1) (hq : 32 * ((t.2 : Nat) / 32) + q < ℓ.nthreads) (hq32 : q < 32) :
    ∃ w, (𝕏).Writes w ∧ (𝕏).In w (W ℓ t m) ∧ ¬(𝕏).IsInit w ∧ idxW w = q := by
  let t'' : Th ℓ := (t.1, ⟨32 * ((t.2 : Nat) / 32) + q, hq⟩)
  obtain ⟨i'', hr'', -⟩ := bar_node hph hcan t'' hm
  have hx'' := warr hph hcan hr''
  have hg : Real.Good runs (.own t'' i'' 0 1) := by simp [Real.Good, hx'']
  have hev'' := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) hg hx''
  have h32 : (32 * ((t.2 : Nat) / 32) + q) / 32 = t.2 / 32 := by omega
  refine ⟨⟨.own t'' i'' 0 1, hg⟩, by simp [Exec.Writes, Exec.acc?, hev'', Op.writes], ?_, not_init_own hev'', ?_⟩
  · simp [Exec.In, Exec.fp, hev'', Ev.fp, W, t'', h32]
  · simp only [idxW, t'']; omega

/-- The arrival of index `k` at the CTA's word, below its rounds' arrivals (`idxR`). -/
theorem R_hex {t : Th ℓ} {k : Nat} (hk : k < M t.1 * ℓ.nthreads) :
    ∃ w, (𝕏).Writes w ∧ (𝕏).In w (R ℓ t) ∧ ¬(𝕏).IsInit w ∧ idxR w = k := by
  have hT : 0 < ℓ.nthreads := Nat.pos_of_ne_zero fun h => by have := t.2.isLt; omega
  let t'' : Th ℓ := (t.1, ⟨k % ℓ.nthreads, Nat.mod_lt _ hT⟩)
  obtain ⟨i'', hr'', hrnd⟩ := bar_node hph hcan t'' (m := k / ℓ.nthreads) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  have hx'' := rarr hph hcan hr''
  have hg : Real.Good runs (.own t'' i'' 2 0) := by simp [Real.Good, hx'']
  have hev'' := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) hg hx''
  refine ⟨⟨.own t'' i'' 2 0, hg⟩, by simp [Exec.Writes, Exec.acc?, hev'', Op.writes], ?_, not_init_own hev'', ?_⟩
  · simp [Exec.In, Exec.fp, hev'', Ev.fp, R, t'']
  · simp only [idxR, hrnd, t'']; exact Nat.div_add_mod' k ℓ.nthreads

/-- Arrivals at a warp's word rank as their lanes. -/
theorem W_mono {t : Th ℓ} {m : Nat} : ∀ w w', (𝕏).Writes w → (𝕏).In w (W ℓ t m) → ¬(𝕏).IsInit w →
    (𝕏).Writes w' → (𝕏).In w' (W ℓ t m) → ¬(𝕏).IsInit w' → idxW w < idxW w' → rank runs w < rank runs w' := by
  intro w w' hw hwl hwi hw' hwl' hwi' hidx
  rcases write_W hph hcan hw hwl with h0 | ⟨t1, i1, h1', rfl, a1, b1, hr1, hrnd1⟩
  · exact absurd h0.1 hwi
  rcases write_W hph hcan hw' hwl' with h0 | ⟨t2, i2, h2', rfl, a2, b2, hr2, hrnd2⟩
  · exact absurd h0.1 hwi'
  rw [rank_lt runs h1' h2' (warr hph hcan hr1) (warr hph hcan hr2)]
  have hp1 : part (runs t1) i1 0 = 1 := by simp [part, hr1, bar, Phased.launch_bar]
  have hp2 : part (runs t2) i2 0 = 1 := by simp [part, hr2, bar, Phased.launch_bar]
  simp only [idxW] at hidx
  exact .inr ⟨by rw [hrnd1, hrnd2], .inr ⟨by rw [hp1, hp2], .inl (by simp only [slot, a1, a2]; omega)⟩⟩

/-- Arrivals at the CTA's word rank as their indices. -/
theorem R_mono {t : Th ℓ} : ∀ w w', (𝕏).Writes w → (𝕏).In w (R ℓ t) → ¬(𝕏).IsInit w →
    (𝕏).Writes w' → (𝕏).In w' (R ℓ t) → ¬(𝕏).IsInit w' → idxR w < idxR w' → rank runs w < rank runs w' := by
  intro w w' hw hwl hwi hw' hwl' hwi' hidx
  rcases write_R hph hcan hw hwl with h0 | ⟨t1, i1, h1', rfl, a1, hr1, -⟩
  · exact absurd h0.1 hwi
  rcases write_R hph hcan hw' hwl' with h0 | ⟨t2, i2, h2', rfl, a2, hr2, -⟩
  · exact absurd h0.1 hwi'
  rw [rank_lt runs h1' h2' (rarr hph hcan hr1) (rarr hph hcan hr2)]
  have hp1 : part (runs t1) i1 2 = 3 := by simp [part, hr1, bar, Phased.launch_bar]
  have hp2 : part (runs t2) i2 2 = 3 := by simp [part, hr2, bar, Phased.launch_bar]
  simp only [idxR] at hidx
  rw [key_lt t1.2.isLt t2.2.isLt] at hidx
  rw [hp1, hp2, lex_round fun ha hs => by
    obtain rfl := slot_inj hs; exact Phased.bar_unique hr1 hr2 (Phased.launch_bar ..) (Phased.launch_bar ..) ha]
  rcases hidx with h | ⟨he, h⟩
  · exact .inl h
  · exact .inr ⟨he, by simp only [slot, a1, a2]; omega⟩

/-- **Every read returns what its sources wrote**, where every read of bytes does: each arrival its word's count of
the arrivals ranked before it, each wait every participant's. -/
theorem returns
    (hret : ∀ r, (𝕏).Reads r → ¬(𝕏).IsInit r → (∀ l ∈ (𝕏).fp r, ∃ p, l.ByteAt p) →
      (𝕏).Returns (fun w l => (𝕏).rf w l r) ((𝕏).fp r) ((𝕏).rv r)) :
    ∀ r, (𝕏).Reads r → ¬(𝕏).IsInit r → (𝕏).Returns (fun w l => (𝕏).rf w l r) ((𝕏).fp r) ((𝕏).rv r) := by
  rintro ⟨n, h⟩ hrd hi
  cases n with
  | init l => exact absurd ⟨l, _, rfl⟩ hi
  | unit _ _ _ => exact absurd h (Real.not_unit (units hph hcan))
  | own t i k j =>
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  have hev := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) h hx
  have htot := Real.rf_total (P := ℓ.prog d) (ρ := rank runs) (fun _ => rfl) rank_pos
  have ht := t.2.isLt
  have hpe := Phased.peers_eq (ℓ := ℓ) (d := d) t.1 t.2
  rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨hr, hm, hp, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact hret _ hrd hi (by simpa [Exec.fp, hev] using hd.bytes)
  · simp [Exec.Reads, Exec.acc?, hev] at hrd
  all_goals
    set m := rnd (runs t) i with hmdef
  · -- a warp arrival: its lane's count
    have hfp : (𝕏).fp ⟨.own t i 0 1, h⟩ = [W ℓ t m] := by simp [Exec.fp, hev, Ev.fp]
    rw [hfp, show (𝕏).rv ⟨.own t i 0 1, h⟩ = .arrived (t.2 % 32) by simp [Exec.rv, hev, Op.rv?, Exec.acc?]]
    refine returns_obj (l₀ := W ℓ t m) (fun w l hrf => ?_) rfl (htot _ _ hrd hi (by simp [Exec.In, hfp]))
    have hl : l = W ℓ t m := by
      have : (𝕏).In ⟨.own t i 0 1, h⟩ l := hrf.2.2.1; simpa [Exec.In, hfp] using this
    subst hl
    refine count_src Val.arrived idxW hrf (fun w hw hwl => ?_) (fun q hq => W_hex hph hcan hm (by omega) (by omega))
      (W_mono hph hcan)
    rcases write_W hph hcan hw hwl with h0 | ⟨t', i', h', rfl, h1, h2, hr', hrnd'⟩
    · exact .inl h0
    have hev' := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) h' (warr hph hcan hr')
    refine .inr ⟨not_init_own hev', by simp [Exec.wv, hev', Upd.eval, idxW, Exec.acc?], ?_, rank_pos _ (not_init_own hev')⟩
    rw [rank_lt runs h' h (warr hph hcan hr') hx]
    have hp' : part (runs t') i' 0 = 1 := by simp [part, hr', bar, Phased.launch_bar]
    rw [← hmdef, hrnd', hp', show part (runs t) i 0 = 1 from hp, lex_slot fun hs => ?_]
    · simp only [slot, h1, idxW]; omega
    obtain rfl := slot_inj hs
    exact Phased.bar_unique hr' hr (Phased.launch_bar ..) (Phased.launch_bar ..) (by rw [hrnd'])
  · -- a warp wait: every lane's arrival
    have hfp : (𝕏).fp ⟨.own t i 1 0, h⟩ = [W ℓ t m] := by simp [Exec.fp, hev, Ev.fp]
    rw [hfp, show (𝕏).rv ⟨.own t i 1 0, h⟩ = .arrived ((ℓ.env d t.1 t.2).peers full) by simp [Exec.rv, hev, Op.rv?, Exec.acc?]]
    refine returns_obj (l₀ := W ℓ t m) (fun w l hrf => ?_) rfl (htot _ _ hrd hi (by simp [Exec.In, hfp]))
    have hl : l = W ℓ t m := by
      have : (𝕏).In ⟨.own t i 1 0, h⟩ l := hrf.2.2.1; simpa [Exec.In, hfp] using this
    subst hl
    rw [hpe]
    refine count_src Val.arrived idxW hrf (fun w hw hwl => ?_) (fun q hq => W_hex hph hcan hm (by omega) (by omega))
      (W_mono hph hcan)
    rcases write_W hph hcan hw hwl with h0 | ⟨t', i', h', rfl, h1, h2, hr', hrnd'⟩
    · exact .inl h0
    have hev' := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) h' (warr hph hcan hr')
    refine .inr ⟨not_init_own hev', by simp [Exec.wv, hev', Upd.eval, idxW, Exec.acc?], ?_, rank_pos _ (not_init_own hev')⟩
    rw [rank_lt runs h' h (warr hph hcan hr') hx]
    have hp' : part (runs t') i' 0 = 1 := by simp [part, hr', bar, Phased.launch_bar]
    have ht' := t'.2.isLt
    simp only [Lex, slot, h1, hrnd', hp, hp', idxW]
    constructor <;> intro <;> omega
  · -- an arrival at the CTA's word: the state after the arrivals ranked before it
    have hfp : (𝕏).fp ⟨.own t i 2 0, h⟩ = [R ℓ t] := by simp [Exec.fp, hev, Ev.fp]
    rw [hfp, show (𝕏).rv ⟨.own t i 2 0, h⟩ = .bar (pre ℓ d t.1 m t.2) by simp [Exec.rv, hev, Op.rv?, Exec.acc?]]
    refine returns_obj (l₀ := R ℓ t) (fun w l hrf => ?_) rfl (htot _ _ hrd hi (by simp [Exec.In, hfp]))
    have hl : l = R ℓ t := by
      have : (𝕏).In ⟨.own t i 2 0, h⟩ l := hrf.2.2.1; simpa [Exec.In, hfp] using this
    subst hl
    rw [show pre ℓ d t.1 m t.2 = pre ℓ d t.1 ((m * ℓ.nthreads + t.2) / ℓ.nthreads) ((m * ℓ.nthreads + t.2) % ℓ.nthreads)
      by rw [key_div ht, key_mod ht]]
    refine count_src (n0 := m * ℓ.nthreads + t.2) (fun k => .bar (pre ℓ d t.1 (k / ℓ.nthreads) (k % ℓ.nthreads))) idxR
      hrf (fun w hw hwl => ?_) (fun q hq => R_hex hph hcan (by have := key_bound ht hm; omega)) (R_mono hph hcan)
    rcases write_R hph hcan hw hwl with h0 | ⟨t', i', h', rfl, h1, hr', -⟩
    · exact .inl ⟨h0.1, h0.2.1, by rw [h0.2.2]; simp [pre, below]⟩
    have hev' := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) h' (rarr hph hcan hr')
    refine .inr ⟨not_init_own hev', by simp [Exec.wv, hev', Upd.eval, arrive_pre t'.2.isLt, idxR, h1, Exec.acc?], ?_,
      rank_pos _ (not_init_own hev')⟩
    rw [rank_lt runs h' h (rarr hph hcan hr') hx]
    have hp' : part (runs t') i' 2 = 3 := by simp [part, hr', bar, Phased.launch_bar]
    rw [← hmdef, hp', show part (runs t) i 2 = 3 from hp, lex_round fun ha hs => ?_,
      show idxR (runs := runs) ⟨.own t' i' 2 0, h'⟩ = rnd (runs t') i' * ℓ.nthreads + t'.2 from rfl,
      key_lt t'.2.isLt ht]
    · simp only [slot, h1]
      constructor <;> intro <;> omega
    obtain rfl := slot_inj hs
    exact Phased.bar_unique hr' hr (Phased.launch_bar ..) (Phased.launch_bar ..) (ha.trans hmdef)
  · -- a wait at the CTA's word: its round's phase completed, every thread's arrival of the round ranked before it
    have hfp : (𝕏).fp ⟨.own t i 3 0, h⟩ = [R ℓ t] := by simp [Exec.fp, hev, Ev.fp]
    rw [hfp, show (𝕏).rv ⟨.own t i 3 0, h⟩ = .bar ⟨List.replicate (m + 1) 0, 0, (0, none), 0⟩ by simp [Exec.rv, hev, Op.rv?, Exec.acc?]]
    refine returns_obj (l₀ := R ℓ t) (fun w l hrf => ?_) rfl (htot _ _ hrd hi (by simp [Exec.In, hfp]))
    have hl : l = R ℓ t := by
      have : (𝕏).In ⟨.own t i 3 0, h⟩ l := hrf.2.2.1; simpa [Exec.In, hfp] using this
    subst hl
    have hT : 0 < ℓ.nthreads := by omega
    rw [show (⟨List.replicate (m + 1) 0, 0, (0, none), 0⟩ : BarState) = pre ℓ d t.1 (((m + 1) * ℓ.nthreads + 0) / ℓ.nthreads)
      (((m + 1) * ℓ.nthreads + 0) % ℓ.nthreads) by rw [key_div hT, key_mod hT]; simp [pre, below]]
    refine count_src (n0 := (m + 1) * ℓ.nthreads + 0) (fun k => .bar (pre ℓ d t.1 (k / ℓ.nthreads) (k % ℓ.nthreads)))
      idxR hrf (fun w hw hwl => ?_) (fun q hq => R_hex hph hcan (by
        have : (m + 1) * ℓ.nthreads ≤ M t.1 * ℓ.nthreads := Nat.mul_le_mul_right _ hm
        omega))
      (R_mono hph hcan)
    rcases write_R hph hcan hw hwl with h0 | ⟨t', i', h', rfl, h1, hr', -⟩
    · exact .inl ⟨h0.1, h0.2.1, by rw [h0.2.2]; simp [pre, below]⟩
    have hev' := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) h' (rarr hph hcan hr')
    refine .inr ⟨not_init_own hev', by simp [Exec.wv, hev', Upd.eval, arrive_pre t'.2.isLt, idxR, h1, Exec.acc?], ?_,
      rank_pos _ (not_init_own hev')⟩
    have hp' : part (runs t') i' 2 = 3 := by simp [part, hr', bar, Phased.launch_bar]
    rw [rank_lt runs h' h (rarr hph hcan hr') hx, ← hmdef, hp', show part (runs t) i 3 = 4 from hp,
      show idxR (runs := runs) ⟨.own t' i' 2 0, h'⟩ = rnd (runs t') i' * ℓ.nthreads + t'.2 from rfl,
      key_lt t'.2.isLt hT]
    unfold Lex
    constructor <;> intro <;> omega

/-- **A barrier kernel's run is realized**, for every launch and every code: runs in rounds of `bar.sync 0`, every
thread of CTA `c` making `M c` barriers, each warp's at its line `site c w m` of round `m` (`Phased`), whose barrier
records read what the round order gives (`Canon`) and whose every read of bytes returns, at the round order, what its
sources wrote, meet their instances (`Prog.Met`) and have an admitted execution, `Real.X` at the round order (`rank`).
That the runs are complete, and so finished, is the author's (`Prog.Complete`, from each thread's progress). -/
theorem realizable
    (hret : ∀ r, (𝕏).Reads r → ¬(𝕏).IsInit r → (∀ l ∈ (𝕏).fp r, ∃ p, l.ByteAt p) →
      (𝕏).Returns (fun w l => (𝕏).rf w l r) ((𝕏).fp r) ((𝕏).rv r)) :
    (ℓ.prog d).Met runs ∧ (ℓ.prog d).Executes runs (𝕏) ∧ (𝕏).Admitted :=
  ⟨met hph hcan, Real.executes (fun t r hr => StepOut.Closed.of_nil (units hph hcan t r hr)) _,
    Real.admitted (fun _ => rfl) rank_pos (rank_ne hph hcan) (rank_po hph hcan) (Real.units_none (units hph hcan))
      (no_sc hph hcan) (exit_conds hph hcan)
      (returns hph hcan hret)⟩

/-! ## A broken copy's race -/

/-- An event touching a byte is a data event. -/
theorem data_of_byte {t : Th ℓ} {i k j : Nat} {x : Ev Loc} (hx : ownAt runs t i k j = some x) {l : Loc}
    {p : Option (Nat × Option Nat)} (hbyte : l.ByteAt p) (hl : l ∈ x.fp) : part (runs t) i k = 0 ∧ x.Data t.1 := by
  rcases ev_cases hph hcan hx with ⟨hp, -, -, hd⟩ | ⟨-, -, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩
  · exact ⟨hp, hd⟩
  all_goals simp only [Ev.fp, List.mem_singleton] at hl; subst hl; simp [W, R] at hbyte

/-- No event is a fresh mbarrier's. -/
theorem no_fresh : ∀ e, ¬(𝕏).IsMbarInit e := by
  rintro ⟨n, hg⟩ ⟨t, r, k, fp, c, he⟩
  cases n with
  | unit _ _ _ => exact absurd hg (Real.not_unit (units hph hcan))
  | init l => cases he
  | own t' i' k' j' =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
    rw [Real.ev_own hg hx] at he
    obtain ⟨-, -, -, rfl⟩ := Event.own.inj he
    rcases ev_cases hph hcan hx with ⟨-, -, -, -, ⟨s, v, h⟩ | ⟨s, n, h⟩ | ⟨v, h⟩⟩ | ⟨-, -, -, ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ <;> cases h

theorem no_after : ∀ e, (𝕏).tcAfterFence e = false := by
  rintro ⟨n, hg⟩
  by_contra ha
  obtain ⟨t, r, k, he⟩ : ∃ t r k, (𝕏).ev ⟨n, hg⟩ = .own t r k (.fence .tcAfter) := by
    unfold Exec.tcAfterFence at ha
    split at ha <;> simp_all
  cases n with
  | unit _ _ _ => exact absurd hg (Real.not_unit (units hph hcan))
  | init l => cases he
  | own t' i' k' j' =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
    rw [Real.ev_own hg hx] at he
    obtain ⟨-, -, -, rfl⟩ := Event.own.inj he
    rcases ev_cases hph hcan hx with ⟨-, -, -, -, ⟨s, v, h⟩ | ⟨s, n, h⟩ | ⟨v, h⟩⟩ | ⟨-, -, -, ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ <;> cases h

theorem no_grant : ∀ e s, ¬(𝕏).Joins e s := by
  rintro ⟨n, hg⟩ s ⟨hu, -, -, -, -, t, r, k, -, a, -, he, -⟩
  cases n with
  | unit _ _ _ => exact absurd hg (Real.not_unit (units hph hcan))
  | init l => cases he
  | own t' i' k' j' =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
    simp only [Exec.upd?, Exec.acc?, Real.ev_own hg hx] at hu
    rcases ev_cases hph hcan hx with ⟨-, -, -, hd⟩ | ⟨-, -, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩⟩
    · cases x with
      | acc c =>
        obtain ⟨fp, a⟩ := c
        rcases hd.2 with ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩ <;> simp at hu
      | _ => first | simp at hu | simp [Ev.Data] at hd
    all_goals simp at hu

/-- An observation ranks after what it observes (`Gen.Latest`). -/
theorem obs_rank {w r : Real.Node runs} (h : (𝕏).Obs w r) : rank runs w < rank runs r := by
  rcases h with h | ⟨h, -⟩
  · induction h with
    | single hh => exact hh.1.1.elim fun _ hrf => hrf.2.2.2.2.2.1
    | tail _ hh ih => exact hh.1.1.elim fun _ hrf => by have := hrf.2.2.2.2.2.1; omega
  · induction h with
    | single hh => exact hh.1.1.elim fun _ hrf => hrf.2.2.2.2.2.1
    | tail _ hh ih => exact hh.1.1.elim fun _ hrf => by have := hrf.2.2.2.2.2.1; omega

/-- **Causality reaches a thread's data of round `m` from no other thread of that or a later round, nor another CTA**,
where every access of bytes is weak: from thread `ta`'s data event to thread `tb`'s of round `m`, `tb ≠ ta`, `ta` in
another CTA or `ta`'s event of a round from `m` on. Backwards from `tb`'s event, base causality stays in its CTA's
earlier rounds and in `tb`'s data of round `m` (a round's wait acquires only arrivals its acquire ranks after, of its
round or earlier, `Sync`, `obs_rank`); an observation from a weak access stays in its thread (`MorallyStrong`) and ranks
after it (`Gen.Latest`). -/
theorem unordered (hweak : ∀ e, (∀ l ∈ (𝕏).fp e, ∃ p, l.ByteAt p) → (𝕏).strong e = false)
    {a b : Real.Node runs} {ta tb : Th ℓ} {ia ib ka kb : Nat} {xa xb : Ev Loc}
    (ha : (𝕏).ev a = .own ta (ta, ia) ka xa) (hb : (𝕏).ev b = .own tb (tb, ib) kb xb) (hda : xa.Data ta.1)
    (hdb : xb.Data tb.1) (hne : ta ≠ tb) (hm : ta.1 ≠ tb.1 ∨ rnd (runs tb) ib ≤ rnd (runs ta) ia) : ¬(𝕏).Cause a b := by
  obtain ⟨ja, hga, rfl, hxa⟩ := Real.node ha
  obtain ⟨jb, hgb, rfl, hxb⟩ := Real.node hb
  -- the events of `tb`'s CTA's earlier rounds, and `tb`'s data of its round
  let T : Real.Node runs → Prop := fun e => match e.1 with
    | .own t i k _ => (t.1 = tb.1 ∧ rnd (runs t) i < rnd (runs tb) ib) ∨
        (t = tb ∧ rnd (runs t) i = rnd (runs tb) ib ∧ part (runs t) i k = 0)
    | _ => True
  have hpo : ∀ u v, (𝕏).po u v → T v → T u := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨t, r, r', k, k', x, y, hea, heb, hor⟩ hT
    cases u with
    | unit _ _ _ => exact absurd hu (Real.not_unit (units hph hcan))
    | init l => cases hea
    | own tu iu ku ju =>
      cases v with
      | unit _ _ _ => exact absurd hv (Real.not_unit (units hph hcan))
      | init l => cases heb
      | own tv iv kv jv =>
        obtain ⟨xu, hxu⟩ := Option.isSome_iff_exists.1 hu
        obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.1 hv
        rw [Real.ev_own hu hxu] at hea; rw [Real.ev_own hv hxv] at heb
        simp only [Event.own.injEq] at hea heb
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hea
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heb
        have hor' : iu < iv ∨ (iu = iv ∧ ku < kv) := by simpa [Real.X, Real.On, Real.G0] using hor
        have hl := po_lex hph hcan hxu hxv hor'
        unfold Lex at hl
        simp only [T] at hT ⊢
        rcases hT with ⟨hc, h⟩ | ⟨h0, h1, h2⟩
        · exact .inl ⟨hc, by omega⟩
        · exact (Nat.lt_or_ge _ _).imp (fun h3 => ⟨congrArg Prod.fst h0, h3⟩) fun h3 => ⟨h0, by omega, by omega⟩
  have hu := Real.no_unit (P := ℓ.prog d) (runs := runs) (ρ := rank runs) (units hph hcan)
  have hback : ∀ u v, (𝕏).Sync u v → T v → T u := by
    rintro u v ⟨hs | ⟨w, r, hrel, hobs, hacq⟩, -⟩ hT
    · exact hs.elim
    · -- `v` acquires: a round's wait, of an earlier round; `w` writes its word: an arrival ranked before it
      obtain ⟨n, hv⟩ := v
      obtain ⟨-, hav, hrv⟩ := hacq
      cases n with
      | unit _ _ _ => exact absurd hv (Real.not_unit (units hph hcan))
      | init l => simp [Exec.acq, Real.X, Real.On, Real.G0, Real.ev, Exec.acc?] at hav
      | own tv iv kv jv =>
        obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.1 hv
        have hev := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) hv hxv
        rcases ev_cases hph hcan hxv with ⟨-, -, -, hd⟩ | ⟨hr, -, hp, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · exfalso
          have hs := hweak ⟨.own tv iv kv jv, hv⟩ (by simpa [Exec.fp, hev] using hd.bytes)
          cases xv with
          | acc a =>
            obtain ⟨fp, a⟩ := a
            simp only [Exec.acq, hev, Exec.acc?, Op.acq_mapR, Option.any_some] at hav
            simp only [Exec.strong, Exec.scope?, hev, Exec.acc?, Op.scope?_mapR, Option.bind_some, Option.isSome_some] at hs
            rw [Racer.acq_scope hav] at hs; cases hs
          | _ => first | (simp [Exec.acq, hev, Exec.acc?] at hav; done) | exact absurd hd (by simp [Ev.Data])
        all_goals try (simp [Exec.acq, hev, Op.acq, Exec.acc?] at hav; done)
        simp only [T, hp] at hT
        obtain ⟨hc, hlt⟩ : tv.1 = tb.1 ∧ rnd (runs tv) iv < rnd (runs tb) ib := by
          rcases hT with h | ⟨-, -, h⟩
          · exact h
          · omega
        have hrin : (𝕏).In r (R ℓ tv) := by
          have hvin : (𝕏).In ⟨.own tv iv 3 0, hv⟩ (R ℓ tv) := by simp [Exec.In, Exec.fp, hev, Ev.fp]
          rcases hrv with rfl | ⟨-, -, h | ⟨-, hfp⟩⟩
          · exact hvin
          · exact (h (by rw [Exec.Reads, Exec.acc?, hev]; rfl)).elim
          · exact (hfp.1 _).1 hvin
        obtain ⟨hwrite, hin⟩ := Real.obs_in hobs hrin
        rcases write_R hph hcan hwrite hin with ⟨⟨l, v', hi⟩, -⟩ | ⟨t', i', h', rfl, hc', hr', -⟩
        · exfalso
          rcases hrel.2 with rfl | ⟨hs, -⟩
          · have := hrel.1; simp [Exec.rel, hi, Exec.acc?] at this
          · simp [Exec.strong, Exec.scope?, hi, Exec.acc?] at hs
        · have hrk : rank runs ⟨.own t' i' 2 0, h'⟩ < rank runs ⟨.own tv iv 3 0, hv⟩ := by
            have h1 := obs_rank hph hcan hobs
            rcases hrv with rfl | ⟨-, hpo', -⟩
            · exact h1
            · have := rank_po hph hcan _ _ hpo'; omega
          have hp' : part (runs t') i' 2 = 3 := by simp [part, hr', bar, Phased.launch_bar]
          rw [rank_lt runs h' hv (rarr hph hcan hr') hxv, hp', hp] at hrk
          have hrnd' : rnd (runs t') i' ≤ rnd (runs tv) iv := by unfold Lex at hrk; omega
          have hTw : T ⟨.own t' i' 2 0, h'⟩ := by
            simp only [T]; exact .inl ⟨Fin.ext (hc'.trans (congrArg Fin.val hc)), by omega⟩
          rcases hrel.2 with rfl | ⟨-, ⟨hpo', -⟩ | ⟨-, i, hi, -⟩⟩
          · exact hTw
          · exact hpo _ _ hpo' hTw
          · rw [Decided.unitOf_none hu] at hi; cases hi
  -- an observation from `a` stays in `ta`'s data, ranked after `a`
  have hda' : ∀ l ∈ (𝕏).fp ⟨.own ta ia ka ja, hga⟩, ∃ p, l.ByteAt p := by
    simpa [Exec.fp, ha] using hda.bytes
  have hstep : ∀ w z, (∃ i k j h, w = ⟨.own ta i k j, h⟩) → (∀ l ∈ (𝕏).fp w, ∃ p, l.ByteAt p) →
      (∃ l, (𝕏).rf w l z) → (𝕏).MorallyStrong w z →
      (∃ i k j h, z = ⟨.own ta i k j, h⟩) ∧ (∀ l ∈ (𝕏).fp z, ∃ p, l.ByteAt p) ∧ rank runs w < rank runs z := by
    rintro w z ⟨i, k, j, hw, rfl⟩ hwb ⟨l, hrf⟩ ⟨hst | ⟨hs, -⟩, -⟩
    · obtain ⟨i', k', j', hz, rfl⟩ := Real.same_thread hst
      obtain ⟨xz, hxz⟩ := Option.isSome_iff_exists.1 hz
      have hevz := Real.ev_own (P := ℓ.prog d) (ρ := rank runs) hz hxz
      obtain ⟨p, hp⟩ := hwb l hrf.2.2.2.2.1
      have hlz : l ∈ xz.fp := by
        have : (𝕏).In ⟨.own ta i' k' j', hz⟩ l := hrf.2.2.1
        simpa [Exec.In, Exec.fp, hevz] using this
      exact ⟨⟨_, _, _, _, rfl⟩, by simpa [Exec.fp, hevz] using (data_of_byte hph hcan hxz hp hlz).2.bytes,
        hrf.2.2.2.2.2.1⟩
    · have := hs.strong; simp [hweak _ hwb] at this
  have hobs : ∀ z, (𝕏).Obs ⟨.own ta ia ka ja, hga⟩ z → ¬T z := by
    intro z hz hT
    have key : (∃ i k j h, z = ⟨.own ta i k j, h⟩) ∧ rank runs ⟨.own ta ia ka ja, hga⟩ < rank runs z := by
      rcases hz with h | ⟨h, hms⟩
      · have : ∀ z, Relation.TransGen (𝕏).Hop ⟨.own ta ia ka ja, hga⟩ z → (∃ i k j h, z = ⟨.own ta i k j, h⟩) ∧
            (∀ l ∈ (𝕏).fp z, ∃ p, l.ByteAt p) ∧ rank runs ⟨.own ta ia ka ja, hga⟩ < rank runs z := by
          intro z h
          induction h with
          | single hh => exact hstep _ _ ⟨_, _, _, _, rfl⟩ hda' hh.1.1 hh.2
          | tail _ hh ih =>
            obtain ⟨h1, h2, h3⟩ := hstep _ _ ih.1 ih.2.1 hh.1.1 hh.2
            exact ⟨h1, h2, by have := ih.2.2; omega⟩
        exact ⟨(this z h).1, (this z h).2.2⟩
      · have hrk : ∀ z, Relation.TransGen (fun a b => (𝕏).ReadsFrom a b ∧ (𝕏).AtomicWith a b)
            ⟨.own ta ia ka ja, hga⟩ z → rank runs ⟨.own ta ia ka ja, hga⟩ < rank runs z := by
          intro z h
          induction h with
          | single hh => exact hh.1.1.elim fun _ hrf => hrf.2.2.2.2.2.1
          | tail _ hh ih => exact hh.1.1.elim fun _ hrf => by have := hrf.2.2.2.2.2.1; omega
        refine ⟨?_, hrk z h⟩
        rcases hms with ⟨hst | ⟨hs, -⟩, -⟩
        · exact Real.same_thread hst
        · have := hs.strong; simp [hweak _ hda'] at this
    obtain ⟨⟨i, k, j, h, rfl⟩, hlt⟩ := key
    simp only [T] at hT
    rcases hT with ⟨hc, h1⟩ | ⟨h0, -⟩
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      rcases hm with hm | hm
      · exact hm hc
      have := (rank_lt runs h hga hx hxa).2 (.inl (by omega))
      omega
    · exact hne h0
  have hpb : part (runs tb) ib kb = 0 := by
    rcases ev_cases hph hcan hxb with ⟨hp, -⟩ | ⟨-, -, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
    · exact hp
    all_goals simp [Ev.Data] at hdb
  intro h
  rcases Racer.cause_into T hback hpo hu (no_fresh hph hcan) (no_after hph hcan) (no_grant hph hcan)
      (by simp only [T]; simp [hpb]) h with
    hTa | ⟨z, hz, hTz⟩
  · simp only [T] at hTa
    rcases hTa with ⟨hc, h1⟩ | ⟨h0, -⟩
    · rcases hm with hm | hm
      · exact hm hc
      · omega
    · exact hne h0
  · exact hobs z hz hTz

/-- **Two accesses by different threads, of one round or of two CTAs, race**, where every access of bytes is weak: data
accesses of one byte, one of them a write (S:7116–7119), neither causing the other (`unordered`), not two writes of the
same number (`SameWrite`). -/
theorem race (hweak : ∀ e, (∀ l ∈ (𝕏).fp e, ∃ p, l.ByteAt p) → (𝕏).strong e = false)
    {a b : Real.Node runs} {ta tb : Th ℓ} {ia ib ka kb : Nat} {xa xb : Ev Loc}
    (ha : (𝕏).ev a = .own ta (ta, ia) ka xa) (hb : (𝕏).ev b = .own tb (tb, ib) kb xb) (hda : xa.Data ta.1)
    (hdb : xb.Data tb.1) (hne : ta ≠ tb) (hm : ta.1 ≠ tb.1 ∨ rnd (runs ta) ia = rnd (runs tb) ib) {l : Loc} (hla : (𝕏).In a l)
    (hlb : (𝕏).In b l) (hma : (𝕏).IsMemOp a) (hmb : (𝕏).IsMemOp b) (hw : (𝕏).Writes a ∨ (𝕏).Writes b)
    (hs : ¬(𝕏).SameWrite a b) : (𝕏).Race := by
  have hu := Real.no_unit (P := ℓ.prog d) (runs := runs) (ρ := rank runs) (units hph hcan)
  have hwa := hweak a (by simpa [Exec.fp, ha] using hda.bytes)
  have hoa : (𝕏).obj a = false := by
    cases xa with
    | acc act => obtain ⟨fp, act⟩ := act; rcases hda.2 with ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩ <;> simp [Exec.obj, ha, Op.obj, Exec.acc?]
    | _ => simp [Exec.obj, ha, Exec.acc?]
  refine Lachesis.Exec.race_of hma hmb (not_init_own ha) (not_init_own hb) hla hlb hw
    (fun ⟨i, hi, _⟩ => by rw [Decided.unitOf_none hu] at hi; cases hi) ?_
    (unordered hph hcan hweak ha hb hda hdb hne (hm.imp id Eq.ge))
    (unordered hph hcan hweak hb ha hdb hda hne.symm (hm.imp Ne.symm Eq.le)) hs
  rintro (⟨⟨t, r, k, x, r', k', y, h1, h2⟩ | ⟨hs, -⟩, -⟩ | ⟨ho, -⟩)
  · rw [ha] at h1; rw [hb] at h2; cases h1; exact hne (Event.own.inj h2).1.symm
  · have := hs.strong; simp [hwa] at this
  · rw [hoa] at ho; cases ho

end Exec

/-! ## For an author's facts -/

/-- **A load returns the write ranked last before it**: where `w₀`, a write of the load's footprint of the number `n`,
ranks before the load and every other write of one of its bytes that is not an initial value ranks after it
(`Real.returns_last` at the round order). -/
theorem returns_last {ℓ : KLaunch} {d : KDecoded} {runs : Th ℓ → List (StepOut Loc)} {r w₀ : Real.Node runs} {n : Nat}
    (hw₀ : (Real.X (ℓ.prog d) runs (rank runs)).Writes w₀) (hi₀ : ¬(Real.X (ℓ.prog d) runs (rank runs)).IsInit w₀)
    (hfp : (Real.X (ℓ.prog d) runs (rank runs)).fp w₀ = (Real.X (ℓ.prog d) runs (rank runs)).fp r)
    (hnd : ((Real.X (ℓ.prog d) runs (rank runs)).fp r).Nodup)
    (hv : (Real.X (ℓ.prog d) runs (rank runs)).wv w₀ = .num n)
    (hb : n < 2 ^ (((Real.X (ℓ.prog d) runs (rank runs)).fp r).map fun l =>
      ((Real.X (ℓ.prog d) runs (rank runs)).space l).bits).sum) (hlt : rank runs w₀ < rank runs r)
    (hafter : ∀ w l, (Real.X (ℓ.prog d) runs (rank runs)).Writes w → ¬(Real.X (ℓ.prog d) runs (rank runs)).IsInit w →
      (Real.X (ℓ.prog d) runs (rank runs)).In w l → l ∈ (Real.X (ℓ.prog d) runs (rank runs)).fp r → w ≠ w₀ →
      rank runs r < rank runs w) :
    (Real.X (ℓ.prog d) runs (rank runs)).Returns (fun w l => (Real.X (ℓ.prog d) runs (rank runs)).rf w l r)
      ((Real.X (ℓ.prog d) runs (rank runs)).fp r) (.num n) :=
  Real.returns_last (fun _ => rfl) (rank_pos (d := d)) hw₀ hi₀ hfp hnd hv hb hlt
    fun w l h1 h2 h3 h4 h5 => .inr (hafter w l h1 h2 h3 h4 h5)

/-! In any execution of runs stopped anywhere, through `Phased.lean`'s rounds (one line per round for every thread). -/

section Any

variable {ℓ : KLaunch} {d : KDecoded} {site : Th ℓ → Nat → Nat} {runs : Th ℓ → List (StepOut Loc)} {E : Type}
  {X : Exec (ids (Th ℓ) Nat Nat Loc) E} (hx : (ℓ.prog d).Executes runs X)
  (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th))
include hx hph

/-- Two accesses of a thread at one record and stage are one event (`Phased.mem_pos`). -/
theorem same {a b : E} {t : Th ℓ} {i k : Nat} {x y : Ev Loc} (ha : X.ev a = .own t (t, i) k x)
    (hb : X.ev b = .own t (t, i) k y) (hma : X.IsMemOp a) (hmb : X.IsMemOp b) : a = b := by
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  obtain ⟨i1, rr1, h1, hr1, hn1⟩ := Phased.mem_pos hn hph ha hma
  obtain ⟨i2, rr2, h2, hr2, hn2⟩ := Phased.mem_pos hn hph hb hmb
  cases h1; cases h2
  rw [hr1] at hr2; cases hr2
  exact hinj (hn1.trans hn2.symm)

/-- **A thread past round `m` saw every thread of its CTA make its `m`-th barrier**: where thread `t` accesses bytes
in a round above `m`, in an admitted execution of phased runs stopped anywhere, thread `t'` of its CTA has more than
`m` barrier records (`BarWord.arrived` for phase `m`). -/
theorem made (h : X.Admitted) {y : E} {t : Th ℓ} {i k : Nat} {v : Ev Loc} (hy : X.ev y = .own t (t, i) k v)
    (hd : v.Data t.1) (hm : X.IsMemOp y) {m : Nat} (hlt : m < rnd (runs t) i) (t' : Th ℓ) (hc : t'.1 = t.1) :
    m < rnd (runs t') (runs t').length := by
  have hR := rounds hx hph
  have hx' := hx
  obtain ⟨name, -, -, hn, -, hcta, -⟩ := hx'
  have hct : ∀ t : Th ℓ, X.cta t = t.1 := fun t => by rw [hcta]; rfl
  have hoff : X.OffWords (fun c => .bar c 0) y := fun _ hl => by
    obtain ⟨p, hp⟩ := hd.bytes _ (by simpa [Exec.In, Exec.fp, hy] using hl)
    simp at hp
  obtain ⟨a, b, ha, hia, hb, -⟩ := hR.before y t (t, i) k v m hy hm hoff (by simpa [round, hy] using hlt)
  have hw := hR.word t
  rw [hw.phase h ha, hia] at hb
  obtain ⟨a', ⟨r', k', u', he'⟩, hia'⟩ := hw.arrived h hb t' (by rw [hct, hct, hc])
  obtain ⟨i', rr, rfl, -, hrr, hbar, -, -⟩ := Phased.bar_pos hn hph he'
  simp only [round, he'] at hia'
  have := Phased.rnd_lt hrr hbar (List.getElem?_eq_some_iff.1 hrr).1
  omega

end Any

end Finish

end Lachesis
