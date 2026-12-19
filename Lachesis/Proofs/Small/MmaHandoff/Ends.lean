import Proofs.Small.MmaHandoff.Leak

/-!
# The multiply hand-off does not hang

`no_hang`, for `Kernel.lean`'s kernel and every launch of it (`MmaHandoff.launch`: one CTA of two warps, any fill
word and output allocation): the program does not hang (`Prog.Hangs`): no execution of runs stopped anywhere, admitted or
not, stalls (`Exec.HangAt`) while each thread all of whose events are done has exited. A thread blocks only at warp 0's
allocation (its warp wait, lane 0's allocator wait, the wait for lane 0's second arrival), at a `bar.sync 0` (its warp
wait, its barrier wait), at warp 0's wait on `full` and at the rendezvous of `tcgen05.ld`, `tcgen05.wait::ld` and the
free (`block_kind`), each waiting only for its thread's earlier events, and a thread with an event not done waits.
Positions are ranked (`rk`) so that what a wait needs ranks below it, and a waiting event of least rank answers
(`hang_free`): every event of lower rank is done and every thread holds a position at its rank or past it (`Least`).
At a warp's word, its lanes' arrivals are done (`warp_waits`, `Exec.Counted.last`); at the allocator, the free waits for
the wait, so the allocator's one done write is its initial value, which has room (`room_ans`); at the barrier's word,
every thread's arrival of the wait's phase is done and the word's last write is past it (`bar_ans`,
`Exec.BarWord.done`, `BarWord.last`); at `full`, lane 0's init and thread 32's commit are done, the init is caused
before the commit's arrive-on through the first `bar.sync 0` (`Copy.init_signal`), and that arrive-on, `full`'s one
update, read the init and is its last write (`one_update`): the phase completed, and a wait of parity 0 answers
(`full_ans`).

`safe_parts` joins `no_hang` with `safe_runs` (`Leak.lean`): `Prog.Safe`'s second and third conjuncts.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## A run's records, where a later event stands -/

/-- The meeting a thread's `bar.sync 0` of index `m` is: warp 0's second and fifth, warp 1's first and second. -/
def bw (m t : Nat) : Nat := if t < 32 then 3 * m + 1 else m

/-- **A position's rank**, the order in which the waits are refuted: warp 0's records by line (lane 0's from
`mbarrier.init` on one later), the allocation's after-wait after lane 0's grant; warp 1's two `bar.sync 0` at warp 0's,
its records between them before warp 0's wait loop, its exit last. -/
def rk (t i k : Nat) : Nat :=
  if t < 32 then
    if i = 3 then 32 + (if t ≠ 0 ∧ k = 2 then 6 else k) else if i < 12 + o0 t then 8 * (i + 1) + k else 8 * (i + 1 - o0 t) + k
  else if i ≤ 3 then 104 + k else if i < 8 + o32 t then 109 + i else if i = 8 + o32 t then 208 + k else 240

set_option maxHeartbeats 4000000 in
/-- A thread's events stand from record 3, at stages below 7 at the allocation (below 3 but lane 0's) and below 4
elsewhere; lane 0's record 12 is its `mbarrier.init` alone. -/
theorem shape_le {env : Env Reg Loc} {t i k j : Nat} {y : Ev Loc} (hs : Shape env t i k j y) :
    3 ≤ i ∧ (i = 3 → k ≤ 6) ∧ (i ≠ 3 → k ≤ 3) ∧ (t < 32 → t ≠ 0 → i = 3 → k ≤ 2) ∧ (t = 0 → i = 12 → k = 0) := by
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hs
  cases_type* Or And Exists
  all_goals (try simp only [o0, o32] at *)
  all_goals (try split_ifs at *) <;> omega

set_option maxHeartbeats 4000000 in
/-- **Rank follows program order** between a thread's events. -/
theorem rk_mono {env : Env Reg Loc} {t i k j i' k' j' : Nat} {y y' : Ev Loc} (hs : Shape env t i k j y)
    (hs' : Shape env t i' k' j' y') (h : i < i' ∨ (i = i' ∧ k < k')) : rk t i k ≤ rk t i' k' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_le hs
  obtain ⟨h1', h2', h3', h4', h5'⟩ := shape_le hs'
  unfold rk
  by_cases ht : t < 32
  · simp only [ht, ↓reduceIte, o0]
    split_ifs <;> omega
  · simp only [ht, ↓reduceIte, o32]
    split_ifs <;> omega

/-- A record of a prefix of a run is the run's. -/
theorem get_at {L : Type} {rs0 rs : List (StepOut L)} {r : StepOut L} {n : Nat} (hp : rs0 <+: rs) (h : rs0[n]? = some r) :
    rs[n]? = some r := by
  rw [prefix_get hp (List.getElem?_eq_some_iff.1 h).1]; exact h

/-- The record after a prefix. -/
theorem get_mid {L : Type} {rs0 rs1 : List (StepOut L)} {r : StepOut L} {n : Nat} (hn : rs0.length = n) :
    (rs0 ++ r :: rs1)[n]? = some r := by
  subst hn; simp

/-- **A run's last record bounds its positions**: those of a last record of `c` stages are at its index, below stage
`c` (a failed meeting's record has its first stages alone). -/
theorem pos_bad {L : Type} {rs0 : List (StepOut L)} {r : StepOut L} (c : Nat) (hr : r.own.length = c) {i k j : Nat}
    {x : Ev L} (hp : (i, k, j, x) ∈ positions (rs0 ++ [r])) : i < rs0.length ∨ (i = rs0.length ∧ k < c) := by
  rw [positions, posFrom_append, List.mem_append] at hp
  rcases hp with hp | hp
  · exact .inl (positions_prefix (List.prefix_refl _) hp).2
  · simp only [posFrom, Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
    obtain ⟨st, k', hst, x', j', -, rfl, rfl, rfl, rfl⟩ := hp
    have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hst)).1
    exact .inr ⟨rfl, by omega⟩

/-- **Warp 0's allocation, passed**: a lane's run with an event past the allocation's first stage holds its record
(record 3; a failed meeting's has its first stage alone). -/
theorem alloc_rec {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {i kk j : Nat} {x : Ev Loc} (hp : (i, kk, j, x) ∈ positions rs) (hi : 3 < i ∨ (i = 3 ∧ 1 ≤ kk)) :
    ∃ ii u0 w0 b v u cs w w', rs[3]? = some (alloc env t ii u0 w0 b v u cs w w') := by
  have hl := (positions_prefix (List.prefix_refl _) hp).2
  rcases (upto0 hA ht).a4 (by omega) with ⟨rs0, ⟨ii, u0, w0, b, v, u, cs, w, w', -, rfl⟩, hpf⟩ | ⟨ii, rfl⟩
  · exact ⟨ii, u0, w0, b, v, u, cs, w, w', get_at hpf rfl⟩
  · exfalso
    simp [positions, posFrom, e, met1] at hp
    omega

/-- **Warp 0's `tcgen05.ld`, passed**: a lane's run with an event past its rendezvous' arrival holds its record
(record `17 + o0 t`; a failed meeting's has its issue and meeting alone). -/
theorem tld_rec {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {i kk j : Nat} {x : Ev Loc} (hp : (i, kk, j, x) ∈ positions rs)
    (hi : 17 + o0 t < i ∨ (i = 17 + o0 t ∧ 2 ≤ kk)) :
    ∃ a ii u0 w0 ls y m, rs[17 + o0 t]? = some (tld env a ii u0 w0 ls y m) := by
  have hl := (positions_prefix (List.prefix_refl _) hp).2
  rcases (upto0 hA ht).l19 (by omega) with ⟨a, m, rs0, ⟨rs1, v, w, ii, u0, w0, ls, y, hB, -, -, rfl⟩, hpf⟩ |
    ⟨a, rs0, v, w, ii, ls, y, m, hB, rfl⟩
  · refine ⟨a % 2 ^ 32, ii, u0, w0, ls, y, m, get_at hpf ?_⟩
    rw [show rs1 ++ [e, wt v w, fn .tcAfter, tld env (a % 2 ^ 32) ii u0 w0 ls y m] =
      (rs1 ++ [e, wt v w, fn .tcAfter]) ++ tld env (a % 2 ^ 32) ii u0 w0 ls y m :: [] by simp]
    have h15 := (hB.shaped).2
    simp only [ht, ↓reduceIte] at h15
    exact get_mid (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  · exfalso
    rw [show rs0 ++ [e, wt v w, fn .tcAfter, tldBad env (a % 2 ^ 32) ii ls y m] =
      (rs0 ++ [e, wt v w, fn .tcAfter]) ++ [tldBad env (a % 2 ^ 32) ii ls y m] by simp] at hp
    have h15 := (hB.shaped).2
    simp only [ht, ↓reduceIte] at h15
    rcases pos_bad 2 (by simp [tldBad]) hp with h | h <;>
      simp only [List.length_append, List.length_cons, List.length_nil] at h <;> omega

set_option hygiene false in
/-- Refutes a line by the lengths of its records. -/
macro "len_ctr" : tactic => `(tactic| (
  exfalso
  (try have := (A4.shaped ‹_› (by omega)).2)
  (try have := (F14.shaped ‹_›).2)
  (try have := (B15.shaped ‹_›).2)
  (try have := (L19.shaped ‹_› (by omega)).2)
  (try have := (S27.shaped ‹_› (by omega)).2)
  (try have := (D29.shaped ‹_› (by omega)).2)
  (try have := (W42.shaped ‹_› (by omega)).2)
  (try have := (Q42.shaped ‹_› (by omega)).2)
  (try simp only [List.length_append, List.length_cons, List.length_nil] at *)
  (try simp only [bp, o0, o32] at *)
  (try split_ifs at *) <;> omega))

set_option maxHeartbeats 8000000 in
/-- The lines whose runs end at a `bar.sync 0`'s record: the barrier's lines, before or past it. -/
theorem bar_line_of {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {m : Nat} (hm : m < 2) (hl : rs.length = bp m t + 1) : k = 13 ∨ k = 14 ∨ k = 26 ∨ k = 27 ∨ k = 41 ∨ k = 42 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | decide
    | skip
  all_goals simp only [ann] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals first
    | contradiction
    | len_ctr

set_option maxHeartbeats 8000000 in
/-- The lines whose runs end within the records from `tcgen05.wait::ld` to the output store: its line, failed, and the
lines after it to the store. -/
theorem twt_line_of {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) (hl1 : 19 + o0 t ≤ rs.length) (hl2 : rs.length < 24 + o0 t) : 19 ≤ k ∧ k ≤ 24 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | (constructor <;> omega)
    | skip
  all_goals simp only [ann] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals first
    | contradiction
    | len_ctr

/-- **Warp 0's `tcgen05.wait::ld`, passed**: a lane's run with an event past its rendezvous' first stage holds its
record (record `18 + o0 t`): a run of no record past the output store is at line 19 to 24 (`twt_line_of`). -/
theorem twt_rec {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {i kk j : Nat} {x : Ev Loc} (hp : (i, kk, j, x) ∈ positions rs)
    (hi : 18 + o0 t < i ∨ (i = 18 + o0 t ∧ 1 ≤ kk)) :
    ∃ ii u0 w0, rs[18 + o0 t]? = some (twt env ii u0 w0) := by
  have hl := (positions_prefix (List.prefix_refl _) hp).2
  by_cases h25 : 24 + o0 t ≤ rs.length
  · obtain ⟨a, m, rs0, ii, u0, w0, vp, np, ls, hL, -, -, hpf⟩ := (upto0 hA ht).out h25
    exact ⟨ii, u0, w0, get_at hpf (get_mid ((hL.shaped ht).2))⟩
  have hk := twt_line_of hA ht (by omega) (by omega)
  obtain ⟨hk1, hk2⟩ := hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try (exfalso; omega)
  all_goals simp only [ann] at hA
  all_goals casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals first
    | exact ⟨_, _, _, get_mid ((L19.shaped ‹_› ht).2)⟩
    | len_ctr
    | (exfalso
       rcases pos_bad 1 (by simp [met1]) hp with h | h <;> have := (L19.shaped ‹_› ht).2 <;> omega)

/-- **Warp 0's free, passed**: a lane's run with an event past its rendezvous' first stage holds its record (record
`27 + o0 t`; a failed meeting's has its first stage alone). -/
theorem dealloc_rec {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {i kk j : Nat} {x : Ev Loc} (hp : (i, kk, j, x) ∈ positions rs)
    (hi : 27 + o0 t < i ∨ (i = 27 + o0 t ∧ 1 ≤ kk)) :
    ∃ ii u0 w0 a cs v u, rs[27 + o0 t]? = some (dealloc env t ii u0 w0 a cs v u) := by
  have hl := (positions_prefix (List.prefix_refl _) hp).2
  rcases (upto0 hA ht).free (by omega) with
    ⟨a, rs0, ⟨rs1, ii, u0, w0, u, w, ii', u0', w0', v, u', cs, hS, -, rfl⟩, hpf⟩ | ⟨a, rs0, ii, u0, w0, u, w, ii', hS, rfl⟩
  · refine ⟨ii', u0', w0', a, cs, v, u', get_at hpf ?_⟩
    rw [show rs1 ++ [barRec env 4 26 ii u0 w0 u w, fn .tcAfter, dealloc env t ii' u0' w0' a cs v u'] =
      (rs1 ++ [barRec env 4 26 ii u0 w0 u w, fn .tcAfter]) ++ dealloc env t ii' u0' w0' a cs v u' :: [] by simp]
    have h26 := (hS.shaped ht).2
    exact get_mid (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  · exfalso
    rw [show rs0 ++ [barRec env 4 26 ii u0 w0 u w, fn .tcAfter, met1 env 5 28 (Nat.pair 32 a) ii'] =
      (rs0 ++ [barRec env 4 26 ii u0 w0 u w, fn .tcAfter]) ++ [met1 env 5 28 (Nat.pair 32 a) ii'] by simp] at hp
    have h26 := (hS.shaped ht).2
    rcases pos_bad 1 (by simp [met1]) hp with h | h <;>
      simp only [List.length_append, List.length_cons, List.length_nil] at h <;> omega

set_option maxHeartbeats 4000000 in
/-- **A run holding a position past a `bar.sync 0`'s first stage** holds its record (record `bp m t`, at the warp's
meeting `bw m t`), the run stopped anywhere: a run of no record past it ends at it, at line 14, 27 or 42 (a failed
meeting's record has its first stage alone). -/
theorem bar_rec {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {m : Nat} (hm : m < 2) {i kk j : Nat} {x : Ev Loc} (hp : (i, kk, j, x) ∈ positions rs)
    (hs : Shape env t i kk j x) (hr : rk t (bp m t) 0 < rk t i kk) :
    ∃ c ins u0 w0 u w, rs[bp m t]? = some (barRec env (bw m t) c ins u0 w0 u w) := by
  have hil := (positions_prefix (List.prefix_refl _) hp).2
  by_cases hl : bp m t + 2 ≤ rs.length
  · by_cases ht : t < 32
    · have hU := upto0 hA ht
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · obtain ⟨a, rs0, ⟨rs1, ins, u0, w0, u, w, va, hF, -, rfl⟩, hpf⟩ := hU.b15 (by simp [bp, ht] at hl; omega)
        refine ⟨13, ins, u0, w0, u, w, get_at hpf ?_⟩
        rw [show bw 0 t = m14 t by simp [bw, m14, ht]]
        exact get_mid (by simp [hF.shaped.2, ht, bp])
      · obtain ⟨a, rs0, ins, u0, w0, u, w, hS, hpf⟩ := hU.b27 (by simp [bp, ht] at hl; omega)
        refine ⟨26, ins, u0, w0, u, w, get_at hpf ?_⟩
        rw [show bw 1 t = 4 by simp [bw, ht]]
        exact get_mid (by simp [(hS.shaped ht).2, ht, bp])
    · have hU := upto1 hA (by omega)
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · obtain ⟨a, rs0, ⟨rs1, ins, u0, w0, u, w, va, hF, -, rfl⟩, hpf⟩ := hU.b15 (by simp [bp, ht] at hl; omega)
        refine ⟨13, ins, u0, w0, u, w, get_at hpf ?_⟩
        rw [show bw 0 t = m14 t by simp [bw, m14, ht]]
        exact get_mid (by simp [hF.shaped.2, ht, bp])
      · obtain ⟨rs0, ⟨rs1, ins, u0, w0, u, w, hW, rfl⟩, hpf⟩ := hU.q42 (by simp [bp, ht] at hl; omega)
        refine ⟨41, ins, u0, w0, u, w, get_at hpf ?_⟩
        rw [show bw 1 t = 1 by simp [bw, ht]]
        exact get_mid (by simp [(hW.shaped (by omega)).2, ht, bp])
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_le hs
  have hi : i = bp m t ∧ 1 ≤ kk := by
    simp only [rk, bp, o0, o32] at hr hl ⊢
    split_ifs at * <;> omega
  obtain ⟨rfl, hk1⟩ := hi
  have hlen : rs.length = bp m t + 1 := by omega
  suffices h : ∃ c' c ins u0 w0 u w, rs[bp m t]? = some (barRec env c' c ins u0 w0 u w) ∧ c' = bw m t by
    obtain ⟨c', c, ins, u0, w0, u, w, h, rfl⟩ := h
    exact ⟨c, ins, u0, w0, u, w, h⟩
  rcases bar_line_of hA hm hlen with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [ann, Q42] at hA
  all_goals casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals (try simp only [List.length_append, List.length_cons, List.length_nil] at hlen)
  all_goals first
    | len_ctr
    | (refine ⟨_, _, _, _, _, _, _, get_mid (by omega), ?_⟩
       (try have := (F14.shaped ‹_›).2)
       (try have := (S27.shaped ‹_› (by omega)).2)
       (try have := (W42.shaped ‹_› (by omega)).2)
       simp only [bw, m14, bp, o0, o32] at *
       split_ifs at * <;> omega)
    | (exfalso
       rcases pos_bad 1 (by simp [badRec]) hp with h | h <;> omega)

/-- **Lane 0's `mbarrier.init`, passed**: lane 0's run past record 12 holds it. -/
theorem init_rec {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs)
    (hl : 13 ≤ rs.length) : rs[12]? = some ini := by
  obtain ⟨rs0, hF, hpf⟩ := (upto0 hA (by norm_num)).f14 (by have : o0 0 = 1 := rfl; omega)
  unfold F14 at hF
  rw [if_pos (by norm_num : (0 : Nat) < 32)] at hF
  obtain ⟨rs1, q, n, hA4, -, rfl⟩ := hF
  have h5 := (A4.shaped hA4 (by norm_num)).2
  exact get_at hpf (by simp [h5])

/-- **A wait at a counted word answers on its done arrivals**, as many as it waits for: in an admitted execution `H`
of the done events `D` (`Exec.HangAt`), the word's last write counts the done arrivals (`Exec.Counted.last`), at least
the count the wait waits for, and the wait returns it. -/
theorem answers_done {I : Ids} {E : Type} {G : Exec I E} {l : I.Loc} (hC : G.Counted l) {D : E → Prop}
    {H : Exec I {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted) {w0 : E} (hw0 : G.IsInit w0) (hl0 : G.In w0 l)
    (hD0 : D w0) {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a ∧ D a) {b : E} {t : I.Th} {r : I.Rec} {k n : Nat}
    {s : Strength Rd} {v v' : Val} (hbe : G.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩))
    (hle : n ≤ A.card)
    (hret : H.Returns (fun w l => G.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (G.fp b) v') :
    ((G.acc? b).map fun a => (a.2.withVal v').answers) ≠ some false := by
  obtain ⟨⟨wl, hwl1, hwl2, hwl3⟩, hval⟩ := hC.last hp hH hw0 hl0 hD0 hA
  have hbl : G.In b l := by simp [Exec.In, Exec.fp, hbe, Ev.fp]
  intro hans
  obtain ⟨w', l', ⟨hbl', hw'1, hw'2, hw'3⟩, hv⟩ :=
    hret.object_source (hret.obj_of (w := wl) ⟨hbl, hwl1, hwl2, hwl3⟩ (by rw [hval wl hwl1 hwl2 hwl3]; rfl))
  obtain rfl : l' = l := by simpa [Exec.In, Exec.fp, hbe, Ev.fp] using hbl'
  rw [hval w' hw'1 hw'2 hw'3] at hv
  subst hv
  simp [Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval, hle] at hans

/-- **One update after an init**: where the writes overlapping an object's init `i0` are initial values, `i0` and one
update `a` of its footprint, caused after `i0`, `a` read `i0` (`Causality`: a source coherence-after `i0`) and is the
coherence-last write of each byte, the only one (`Copy.two_updates`, of one update). -/
theorem one_update {I : Ids} {E : Type} {G : Exec I E} (h : G.Admitted) {i0 a : E}
    (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w = a) (hiw : G.Writes i0) (hir : ¬G.Reads i0)
    {l0 : I.Loc} (hl0 : l0 ∈ G.fp i0) (ha : G.Reads a) (haw : G.Writes a) (hai : ¬G.IsInit a)
    (hfa : G.fp a = G.fp i0) (hca : G.Cause i0 a)
    (hn0 : ((G.wv i0).obj = true ∧ G.fp a ≠ []) ∨
        ∃ m k, G.wv i0 = .num m ∧ (∀ l ∈ G.fp a, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp a).length)) :
    G.rv a = G.wv i0 ∧
      ∀ w l, G.Writes w → G.In w l → l ∈ G.fp i0 → ((∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ↔ w = a) := by
  classical
  have hia : i0 ≠ a := by rintro rfl; exact hir ha
  have hla : ∀ l, l ∈ G.fp i0 → G.In a l := fun l hl => by simp [Exec.In, hfa, hl]
  have hli : ∀ l, l ∈ G.fp i0 → G.In i0 l := fun l hl => by simp [Exec.In, hl]
  have hcoa : G.co i0 a := h.co_of_cause hiw haw ⟨l0, hli l0 hl0, hla l0 hl0⟩ hia hca
  refine ⟨h.rv_eq ha (fun l hl => ?_) hfa.symm hn0, fun w l hww hwl hl => ⟨fun hlast => ?_, ?_⟩⟩
  · obtain ⟨w, hrf⟩ := h.wf.rf_total a l ha hl
    obtain ⟨hww, -, hwl, -⟩ := h.wf.rf_wf w l a hrf
    have hl' : l ∈ G.fp i0 := by rw [← hfa]; exact hl
    rcases hw w hww ⟨l, hwl, hli l hl'⟩ with hwi | e | e
    · by_cases e : w = i0
      · rw [← e]; exact hrf
      · exact (h.co_cycle (h.co_of_cause_rf hrf (not_nc_writes haw) hiw (hli l hl') (Ne.symm e) hia hca)
          (h.wf.co_init w i0 hwi hiw ⟨l, hwl, hli l hl'⟩ e)).elim
    · rw [← e]; exact hrf
    · rw [e] at hrf; exact (h.rf_self hrf hai).elim
  · rcases hw w hww ⟨l, hwl, hli l hl⟩ with hwi | e | e
    · by_cases e : w = a
      · exact e
      · exact (hlast a haw (hla l hl) (h.wf.co_init w a hwi haw ⟨l, hwl, hla l hl⟩ e)).elim
    · exact (hlast a haw (hla l hl) (by rw [e]; exact hcoa)).elim
    · exact e
  · intro hwa w' hw' hl' hco'
    rw [hwa] at hco'
    rcases hw w' hw' ⟨l, hl', hli l hl⟩ with hwi | e | e
    · exact h.co_cycle hco' (h.wf.co_init w' a hwi haw ⟨l, hl', hla l hl⟩ (fun e => hai (e ▸ hwi)))
    · exact h.co_cycle hco' (by rw [e]; exact hcoa)
    · rw [e] at hco'; exact h.wf.co_irrefl a hco'

/-- **A warp's 32 lanes**: an event of each lane of `t`'s warp, at one stage, makes 32 events. -/
theorem lanes_card {fill : Nat} {out : Alloc} {E : Type} [DecidableEq E] {X : Exec (ids (Th fill out) Nat Nat Loc) E} (t : Th fill out) (st : Nat)
    (f : Th fill out → E) (hf : ∀ t', (t'.2 : Nat) / 32 = (t.2 : Nat) / 32 → ∃ i' y, X.ev (f t') = .own t' (t', i') st y) :
    32 ≤ ((Finset.univ.filter fun t' : Th fill out => (t'.2 : Nat) / 32 = (t.2 : Nat) / 32).image f).card := by
  classical
  rw [Finset.card_image_of_injOn]
  · have hlt : ∀ k : Fin 32, (t.2 : Nat) / 32 * 32 + k.val < (launch fill out).nthreads := fun k => by
      have := k.isLt; have := t.2.isLt; simp only [KLaunch.nthreads, PTX.vol, KLaunch.line] at *; omega
    let mk : Fin 32 → Th fill out := fun k => (t.1, ⟨(t.2 : Nat) / 32 * 32 + k.val, hlt k⟩)
    calc 32 = (Finset.univ : Finset (Fin 32)).card := (Finset.card_fin _).symm
      _ ≤ _ := by
        refine Finset.card_le_card_of_injOn mk (by intro k _; simp [mk]; omega) ?_
        intro k1 _ k2 _ h
        have := congrArg (fun x : Th fill out => (x.2 : Nat)) h
        simp only [mk] at this
        exact Fin.ext (by omega)
  · intro t1 h1 t2 h2 heq
    obtain ⟨i1, y1, e1⟩ := hf t1 (Finset.mem_filter.1 h1).2
    obtain ⟨i2, y2, e2⟩ := hf t2 (Finset.mem_filter.1 h2).2
    rw [heq] at e1; rw [e1] at e2; exact (Event.own.inj e2).1

/-- A `bar.sync 0` record's rank: 104 or 208 past its stage. -/
theorem rk_bar {t m k : Nat} (hm : m < 2) : rk t (bp m t) k = (if m = 0 then 104 else 208) + k := by
  unfold rk bp o0 o32; split_ifs <;> omega

/-- An event's rank: its position's (`rk`), for a thread event. -/
def rkE {fill : Nat} {out : Alloc} {E : Type} (X : Exec (ids (Th fill out) Nat Nat Loc) E) (e : E) : Nat :=
  match X.ev e with
  | .own t r k _ => rk t.2 r.2 k
  | _ => 0

section Ends

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

/-- **What a stall gives at a rank `R` no waiting event is below**: `H` is an admitted execution of the done events
`D` (`Exec.HangAt`), which hold the initial values, every done issue's unit and what a done event waits for; every
thread event of lower rank is done; every thread has an event at rank `R` or 232 or above. -/
structure Least (d : KDecoded) (runs : Th fill out → List (StepOut Loc)) (X : Exec (ids (Th fill out) Nat Nat Loc) E)
    (D : E → Prop) (H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}) (R : Nat) : Prop where
  perf : X.RestrictsTo D H
  adm : H.Admitted
  init : ∀ e, X.IsInit e → D e
  waits : ∀ a e, D e → X.Enables a e → D a
  unit : ∀ u e, D e → X.issueOf u = some e → D u
  stall : ∀ e, X.IsThread e → ¬D e → ∃ b, X.WaitsAt D b ∧ (b = e ∨ X.po b e)
  done : ∀ a (t : Th fill out) i k y, X.ev a = .own t (t, i) k y → rk t.2 i k < R → D a
  reach : ∀ t : Th fill out, ∃ i k j y, (i, k, j, y) ∈ positions (runs t) ∧
    Shape ((launch fill out).env d t.1 t.2) t.2 i k j y ∧ min R 232 ≤ rk t.2 i k

/-- **A least-ranked waiting event answers**: in a stall's execution `H`, a waiting event of the rank `R` below which
none waits answers on the co-last writes of its bytes. -/
def Answers (d : KDecoded) (runs : Th fill out → List (StepOut Loc)) (X : Exec (ids (Th fill out) Nat Nat Loc) E) : Prop :=
  ∀ {D : E → Prop} {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat} {b : E},
    Least d runs X D H R → X.WaitsAt D b → rkE X b = R → ∀ v, H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧
      ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') (X.fp b) v →
      ((X.acc? b).map fun a => (a.2.withVal v).answers) ≠ some false

omit hA in
/-- Program order is transitive. -/
theorem po_trans {a b e : E} (h1 : X.po a b) (h2 : X.po b e) : X.po a e := by
  have hx' := hx
  obtain ⟨-, -, -, -, hro, -⟩ := hx'
  obtain ⟨t, r, r', k, k', x, y, ha, hb, h1⟩ := h1
  obtain ⟨t', s, s', j, j', x', z, hb', he, h2⟩ := h2
  rw [hb] at hb'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj hb'
  refine ⟨t, r, s', k, j', x, z, ha, he, ?_⟩
  simp only [hro] at h1 h2 ⊢
  rcases h1 with ⟨h1a, h1b⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨rfl, h2⟩
  · exact .inl ⟨h1a.trans h2a, h1b.trans h2b⟩
  · exact .inl ⟨h1a, h1b⟩
  · exact .inl ⟨h2a, h2b⟩
  · exact .inr ⟨rfl, h1.trans h2⟩

omit hA in
/-- **Two of a thread's events at a stage of one event** are one. -/
theorem own_one {e e' : E} {t : Th fill out} {i k : Nat} {r : StepOut Loc} {z y y' : Ev Loc} (hr : (runs t)[i]? = some r)
    (h1 : r.own[k]? = some [z]) (he : X.ev e = .own t (t, i) k y) (he' : X.ev e' = .own t (t, i) k y') : e = e' := by
  have hx' := hx
  obtain ⟨name, hinj, -, hn, -⟩ := hx'
  have hj : ∀ j x, ownAt runs t i k j = some x → j = 0 := fun j x h => by
    simp only [ownAt, hr, h1, Option.bind_some] at h
    rcases j with _ | j
    · rfl
    · simp at h
  obtain ⟨n, j, hr1, hnm, hjx⟩ := Prog.own_name hn he
  obtain ⟨n', j', hr2, hnm', hjx'⟩ := Prog.own_name hn he'
  obtain rfl := (Prod.mk.inj hr1).2
  obtain rfl := (Prod.mk.inj hr2).2
  obtain rfl := hj _ _ hjx
  obtain rfl := hj _ _ hjx'
  exact hinj (hnm.trans hnm'.symm)

/-- **A thread's `bar.sync 0` of index `m`, where it holds a position past its first stage**: its arrival at its
warp's word there, its arrival at the barrier's word, of index `m` (`rnd`), and its wait, for the phase that arrival
read. -/
theorem bar_evs (t : Th fill out) {m : Nat} (hm : m < 2) {i k j : Nat} {y : Ev Loc}
    (hp : (i, k, j, y) ∈ positions (runs t)) (hs : Shape ((launch fill out).env d t.1 t.2) t.2 i k j y)
    (hr : rk t.2 (bp m t.2) 0 < rk t.2 i k) :
    ∃ a0 a b u0 u w, X.ev a0 = .own t (t, bp m t.2) 0
        (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) (bw m t.2)], .rmw .weak .rendezvousArrive none u0⟩) ∧
      X.ev a = .own t (t, bp m t.2) 2 (.acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta)
        (.bar (0, none) 0 64 (weight ((launch fill out).env d t.1 t.2))) none u⟩) ∧ rnd X a = m ∧
      X.ev b = .own t (t, bp m t.2) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
  obtain ⟨k0, s0, hs0⟩ := hA t
  obtain ⟨c, ins, u0, w0, u, w, hrec⟩ := bar_rec hs0 hm hp hs hr
  obtain ⟨a0, ha0⟩ := hx.own_event (t := t) (i := bp m t.2) (k := 0) (j := 1)
    (x := .acc ⟨[.meet 0 ((t.2 : Nat) / 32) (bw m t.2)], .rmw .weak .rendezvousArrive none u0⟩)
    (by simp [ownAt, hrec, barRec, meet_env t])
  obtain ⟨a, ha⟩ := hx.own_event (t := t) (i := bp m t.2) (k := 2) (j := 0)
    (x := .acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta)
        (.bar (0, none) 0 64 (weight ((launch fill out).env d t.1 t.2))) none u⟩)
    (by simp [ownAt, hrec, barRec, (bar_env t).1, (bar_env t).2])
  obtain ⟨b, hb⟩ := hx.own_event (t := t) (i := bp m t.2) (k := 3) (j := 0)
    (x := .acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)
    (by simp [ownAt, hrec, barRec, (bar_env t).1])
  refine ⟨a0, a, b, u0, u, w, ha0, ha, ?_, hb⟩
  simp only [rnd, ha]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · simp
  · simp [(bp_lt t.2).ne']

/-- **The barrier's word in a stall's execution** keeps its structure (`BarWord.done`): a done event at it, strong,
waits for what blocks before it in its thread, so that is done. -/
theorem bar_done (hd : decodeKernelText text = .ok d) {D : E → Prop}
    {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat} (hL : Least d runs X D H R) :
    H.BarWord (.bar 0 0) 0 0 64 (fun t => weight ((launch fill out).env d t.1 t.2)) (fun x => rnd X x.1) := by
  have hw := bar_word hA (fun _ => .refl) hx hd
  exact hw.done hL.perf fun a x hDa hal hai hxa => by
    by_contra hxD
    obtain ⟨tx, rx, rx', kx, kx', yx, za, hxe, -, -⟩ := id hxa
    obtain ⟨b', hb', hb'x⟩ := hL.stall x ⟨_, _, _, _, hxe⟩ hxD
    have hb'a : X.po b' a := hb'x.elim (fun e => e ▸ hxa) fun h => hx.upTo.po_trans h hxa
    obtain ⟨ta, ra, ka, ya, -, hae, hobj, hsc⟩ := hw.ev_cases hal hai
    exact hb'.1 (hL.waits b' a hDa (.inl ⟨.inl hb'.2.1, hb'a, .inr ⟨.inr (.inl (by simp [Exec.obj, hae, hobj, Exec.acc?])),
      .inr (.inr (by simp [Exec.strong, Exec.scope?, hae, hsc, Exec.acc?]))⟩⟩))

/-- **A least-ranked barrier wait answers**: every thread holds a position at its rank or above, so its arrival of the
wait's index, of lower rank, is done; in the stall's execution the barrier's word keeps its structure (a done event at
it, strong, waits for what blocks before it, `BarWord.done`), the wait waits for the phase its arrival read, its
index (`BarWord.phase`), and the word's last write is past it (`BarWord.last`). -/
theorem bar_ans (hd : decodeKernelText text = .ok d) {D : E → Prop}
    {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat} (hL : Least d runs X D H R) {b : E}
    {t : Th fill out} {m q : Nat} {w : Val} (hm : m < 2)
    (hbe : X.ev b = .own t (t, bp m t.2) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩))
    (hR : rk t.2 (bp m t.2) 3 = R) {v : Val}
    (hrt : H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (X.fp b) v) :
    ((X.acc? b).map fun a => (a.2.withVal v).answers) ≠ some false := by
  classical
  have hx' := hx
  obtain ⟨name, -, hcov, hn, hro, hcta, -⟩ := hx'
  have hH := bar_done hA hx hd hL
  have hRv : R = (if m = 0 then 104 else 208) + 3 := by rw [← hR, rk_bar hm]
  -- every thread's arrival of index `m` is done
  have hall : ∀ t' : Th fill out, H.cta t' = 0 → ∃ a', H.Arrives (.bar 0 0) 0 64
      (weight ((launch fill out).env d t'.1 t'.2)) t' a' ∧ rnd X a'.1 = m := fun t' _ => by
    obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
    obtain ⟨-, a, -, -, u, -, -, ha, hra, -⟩ := bar_evs hA hx t' hm hp' hs' (by rw [rk_bar hm]; split_ifs at hRv ⊢ <;> omega)
    exact ⟨⟨a, hL.done a t' _ _ _ ha (by rw [rk_bar hm]; split_ifs at hRv ⊢ <;> omega)⟩,
      hL.perf.arrives.2 ⟨_, _, _, ha⟩, hra⟩
  -- the wait's phase is its arrival's index
  obtain ⟨ib, jb, hib, hpb, hsb⟩ := own_shape hA hx hbe
  obtain rfl := (Prod.mk.inj hib).2
  obtain ⟨-, a, b', -, u, w', -, ha, hra, hb'⟩ := bar_evs hA hx t hm hpb hsb (by rw [rk_bar hm, rk_bar hm]; omega)
  obtain rfl := own_unique hA (fun _ => .refl) hx hbe hb' (hx.upTo.own_lt hbe) 0 fun j z hz _ => shape_bar_j hm (by norm_num) hz
  have hq : q = u.phase := by
    have h' := hbe.symm.trans hb'
    simp at h'
    exact h'.1
  have hDa : D a := hL.done a t _ _ _ ha (by rw [rk_bar hm]; split_ifs at hRv ⊢ <;> omega)
  have hph : u.phase = m := by
    have h' := hH.phase hL.adm (t := t) (a := ⟨a, hDa⟩) (hL.perf.arrives.2 ⟨_, _, _, ha⟩)
    rw [(hL.perf.agree ⟨a, hDa⟩).2.2.2.2.1] at h'
    simp only at h'
    rw [hra] at h'
    simpa [Exec.rv, ha, Op.rv?, Exec.acc?] using h'
  -- the word's last write in the stall's execution is past it
  obtain ⟨e1, he1⟩ := hcov (.init (.bar 0 0)) (by simp [Prog.evAt])
  obtain ⟨v1, hi1⟩ : ∃ v1, X.ev e1 = .init (.bar 0 0) v1 := by
    have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
    cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
    obtain ⟨rfl, rfl⟩ := this; exact ⟨_, rfl⟩
  let x1 : {e // D e} := ⟨e1, hL.init e1 ⟨_, _, hi1⟩⟩
  have hbl : X.In b (.bar 0 0) := by simp [Exec.In, Exec.fp, hbe, Ev.fp]
  obtain ⟨AH, hAH⟩ := hH.finset
  obtain ⟨wl, hwl1, hwl2, hwl3⟩ := last_write (G := H) (A := AH) (l := .bar 0 0) hL.adm
    (fun x hx hl => (hH.writes hx hl).imp_right fun ⟨t, ht⟩ => (hAH x).2 ⟨t, ht⟩)
    (fun x hx => let ⟨_, ht⟩ := (hAH x).1 hx; ⟨(BarWord.arr_ev ht).2.1, (BarWord.arr_ev ht).2.2.1⟩)
    (w0 := x1) ((hL.perf.agree x1).2.2.2.1.2 ⟨_, _, hi1⟩)
    (by rw [Exec.In, (hL.perf.agree x1).1]; exact (show X.In e1 (.bar 0 0) by simp [Exec.In, Exec.fp, hi1]))
  obtain ⟨sl, hsl, -⟩ := hH.wv_bar hL.adm hwl1 hwl2
  obtain ⟨w'', l', ⟨hbl', hw'1, hw'2, hw'3⟩, hv⟩ :=
    hrt.object_source (hrt.obj_of (w := wl) ⟨hbl, hwl1, hwl2, hwl3⟩ (by simp [hsl, Val.obj]))
  obtain rfl : l' = .bar 0 0 := by simpa [Exec.In, Exec.fp, hbe, Ev.fp] using hbl'
  have hp := hH.last hL.adm (p := m) hall (t0 := t) (by rw [hL.perf.2.2.1, hcta]; exact KLaunch.one_cta t) hw'1 hw'2
    hw'3
  obtain ⟨s', hs', -⟩ := hH.wv_bar hL.adm hw'1 hw'2
  rw [hs'] at hp
  intro hans
  rw [← hv, hs'] at hans
  rw [hq, hph] at hbe
  simp [Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval, Val.phase] at hans hp
  omega

/-- **A least-ranked wait at a warp's meeting word answers** where as many of the word's arrivals as it waits for are
done (`answers_done`, the arrivals finitely many, `Prog.ExecutesUpTo.finite_own`). -/
theorem warp_ans (hd : decodeKernelText text = .ok d) {D : E → Prop}
    {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat} (hL : Least d runs X D H R) {b : E}
    {t : Th fill out} {r : Th fill out × Nat} {k n wn m : Nat} {s : Strength Rd} {w : Val}
    (hbe : X.ev b = .own t r k (.acc ⟨[.meet 0 wn m], .read s (.wait (.reached n)) w⟩)) {P : Finset E}
    (hP : ∀ a ∈ P, X.Arrival (.meet 0 wn m) a ∧ D a) (hn : n ≤ P.card) {v : Val}
    (hrt : H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (X.fp b) v) :
    ((X.acc? b).map fun a => (a.2.withVal v).answers) ≠ some false := by
  classical
  have hx' := hx
  obtain ⟨name, -, hcov, hn', -⟩ := hx'
  have hfin := hx.upTo.finite_own (Q := fun a => X.Arrival (.meet 0 wn m) a ∧ D a)
    fun a ⟨⟨t, r, k, s, u, he⟩, _⟩ => ⟨_, _, _, _, he⟩
  obtain ⟨e1, he1⟩ := hcov (.init (.meet 0 wn m)) (by simp [Prog.evAt])
  obtain ⟨v1, hi1⟩ : ∃ v1, X.ev e1 = .init (.meet 0 wn m) v1 := by
    have := hn' e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
    cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
    obtain ⟨rfl, rfl⟩ := this; exact ⟨_, rfl⟩
  exact answers_done (word_counted hA hx hd wn m) hL.perf hL.adm ⟨_, _, hi1⟩ (by simp [Exec.In, Exec.fp, hi1])
    (hL.init _ ⟨_, _, hi1⟩) (A := hfin.toFinset) (fun a => by simp) hbe
    (hn.trans (Finset.card_le_card fun a ha => by simpa using hP a ha)) hrt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **Where a thread blocks**: warp 0's allocation (its warp wait, lane 0's allocator wait, the wait for lane 0's second
arrival), a `bar.sync 0` (its warp wait, its barrier wait), warp 0's wait on `full`, the rendezvous of `tcgen05.ld`,
`tcgen05.wait::ld` and the free. -/
theorem block_kind {b : E} {t : Th fill out} {r : Th fill out × Nat} {k : Nat} {y : Ev Loc}
    (hbe : X.ev b = .own t r k y) (hb : X.blocks b) : ∃ w,
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 3) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩)) ∨
    ((t.2 : Nat) = 0 ∧ ∃ bb, X.ev b = .own t (t, 3) 2 (.acc ⟨[.alloc 0], .rmw .weak (.alloc bb 1)
      (some (.wait (.room 1))) w⟩)) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 3) (2 + 4 * o0 t.2) (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0],
      .read .weak (.wait (.reached (((launch fill out).env d t.1 t.2).peers + 1))) w⟩)) ∨
    (∃ m < 2, X.ev b = .own t (t, bp m t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) (bw m t.2)],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩)) ∨
    (∃ m < 2, ∃ q, X.ev b = .own t (t, bp m t.2) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta)
      (.wait (.past q)) w⟩)) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 15 + o0 t.2) 1 (.acc ⟨full8, .read (.strong .acquire .cta)
      (.wait (.parity false)) w⟩)) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 17 + o0 t.2) 2 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 2],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩)) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 18 + o0 t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 3],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩)) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 27 + o0 t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 5],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩)) := by
  obtain ⟨i, jj, rfl, -, hsh⟩ := own_shape hA hx hbe
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv, (bar_env t).1, meet_env t] at hsh
  cases_type* Or And Exists
  all_goals subst_vars
  all_goals try (simp [Exec.blocks, hbe, Op.blocks, Exec.acc?] at hb; done)
  all_goals first
    | exact ⟨_, .inl ⟨by omega, hbe⟩⟩
    | exact ⟨_, .inr (.inl ⟨by omega, _, hbe⟩)⟩
    | exact ⟨_, .inr (.inr (.inl ⟨by omega, hbe⟩))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hbe⟩)))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hbe⟩))))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hbe⟩)))))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, hbe⟩)))))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inl ⟨0, by norm_num, by simpa [bp, bw, m14, ‹(t.2 : Nat) < 32›] using hbe⟩)))⟩
    | exact ⟨_, .inr (.inr (.inr (.inl ⟨1, by norm_num, by simpa [bp, bw, ‹(t.2 : Nat) < 32›] using hbe⟩)))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨0, by norm_num, _, by simpa [bp, ‹(t.2 : Nat) < 32›] using hbe⟩))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨1, by norm_num, _, by simpa [bp, ‹(t.2 : Nat) < 32›] using hbe⟩))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inl ⟨0, by norm_num, by simpa [bp, bw, m14, Nat.not_lt.mpr ‹32 ≤ (t.2 : Nat)›] using hbe⟩)))⟩
    | exact ⟨_, .inr (.inr (.inr (.inl ⟨1, by norm_num, by simpa [bp, bw, Nat.not_lt.mpr ‹32 ≤ (t.2 : Nat)›] using hbe⟩)))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨0, by norm_num, _, by simpa [bp, Nat.not_lt.mpr ‹32 ≤ (t.2 : Nat)›] using hbe⟩))))⟩
    | exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨1, by norm_num, _, by simpa [bp, Nat.not_lt.mpr ‹32 ≤ (t.2 : Nat)›] using hbe⟩))))⟩

/-- **A warp-0 lane past the allocation's first arrival** arrived at the allocation's meeting (record 3, stage 0); lane
0 also at its stage 5. -/
theorem alloc_arr (t : Th fill out) (ht : (t.2 : Nat) < 32) {i k j : Nat} {y : Ev Loc}
    (hp : (i, k, j, y) ∈ positions (runs t)) (hs : Shape ((launch fill out).env d t.1 t.2) t.2 i k j y)
    (hr : 32 < rk t.2 i k) :
    (∃ a u, X.ev a = .own t (t, 3) 0 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0], .rmw .weak .rendezvousArrive none u⟩)) ∧
    ((t.2 : Nat) = 0 → ∃ a u, X.ev a = .own t (t, 3) 5
      (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0], .rmw .weak .rendezvousArrive none u⟩)) := by
  obtain ⟨k0, s0, hs0⟩ := hA t
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_le hs
  obtain ⟨ii, u0, w0, bb, v, u, cs, w, w', hrec⟩ := alloc_rec hs0 ht hp
    (by simp only [rk, ht, ↓reduceIte] at hr; split_ifs at hr <;> omega)
  refine ⟨?_, fun h0 => ?_⟩
  · obtain ⟨a, ha⟩ := hx.own_event (t := t) (i := 3) (k := 0) (j := 1)
      (x := .acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0], .rmw .weak .rendezvousArrive none u0⟩)
      (by simp [ownAt, hrec, alloc, sync, meet_env t])
    exact ⟨a, u0, ha⟩
  · obtain ⟨a, ha⟩ := hx.own_event (t := t) (i := 3) (k := 5) (j := 0)
      (x := .acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0], .rmw .weak .rendezvousArrive none w⟩)
      (by simp [ownAt, hrec, alloc, sync, grant, h0,
        (by simpa [h0] using meet_env t 0 : ((launch fill out).env d t.1 0).meet 0 = .meet 0 0 0)])
    exact ⟨a, w, ha⟩

/-- **A warp-0 lane past its `tcgen05.ld`'s arrival** arrived at its meeting 2 (record `17 + o0 t`, stage 1). -/
theorem tld_arr (t : Th fill out) (ht : (t.2 : Nat) < 32) {i k j : Nat} {y : Ev Loc}
    (hp : (i, k, j, y) ∈ positions (runs t)) (hs : Shape ((launch fill out).env d t.1 t.2) t.2 i k j y)
    (hr : 145 < rk t.2 i k) :
    ∃ a u, X.ev a = .own t (t, 17 + o0 t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 2], .rmw .weak .rendezvousArrive none u⟩) := by
  obtain ⟨k0, s0, hs0⟩ := hA t
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_le hs
  obtain ⟨a, ii, u0, w0, ls, y', m, hrec⟩ := tld_rec hs0 ht hp
    (by simp only [rk, o0, ht, ↓reduceIte] at hr ⊢; split_ifs at * <;> omega)
  obtain ⟨e, he⟩ := hx.own_event (t := t) (i := 17 + o0 t.2) (k := 1) (j := 1)
    (x := .acc ⟨[.meet 0 ((t.2 : Nat) / 32) 2], .rmw .weak .rendezvousArrive none u0⟩)
    (by simp [ownAt, hrec, tld, sync, meet_env t])
  exact ⟨e, u0, he⟩

/-- **A warp-0 lane past its `tcgen05.wait::ld`'s first stage** arrived at its meeting 3 (record `18 + o0 t`). -/
theorem twt_arr (t : Th fill out) (ht : (t.2 : Nat) < 32) {i k j : Nat} {y : Ev Loc}
    (hp : (i, k, j, y) ∈ positions (runs t)) (hs : Shape ((launch fill out).env d t.1 t.2) t.2 i k j y)
    (hr : 152 < rk t.2 i k) :
    ∃ a u, X.ev a = .own t (t, 18 + o0 t.2) 0 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 3], .rmw .weak .rendezvousArrive none u⟩) := by
  obtain ⟨k0, s0, hs0⟩ := hA t
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_le hs
  obtain ⟨ii, u0, w0, hrec⟩ := twt_rec hs0 ht hp
    (by simp only [rk, o0, ht, ↓reduceIte] at hr ⊢; split_ifs at * <;> omega)
  obtain ⟨e, he⟩ := hx.own_event (t := t) (i := 18 + o0 t.2) (k := 0) (j := 1)
    (x := .acc ⟨[.meet 0 ((t.2 : Nat) / 32) 3], .rmw .weak .rendezvousArrive none u0⟩)
    (by simp [ownAt, hrec, twt, sync, meet_env t])
  exact ⟨e, u0, he⟩

/-- **A warp-0 lane past its free's first stage** arrived at its meeting 5 (record `27 + o0 t`). -/
theorem dealloc_arr (t : Th fill out) (ht : (t.2 : Nat) < 32) {i k j : Nat} {y : Ev Loc}
    (hp : (i, k, j, y) ∈ positions (runs t)) (hs : Shape ((launch fill out).env d t.1 t.2) t.2 i k j y)
    (hr : 224 < rk t.2 i k) :
    ∃ a u, X.ev a = .own t (t, 27 + o0 t.2) 0 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 5], .rmw .weak .rendezvousArrive none u⟩) := by
  obtain ⟨k0, s0, hs0⟩ := hA t
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_le hs
  obtain ⟨ii, u0, w0, a, cs, v, u, hrec⟩ := dealloc_rec hs0 ht hp
    (by simp only [rk, o0, ht, ↓reduceIte] at hr ⊢; split_ifs at * <;> omega)
  obtain ⟨e, he⟩ := hx.own_event (t := t) (i := 27 + o0 t.2) (k := 0) (j := 1)
    (x := .acc ⟨[.meet 0 ((t.2 : Nat) / 32) 5], .rmw .weak .rendezvousArrive none u0⟩)
    (by simp [ownAt, hrec, dealloc, sync, meet_env t])
  exact ⟨e, u0, he⟩

/-- **A least-ranked warp wait answers** where every lane of the warp made a done arrival at its word, at one stage
(`warp_ans`, the lanes 32, `lanes_card`). -/
theorem warp_lanes (hd : decodeKernelText text = .ok d) {D : E → Prop}
    {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat} (hL : Least d runs X D H R) {b : E}
    {t : Th fill out} {r : Th fill out × Nat} {k m st : Nat} {w : Val} {extra : Finset E}
    (hbe : X.ev b = .own t r k (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) m],
      .read .weak (.wait (.reached (((launch fill out).env d t.1 t.2).peers + extra.card))) w⟩))
    (harr : ∀ t' : Th fill out, (t'.2 : Nat) / 32 = (t.2 : Nat) / 32 → ∃ a i' u, X.ev a = .own t' (t', i') st
      (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) m], .rmw .weak .rendezvousArrive none u⟩) ∧ D a)
    (hex : ∀ a ∈ extra, X.Arrival (.meet 0 ((t.2 : Nat) / 32) m) a ∧ D a ∧ ∀ t' r' k' y', X.ev a = .own t' r' k' y' → k' ≠ st)
    {v : Val}
    (hrt : H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (X.fp b) v) :
    ((X.acc? b).map fun a => (a.2.withVal v).answers) ≠ some false := by
  classical
  haveI : Nonempty E := ⟨b⟩
  choose! f hf using harr
  let P := (Finset.univ.filter fun t' : Th fill out => (t'.2 : Nat) / 32 = (t.2 : Nat) / 32).image f
  have hP : ∀ a ∈ P, X.Arrival (.meet 0 ((t.2 : Nat) / 32) m) a ∧ D a := by
    intro a ha
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i', u, he, hD⟩ := hf t' (Finset.mem_filter.1 ht').2
    exact ⟨⟨_, _, _, _, _, he⟩, hD⟩
  have hc := lanes_card (X := X) t st f fun t' h => let ⟨i', u, he, _⟩ := hf t' h; ⟨_, _, he⟩
  have hdis : Disjoint P extra := by
    rw [Finset.disjoint_left]
    intro a ha hae
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i', u, he, -⟩ := hf t' (Finset.mem_filter.1 ht').2
    exact (hex _ hae).2.2 _ _ _ _ he rfl
  refine warp_ans hA hx hd hL hbe (P := P ∪ extra) (fun a ha => ?_) ?_ hrt
  · rcases Finset.mem_union.1 ha with h | h
    · exact hP a h
    · exact ⟨(hex a h).1, (hex a h).2.1⟩
  · rw [Finset.card_union_of_disjoint hdis, KLaunch.line_peers]
    have := KLaunch.tid_lt t.2
    have hcP : P.card = (Finset.image f (Finset.univ.filter fun t' : Th fill out =>
      (t'.2 : Nat) / 32 = (t.2 : Nat) / 32)).card := rfl
    have hn : (launch fill out).nthreads = 64 := rfl
    simp only [hn] at *
    omega

omit hA hx in
/-- A lane of `t`'s warp is in warp 0 where `t` is. -/
theorem warp0 {t t' : Th fill out} (hw : (t'.2 : Nat) / 32 = (t.2 : Nat) / 32) (ht : (t.2 : Nat) < 32) :
    (t'.2 : Nat) < 32 := by
  omega

/-- **A least-ranked wait at a warp's word answers** (`warp_lanes`): every lane holds a position at its rank or above
(`Least`), so its arrival there, of lower rank, is done; at the allocation's second wait lane 0's second arrival too. -/
theorem warp_waits (hd : decodeKernelText text = .ok d) {D : E → Prop}
    {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat} (hL : Least d runs X D H R) {b : E}
    {t : Th fill out} {w v : Val}
    (hrt : H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (X.fp b) v)
    (h : ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 3) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩) ∧ rk t.2 3 1 = R) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 3) (2 + 4 * o0 t.2) (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 0],
      .read .weak (.wait (.reached (((launch fill out).env d t.1 t.2).peers + 1))) w⟩) ∧ rk t.2 3 (2 + 4 * o0 t.2) = R) ∨
    (∃ m < 2, X.ev b = .own t (t, bp m t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) (bw m t.2)],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩) ∧ rk t.2 (bp m t.2) 1 = R) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 17 + o0 t.2) 2 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 2],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩) ∧ rk t.2 (17 + o0 t.2) 2 = R) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 18 + o0 t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 3],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩) ∧ rk t.2 (18 + o0 t.2) 1 = R) ∨
    ((t.2 : Nat) < 32 ∧ X.ev b = .own t (t, 27 + o0 t.2) 1 (.acc ⟨[.meet 0 ((t.2 : Nat) / 32) 5],
      .read .weak (.wait (.reached ((launch fill out).env d t.1 t.2).peers)) w⟩) ∧ rk t.2 (27 + o0 t.2) 1 = R)) :
    ((X.acc? b).map fun a => (a.2.withVal v).answers) ≠ some false := by
  have h0 : (Finset.card (∅ : Finset E)) = 0 := Finset.card_empty
  rcases h with ⟨ht, hbe, hR⟩ | ⟨ht, hbe, hR⟩ | ⟨m, hm, hbe, hR⟩ | ⟨ht, hbe, hR⟩ | ⟨ht, hbe, hR⟩ | ⟨ht, hbe, hR⟩
  · have hRv : R = 33 := by simp [rk, ht] at hR; omega
    refine warp_lanes hA hx hd hL (extra := ∅) (st := 0) (by rw [h0, Nat.add_zero]; exact hbe)
      (fun t' hw => ?_) (by simp) hrt
    have ht' := warp0 hw ht
    obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
    obtain ⟨⟨a, u, ha⟩, -⟩ := alloc_arr hA hx t' ht' hp' hs' (by omega)
    rw [hw] at ha
    exact ⟨a, _, u, ha, hL.done a t' _ _ _ ha (by simp [rk, ht']; omega)⟩
  · have hRv : R = 38 := by simp only [rk, o0, ht, ↓reduceIte] at hR; split_ifs at hR <;> omega
    -- lane 0's second arrival
    have hl0 : (0 : Nat) < (launch fill out).nthreads := by simp [KLaunch.nthreads, KLaunch.line]
    let t0 : Th fill out := (t.1, ⟨0, hl0⟩)
    obtain ⟨i0, k0, j0, y0, hp0, hs0, hr0⟩ := hL.reach t0
    obtain ⟨-, h5⟩ := alloc_arr hA hx t0 (by simp [t0]) hp0 hs0 (by omega)
    obtain ⟨a5, u5, ha5⟩ := h5 rfl
    have hw0 : ((t0.2 : Nat) / 32) = (t.2 : Nat) / 32 := by simp [t0]; omega
    rw [hw0] at ha5
    refine warp_lanes hA hx hd hL (extra := {a5}) (st := 0) (by rw [Finset.card_singleton]; exact hbe)
      (fun t' hw => ?_) (fun a ha => ?_) hrt
    · have ht' := warp0 hw ht
      obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
      obtain ⟨⟨a, u, ha⟩, -⟩ := alloc_arr hA hx t' ht' hp' hs' (by omega)
      rw [hw] at ha
      exact ⟨a, _, u, ha, hL.done a t' _ _ _ ha (by simp [rk, ht']; omega)⟩
    · obtain rfl := Finset.mem_singleton.1 ha
      refine ⟨⟨_, _, _, _, _, ha5⟩, hL.done _ t0 _ _ _ ha5 (by simp [rk, t0]; omega), fun t' r' k' y' he => ?_⟩
      rw [ha5] at he
      obtain ⟨-, -, rfl, -⟩ := Event.own.inj he
      omega
  · have hRv : R = (if m = 0 then 104 else 208) + 1 := by rw [← hR, rk_bar hm]
    refine warp_lanes hA hx hd hL (extra := ∅) (st := 0) (by rw [h0, Nat.add_zero]; exact hbe)
      (fun t' hw => ?_) (by simp) hrt
    obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
    obtain ⟨a0, -, -, u0, -, -, ha0, -⟩ := bar_evs hA hx t' hm hp' hs'
      (by rw [rk_bar hm]; split_ifs at hRv ⊢ <;> omega)
    have hb : bw m t'.2 = bw m t.2 := by
      have := KLaunch.tid_lt t.2
      have := KLaunch.tid_lt t'.2
      simp only [bw]; split_ifs <;> omega
    rw [hw, hb] at ha0
    exact ⟨a0, _, u0, ha0, hL.done a0 t' _ _ _ ha0 (by rw [rk_bar hm]; split_ifs at hRv ⊢ <;> omega)⟩
  · have hRv : R = 146 := by simp only [rk, o0, ht, ↓reduceIte] at hR; split_ifs at hR <;> omega
    refine warp_lanes hA hx hd hL (extra := ∅) (st := 1) (by rw [h0, Nat.add_zero]; exact hbe)
      (fun t' hw => ?_) (by simp) hrt
    have ht' := warp0 hw ht
    obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
    obtain ⟨a, u, ha⟩ := tld_arr hA hx t' ht' hp' hs' (by omega)
    rw [hw] at ha
    exact ⟨a, _, u, ha, hL.done a t' _ _ _ ha (by simp only [rk, o0, ht', ↓reduceIte]; split_ifs <;> omega)⟩
  · have hRv : R = 153 := by simp only [rk, o0, ht, ↓reduceIte] at hR; split_ifs at hR <;> omega
    refine warp_lanes hA hx hd hL (extra := ∅) (st := 0) (by rw [h0, Nat.add_zero]; exact hbe)
      (fun t' hw => ?_) (by simp) hrt
    have ht' := warp0 hw ht
    obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
    obtain ⟨a, u, ha⟩ := twt_arr hA hx t' ht' hp' hs' (by omega)
    rw [hw] at ha
    exact ⟨a, _, u, ha, hL.done a t' _ _ _ ha (by simp only [rk, o0, ht', ↓reduceIte]; split_ifs <;> omega)⟩
  · have hRv : R = 225 := by simp only [rk, o0, ht, ↓reduceIte] at hR; split_ifs at hR <;> omega
    refine warp_lanes hA hx hd hL (extra := ∅) (st := 0) (by rw [h0, Nat.add_zero]; exact hbe)
      (fun t' hw => ?_) (by simp) hrt
    have ht' := warp0 hw ht
    obtain ⟨i', k', j', y', hp', hs', hr'⟩ := hL.reach t'
    obtain ⟨a, u, ha⟩ := dealloc_arr hA hx t' ht' hp' hs' (by omega)
    rw [hw] at ha
    exact ⟨a, _, u, ha, hL.done a t' _ _ _ ha (by simp only [rk, o0, ht', ↓reduceIte]; split_ifs <;> omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- **Lane 0's allocator wait answers where it is least-ranked**: the free, a write of the allocator after it, waits for
it (`Enables`'s first arm), so it is not done; the allocator's only other writer is the wait itself, so in the stall's
execution its one write is its initial value, which has room. -/
theorem room_ans {D : E → Prop} {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}} {R : Nat}
    (hL : Least d runs X D H R) {b : E} (hb : X.WaitsAt D b) {t : Th fill out} {bb : Nat} {w : Val}
    (ht : (t.2 : Nat) = 0)
    (hbe : X.ev b = .own t (t, 3) 2 (.acc ⟨[.alloc 0], .rmw .weak (.alloc bb 1) (some (.wait (.room 1))) w⟩))
    {v : Val}
    (hrt : H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (X.fp b) v) :
    ((X.acc? b).map fun a => (a.2.withVal v).answers) ≠ some false := by
  classical
  have hx' := hx
  obtain ⟨name, -, hcov, hn, hro, -⟩ := hx'
  -- every done write of the allocator is its initial value
  have hwr : ∀ x : {e // D e}, H.Writes x → H.In x (.alloc 0) → H.IsInit x := by
    intro x hxw hxl
    have hs := hL.perf.agree x
    have hxw' := hs.2.2.1.1 hxw
    have hxl' : X.In x.1 (.alloc 0) := by simpa [Exec.In, hs.1] using hxl
    refine hs.2.2.2.1.2 ?_
    by_contra hni
    cases hev : X.ev x.1 with
    | init l v => exact hni ⟨l, v, hev⟩
    | own t' r' k' y' =>
      obtain ⟨i, jj, rfl, -, hsh⟩ := own_shape hA hx hev
      simp only [Exec.In, Exec.fp, hev] at hxl'
      simp only [Exec.Writes, Exec.acc?, hev] at hxw'
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv, (bar_env t').1, meet_env t'] at hsh
      cases_type* Or And Exists
      all_goals subst_vars
      all_goals first
        | (simp [Ev.fp, Op.writes, ta4, tile4, tileB, full8, q4, p8] at hxl' hxw'; done)
        | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hxl')) (by simp))
        | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hxl')) (by simp))
        | (obtain rfl : t' = t := KLaunch.line_th_eq (by omega)
           have := own_unique hA (fun _ => .refl) hx hev hbe (hx.upTo.own_lt hev) 0 fun j z hz _ => by
             simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, ht, ↓reduceIte] at hz
             cases_type* Or And Exists <;> omega
           exact hb.1 (this ▸ x.2))
        | (obtain rfl : t' = t := KLaunch.line_th_eq (by omega)
           have hpo := Prog.po_own hro hbe hev (.inl (by norm_num))
           exact hb.1 (hL.waits b x.1 x.2 (.inl ⟨.inl hb.2.1, hpo, .inr ⟨.inl (by
             simp [Exec.Writes, Exec.acc?, hev, Op.writes]), .inr (.inl fun h => h.2 (by
             simp [Exec.Reads, Exec.acc?, hev, Op.reads]))⟩⟩)))
    | unit i bd =>
      exfalso
      simp only [Exec.In, Exec.fp, hev] at hxl'
      simp only [Exec.Writes, Exec.acc?, hev] at hxw'
      obtain ⟨t', n, x', -, ⟨-, -, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v', rfl⟩ |
        ⟨-, -, a, ls, x'', m', hc, -, l, hl', rfl⟩⟩ := unit_shape hA hx hev
      · simp [Op.writes] at hxw'
      · obtain ⟨-, -, -, -, hds, -⟩ := hok
        obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hxl'
        simp at hc
      · simp [Access.signal, full8] at hxl'
      · simp [Op.writes] at hxw'
  -- the stall's one write of the allocator, its initial value, has room
  obtain ⟨e1, he1⟩ := hcov (.init (.alloc 0)) (by simp [Prog.evAt])
  obtain ⟨v1, hi1⟩ : ∃ v1, X.ev e1 = .init (.alloc 0) v1 := by
    have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
    cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
    obtain ⟨rfl, rfl⟩ := this; exact ⟨_, rfl⟩
  let x1 : {e // D e} := ⟨e1, hL.init e1 ⟨_, _, hi1⟩⟩
  have hbl : X.In b (.alloc 0) := by simp [Exec.In, Exec.fp, hbe, Ev.fp]
  obtain ⟨wl, hwl1, hwl2, hwl3⟩ := last_write (G := H) (A := ∅) (l := .alloc 0) hL.adm
    (fun x hx hl => .inl (hwr x hx hl)) (by simp) (w0 := x1) ((hL.perf.agree x1).2.2.2.1.2 ⟨_, _, hi1⟩)
    (by rw [Exec.In, (hL.perf.agree x1).1]; exact (show X.In e1 (.alloc 0) by simp [Exec.In, Exec.fp, hi1]))
  have hval : ∀ x : {e // D e}, H.Writes x → H.In x (.alloc 0) → H.wv x = .tmem TmemState.init := by
    intro x hxw hxl
    obtain ⟨l', v', he'⟩ := (hL.perf.agree x).2.2.2.1.1 (hwr x hxw hxl)
    have hl' : X.In x.1 (.alloc 0) := by simpa [Exec.In, (hL.perf.agree x).1] using hxl
    obtain rfl : Loc.alloc 0 = l' := by simpa [Exec.In, Exec.fp, he'] using hl'
    rw [(hL.perf.agree x).2.2.2.2.2, Exec.wv, he', hx.initial_value he']
    simp [KLaunch.prog, KLaunch.init, Loc.init]
  obtain ⟨w'', l', ⟨hbl', hw'1, hw'2, hw'3⟩, hv⟩ :=
    hrt.object_source (hrt.obj_of (w := wl) ⟨hbl, hwl1, hwl2, hwl3⟩ (by rw [hval wl hwl1 hwl2]; rfl))
  obtain rfl : l' = .alloc 0 := by simpa [Exec.In, Exec.fp, hbe, Ev.fp] using hbl'
  rw [hval w'' hw'1 hw'2] at hv
  subst hv
  intro hans
  simp [Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval] at hans
  revert hans
  decide

/-- **A least-ranked wait on `full` answers**: lane 0 and thread 32 hold positions of rank 129 or above, so
lane 0's init (record 12) and arrival at the first `bar.sync 0` (record 13), thread 32's wait there (record 3), its
after-fence (record 8) and its commit (record 16), all of lower rank, are done, and the commit's arrive-on with it; in
the stall's execution the init reaches the commit's issue in base causality (`BarWord.sync`, `CausalPo`), so it is caused
before the arrive-on (`Copy.init_signal`), `full`'s one write but the init and initial values (`full_writer`): the
arrive-on read the init and is each byte's last write (`one_update`), its phase 0 complete. -/
theorem full_ans (hd : decodeKernelText text = .ok d) {D : E → Prop} {H : Exec (ids (Th fill out) Nat Nat Loc) {e // D e}}
    {R : Nat} {q : E} {t : Th fill out} {w : Val} (hL : Least d runs X D H R) (ht : (t.2 : Nat) < 32)
    (hqe : X.ev q = .own t (t, 15 + o0 t.2) 1 (.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩))
    (hR : rk t.2 (15 + o0 t.2) 1 = R) {v : Val}
    (hrt : H.Returns (fun w l => X.In q l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
      (X.fp q) v) :
    ((X.acc? q).map fun a => (a.2.withVal v).answers) ≠ some false := by
  classical
  have hx' := hx
  obtain ⟨-, -, -, -, hro, -⟩ := hx'
  have hroH : H.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := hL.perf.2.1.trans hro
  have hRv : R = 129 := by rw [← hR]; simp only [rk, o0, ht, ↓reduceIte]; split_ifs <;> omega
  subst hRv
  obtain ⟨t0, h00⟩ : ∃ t0 : Th fill out, (t0.2 : Nat) = 0 :=
    ⟨(t.1, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  obtain ⟨t32, h32⟩ : ∃ t32 : Th fill out, (t32.2 : Nat) = 32 :=
    ⟨(t.1, ⟨32, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  -- lane 0 and thread 32 hold positions of rank 129 or above
  obtain ⟨i1, k1, j1, y1, hp1, hs1, hr1⟩ := hL.reach t0
  obtain ⟨i2, k2, j2, y2, hp2, hs2, hr2⟩ := hL.reach t32
  have hr1' : 129 ≤ rk t0.2 i1 k1 := le_trans (le_min le_rfl (by norm_num)) hr1
  have hr2' : 129 ≤ rk t32.2 i2 k2 := le_trans (le_min le_rfl (by norm_num)) hr2
  rw [h00] at hr1'
  rw [h32] at hr2'
  have hl1 := (positions_prefix (List.prefix_refl _) hp1).2
  have hl2 := (positions_prefix (List.prefix_refl _) hp2).2
  obtain ⟨-, h1a, h1b, -, -⟩ := shape_le hs1
  obtain ⟨-, h2a, h2b, -, -⟩ := shape_le hs2
  have hl0 : 13 ≤ (runs t0).length := by simp only [rk, o0] at hr1'; split_ifs at hr1' <;> omega
  have hl32 : 17 ≤ (runs t32).length := by simp only [rk, o32] at hr2'; split_ifs at hr2' <;> omega
  -- lane 0's init and arrival; thread 32's wait, after-fence, commit and arrive-on
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  have h13 := init_rec hs0 hl0
  obtain ⟨i0, hi0⟩ := hx.own_event (t := t0) (i := 12) (k := 0) (j := 0) (x := .acc ⟨full8, .fresh c1⟩)
    (by simp [ownAt, h13, ini])
  obtain ⟨-, a, -, -, ua, -, -, ha, hra0, -⟩ := bar_evs hA hx t0 (m := 0) (by norm_num) hp1 hs1
    (by rw [rk_bar (m := 0) (by norm_num), if_pos rfl, h00]; omega)
  obtain ⟨-, -, b, -, u, wb, -, -, -, hb⟩ := bar_evs hA hx t32 (m := 0) (by norm_num) hp2 hs2
    (by rw [rk_bar (m := 0) (by norm_num), if_pos rfl, h32]; omega)
  obtain ⟨k32, s32, hs32⟩ := hA t32
  rw [h32] at hs32
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem ((run_has hs32).1 rfl (by omega)))
  obtain ⟨-, -, -, -, -, -, wc, -, -, -, -, -, -, h17⟩ := run_mma hs32 hl32
  obtain ⟨sg, ic, vc, hsg, hic⟩ := commit_event hA hx h17 (by simp [ownAt, h17, commit])
  -- all of rank below 129: done
  have hDi : D i0 := hL.done i0 t0 _ _ _ hi0 (by rw [h00]; decide)
  have hDa : D a := hL.done a t0 _ _ _ ha (by rw [rk_bar (m := 0) (by norm_num), if_pos rfl]; norm_num)
  have hDb : D b := hL.done b t32 _ _ _ hb (by rw [rk_bar (m := 0) (by norm_num), if_pos rfl]; norm_num)
  have hDf : D f := hL.done f t32 _ _ _ hf (by rw [h32]; decide)
  have hDc : D ic := hL.done ic t32 _ _ _ hic (by rw [h32]; decide)
  have hDs : D sg := hL.unit sg ic hDc (by simp [Exec.issueOf, hsg])
  obtain ⟨xi, rfl⟩ : ∃ x : {e // D e}, x.1 = i0 := ⟨⟨i0, hDi⟩, rfl⟩
  obtain ⟨xa, rfl⟩ : ∃ x : {e // D e}, x.1 = a := ⟨⟨a, hDa⟩, rfl⟩
  obtain ⟨xb, rfl⟩ : ∃ x : {e // D e}, x.1 = b := ⟨⟨b, hDb⟩, rfl⟩
  obtain ⟨xf, rfl⟩ : ∃ x : {e // D e}, x.1 = f := ⟨⟨f, hDf⟩, rfl⟩
  obtain ⟨xc, rfl⟩ : ∃ x : {e // D e}, x.1 = ic := ⟨⟨ic, hDc⟩, rfl⟩
  obtain ⟨xs, rfl⟩ : ∃ x : {e // D e}, x.1 = sg := ⟨⟨sg, hDs⟩, rfl⟩
  have hiH := hL.perf.own (x := xi) hi0
  have haH := hL.perf.own (x := xa) ha
  have hbH := hL.perf.own (x := xb) hb
  have hfH := hL.perf.own (x := xf) hf
  have hcH := hL.perf.own (x := xc) hic
  obtain ⟨_, hsH⟩ := hL.perf.unit_rmw (x := xs) hsg
  -- in the stall's execution, the init is caused before the arrive-on
  have hsync : H.Sync xa xb := (bar_done hA hx hd hL).sync hL.adm (hL.perf.arrives.2 ⟨_, _, _, ha⟩)
    (hL.perf.waitsOn.2 ⟨_, _, _, hb⟩) (hra0.trans_le (Nat.zero_le _))
  have hbase : H.BasePath xi xc :=
    .tail (.tail (.tail (.single (.inl ⟨Prog.po_own hroH hiH haH (.inl (by simp [bp, o0, h00])),
        by simp [Exec.tcgen05, hiH, haH]⟩))
      (.inr (.inl ⟨hsync, not_restrictedFence_acc haH, not_restrictedFence_acc hbH⟩)))
      (.inl ⟨Prog.po_own hroH hbH hfH (.inl (by simp [bp, h32])),
        by simp [Exec.tcAfterFence, hfH]⟩))
      (.inl ⟨Prog.po_own hroH hfH hcH (.inl (by norm_num)),
        by simp [Exec.tcgen05, hfH, hcH, AsyncOp.tcgen05, AsyncOp.committed]⟩)
  have hcs : H.Cause xi xs :=
    Copy.init_signal hiH hsH rfl (fun l => by simp [Exec.In, Exec.fp, hiH, hsH, Ev.fp]) hbase
  -- `full`'s writes: initial values, the init and the arrive-on
  have hwH : ∀ x, H.Writes x → H.Overlap x xi → H.IsInit x ∨ x = xi ∨ x = xs := by
    intro x hxw ⟨l, hxl, hil⟩
    have hs := hL.perf.agree x
    by_cases hxi : H.IsInit x
    · exact .inl hxi
    have hl8 : l ∈ full8 := by simpa [Exec.In, Exec.fp, hiH, Ev.fp] using hil
    rcases full_writer hA hx (hs.2.2.1.1 hxw) (fun h => hxi (hs.2.2.2.1.2 h))
        (by simpa [Exec.In, hs.1] using hxl) hl8 with ⟨t', h0', he'⟩ | ⟨t', i', x', v', h32', hi', he'⟩
    · obtain rfl := KLaunch.line_th_eq (h0'.trans h00.symm)
      exact .inr (.inl (Subtype.ext (own_one hx (z := .acc ⟨full8, .fresh c1⟩) h13 rfl he' hi0)))
    · obtain rfl := KLaunch.line_th_eq (h32'.trans h32.symm)
      obtain rfl := own_one hx (z := .issue .commit) h17 rfl hi' hic
      exact .inr (.inr (Subtype.ext (commit_unique hA hx he' hsg hic h32)))
  -- the arrive-on read the init and is each byte's last write: phase 0 is complete, and the wait answers
  obtain ⟨hiw, hir, hiv⟩ := LemSync.mb_init hiH
  have hl0' : (.byte "full" (some (0, none)) 0 : Loc) ∈ H.fp xi := by simp [Exec.fp, hiH, Ev.fp, full8]
  have hfa : H.fp xs = H.fp xi := by simp [Exec.fp, hsH, hiH, Ev.fp]
  have hsr : H.Reads xs := by simp [Exec.Reads, Exec.acc?, hsH, Op.reads]
  have hsw : H.Writes xs := by simp [Exec.Writes, Exec.acc?, hsH, Op.writes]
  have hsi : ¬H.IsInit xs := by rintro ⟨l, v, h⟩; rw [hsH] at h; cases h
  obtain ⟨hra, hlast⟩ := one_update hL.adm hwH hiw hir hl0' hsr hsw hsi hfa hcs
    (Or.inl ⟨by rw [hiv]; simp [Val.obj], by rw [hfa]; exact List.ne_nil_of_mem hl0'⟩)
  have hrv : H.rv xs = vc := by simp [Exec.rv, Exec.acc?, hsH, Op.rv?]
  have hwv : H.wv xs = .mbar ⟨1, 1, 1, 0⟩ := by
    have h1 : H.wv xs = (Upd.eval (.mb 1 0) vc).getD vc := by simp [Exec.wv, Exec.acc?, hsH]
    rw [h1, ← hrv, hra, hiv]
    first | decide | rfl
  have hsl0 : H.In xs (.byte "full" (some (0, none)) 0) := by simp only [Exec.In, hfa]; exact hl0'
  obtain ⟨w', l', ⟨hql', hw'1, hw'2, hw'3⟩, hv⟩ := hrt.object_source (hrt.obj_of (w := xs)
    ⟨by simp [Exec.In, Exec.fp, hqe, Ev.fp, full8], hsw, hsl0, (hlast xs _ hsw hsl0 hl0').2 rfl⟩ (by rw [hwv]; rfl))
  have hl' : l' ∈ H.fp xi := by simpa [Exec.In, Exec.fp, hqe, Ev.fp, hiH] using hql'
  obtain rfl := (hlast w' l' hw'1 hw'2 hl').1 hw'3
  intro hans
  rw [← hv, hwv] at hans
  simp [Exec.acc?, hqe, Op.withVal, Op.answers, Cond.eval] at hans

/-- **A least-ranked waiting event answers** (`Answers`): at a warp's word (`warp_waits`), the barrier's (`bar_ans`),
the allocator (`room_ans`), `full` (`full_ans`). -/
theorem answers (hd : decodeKernelText text = .ok d) : Answers d runs X := by
  intro D H R b hL hb hR v hrt
  obtain ⟨t, r, k, y, hbe⟩ := hb.thread
  obtain ⟨w, ⟨ht, h⟩ | ⟨ht, bb, h⟩ | ⟨ht, h⟩ | ⟨m, hm, h⟩ | ⟨m, hm, q, h⟩ | ⟨ht, h⟩ | ⟨ht, h⟩ | ⟨ht, h⟩ | ⟨ht, h⟩⟩ :=
    block_kind hA hx hbe hb.2.1
  all_goals simp only [rkE, h] at hR
  · exact warp_waits hA hx hd hL hrt (.inl ⟨ht, h, hR⟩)
  · exact room_ans hA hx hL hb ht h hrt
  · exact warp_waits hA hx hd hL hrt (.inr (.inl ⟨ht, h, hR⟩))
  · exact warp_waits hA hx hd hL hrt (.inr (.inr (.inl ⟨m, hm, h, hR⟩)))
  · exact bar_ans hA hx hd hL hm h hR hrt
  · exact full_ans hA hx hd hL ht h hR hrt
  · exact warp_waits hA hx hd hL hrt (.inr (.inr (.inr (.inl ⟨ht, h, hR⟩))))
  · exact warp_waits hA hx hd hL hrt (.inr (.inr (.inr (.inr (.inl ⟨ht, h, hR⟩)))))
  · exact warp_waits hA hx hd hL hrt (.inr (.inr (.inr (.inr (.inr ⟨ht, h, hR⟩)))))

/-- **No hang** (`Exec.HangAt`), admitted or not, when a thread all of whose events are done has its run's records
(`Full`) and a least-ranked waiting event answers (`Answers`): a waiting event waits only for its thread's earlier
events, all done, so its condition fails in the stall's execution; take a waiting event of least rank: an event of lower
rank not done lies at or after a waiting event of no higher rank (`rk_mono`), and a thread with an event not done waits,
at the least rank or above, or is `Full`, its exit at rank 232 or above. -/
theorem hang_free {D : E → Prop}
    (hF : ∀ t, (∀ e, X.thOf e = some t → D e) → Full ((launch fill out).env d t.1 t.2) t.2 (runs t))
    (hans : Answers d runs X) : ¬X.HangAt D := by
  classical
  rintro ⟨hDi, hDc, hDu, hDt, ⟨e0, he0, hne0⟩, -, H, hperf, hHadm, hwait⟩
  -- a waiting event waits only for its thread's earlier events, all done: its condition fails in `H`
  have hret : ∀ b, X.WaitsAt D b → ∃ v, H.Returns (fun w l => X.In b l ∧ H.Writes w ∧ H.In w l ∧
      ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') (X.fp b) v ∧
      ((X.acc? b).map fun a => (a.2.withVal v).answers) = some false := by
    intro b hb
    have one : ∀ a, (X.grant? a).isSome → X.fp a = [.alloc 0] := by
      intro a ha
      obtain ⟨⟨⟨t,q⟩,k⟩,hkey⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨_,_,_,_,_,_,he⟩ := Exec.grant_event hkey
      obtain ⟨w, ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩⟩ :=
        block_kind hA hx he (by simp [Exec.blocks,Exec.acc?,he,Op.blocks])
      all_goals first | (rw [he] at h; cases h; done) | simp [Exec.fp,h,Ev.fp]
    exact (hwait b hb).one_word hHadm (.alloc 0) one
  -- a thread with an event not done waits (a unit event's issuer is not done)
  have hwt : ∀ t e, X.thOf e = some t → ¬D e → ∃ b, X.WaitsAt D b ∧ X.thOf b = some t := by
    intro t e he hne
    obtain ⟨a, hta, hna, hat⟩ : ∃ a, X.IsThread a ∧ ¬D a ∧ X.thOf a = some t := by
      cases hev : X.ev e with
      | init l v => simp [Exec.thOf, hev] at he
      | own t1 r k y => exact ⟨e, ⟨_, _, _, _, hev⟩, hne, he⟩
      | unit i bd =>
        cases hi : X.ev i with
        | own t1 r k y =>
          refine ⟨i, ⟨_, _, _, _, hi⟩, fun hDi' => hne (hDu e i hDi' (by simp [Exec.issueOf, hev])), ?_⟩
          simpa [Exec.thOf, hev, hi] using he
        | _ => simp [Exec.thOf, hev, hi] at he
    obtain ⟨b, hb, hbe⟩ := hDt a hta hna
    refine ⟨b, hb, ?_⟩
    rcases hbe with rfl | ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, -⟩
    · exact hat
    · simp only [Exec.thOf, h2] at hat; simp [Exec.thOf, h1, hat]
  -- a waiting event of least rank
  have hex : ∃ m, ∃ b, X.WaitsAt D b ∧ rkE X b = m :=
    let ⟨b, hb, _⟩ := hDt e0 he0 hne0
    ⟨_, b, hb, rfl⟩
  obtain ⟨b, hb, hm⟩ := Nat.find_spec hex
  have hmin : ∀ b', X.WaitsAt D b' → Nat.find hex ≤ rkE X b' := fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  have hdone : ∀ a (t : Th fill out) i k y, X.ev a = .own t (t, i) k y → rk t.2 i k < Nat.find hex → D a := by
    intro a t i k y hae hlt
    by_contra hna
    obtain ⟨b', hb', hba⟩ := hDt a ⟨_, _, _, _, hae⟩ hna
    obtain ⟨t', r', kb, z, hbe⟩ := hb'.thread
    have h1 := hmin b' hb'
    obtain ⟨ib, jb, rfl, -, hsb⟩ := own_shape hA hx hbe
    obtain ⟨ia, ja, hia, -, hsa⟩ := own_shape hA hx hae
    obtain rfl := (Prod.mk.inj hia).2
    rw [show rkE X b' = rk t'.2 ib kb by simp only [rkE, hbe]] at h1
    rcases hba with rfl | hpo
    · rw [hae, Event.own.injEq] at hbe
      obtain ⟨rfl, h2, rfl, -⟩ := hbe
      obtain rfl := (Prod.mk.inj h2).2
      omega
    · obtain ⟨rfl, hlt'⟩ := hx.upTo.po_at hpo hbe hae
      have := rk_mono hsb hsa hlt'
      omega
  have hreach : ∀ t : Th fill out, ∃ i k j y, (i, k, j, y) ∈ positions (runs t) ∧
      Shape ((launch fill out).env d t.1 t.2) t.2 i k j y ∧ min (Nat.find hex) 232 ≤ rk t.2 i k := by
    intro t
    obtain ⟨k0, s0, hs0⟩ := hA t
    by_cases hall : ∀ e, X.thOf e = some t → D e
    · obtain ⟨s, -, ⟨ht, a, rs0, hD, hrs⟩ | ⟨ht, rs0, hQ, hrs⟩⟩ := hF t hall
      · have hp : (rs0.length, 0, 0, Ev.exit) ∈ positions (runs t) := by
          rw [hrs]; exact pos_of (List.prefix_refl _) (by simp [posFrom, ex])
        refine ⟨_, _, _, _, hp, (shape hs0).1 _ _ _ _ hp, ?_⟩
        rw [(hD.shaped ht).2]
        simp only [rk, o0, ht, ↓reduceIte]
        split_ifs <;> omega
      · have hp : (rs0.length, 0, 0, Ev.exit) ∈ positions (runs t) := by
          rw [hrs]; exact pos_of (List.prefix_refl _) (by simp [posFrom, ex])
        refine ⟨_, _, _, _, hp, (shape hs0).1 _ _ _ _ hp, ?_⟩
        rw [(hQ.shaped ht).2]
        simp only [rk, o32, show ¬(t.2 : Nat) < 32 by omega, ↓reduceIte]
        split_ifs <;> omega
    · push Not at hall
      obtain ⟨e, he, hne⟩ := hall
      obtain ⟨b', hb', hbt⟩ := hwt t e he hne
      obtain ⟨t', r', kb, z, hbe⟩ := hb'.thread
      obtain rfl : t' = t := by simpa [Exec.thOf, hbe] using hbt
      obtain ⟨ib, jb, rfl, hpb, hsb⟩ := own_shape hA hx hbe
      have h1 := hmin b' hb'
      rw [show rkE X b' = rk t'.2 ib kb by simp only [rkE, hbe]] at h1
      exact ⟨ib, kb, jb, z, hpb, hsb, le_trans (min_le_left _ _) h1⟩
  obtain ⟨v, hrt, hns⟩ := hret b hb
  exact hans ⟨hperf, hHadm, hDi, hDc, hDu, hDt, hdone, hreach⟩ hb hm v hrt hns

end Ends

/-- **The program does not hang** (`Prog.Hangs`), for every launch, any fill word and output allocation: a thread all
of whose events are done has exited, so its run is `Full` (`hang_free`, `answers`). A thread with no step is
`Prog.Undefined`'s, not a hang: where the output store cannot reach `out` (too small, misaligned), the run stops there,
and this still holds; that the kernel ends is `Prog.Safe` whole. -/
theorem no_hang {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc} :
    ¬((launch fill out).prog d).Hangs := by
  rintro ⟨runs, hsched, E, X, D, hx, hh, hth⟩
  have hR := (Prog.Runs.of_post hsched hth).1
  have hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th) := fun th =>
    let ⟨s, g, _⟩ := hth th
    ⟨_, s, th_ann hd th g⟩
  exact hang_free hA hx (fun th hall => let ⟨_, g, hxs⟩ := hth th
    th_full hd th g (hx.exited ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hR (hxs hall)))
    (answers hA hx hd) hh

/-- **The multiply is safe but for `Prog.Undefined`**, for every fill word and output allocation (`launch fill out`):
`Prog.Safe`'s second conjunct, bounded runs in which nothing goes wrong or is faulty (`safe_runs`), and its third, no
hang (`no_hang`). Its first, `¬Prog.Undefined` (every thread has a step: addresses the launch reaches, the multiply's
function, the `.aligned` meetings), is `MmaHandoff.defined`'s, for an output allocation 4-aligned with room
for the 32 words; without it these two do not show that the kernel runs: where the output store cannot reach `out`,
a thread stops there with no step, and both still hold. `MmaHandoff.claim` joins the three. -/
theorem safe_parts {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc} :
    (∃ n, ∀ runs, ((launch fill out).prog d).Runs runs →
      ∀ (E : Type) (X : Exec (ids (Th fill out) Nat Nat Loc) E), ((launch fill out).prog d).Executes runs X →
        X.Admitted → (∀ t, (runs t).length ≤ n) ∧ ¬X.Wrong ∧
          (((launch fill out).prog d).Complete runs → ¬X.Faulty)) ∧
    ¬((launch fill out).prog d).Hangs :=
  ⟨safe_runs hd, no_hang hd⟩

#print axioms no_hang
#print axioms safe_parts

end Lachesis.MmaHandoff
