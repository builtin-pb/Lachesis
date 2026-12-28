import Kernels.AllReduceSglOneFence.Host
import Kernels.AllReduceSglOneFence.Acts

/-! # What each kernel's thread does

**A copy** (`copyActs`): its parameters; the wait for the launches before; the word that later ones may start; 32 bytes read and written, if its number is below the count.

**A sum** (`sumActs`), of thread `u` in block `c` on rank `r`. Each rank has two words that count, `W` (0) and `B` (1):
* its parameters, and the wait for the launches before;
* `enter`: thread `q` of block 0 adds one to rank `q`'s `W`, for each rank `q` but its own, and thread `r` of every block looks at its own rank's `W` until it is 7 or more. Then the block's barrier (`bar 0`);
* the trips of its loop, by fours, then two, then one: for each, eight numbers read from all eight workspaces (`gather`), and then for each their sums stored into all (`scatter`);
* the signal to dependents (inert on the ordinary stream), and the block's barrier (`bar 1`);
* `leave`: thread `r` of every block adds one to its rank's `B`. That of block 0 looks at `B` until it is 32 or more, takes 32 away, fences, adds one to every rank's `W`, looks at its own until it is 15 or more, and takes 15 away. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow

abbrev Rec := StepOut (Option Nat × Loc)
abbrev Answer := Told × Pick

/-! ## The records -/

/-- `k` bytes from `off` of launch `κ`'s allocation `a`; and of its parameter `n`. -/
def mem (κ a k off : Nat) : List (Option Nat × Loc) := (List.range k).map fun b => (some κ, .heap a (off + b))
def par (κ : Nat) (n : String) (k off : Nat) : List (Option Nat × Loc) := (List.range k).map fun b => (some κ, .byte n none (off + b))

def one (x : Ev (Option Nat × Loc)) : Rec := ⟨[[x]], []⟩
def arg (κ : Nat) (n : String) (k off : Nat) (v : Val) : Rec := one (.acc ⟨par κ n k off, .read .weak .ret v⟩)

/-- Later launches may start; the answer says whether this was the block's first word of it. -/
def letGo (w : Answer) : Rec := one (.launchDependents (w.2.num 0 != 0))

/-- Word `c` of rank `q`, and the scope of all that is done to it: `B` is for its own rank alone. -/
def word (κ q c : Nat) : List (Option Nat × Loc) := mem κ (8 + q) 4 (128 * c + 4)
def reach (c : Nat) : Scope := if c = 0 then .sys else .gpu
def add (κ q c : Nat) (ord : Wr) (v : Nat) (w : Answer) : Rec :=
  one (.acc ⟨word κ q c, .rmw (.strong (.relaxed, ord) (reach c)) (.atom (.alu (.add 32)) [v] 4) none (w.1.own 0)⟩)
/-- The word is short of `θ`: look again. -/
def short (θ : Nat) : Cond := .cmp .lt 32 false θ true
def look (κ q c θ : Nat) (w : Answer) : Rec :=
  ⟨[[.acc ⟨word κ q c, .read (.strong .acquire (reach c)) (.test (short θ)) (w.1.own 0)⟩], [.acc ⟨word κ q c, .read (.strong .acquire (reach c)) (.wait (short θ)) (w.1.own 1)⟩]], []⟩

/-- The places that `m` elements of `k` bytes at `off` of the multicast address have in the eight workspaces, each with the element's number. -/
def tiles (κ k m off : Nat) : List (List (Option Nat × Loc) × Nat) :=
  (List.range 8).flatMap fun q => (List.range m).map fun i => (mem κ (18 + q) k (off + i * k), i)
def gather (κ off : Nat) (w : Answer) : Rec := ⟨[(tiles κ 2 8 off).zipIdx.map fun ((l, _), j) => .acc ⟨l, .read .weak .ret (w.1.own j)⟩], []⟩
/-- The eight sums that a `gather` leaves, as one number. -/
def sums (w : Answer) : Nat := w.2.num 64 % 2 ^ 128
def scatter (κ off x : Nat) : Rec := ⟨[(tiles κ 4 4 off).map fun (l, i) => .acc ⟨l, .write .weak (bits x (32 * i) 32)⟩], []⟩
/-- Each of them is a sum of what the eight workspaces gave. -/
def Adds (w : Answer) : Prop := ∀ i < 8, (Reduction.sum Float.bf16 Float.f32).gives ((List.range 8).map fun q => (w.1.own (8 * q + i)).loaded 2 (w.2.num (8 * q + i))) (bits (sums w) (16 * i) 16) = true

/-- A copy's bytes. -/
def fetch (κ a off : Nat) (w : Answer) : Rec := ⟨[(List.range 4).map fun i => .acc ⟨mem κ a 8 (off + i * 8), .read .weak .ret (w.1.own i)⟩], []⟩
def put (κ a off : Nat) (w : Answer) : Rec := ⟨[(List.range 4).map fun i => .acc ⟨mem κ a 8 (off + i * 8), .write .weak ((w.1.own i).loaded 8 (w.2.num i) % 2 ^ 64)⟩], []⟩

/-- Meeting `m` at barrier 0, on line `pc`: the warp's, then the block's; or a warp's that failed. -/
def agrees (pc : Nat) (w : Answer) : Bool := w.1.ins.all (·.site == pc) && ArgOk 0 w.1.ins
def met {L : Type} (e : Env Nat L) (pc m : Nat) (w : Answer) : StepOut L :=
  ⟨syncEvs e { e.start with pc := pc, meets := m } full 0 false w.1 ++ barEvs (e.bar 0) (0, none) 0 512 1 true (w.1.own 2) (w.1.own 3), []⟩
def unmet {L : Type} (e : Env Nat L) (pc m : Nat) (w : Answer) : StepOut L := ⟨[[.meet (e.meet full m) ⟨pc, 0⟩ w.1.ins], [.fail]], []⟩
def bar {L : Type} (e : Env Nat L) (pc m : Nat) (w : Answer) : StepOut L := if agrees pc w then met e pc m w else unmet e pc m w

/-! ## The lists -/

/-- The labels of a sum's second half come after those of its rounds, however many. -/
def far : Nat := 2 ^ 40

/-- A thread's share of `N` groups of eight numbers on rank `r`, and the group it begins at. -/
def share (N r : Nat) : Nat := N / 8 + if r < N % 8 then 1 else 0
def first (N r : Nat) : Nat := r * (N / 8) + min r (N % 8)
/-- The rounds of the thread whose first group is `e`, of `q`; each round goes 32 blocks of 512 on. -/
def rounds (e q : Nat) : Nat := (q - e + 16383) / 16384

/-- The groups of `R` trips, each with its first and its number: fours, then two, then one. And the first of trip `n`'s group. -/
def groups (R : Nat) : List (Nat × Nat) := (List.range (R / 4)).map (fun g => (4 * g, 4)) ++ ((if 2 ≤ R % 4 then [(R / 4 * 4, 2)] else []) ++ if R % 2 = 1 then [(R - 1, 1)] else [])
def lead (R n : Nat) : Nat := if n < R / 4 * 4 then n / 4 * 4 else if n < R / 2 * 2 then n / 2 * 2 else n

theorem of_groups {R : Nat} {p : Nat × Nat} (h : p ∈ groups R) : p.2 ≤ 4 ∧ p.1 + p.2 ≤ R ∧ ∀ j < p.2, lead R (p.1 + j) = p.1 := by
  simp only [groups, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨g, hg, rfl⟩ | h | h
  · refine ⟨by simp, by simp only; omega, fun j hj => ?_⟩
    simp only at hj ⊢; unfold lead; rw [ite_eq_left (by omega)]; omega
  · split at h <;> simp at h
    subst h
    refine ⟨by simp, by simp only; omega, fun j hj => ?_⟩
    simp only at hj ⊢; unfold lead; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · split at h <;> simp at h
    subst h
    refine ⟨by simp, by simp only; omega, fun j hj => ?_⟩
    simp only at hj ⊢; unfold lead; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

theorem group_of {R n : Nat} (h : n < R) : ∃ p ∈ groups R, ∃ j < p.2, n = p.1 + j := by
  simp only [groups, List.mem_append, List.mem_map, List.mem_range]
  by_cases a : n < R / 4 * 4
  · exact ⟨_, .inl ⟨n / 4, by omega, rfl⟩, n % 4, by simp only; omega, by simp only; omega⟩
  by_cases b : n < R / 2 * 2
  · exact ⟨(R / 4 * 4, 2), .inr (.inl (by rw [ite_eq_left (by omega)]; exact .head _)), n % 2, by simp only; omega, by simp only; omega⟩
  · exact ⟨(R - 1, 1), .inr (.inr (by rw [ite_eq_left (by omega)]; exact .head _)), 0, by simp, by simp only; omega⟩

theorem groups_inc (R : Nat) : (groups R).Pairwise fun p q => p.1 + p.2 ≤ q.1 := by
  unfold groups
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_map]
  refine ⟨List.pairwise_lt_range.imp fun h => by simp only; omega, ⟨by split <;> simp, by split <;> simp, ?_⟩, ?_⟩
  · intro p hp q hq; split at hp <;> split at hq <;> simp at hp hq; subst p q; simp only; omega
  · intro p hp q hq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp; have := List.mem_range.1 hg
    rcases List.mem_append.1 hq with hq | hq <;> split at hq <;> simp at hq <;> subst q <;> simp only <;> omega

variable {S : Launches} (H : Host S) (t : S.Thread)

namespace Host
/-- A thread's number in its launch; its share; the place of its round `i` in the workspaces. -/
def number (t : S.Thread) : Nat := t.2.1.val * threads t.1 + t.2.2.val
def share : Nat := AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8)
def tile (i : Nat) : Nat := 16 * (first (H.size t.1 / 16) (t.1.val % 8) + (number t + 16384 * i))
def rounds : Nat := AllReduceSglOneFence.rounds (number t) (H.share t)

def begin (t : S.Thread) : List (Nat × Rec) := if t.1.val < 8 then [] else [(0, one (.asyncWait .start))]

/-- The name of a kernel's parameter. -/
noncomputable def pname (t : S.Thread) (j : Nat) : String := (S.launches[t.1].d.params[j]?).elim "" (·.name)

/-- The address of rank `q`'s words. -/
noncomputable def ask (q : Nat) : Rec := arg t.1 (pname t 0) 8 (24 + 8 * q) (.num (H.C.words (t.1.val % 8) q))

noncomputable def enter : Script (Option Nat × Loc) := fun o =>
  let u := t.2.2.val; let r := t.1.val % 8
  (if t.2.1.val = 0 ∧ u < 8 ∧ u ≠ r then [(20, H.ask t u), (21, add t.1 u 0 .release 1 (o 21))] else []) ++
    if u = r then [(30, H.ask t r), (31, look t.1 r 0 7 (o 31))] else []

/-- To each rank, that all of this one's blocks are done. -/
noncomputable def tell : Script (Option Nat × Loc) := fun o => (List.range 8).flatMap fun q =>
  [(far + 20 + 2 * q, H.ask t q), (far + 21 + 2 * q, add t.1 q 0 .relaxed 1 (o (far + 21 + 2 * q)))]

noncomputable def leave : Script (Option Nat × Loc) := fun o =>
  let r := t.1.val % 8
  if t.2.2.val = r then (far + 10, H.ask t r) :: (far + 11, add t.1 r 1 .release 1 (o (far + 11))) ::
    if t.2.1.val = 0 then (far + 12, look t.1 r 1 32 (o (far + 12))) :: (far + 13, add t.1 r 1 .relaxed 4294967264 (o (far + 13))) ::
      (far + 14, one (.fence (.thread .release .sys))) :: (H.tell t o ++
        [(far + 40, look t.1 r 0 15 (o (far + 40))), (far + 41, add t.1 r 0 .relaxed 4294967281 (o (far + 41)))])
    else []
  else []

/-- `w` trips from `i` on: their loads, then their stores. -/
def batch (i w : Nat) : Script (Option Nat × Loc) := fun o =>
  ((List.range w).map fun j => (400 + 16 * i + 2 * j, gather t.1 (H.tile t (i + j)) (o (400 + 16 * i + 2 * j)))) ++
    (List.range w).map fun j => (409 + 16 * i + 2 * j, scatter t.1 (H.tile t (i + j)) (sums (o (400 + 16 * i + 2 * j))))

noncomputable def sumActs : Script (Option Nat × Loc) := fun o =>
  begin t ++ (2, arg t.1 (pname t 0) 8 8 (.num (H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8)))) :: (3, arg t.1 (pname t 0) 8 160 (.num (H.C.group (t.1.val % 8)))) ::
    (10, one (.asyncWait .grid)) :: (H.enter t o ++ (339, bar (S.prog.env t) 37 0 (o 339)) :: ((groups (H.rounds t)).flatMap (fun p => H.batch t p.1 p.2 o) ++
      (far - 1, letGo (o (far - 1))) :: (far, bar (S.prog.env t) 127 1 (o far)) :: (H.leave t o ++ [(far + 339, one .exit)])))

/-- The allocations between which a copy goes, and the places in them. -/
def source (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 0 then 16 else t.1.val % 8
def target (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 0 then t.1.val % 8 else 17

noncomputable def copyActs : Script (Option Nat × Loc) := fun o =>
  begin t ++ (2, arg t.1 (pname t 0) 8 0 (.num (H.dst t.1))) :: (3, arg t.1 (pname t 1) 8 0 (.num (H.src t.1))) :: (4, arg t.1 (pname t 2) 4 0 (.num (H.size t.1 / 32))) ::
    (10, one (.asyncWait .grid)) :: (11, letGo (o 11)) ::
      ((if number t < H.size t.1 / 32 then [(12, fetch t.1 (source t) (32 * number t) (o 12)), (13, put t.1 (target t) (32 * number t) (o 12))] else []) ++ [(14, one .exit)])

noncomputable def script : Script (Option Nat × Loc) := if t.1.val % 24 / 8 = 1 then H.sumActs t else H.copyActs t

/-! ## The labels grow -/

theorem enter_label {o} {p : Nat × Rec} (h : p ∈ H.enter t o) : 20 ≤ p.1 ∧ p.1 ≤ 31 := by
  unfold enter at h
  rcases List.mem_append.1 h with h | h <;> split at h <;> simp at h <;> rcases h with rfl | rfl <;> simp

theorem enter_inc {o} : (H.enter t o).Pairwise (·.1 < ·.1) := by
  unfold enter; dsimp only
  split <;> split <;> simp

theorem leave_label {o} {p : Nat × Rec} (h : p ∈ H.leave t o) : far + 10 ≤ p.1 ∧ p.1 ≤ far + 41 := by
  simp only [leave, tell] at h
  split at h
  · split at h <;> simp at h
    · rcases h with rfl | rfl | rfl | rfl | rfl | ⟨q, hq, rfl | rfl⟩ | rfl | rfl <;> simp <;> omega
    · rcases h with rfl | rfl <;> simp
  · cases h

theorem leave_inc {o} : (H.leave t o).Pairwise (·.1 < ·.1) := by
  refine List.pairwise_map.1 (?_ : ((H.leave t o).map Prod.fst).Pairwise (· < ·))
  unfold leave; dsimp only
  split
  · split
    · change ([10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41].map (far + ·)).Pairwise (· < ·)
      rw [List.pairwise_map]; decide
    · simp
  · exact .nil

theorem batch_label {o} {i w : Nat} (hw : w ≤ 4) {p : Nat × Rec} (h : p ∈ H.batch t i w o) : 400 + 16 * i ≤ p.1 ∧ p.1 < 416 + 16 * i := by
  simp only [batch, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> simp only <;> omega

theorem batch_inc {o} {i w : Nat} (hw : w ≤ 4) : (H.batch t i w o).Pairwise (·.1 < ·.1) := by
  unfold batch
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨List.pairwise_lt_range.imp fun h => by simp only; omega, List.pairwise_lt_range.imp fun h => by simp only; omega, fun p hp q hq => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp; have := List.mem_range.1 hj
  obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hq
  simp only; omega

theorem rounds_inc {R : Nat} {o} : ((groups R).flatMap fun p => H.batch t p.1 p.2 o).Pairwise (·.1 < ·.1) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun p hp => H.batch_inc t (of_groups hp).1, (groups_inc R).imp_of_mem fun {p q} hp hq h x hx y hy => ?_⟩
  have := H.batch_label t (of_groups hp).1 hx; have := H.batch_label t (of_groups hq).1 hy
  have : 0 < p.2 := by
    by_contra z
    rw [show p.2 = 0 by omega] at hx; cases hx
  omega

theorem rounds_le : H.rounds t ≤ 64 := by
  have := (H.size_ok t.1).2.2.2
  unfold rounds AllReduceSglOneFence.rounds share AllReduceSglOneFence.share
  split <;> omega

theorem round_label {o} {p : Nat × Rec} (h : p ∈ (groups (H.rounds t)).flatMap fun p => H.batch t p.1 p.2 o) : 400 ≤ p.1 ∧ p.1 < far - 1 := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
  have := H.rounds_le t; have G := of_groups hg; have := H.batch_label t G.1 h
  unfold far; omega

theorem script_inc (o) : (H.script t o).Pairwise (·.1 < ·.1) := by
  have b : ∀ p ∈ begin t, p.1 = 0 := by unfold begin; split <;> simp
  have b' : (begin t).Pairwise (·.1 < ·.1) := by unfold begin; split <;> simp
  unfold script
  split
  · have a0 := fun p h => H.enter_label t (o := o) (p := p) h
    have a1 := fun p h => H.leave_label t (o := o) (p := p) h
    have l := fun p h => H.round_label t (o := o) (p := p) h
    have f : far = 2 ^ 40 := rfl
    unfold sumActs
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    refine ⟨b', ⟨?_, ?_, ?_, H.enter_inc t, ⟨?_, H.rounds_inc t, ⟨?_, ?_, H.leave_inc t, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    case refine_7 => exact ⟨fun _ h => h.elim, .nil⟩
    all_goals
      intro p hp
      try intro q hq
      (try casesm* _ ∨ _) <;>
        (first | have e := congrArg Prod.fst hp | have e := a0 _ hp | have e := a1 _ hp | have e := l _ hp | have e := b _ hp) <;>
        (try first | have e' := congrArg Prod.fst hq | have e' := a0 _ hq | have e' := a1 _ hq | have e' := l _ hq) <;>
        (try dsimp only at e) <;> (try dsimp only at e') <;> omega
  · unfold copyActs
    split <;> simp [List.pairwise_append, b'] <;> intro a r h <;> have := b _ h <;> simp only at this <;> omega

/-! ## An action, by its label -/

/-- A thread's last label. -/
def stop (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 1 then far + 339 else 14
def isSum (t : S.Thread) : Prop := t.1.val % 24 / 8 = 1
/-- The thread that speaks for its block, and the one that does for its rank. -/
def Leads (t : S.Thread) : Prop := isSum t ∧ t.2.2.val = t.1.val % 8
def Heads (t : S.Thread) : Prop := Leads t ∧ t.2.1.val = 0

/-- Trip `n`'s labels. -/
def ld (n : Nat) : Nat := 400 + 16 * lead (H.rounds t) n + 2 * (n - lead (H.rounds t) n)
def st (n : Nat) : Nat := H.ld t n + 9

theorem ld_lt {n : Nat} (h : n < H.rounds t) : 400 ≤ H.ld t n ∧ H.ld t n + 10 < far ∧ H.ld t n % 2 = 0 ∧ H.st t n = H.ld t n + 9 := by
  have := H.rounds_le t; have : lead (H.rounds t) n ≤ n := by unfold lead; split_ifs <;> omega
  unfold st ld far; omega

include H in
theorem block_lt (s : isSum t) : t.2.1.val < 32 := (H.cta_lt t).trans_eq (ite_eq_left s)

/-- What a call pays of a word, and where. -/
def due (c : Nat) : Nat := if c = 0 then 15 else 32
def pay (c : Nat) : Nat := if c = 0 then far + 41 else far + 13

/-- At label `a`, thread `t` adds `v` to word `c` of rank `q`; -/
inductive Sends (t : S.Thread) : (a q c : Nat) → Wr → (v : Nat) → Prop
  | enter : isSum t → t.2.1.val = 0 → t.2.2.val < 8 → t.2.2.val ≠ t.1.val % 8 → Sends t 21 t.2.2 0 .release 1
  | done : Leads t → Sends t (far + 11) (t.1.val % 8) 1 .release 1
  | tell {q} : Heads t → q < 8 → Sends t (far + 21 + 2 * q) q 0 .relaxed 1
  | pay {c} : Heads t → c < 2 → Sends t (pay c) (t.1.val % 8) c .relaxed (2 ^ 32 - due c)
/-- it looks at word `c` of its rank until it is `θ` or more. -/
inductive Looks (t : S.Thread) : (a c θ : Nat) → Prop
  | enter : Leads t → Looks t 31 0 7
  | call {c} : Heads t → c < 2 → Looks t (pay c - 1) c (due c)

@[simp] def parameter (a : Nat) := a ∈ [2, 3, 4, 20, 30, far + 10] ∨ far + 20 ≤ a ∧ a < far + 36 ∧ a % 2 = 0
instance (a : Nat) : Decidable (parameter a) := by unfold parameter; infer_instance

theorem stop_sum (s : isSum t) : stop t = far + 339 := ite_eq_left s
theorem stop_copy (s : ¬isSum t) : stop t = 14 := ite_eq_right s
theorem script_sum (s : isSum t) : H.script t = H.sumActs t := ite_eq_left s
theorem script_copy (s : ¬isSum t) : H.script t = H.copyActs t := ite_eq_right s

inductive Line (o : Nat → Answer) : Nat → Rec → Prop
  | start : 8 ≤ t.1.val → Line o 0 (one (.asyncWait .start))
  | param {a j k off v} : parameter a → j < (if t.1.val % 24 / 8 = 1 then 1 else 3) → 0 < k → Line o a (arg t.1 (pname t j) k off v)
  | grid : Line o 10 (one (.asyncWait .grid))
  | add {a q c ord v} : Sends t a q c ord v → Line o a (add t.1 q c ord v (o a))
  | look {a c θ} : Looks t a c θ → Line o a (look t.1 (t.1.val % 8) c θ (o a))
  | release : Heads t → Line o (far + 14) (one (.fence (.thread .release .sys)))
  | go : isSum t → Line o (far - 1) (letGo (o (far - 1)))
  | bar0 : isSum t → Line o 339 (bar (S.prog.env t) 37 0 (o 339))
  | bar1 : isSum t → Line o far (bar (S.prog.env t) 127 1 (o far))
  | gather {n} : isSum t → n < H.rounds t → Line o (H.ld t n) (gather t.1 (H.tile t n) (o (H.ld t n)))
  | scatter {n} : isSum t → n < H.rounds t → Line o (H.st t n) (scatter t.1 (H.tile t n) (sums (o (H.ld t n))))
  | first : ¬isSum t → Line o 11 (letGo (o 11))
  | fetch : ¬isSum t → number t < H.size t.1 / 32 → Line o 12 (fetch t.1 (source t) (32 * number t) (o 12))
  | put : ¬isSum t → number t < H.size t.1 / 32 → Line o 13 (put t.1 (target t) (32 * number t) (o 12))
  | exit : Line o (stop t) (one .exit)

theorem Sends.isSum {t : S.Thread} {a q c ord v} (h : Sends t a q c ord v) : isSum t ∧ q < 8 ∧ c < 2 := by
  cases h with
  | enter s _ l => exact ⟨s, l, by decide⟩
  | done l => exact ⟨l.1, by omega, by decide⟩
  | tell l hq => exact ⟨l.1.1, hq, by decide⟩
  | pay l hc => exact ⟨l.1.1, by omega, hc⟩
theorem Looks.isSum {t : S.Thread} {a c θ} (h : Looks t a c θ) : Leads t ∧ c < 2 := by
  cases h with
  | enter l => exact ⟨l, by decide⟩
  | call l hc => exact ⟨l.1, hc⟩

private theorem asks {o a q} (s : isSum t) (p : parameter a) : Line H t o a (H.ask t q) := .param p (by rw [show t.1.val % 24 / 8 = 1 from s]; decide) (by decide)

theorem enter_line {o} {a} {r : Rec} (s : isSum t) (m : (a, r) ∈ H.enter t o) : Line H t o a r := by
  unfold enter at m
  rcases List.mem_append.1 m with m | m <;> split at m <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m <;> rename_i c <;> rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.asks t s (by decide)
  · exact .add (.enter s c.1 c.2.1 c.2.2)
  · exact H.asks t s (by decide)
  · exact .look (.enter ⟨s, c⟩)

theorem leave_line {o} {a} {r : Rec} (s : isSum t) (m : (a, r) ∈ H.leave t o) : Line H t o a r := by
  simp only [leave, tell] at m
  split at m
  · rename_i l
    split at m
    · rename_i z
      have h : Heads t := ⟨⟨s, l⟩, z⟩
      simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Prod.mk.injEq] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [H.asks t s (by decide), .add (.done h.1), .look (.call (c := 1) h (by decide)), .add (.pay (c := 1) h (by decide)), .release h, H.asks t s (.inr (by have : far % 2 = 0 := rfl; omega)), .add (.tell h hq),
        .look (.call (c := 0) h (by decide)), .add (.pay (c := 0) h (by decide))]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [H.asks t s (by decide), .add (.done ⟨s, l⟩)]
  · cases m

theorem round_line {o} {a} {r : Rec} (s : isSum t) (m : (a, r) ∈ (groups (H.rounds t)).flatMap fun p => H.batch t p.1 p.2 o) : Line H t o a r := by
  obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 m
  obtain ⟨-, le, eq⟩ := of_groups hp
  simp only [batch, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at m
  have e : ∀ j < p.2, H.ld t (p.1 + j) = 400 + 16 * p.1 + 2 * j := fun j hj => by unfold ld; rw [eq j hj]; omega
  rcases m with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · have := Line.gather (H := H) (t := t) (o := o) (n := p.1 + j) s (by omega); rwa [e j hj] at this
  · have := Line.scatter (H := H) (t := t) (o := o) (n := p.1 + j) s (by omega)
    rwa [st, e j hj, show 400 + 16 * p.1 + 2 * j + 9 = 409 + 16 * p.1 + 2 * j by omega] at this

/-- **What a script holds.** -/
theorem line {o} {a : Nat} {r : Rec} (m : (a, r) ∈ H.script t o) : Line H t o a r := by
  have b0 : (a, r) ∈ begin t → Line H t o a r := fun m => by
    unfold begin at m
    split at m
    · cases m
    · obtain ⟨rfl, rfl⟩ := by simpa using m
      exact .start (by omega)
  have ex : ∀ {b}, b = stop t → a = b → r = one .exit → Line H t o a r := by rintro _ rfl rfl rfl; exact .exit
  unfold script at m
  split at m
  · rename_i s
    unfold sumActs at m
    simp only [List.mem_append (s := begin t), List.mem_append (s := H.enter t o), List.mem_append (s := H.leave t o), List.mem_append (s := (groups (H.rounds t)).flatMap _), List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with m | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m | ⟨rfl, rfl⟩ | m | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m | ⟨ha, hr⟩
    exacts [b0 m, .param (by decide) (by simp [s]) (by decide), .param (by decide) (by simp [s]) (by decide), .grid, H.enter_line t s m, .bar0 s, H.round_line t s m, .go s, .bar1 s, H.leave_line t s m,
      ex (stop_sum t s).symm ha hr]
  · rename_i s
    unfold copyActs at m
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with m | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m | ⟨ha, hr⟩
    · exact b0 m
    · exact .param (by decide) (by simp [s]) (by decide)
    · exact .param (by decide) (by simp [s]) (by decide)
    · exact .param (by decide) (by simp [s]) (by decide)
    · exact .grid
    · exact .first s
    · split at m
      · rename_i hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.fetch s hn, .put s hn]
      · cases m
    · exact ex (stop_copy t s).symm ha hr

/-- All of it, but that a parameter may be another. -/
theorem Line.mem {o} {a : Nat} {r : Rec} (l : Line H t o a r) (np : ¬parameter a) : (a, r) ∈ H.script t o := by
  have fst : isSum t → (a, r) ∈ H.enter t o → (a, r) ∈ H.script t o := fun s m => by
    rw [H.script_sum t s]; simp only [sumActs, List.mem_append, List.mem_cons]; tauto
  have lst : isSum t → (a, r) ∈ H.leave t o → (a, r) ∈ H.script t o := fun s m => by
    rw [H.script_sum t s]; simp only [sumActs, List.mem_append, List.mem_cons]; tauto
  have mid : isSum t → ∀ n < H.rounds t, (∀ p : Nat × Nat, ∀ j < p.2, n = p.1 + j → H.ld t n = 400 + 16 * p.1 + 2 * j → (a, r) ∈ H.batch t p.1 p.2 o) → (a, r) ∈ H.script t o := fun s n hn f => by
    obtain ⟨p, hp, j, hj, e⟩ := group_of hn
    have := List.mem_flatMap (f := fun p => H.batch t p.1 p.2 o).2 ⟨p, hp, f p j hj e (by unfold ld; rw [e, (of_groups hp).2.2 j hj]; omega)⟩
    rw [H.script_sum t s]; simp only [sumActs, List.mem_append, List.mem_cons]; tauto
  cases l with
  | param m => exact (np m).elim
  | start ht => unfold script; split <;> simp [sumActs, copyActs, begin, Nat.not_lt.2 ht]
  | grid => unfold script; split <;> simp [sumActs, copyActs]
  | exit => unfold script stop; split <;> simp [sumActs, copyActs]
  | add d =>
    cases d with
    | enter s z l ne => exact fst s (by simp [enter, z, l, ne])
    | done l => exact lst l.1 (by simp [leave, l.2])
    | tell l hq => exact lst l.1.1 (by simp only [leave, l.1.2, l.2, ite_true, tell, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, hq, .inr (.inl rfl)⟩))))))
    | pay l hc => rename_i c; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> exact lst l.1.1 (by simp [leave, l.1.2, l.2, pay, due])
  | look d =>
    cases d with
    | enter l => exact fst l.1 (by simp [enter, l.2])
    | call l hc => rename_i c; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> exact lst l.1.1 (by simp [leave, l.1.2, l.2, pay, due])
  | release l => exact lst l.1.1 (by simp [leave, l.1.2, l.2])
  | go s | bar0 s | bar1 s => rw [H.script_sum t s]; simp [sumActs]
  | gather s hn =>
    refine mid s _ hn fun p j hj e e' => ?_
    rw [e'] at *; subst e
    exact List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  | scatter s hn =>
    refine mid s _ hn fun p j hj e e' => ?_
    subst e
    rw [st, e', show 400 + 16 * p.1 + 2 * j + 9 = 409 + 16 * p.1 + 2 * j by omega]
    exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  | first s => rw [H.script_copy t s]; simp [copyActs]
  | fetch s hn | put s hn => rw [H.script_copy t s]; simp [copyActs, hn]

end Host
end Lachesis.AllReduceSglOneFence
