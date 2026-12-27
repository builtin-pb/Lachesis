import Kernels.AllReduceSgl.Host
import Kernels.AllReduceSgl.Acts

/-! # What each kernel's thread does

**A copy** (`copyActs`): its parameters; the wait for the launches before; the word that later ones may start; 32 bytes read and written, if its number is below the count.

**A sum** (`sumActs`), of thread `u` in block `c` on rank `r`:
* its parameters, and the wait for the launches before;
* the first wait, `await`: threads 0 to 7 each add one to a rank's word (`arrive`), and thread `r` takes eight away from its own (`take`); if the word was less than eight, it looks at it until nothing is owed (`look`). Then an alias fence, and the block's barrier (`bar 0`);
* round `i` of its loop: eight numbers read from all eight workspaces (`gather`) and their sums stored into all (`scatter`);
* the block's barrier (`bar 1`), and the second wait;
* on thread `r` a release fence, and the word that later launches may start; then its end. -/

namespace Lachesis.AllReduceSgl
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

/-- The word of a wait. -/
def word (κ c q : Nat) : List (Option Nat × Loc) := mem κ (8 + q) 4 (128 * c + 4)
def add (sem : Rd × Wr) (fp : List (Option Nat × Loc)) (v : Nat) (ret : Option (Use .thread)) (w : Answer) : Rec :=
  one (.acc ⟨fp, .rmw (.strong sem .sys) (.atom (.alu (.add 32)) [v] 4) ret (w.1.own 0)⟩)
def arrive (fp : List (Option Nat × Loc)) : Answer → Rec := add (.relaxed, .release) fp 1 none
def take (fp : List (Option Nat × Loc)) : Answer → Rec := add (.acquire, .relaxed) fp 4294967288 (some .ret)
/-- Nothing is owed: the word, as a signed number, is not negative. -/
def owed : Cond := .cmp .lt 32 true 0 true
def look (fp : List (Option Nat × Loc)) (w : Answer) : Rec :=
  ⟨[[.acc ⟨fp, .read (.strong .acquire .sys) (.test owed) (w.1.own 0)⟩], [.acc ⟨fp, .read (.strong .acquire .sys) (.wait owed) (w.1.own 1)⟩]], []⟩
/-- Whether a thread that took eight away goes on without a look. -/
def ready (w : Answer) : Prop :=
  AluOp.apply (.setp .gt 32 true) [AluOp.apply (.add 32) [(w.1.own 0).loaded 4 (w.2.num 0), 4294967288], 4294967295] ≠ 0

instance (w : Answer) : Decidable (ready w) := by unfold ready; infer_instance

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

variable {S : Launches} (H : Host S) (t : S.Thread)

namespace Host
/-- A thread's number in its launch; its share; the place of its round `i` in the workspaces. -/
def number (t : S.Thread) : Nat := t.2.1.val * threads t.1 + t.2.2.val
def share : Nat := AllReduceSgl.share (H.size t.1 / 16) (t.1.val % 8)
def tile (i : Nat) : Nat := 16 * (first (H.size t.1 / 16) (t.1.val % 8) + (number t + 16384 * i))
def rounds : Nat := AllReduceSgl.rounds (number t) (H.share t)

def begin (t : S.Thread) : List (Nat × Rec) := if t.1.val < 8 then [] else [(0, one (.asyncWait .start))]

/-- The name of a kernel's parameter. -/
noncomputable def pname (t : S.Thread) (j : Nat) : String := (S.launches[t.1].d.params[j]?).elim "" (·.name)

/-- Wait `k` of a sum, its labels from `B` on. -/
noncomputable def await (k B : Nat) : Script (Option Nat × Loc) := fun o =>
  let u := t.2.2.val; let fp := word t.1 t.2.1 u
  if u < 8 then (B, arg t.1 (pname t 0) 8 (24 + 8 * u) (.num (H.C.words (t.1.val % 8) u))) :: (B + 1, arrive fp (o (B + 1))) ::
    if u = t.1.val % 8 then (B + 2, take fp (o (B + 2))) :: ((if ready (o (B + 2)) then [] else [(B + 3, look fp (o (B + 3)))]) ++
      if k = 0 then [(B + 4, one (.fence .aliased))] else [(B + 4, one (.fence (.thread .release .gpu))), (B + 5, letGo (o (B + 5)))])
    else []
  else []

def round (i : Nat) : Script (Option Nat × Loc) := fun o =>
  [(100 + 2 * i, gather t.1 (H.tile t i) (o (100 + 2 * i))), (101 + 2 * i, scatter t.1 (H.tile t i) (sums (o (100 + 2 * i))))]

noncomputable def sumActs : Script (Option Nat × Loc) := fun o =>
  begin t ++ (2, arg t.1 (pname t 0) 8 8 (.num (H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8)))) :: (3, arg t.1 (pname t 0) 8 160 (.num (H.C.group (t.1.val % 8)))) ::
    (10, one (.asyncWait .grid)) :: (H.await t 0 20 o ++ (39, bar (S.prog.env t) 38 0 (o 39)) :: ((List.range (H.rounds t)).flatMap (fun i => H.round t i o) ++
      (far, bar (S.prog.env t) 58 1 (o far)) :: (H.await t 1 (far + 20) o ++ [(far + 39, one .exit)])))

/-- The allocations between which a copy goes, and the places in them. -/
def source (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 0 then 16 else t.1.val % 8
def target (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 0 then t.1.val % 8 else 17

noncomputable def copyActs : Script (Option Nat × Loc) := fun o =>
  begin t ++ (2, arg t.1 (pname t 0) 8 0 (.num (H.dst t.1))) :: (3, arg t.1 (pname t 1) 8 0 (.num (H.src t.1))) :: (4, arg t.1 (pname t 2) 4 0 (.num (H.size t.1 / 32))) ::
    (10, one (.asyncWait .grid)) :: (11, letGo (o 11)) ::
      ((if number t < H.size t.1 / 32 then [(12, fetch t.1 (source t) (32 * number t) (o 12)), (13, put t.1 (target t) (32 * number t) (o 12))] else []) ++ [(14, one .exit)])

noncomputable def script : Script (Option Nat × Loc) := if t.1.val % 24 / 8 = 1 then H.sumActs t else H.copyActs t

/-! ## The labels grow -/

theorem await_label {k B : Nat} {o} {p : Nat × Rec} (h : p ∈ H.await t k B o) : B ≤ p.1 ∧ p.1 ≤ B + 5 := by
  unfold await at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> split at h <;> simp at h <;> (repeat' rcases h with rfl | h) <;> (try subst h) <;> simp
    · simp at h; rcases h with rfl | rfl <;> simp
  · cases h

theorem await_inc {k B : Nat} {o} : (H.await t k B o).Pairwise (·.1 < ·.1) := by
  unfold await
  dsimp only
  split
  · split
    · split <;> split <;> simp
    · simp
  · exact .nil

theorem rounds_inc {n : Nat} {o} : ((List.range n).flatMap fun i => H.round t i o).Pairwise (·.1 < ·.1) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => by simp [round], (List.pairwise_lt_range (n := n)).imp fun {i j} h p hp q hq => ?_⟩
  simp [round] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp <;> omega

theorem rounds_le : H.rounds t ≤ 2 ^ 20 := by
  have := (H.size_ok t.1).2.2.2
  unfold rounds AllReduceSgl.rounds share AllReduceSgl.share
  split <;> omega

theorem round_label {o} {p : Nat × Rec} (h : p ∈ (List.range (H.rounds t)).flatMap fun i => H.round t i o) : 100 ≤ p.1 ∧ p.1 < far := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
  have := List.mem_range.1 hi; have := H.rounds_le t
  simp [round] at h
  unfold far
  rcases h with rfl | rfl <;> simp <;> omega

theorem script_inc (o) : (H.script t o).Pairwise (·.1 < ·.1) := by
  have b : ∀ p ∈ begin t, p.1 = 0 := by unfold begin; split <;> simp
  have b' : (begin t).Pairwise (·.1 < ·.1) := by unfold begin; split <;> simp
  unfold script
  split
  · have a0 := fun p h => H.await_label t (k := 0) (B := 20) (o := o) (p := p) h
    have a1 := fun p h => H.await_label t (k := 1) (B := far + 20) (o := o) (p := p) h
    have l := fun p h => H.round_label t (o := o) (p := p) h
    have f : far = 2 ^ 40 := rfl
    unfold sumActs
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    refine ⟨b', ⟨?_, ?_, ?_, H.await_inc t, ⟨?_, H.rounds_inc t, ⟨?_, H.await_inc t, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    case refine_6 => exact ⟨fun _ h => h.elim, .nil⟩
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

/-- The labels of wait `k` begin at `base k`; a thread's last is `stop`. -/
def base (k : Nat) : Nat := if k = 0 then 20 else far + 20
def stop (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 1 then far + 39 else 14
def isSum (t : S.Thread) : Prop := t.1.val % 24 / 8 = 1
/-- A thread that arrives at a word; and the one that takes from its own. -/
def Arrives (t : S.Thread) : Prop := isSum t ∧ t.2.2.val < 8
def Takes (t : S.Thread) : Prop := isSum t ∧ t.2.2.val = t.1.val % 8
def wordOf (t : S.Thread) : List (Option Nat × Loc) := word t.1 t.2.1 t.2.2

theorem stop_sum (s : isSum t) : stop t = far + 39 := ite_eq_left s
theorem stop_copy (s : ¬isSum t) : stop t = 14 := ite_eq_right s
theorem script_sum (s : isSum t) : H.script t = H.sumActs t := ite_eq_left s
theorem script_copy (s : ¬isSum t) : H.script t = H.copyActs t := ite_eq_right s

inductive Line (o : Nat → Answer) : Nat → Rec → Prop
  | start : 8 ≤ t.1.val → Line o 0 (one (.asyncWait .start))
  | param {a j k off v} : a ∈ [2, 3, 4, 20, far + 20] → j < (if t.1.val % 24 / 8 = 1 then 1 else 3) → 0 < k → Line o a (arg t.1 (pname t j) k off v)
  | grid : Line o 10 (one (.asyncWait .grid))
  | arrive {k} : k < 2 → Arrives t → Line o (base k + 1) (arrive (wordOf t) (o (base k + 1)))
  | take {k} : k < 2 → Takes t → Line o (base k + 2) (take (wordOf t) (o (base k + 2)))
  | look {k} : k < 2 → Takes t → ¬ready (o (base k + 2)) → Line o (base k + 3) (look (wordOf t) (o (base k + 3)))
  | alias : Takes t → Line o 24 (one (.fence .aliased))
  | release : Takes t → Line o (far + 24) (one (.fence (.thread .release .gpu)))
  | go : Takes t → Line o (far + 25) (letGo (o (far + 25)))
  | bar0 : isSum t → Line o 39 (bar (S.prog.env t) 38 0 (o 39))
  | bar1 : isSum t → Line o far (bar (S.prog.env t) 58 1 (o far))
  | gather {i} : isSum t → i < H.rounds t → Line o (100 + 2 * i) (gather t.1 (H.tile t i) (o (100 + 2 * i)))
  | scatter {i} : isSum t → i < H.rounds t → Line o (101 + 2 * i) (scatter t.1 (H.tile t i) (sums (o (100 + 2 * i))))
  | first : ¬isSum t → Line o 11 (letGo (o 11))
  | fetch : ¬isSum t → number t < H.size t.1 / 32 → Line o 12 (fetch t.1 (source t) (32 * number t) (o 12))
  | put : ¬isSum t → number t < H.size t.1 / 32 → Line o 13 (put t.1 (target t) (32 * number t) (o 12))
  | exit : Line o (stop t) (one .exit)

theorem await_line {o} {a k B : Nat} {r : Rec} (s : isSum t) (hk : k < 2) (hB : B = base k) (m : (a, r) ∈ H.await t k B o) : Line H t o a r := by
  subst hB
  have k01 : k = 0 ∨ k = 1 := by omega
  unfold await at m
  dsimp only at m
  split at m
  · rename_i hu
    simp only [List.mem_cons, Prod.mk.injEq] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m
    · exact .param (by rcases k01 with rfl | rfl <;> simp [base]) (by rw [show (if t.1.val % 24 / 8 = 1 then 1 else 3) = 1 from ite_eq_left s]; decide) (by decide)
    · exact .arrive hk ⟨s, hu⟩
    · split at m
      · rename_i hr
        have T : Takes t := ⟨s, hr⟩
        simp only [List.mem_cons, List.mem_append, Prod.mk.injEq] at m
        rcases m with ⟨rfl, rfl⟩ | m | m
        · exact .take hk T
        · split at m
          · cases m
          · obtain ⟨rfl, rfl⟩ := by simpa using m
            exact .look hk T ‹_›
        · rcases k01 with rfl | rfl
          · obtain ⟨rfl, rfl⟩ := by simpa using m
            exact .alias T
          · simp only [Nat.one_ne_zero, if_false, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
            rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [.release T, .go T]
      · cases m
  · cases m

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
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, round, List.mem_range, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with m | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m | ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | m | ⟨ha, hr⟩
    exacts [b0 m, .param (by simp) (by simp [s]) (by decide), .param (by simp) (by simp [s]) (by decide), .grid, H.await_line t s (by decide) rfl m, .bar0 s, .gather s hi, .scatter s hi, .bar1 s, H.await_line t s (by decide) rfl m,
      ex (stop_sum t s).symm ha hr]
  · rename_i s
    unfold copyActs at m
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with m | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m | ⟨ha, hr⟩
    · exact b0 m
    · exact .param (by simp) (by simp [s]) (by decide)
    · exact .param (by simp) (by simp [s]) (by decide)
    · exact .param (by simp) (by simp [s]) (by decide)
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
theorem Line.mem {o} {a : Nat} {r : Rec} (l : Line H t o a r) (np : a ∉ [2, 3, 4, 20, far + 20]) : (a, r) ∈ H.script t o := by
  have aw : ∀ {k}, k < 2 → isSum t → (a, r) ∈ H.await t k (base k) o → (a, r) ∈ H.script t o := fun {k} hk s m => by
    rw [H.script_sum t s]
    unfold sumActs
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ m))))
    · exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.tail _ (List.mem_append_left _ m))))))))
  have lt : Takes t → t.2.2.val < 8 := fun T => by rw [T.2]; omega
  cases l with
  | param m => exact (np m).elim
  | start ht => unfold script; split <;> simp [sumActs, copyActs, begin, Nat.not_lt.2 ht]
  | grid => unfold script; split <;> simp [sumActs, copyActs]
  | exit => unfold script stop; split <;> simp [sumActs, copyActs]
  | arrive hk A => exact aw hk A.1 (by simp [await, A.2, wordOf])
  | take hk T => exact aw hk T.1 (by simp [await, lt T, T.2, wordOf, Nat.mod_lt])
  | look hk T nr => exact aw hk T.1 (by simp [await, T.2, wordOf, Nat.mod_lt, nr])
  | «alias» T => exact aw (k := 0) (by decide) T.1 (by simp [await, T.2, base, Nat.mod_lt])
  | release T => exact aw (k := 1) (by decide) T.1 (by simp [await, T.2, base, Nat.mod_lt])
  | go T => exact aw (k := 1) (by decide) T.1 (by simp [await, T.2, base, Nat.mod_lt])
  | bar0 s | bar1 s => rw [H.script_sum t s]; simp [sumActs]
  | gather s hi | scatter s hi =>
    rw [H.script_sum t s]; unfold sumActs
    refine List.mem_append_right _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 hi, ?_⟩)))))))
    simp [round]
  | first s => rw [H.script_copy t s]; simp [copyActs]
  | fetch s hn | put s hn => rw [H.script_copy t s]; simp [copyActs, hn]

end Host
end Lachesis.AllReduceSgl
