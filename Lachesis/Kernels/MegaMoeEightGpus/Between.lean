import Kernels.MegaMoeEightGpus.Rooms
import Kernels.MegaMoeEightGpus.OrderHand
import Kernels.MegaMoeEightGpus.Main
import Kernels.MegaMoeEightGpus.TotalDef

/-!
# From what each launch shows by itself to a run of all: the statements

A launch shows its own uses of memory (`Rooms`, and `Uses`, which hold whatever its threads were told). Here is what the parts between launches take and give:

* `begins`: every kernel that has begun finds the grid's words, the count of calls and the counters of the 384 experts as they are to be (`Begins`), by induction on the calls, from what a kernel that has ended leaves there (`Closes`). It asks for no total. From it come `Run.Lone` and `Fenced`, and so the sums.
* `opened`: then the rank's other words (`Opened`), from what an ended kernel that knows its sums leaves (`Clears`).
* `right` (`BetweenSafe`): then all of memory is safe.
* `token_own`, `token_peer`, `expert_own`, `expert_peer`, `result_source` (`BetweenKnown`): what a load of the tokens and of the results gives.
* `BetweenAll`: how the parts join. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

variable {k : Job} {C : Calls}

/-- Some thread of the launch has done something: only then does the launch find what the calls before have left. -/
def Begun (W : World k C) : Prop := ∃ e, W.Mine e
/-- All threads of the launch have come to their ends. -/
def Over (W : World k C) : Prop := ∀ t : Thread k, ∃ e n q, W.H.ev e = .own (k.th t) (k.th t, n) q .exit

/-- The places of its own by which the launch works, but for its words of meetings and its parameters. -/
def Room (k : Job) (l : Loc) : Prop := (∃ c, ∃ o < 229764, l = sm k c o) ∨ (∃ c < 148, ∃ x < 128, ∃ y < 512, l = k.own (.cell c x y)) ∨ ∃ c < 148, l = k.own (.alloc c 2) ∨ l = k.own (.hand c)

/-- **What a kernel's uses of memory are, before anything is known of the sums**: read off its lines, and for four stores (4055, 4589, 5141, 5176) off the task's words, whose slice and tile are in range by how they are made. -/
structure Uses (W : World k C) : Prop where
  /-- It stores in another rank's buffer only where ranks share, and never where the writers store. -/
  stores : ∀ {e q o}, W.Mine e → W.H.Writes e → q < 8 → W.H.In e (bufOf q o) → (q = k.r ∨ Shared o) ∧ ¬(At.token ≤ o ∧ o < At.sharedInner)
  /-- No line of the tensor cores' touches global memory, nothing reads a map there, and what touches it touches nothing else; -/
  plain : ∀ {e m b}, W.Mine e → W.H.IsMemOp e → W.H.In e (none, .heap m b) → W.H.Plain e ∧ W.H.proxy e ≠ .tensormap ∧ ∀ l, W.H.In e l → ∃ m b, l = (none, .heap m b)
  /-- no copy goes from global memory to global memory. -/
  apart : ∀ {a b m o}, W.Mine a → a ≠ b → W.H.Writes a → W.H.IsMemOp b → W.H.In a (none, .heap m o) → W.H.In b (none, .heap m o) → ¬W.H.SameUnit a b
  /-- What touches the words at a buffer's head is a load, a store or a `red` of a number. -/
  words : ∀ {e q o}, W.Mine e → W.H.IsMemOp e → q < 8 → o < At.words → W.H.In e (bufOf q o) → Plainly W e
  /-- What it stores among the results, of any rank's, are numbers: stores put them there, no copies. -/
  stored : ∀ {e q o}, W.Mine e → W.H.Writes e → q < 8 → 1965103872 ≤ o → W.H.In e (bufOf q o) → ∃ n, W.H.wv e = .num n
  /-- The output is not read by who has been told the sums and rows there may be; others read where wrong numbers send them. -/
  unread : Sums W → Counted W.X → ∀ {e b}, W.Mine e → W.H.In e (tenOf k .output b) → ¬W.H.Reads e
  /-- Of its own places it touches those of `Rooms`, or its words of meetings and its parameters, which are safe in a whole run in which no line fails. -/
  own : k.prog.Executes W.X.all W.H → ¬W.H.Failed → ∀ {e p}, W.Mine e → W.H.IsMemOp e → W.H.In e (k.own p) → Room k (k.own p) ∨ Safe W (k.own p)
  /-- An access of no place, a tile's part beyond its map's end, is one of data. -/
  nowhere : W.H.Fed → ∀ {e}, W.Mine e → W.H.IsMemOp e → W.H.fp e = [] → W.H.Data e ∧ (W.H.Writes e → (W.H.wv e).owed = false)
  /-- A barrier's update is at a word among the barriers. -/
  update : ∀ {a}, W.Mine a → W.H.mbUpdate a → ∃ c o, 229440 ≤ o ∧ o < 229760 ∧ W.H.In a (sm k c o)

/-! ## What a kernel leaves -/

/-- **The launch leaves the number `v`** in the `n` bytes from `o` on: its last write of each does. -/
def Ends (W : World k C) (o n v : Nat) : Prop := ∀ b < n, ∃ z, W.Mine z ∧ LeavesAt W.X z (buf k (o + b)) (v / 256 ^ b % 256) ∧ ∀ w, W.Mine w → W.H.Writes w → W.H.In w (buf k (o + b)) → w = z ∨ W.H.co w z
/-- The launch stores nothing at byte `o`, or 0 last. -/
def Zeroed (W : World k C) (o : Nat) : Prop := (∀ w, W.Mine w → W.H.Writes w → ¬W.H.In w (buf k o)) ∨ Ends W o 1 0

/-- **What a kernel finds that needs no total**: the grid's two words, the count of calls, and the counters of the 384 experts. -/
structure Begins (W : World k C) : Prop where
  grid : Stands W 0 4 (2 ^ 31 * ((C.before + k.j) % 2))
  grid' : Stands W 4 4 (2 ^ 31 * ((C.before + k.j) % 2))
  calls : Stands W 16 4 ((C.before + k.j) % 2 ^ 32)
  counts : ∀ o : Nat, 768 ≤ o ∧ o < 3840 → Stands W o 1 0

/-- **What a kernel that has ended leaves there**, for the next call. -/
structure Closes (W : World k C) : Prop where
  grid : Ends W 0 4 (2 ^ 31 * ((C.before + (k.j + 1)) % 2))
  grid' : Ends W 4 4 (2 ^ 31 * ((C.before + (k.j + 1)) % 2))
  calls : Ends W 16 4 ((C.before + (k.j + 1)) % 2 ^ 32)
  counts : ∀ o : Nat, 768 ≤ o ∧ o < 3840 → Zeroed W o

/-- **What it leaves in the rank's other words**, by the sums that it was told. -/
def Clears (W : World k C) : Prop := ∀ o : Nat, 28 ≤ o ∧ o < 128 ∨ 3840 ≤ o ∧ o < 17152 ∨ 37632 ≤ o ∧ o < 21140224 → Zeroed W o

theorem Opened.begins {W : World k C} (O : Opened W) : Begins W := ⟨O.grid, O.grid', O.calls, fun o h => O.zeros o (by omega) (.inr (.inl ⟨h.1, by omega⟩))⟩

/-! ## Launches of a run -/
namespace Run
variable {S : Launches} {X : Run S C} {κ : Fin S.launches.length} {j r : Nat}

/-- What the parts take of every kernel of a run: `P` holds of it, once it has begun. -/
def Each (X : Run S C) (P : ∀ {k : Job}, World k C → Prop) : Prop := ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Begun (X.at h) → P (X.at h)

theorem mine_iff {h : Setup ⟨S, κ⟩ C} {e : X.E} : (X.at (k := ⟨S, κ⟩) h).Mine e ↔ X.Of κ.val e := by
  constructor
  · rintro ⟨t, ht⟩; exact ⟨_, ht, rfl⟩
  · rintro ⟨⟨κ', t⟩, ht, hk⟩
    obtain rfl : κ' = κ := Fin.ext hk
    exact ⟨t, ht⟩

theorem job_kernel (hk : κ.val = kernel j r) (hr : r < 8) : (⟨S, κ⟩ : Job).j = j ∧ (⟨S, κ⟩ : Job).r = r := by
  show κ.val / 16 = j ∧ κ.val % 16 - 8 = r
  rw [hk]; unfold kernel; omega

include X in
/-- A kernel of a run is one that the contract admits. -/
theorem ksetup (hk : κ.val = kernel j r) (hr : r < 8) : Setup ⟨S, κ⟩ C := by
  obtain ⟨hj, hr'⟩ := job_kernel hk hr
  have hall := X.hosted
  obtain ⟨ds, hc, ha, hd⟩ := X.hosted
  obtain ⟨w, d, rfl, hD⟩ := Decoded.all hd
  have lt : j < C.rows.length := by have := (X.launches κ).1; rwa [hk, (kernel_call hr).1] at this
  obtain ⟨g, hg, hw, h⟩ := hc.kernels j _ (List.getElem?_eq_getElem lt) r hr
  have e : S.launches[κ] = g := by
    have h1 : S.launches[κ.val]? = some g := by rw [hk]; exact hg
    rw [List.getElem?_eq_getElem κ.isLt] at h1; exact Option.some.inj h1
  have hn : (⟨S, κ⟩ : Job).rows = C.rows[j] := by show S.launches[κ].ℓ.arg 2 = _; rw [e]; exact h.count
  refine ⟨by rw [hj, hr']; exact hk, by rw [hr']; exact hr, by rw [hj, hn]; exact List.getElem?_eq_getElem lt, ?_, (ha.2.1 _ (List.getElem_mem κ.isLt)).2.1, ?_, hall⟩
  · rw [hj, hr', hn]; show Runs C j r S.launches[κ] _; rw [e]; exact h
  · show DecodedK S.launches[κ].d
    rw [e, show g.d = d from (Option.some.inj hw).symm]; exact hD.kernel

end Run
end Lachesis.MegaMoeEightGpus
