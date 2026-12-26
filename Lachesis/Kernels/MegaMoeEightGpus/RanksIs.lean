import Kernels.MegaMoeEightGpus.RanksRun
import Kernels.MegaMoeEightGpus.Ranks.Letters
import Kernels.MegaMoeEightGpus.Ranks.Counter

/-!
# The words of the ranks in any run of the kernel

`Run.ranks` says which events of a run are the announcements, waits, clears and signals of `Ranks/Ranks.lean`, by their launch, their word and what they do to it. `Lone` is what the proof of one launch must show of its own events, whatever the others do, with the lines that give it; from it follow the rounds of all words in all calls (`Lone.good`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec Finset

/-! ## The words, by their byte offsets in the owner's buffer -/
namespace At
/-- How many rows come for the owner's expert `e`: the ranks' counts and, in the high half, how many ranks have added theirs. -/
def sum (e : Nat) : Nat := 33536 + 8 * e
/-- How many rank `q` sends to expert `e`, with a 1 in the high half. -/
def count (e q : Nat) : Nat := 17152 + 64 * e + 8 * q
/-- Which row and place is the `s`-th that `q` sends to expert `e`, counted from 1. -/
def slot (e q s : Nat) : Nat := 21140224 + 4 * (138240 * e + 17280 * q + s)
/-- Whether rank `s` has stored its results: it has when the word is 0. -/
def back (s : Nat) : Nat := 128 + 8 * s
/-- The ranks' barrier. -/
def signal (p : Nat) : Nat := 20 + 4 * p
/-- The count of the calls. -/
def calls : Nat := 16
end At

/-- The rows and places of rank `s` that go to expert `e` of rank `d` in call `j`. -/
def Calls.places (C : Calls) (j s d e : Nat) : Finset (Nat × Nat) := (range ((C.rows[j]?).getD 0) ×ˢ range 6).filter fun x => C.expert j s x.1 x.2 = 48 * d + e
/-- **How many rows rank `s` sends to expert `e` of rank `d`** in call `j`; a row counts once for each of its places that names the expert. -/
def Calls.sent (C : Calls) (j s d e : Nat) : Nat := (C.places j s d e).card
/-- The word of the barrier that call `j` uses, -/
def Calls.turn (C : Calls) (j : Nat) : Fin 2 := ⟨(C.before + j) % 2, Nat.mod_lt _ Nat.two_pos⟩
/-- and whether it counts up. -/
def Calls.up (C : Calls) (j : Nat) : Prop := (C.before + j) / 2 % 2 = 0
instance (C : Calls) (j : Nat) : Decidable (C.up j) := inferInstanceAs (Decidable (_ = _))

section
variable {I : Ids} {E : Type}
theorem adds_scope {G : Exec I E} {sc : Scope} {l : List I.Loc} {n : Nat} {x : E} (h : Adds G sc l n x) : G.scope? x = some sc ∧ G.fp x = l := by
  obtain ⟨_, _, _, _, _, _, _, e, -, f⟩ := h; exact ⟨by simp [scope?, acc?, e, Op.scope?], f⟩
theorem adds_inj {G : Exec I E} {sc sc' : Scope} {l l' : List I.Loc} {n n' : Nat} {x : E} (h : Adds G sc l n x) (h' : Adds G sc' l' n' x) : n = n' := by
  have key {sc l n} (h : Adds G sc l n x) : adding G x = n := by obtain ⟨_, _, _, _, _, _, _, e, -⟩ := h; simp [adding, e]
  exact (key h).symm.trans (key h')
theorem looks_scope {G : Exec I E} {sc : Scope} {l : List I.Loc} {x : E} (h : Looks G sc l x) : G.scope? x = some sc ∧ G.fp x = l ∧ ¬G.Writes x := by
  obtain ⟨_, _, _, _, _, _, _, e, f⟩ := h; exact ⟨by simp [scope?, acc?, e, Op.scope?], f, by simp [Exec.Writes, acc?, e, Op.writes]⟩

end

namespace Run
variable {S : Launches} {C : Calls} (X : Run S C)

/-- `x` is an access that a thread of rank `r`'s kernel of call `j` makes itself, none of the tensor cores'. -/
def Act (j r : Nat) (x : X.E) : Prop := ∃ t : Threads S, t.1.val = kernel j r ∧ (∃ q k b, X.H.ev x = .own t q k (.acc b)) ∧ X.H.tcgen05 x = false

/-- The ranks' words. -/
def words : Ranks.Word 8 (Fin 48) (Fin 2) → List Loc
  | .total d e => wordAt d (At.sum e) 8
  | .ready d s => wordAt d (At.back s) 8
  | .signal d p => wordAt d (At.signal p) 4

/-- **Who announces, waits, clears and signals**, by lines of the text: `announce` 362, 399, 436; `poll` 491, 512, 2721, 2743, once they have seen all; `clear` 858; `owes` 3273; `done` 5799; `fetch` 5857, once it has seen 0; `leave` 1072; `wait` 1082, once it has seen all; `look` the first reads of the loops that wait. -/
def ranks : Ranks X.H 8 (Fin 48) (Fin 2) where
  total d e := words (.total d e)
  ready d s := words (.ready d s)
  signal d p := words (.signal d p)
  act j r := X.Act j r
  announce j s d e a := X.Act j s a ∧ Adds X.H .sys (words (.total d e)) (2 ^ 32 + C.sent j s d e) a ∧ X.H.rel a
  poll j d e p := X.Act j d p ∧ ∃ n, Hears X.H .sys (words (.total d e)) n p ∧ n / 2 ^ 32 = 8
  clear j d e z := X.Act j d z ∧ Clears X.H (words (.total d e)) 0 z
  owes j d s a := X.Act j d a ∧ Adds X.H .sys (words (.ready d s)) (2 ^ 64 - 1) a ∧ X.H.rel a
  done j s d a := X.Act j s a ∧ Adds X.H .sys (words (.ready d s)) 1 a ∧ X.H.rel a
  fetch j d s r := X.Act j d r ∧ Hears X.H .sys (words (.ready d s)) 0 r
  leave j s d a := X.Act j s a ∧ Adds X.H .sys (words (.signal d (C.turn j))) (if C.up j then 1 else 2 ^ 32 - 1) a ∧ X.H.rel a
  wait j d r := X.Act j d r ∧ Hears X.H .sys (words (.signal d (C.turn j))) (if C.up j then 8 else 0) r
  look j d ω r := X.Act j d r ∧ Looks X.H .sys (words ω) r
  count j s d e := C.sent j s d e
  call p e := 2 * e + (p + C.before) % 2
  step j := if C.up j then 1 else 2 ^ 32 - 1
  base p e := if C.up (2 * e + (p + C.before) % 2) then 0 else 8
  owe := 2 ^ 64 - 1

/-- **What a launch shows of its own events alone**, whatever the others do. Each clause speaks of one launch. -/
structure Lone : Prop where
  /-- Whatever stores into the ranks' words is a kernel's use of them: the lines above that write, and no other, reach these offsets, whatever the threads have been told. (Of reads: `Lone.Reads`.) The amount of an announcement is the rank's own count (332 and 327 behind 312), the barrier's word and sign are by the count of calls (1056, `Run.Called.value`). -/
  sites : ∀ {n x ω l}, X.Of n x → X.H.Writes x → l ∈ words ω → X.H.In x l → ∃ j, ∃ r : Fin 8, n = kernel j r ∧ X.ranks.Used j r ω x
  /-- One block is the last to count its rows for an expert (336, 372, 409), and one thread of it announces; one thread adds for each rank (3268, 5788, 1055 and 1065). -/
  announced : ∀ {j s d e a a'}, X.ranks.announce j s d e a → X.ranks.announce j s d e a' → a = a'
  owed : ∀ {j d s a a'}, X.ranks.owes j d s a → X.ranks.owes j d s a' → a = a'
  did : ∀ {j s d a a'}, X.ranks.done j s d a → X.ranks.done j s d a' → a = a'
  left : ∀ {j s d a a'}, X.ranks.leave j s d a → X.ranks.leave j s d a' → a = a'
  /-- The first thread of the first block exits past 1082. -/
  ended : ∀ {j} {r : Fin 8}, kernel j r < S.launches.length → (∀ t : Threads S, t.1.val = kernel j r → ∃ e n k, X.H.ev e = .own t (t, n) k .exit) → ∃ w, X.ranks.wait j r w
  /-- Before 1072 all blocks have met (1044, 1049, 1050, 1054), each past its 858; -/
  cleared : ∀ {j} {r d : Fin 8} {a}, X.ranks.leave j r d a → ∀ e, (∃ z, X.ranks.clear j r e z) ∧ ∀ z, X.ranks.clear j r e z → X.H.Ahead z a
  /-- and the first block is past 3273 (3278 with 530) and past 5799 (5803 with 784). -/
  opened : ∀ {j} {r d : Fin 8} {a}, X.ranks.leave j r d a → ∀ s, ∃ b, X.ranks.owes j r s b
  finished : ∀ {j} {r d : Fin 8} {a}, X.ranks.leave j r d a → ∀ d', ∃ b, X.ranks.done j r d' b ∧ X.H.Ahead b a
  /-- The block that clears has waited at 491 and 512 itself; and it is past 784, so (5803) past 5784, where all blocks have met on their way from theirs (530 with 3278, 5774). -/
  polled : ∀ {j} {r : Fin 8} {e z}, X.ranks.clear j r e z → (∃ p, X.ranks.poll j r e p ∧ X.H.Prior p z) ∧ ∀ p, X.ranks.poll j r e p ∨ X.ranks.look j r (.total r e) p → X.H.ComesTo p z
  /-- 5799 and 1072 come after the first block's 491 (530 with 3278). -/
  begun : ∀ {j} {r d : Fin 8} {b}, X.ranks.done j r d b ∨ X.ranks.leave j r d b → ∃ e p, X.ranks.poll j r e p ∧ X.H.HeldBy p b
  /-- 5857 comes after 5784, where all blocks have met, the first one past 3273. -/
  surely : ∀ {j} {d s : Fin 8} {r}, X.ranks.fetch j d s r → ∃ a, X.ranks.owes j d s a ∧ X.H.Ahead a r

/-- **The same of what only reads the ranks' words**: 491, 512, 1082, 2721, 2743 and 5857, and no other. Some lines read where what they were told sends them (623, 687, 705, 716, 5227), so this is shown once that is known; only `Lone.no_race` asks for it. -/
def Lone.Reads : Prop := ∀ {n x ω l}, X.Of n x → X.H.Reads x → ¬X.H.Writes x → l ∈ words ω → X.H.In x l → ∃ j, ∃ r : Fin 8, n = kernel j r ∧ X.ranks.Used j r ω x

variable {X}

/-! ## The launch's own events -/

theorem kernel_inj {j r j' r' : Nat} (hr : r < 8) (hr' : r' < 8) (h : kernel j r = kernel j' r') : j = j' ∧ r = r' := by unfold kernel at h; omega

theorem Act.unique {j j' : Nat} {r r' : Fin 8} {x : X.E} (h : X.Act j r x) (h' : X.Act j' r' x) : j = j' ∧ r = r' := by
  obtain ⟨t, ht, ⟨q, k, b, e⟩, -⟩ := h
  obtain ⟨t', ht', ⟨q', k', b', e'⟩, -⟩ := h'
  obtain ⟨rfl, -⟩ := Event.own.inj (e.symm.trans e')
  obtain ⟨h1, h2⟩ := kernel_inj r.isLt r'.isLt (ht.symm.trans ht')
  exact ⟨h1, Fin.ext h2⟩

theorem Act.of {j r : Nat} {x : X.E} (h : X.Act j r x) : X.Of (kernel j r) x := by
  obtain ⟨t, ht, ⟨q, k, b, e⟩, -⟩ := h; exact ht ▸ Of.own e
theorem Act.not_start {j r : Nat} {x : X.E} (h : X.Act j r x) : ¬X.H.IsStart x := by
  obtain ⟨t, ht, ⟨q, k, b, e⟩, -⟩ := h; rintro ⟨_, _, _, e'⟩; rw [e] at e'; cases e'
theorem Act.plain {j r : Nat} {x : X.E} (h : X.Act j r x) : X.H.Plain x := by
  obtain ⟨t, ht, ⟨q, k, b, e⟩, h⟩ := h; exact ⟨h, fun i hi => by simp [issueOf, e] at hi⟩

/-- A launch of an earlier call is there. -/
theorem Of.there {n m : Nat} {y : X.E} (h : X.Of n y) (e : Earlier m n) : m < S.launches.length := by
  obtain ⟨⟨κ, hκ⟩, rfl⟩ := h.fin
  have h1 := e.1
  unfold callOf at h1
  simp only at h1 ⊢
  omega

theorem earlier {i j r : Nat} (hr : r < 8) (h : i < j) : Earlier (kernel i r) (kernel j r) := by
  have h1 := kernel_call (j := i) hr
  have h2 := kernel_call (j := j) hr
  exact ⟨by omega, by omega⟩

/-- A rank's launch comes after its launch of the call before, whatever the addresses. -/
theorem crosses {j r : Nat} {x y : X.E} (hr : r < 8) (hx : X.Act j r x) (hy : X.Act (j + 1) r y) : X.H.Crosses x y := by
  have hj := kernel_call (j := j) hr
  have hj' := kernel_call (j := j + 1) hr
  obtain ⟨w, t, hw, ht, l⟩ := past_start hy.of (by omega) hy.not_start
  obtain ⟨t', h', ht'⟩ := hx.of
  have g : X.H.AfterGrid x w := ⟨t', h', X.waits_start hw (by rw [ht, ht']; omega) (by rw [ht, ht']; omega)⟩
  have hs : X.H.IsStart w := ⟨t, _, _, hw⟩
  have p : X.H.po w y := l.resolve_right fun ⟨i, hi, _⟩ => by
    obtain ⟨_, -, ⟨q, k, b, e⟩, -⟩ := hy; simp [issueOf, e] at hi
  have p1 : X.H.BasePath x w := .single (g.edge hs)
  have p2 : X.H.BasePath w y := l.path hs.awaits.plain hy.plain
  exact ⟨p1.trans p2, ⟨w, .inr (.single (.inl (.inr (.inr (.inr g))))), .inr ⟨⟨hs, x, g⟩, p⟩⟩, w, .inr hs, .inr p1, .inr p2⟩

theorem of_some {x : X.E} (h : ¬X.H.IsInit x) : ∃ n, X.Of n x := by
  cases e : X.H.ev x with
  | init l v => exact (h ⟨l, v, e⟩).elim
  | own t q k y => exact ⟨_, Of.own e⟩
  | unit i b =>
    obtain ⟨t, m, _, _, _, _, y, _, -, -, h1, -⟩ := X.unit_at e
    exact ⟨t.1.val, t, by simp [thOf, e, h1], rfl⟩

/-! ## The bytes at the start -/

theorem space_word {m off n : Nat} : ∀ l ∈ wordAt m off n, (X.H.space l).bits = 8 := by
  intro l hl
  obtain ⟨b, -, rfl⟩ := mem_word.1 hl
  obtain ⟨_, -, -, -, -, -, -, h, -⟩ := X.he
  rw [h]; rfl

theorem starts_byte (X : Run S C) {d off n v i : Nat} (h : Starts S d off n v) (hi : i < n) {w : X.E} (hw : X.H.IsInit w) (hl : X.H.In w (none, .heap d (off + i))) : X.H.wv w = .num (bits v (8 * i) 8) := by
  obtain ⟨l, a, e⟩ := hw
  have h1 : (none, .heap d (off + i)) = l := by simpa [In, fp, e] using hl
  subst h1
  have h2 := X.init_ev e
  have h3 := h i hi
  obtain ⟨b, h4, h5⟩ := Option.map_eq_some_iff.1 h3
  have h6 : S.prog.init (none, .heap d (off + i)) = .num b.val := by
    show (match S.init d (off + i) with | some n => Val.num n.val | none => .leftover) = _
    rw [h4]
  simp only [wv, e]
  rw [h2, h6, h5]; simp [bits, pow_mul]

/-- The words of the letters, and all others but the calls' five, are zeros at the start. -/
theorem zeros (X : Run S C) {d off n : Nat} (hd : d < 8) (h1 : 28 ≤ off) (h2 : off + n ≤ At.words) : Starts S d off n 0 := by
  obtain ⟨_, hc, -⟩ := X.hosted
  intro b hb
  have := (hc.buffers d hd).2.2 (off + b) (by omega) (by omega) 0 (by omega)
  simpa using this

/-! ## The words' arithmetic -/

theorem turn_call (p : Fin 2) (e : Nat) : C.turn (2 * e + (p + C.before) % 2) = p := by
  apply Fin.ext; show (C.before + (2 * e + (p.val + C.before) % 2)) % 2 = p.val; omega
theorem call_turn (j : Nat) : 2 * (j / 2) + ((C.turn j).val + C.before) % 2 = j := by
  show 2 * (j / 2) + ((C.before + j) % 2 + C.before) % 2 = j; omega
theorem up_next (p e : Nat) : C.up (2 * (e + 1) + (p + C.before) % 2) ↔ ¬C.up (2 * e + (p + C.before) % 2) := by unfold Calls.up; omega

/-- A rank sends at most `6 * 2048` rows, fewer than would reach a sum's high half. -/
theorem sent_le (X : Run S C) (j : Nat) (s : Fin 8) (d e : Nat) : C.sent j s d e ≤ 12288 := by
  have h1 : C.sent j s d e ≤ (C.rows[j]?).getD 0 * 6 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range, card_range]
  cases hj : C.rows[j]? with
  | none => rw [hj] at h1; exact h1.trans (by simp)
  | some n =>
    obtain ⟨_, hc, -⟩ := X.hosted
    obtain ⟨g, -, -, hR⟩ := hc.kernels j n hj s s.isLt
    rw [hj] at h1
    have := hR.rows
    simp only [Option.getD_some] at h1; omega

/-- The high half of a sum counts those who have added. -/
theorem high {S : Finset (Fin 8)} {f : Fin 8 → Nat} (hf : ∀ s, f s ≤ 12288) (h : (0 + ∑ s ∈ S, (2 ^ 32 + f s)) % 2 ^ (8 * 8) / 2 ^ 32 = 8) : S = univ := by
  have h1 : ∑ s ∈ S, f s ≤ S.card * 12288 := by simpa using sum_le_card_nsmul S f 12288 fun s _ => hf s
  have h2 : S.card ≤ 8 := by simpa using card_le_univ S
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.zero_add] at h
  refine eq_univ_of_card S ?_
  rw [Fintype.card_fin]
  generalize ∑ s ∈ S, f s = F at *
  generalize S.card = c at *
  have h3 : c * 2 ^ 32 + F < 2 ^ (8 * 8) := by omega
  rw [Nat.mod_eq_of_lt h3] at h
  omega

/-- The barrier's word shows all eight only when all have added. -/
theorem all_eight {S : Finset (Fin 8)} {u : Prop} [Decidable u] (h : (if u then 8 else 0) = ((if u then 0 else 8) + ∑ _s ∈ S, if u then 1 else 2 ^ 32 - 1) % 2 ^ (8 * 4)) : S = univ := by
  have h2 : S.card ≤ 8 := by simpa using card_le_univ S
  refine eq_univ_of_card S ?_
  rw [Fintype.card_fin]
  rw [sum_const, smul_eq_mul] at h
  generalize S.card = c at *
  by_cases hu : u <;> simp only [hu, ite_true, ite_false] at h <;> interval_cases c <;> first | rfl | exact absurd h (by decide)

/-- A rank's word for another is 0 after its own -1 only when the other's 1 is there. -/
theorem both_there : ∀ T : Finset Bool, false ∈ T → 0 = (0 + ∑ s ∈ T, if s = true then 1 else 2 ^ 64 - 1) % 2 ^ (8 * 8) → T = univ := by decide +kernel

theorem rounds (p : Fin 2) (e : Nat) : (if C.up (2 * (e + 1) + (p.val + C.before) % 2) then 0 else 8) % 2 ^ (8 * 4) =
    ((if C.up (2 * e + (p.val + C.before) % 2) then 0 else 8) + 8 * (if C.up (2 * e + (p.val + C.before) % 2) then 1 else 2 ^ 32 - 1)) % 2 ^ (8 * 4) := by
  by_cases h : C.up (2 * e + (p.val + C.before) % 2)
  · rw [ite_eq_right (mt (up_next _ _).1 (not_not.2 h)), ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_left ((up_next _ _).2 h), ite_eq_right h, ite_eq_right h]; decide

/-- What the calls before have left in the barrier's words. -/
theorem before_signal (X : Run S C) {d : Nat} (hd : d < 8) (p : Fin 2) : Starts S d (At.signal p) 4 (if C.up (2 * 0 + (p.val + C.before) % 2) then 0 else 8) := by
  obtain ⟨_, hc, -⟩ := X.hosted
  have h := (hc.buffers d hd).2.1
  match p with
  | 0 =>
    have h0 := h (20, if C.before % 4 = 1 ∨ C.before % 4 = 2 then 8 else 0) (by simp [after])
    refine (congrArg (Starts S d 20 4) ?_).mpr h0
    unfold Calls.up; show (if (C.before + (2 * 0 + (0 + C.before) % 2)) / 2 % 2 = 0 then 0 else 8) = _
    split <;> split <;> omega
  | 1 =>
    have h0 := h (24, if C.before % 4 = 2 ∨ C.before % 4 = 3 then 8 else 0) (by simp [after])
    refine (congrArg (Starts S d 24 4) ?_).mpr h0
    unfold Calls.up; show (if (C.before + (2 * 0 + (1 + C.before) % 2)) / 2 % 2 = 0 then 0 else 8) = _
    split <;> split <;> omega

/-! ## The board -/

theorem board_fp (ω : Ranks.Word 8 (Fin 48) (Fin 2)) : X.ranks.board.fp ω = words ω := by cases ω <;> rfl
theorem words_len (ω : Ranks.Word 8 (Fin 48) (Fin 2)) : (words ω).length = match ω with | .signal .. => 4 | _ => 8 := by cases ω <;> exact word_length

/-- Every use of a word is an act of some rank, for all devices. -/
theorem uses_act {ω : Ranks.Word 8 (Fin 48) (Fin 2)} {e : Nat} {x : X.E} (h : X.ranks.board.Uses ω e x) : ∃ j, ∃ r : Fin 8, X.Act j r x ∧ X.H.scope? x = some .sys ∧ X.H.fp x = words ω := by
  have ad {l n} (h : Adds X.H .sys l n x) := adds_scope h
  have lo {l} (h : Looks X.H .sys l x) : X.H.scope? x = some .sys ∧ X.H.fp x = l := ⟨(looks_scope h).1, (looks_scope h).2.1⟩
  cases ω with
  | total d q =>
    rcases h with ⟨s, h⟩ | h | h
    exacts [⟨_, _, h.1, ad h.2.1⟩, ⟨_, _, h.1, lo h.2.choose_spec.1.looks⟩, ⟨_, _, h.1, lo h.2⟩]
  | ready d s =>
    rcases h with ⟨_ | _, h⟩ | h | h
    exacts [⟨_, _, h.1, ad h.2.1⟩, ⟨_, _, h.1, ad h.2.1⟩, ⟨_, _, h.1, lo h.2.looks⟩, ⟨_, _, h.1, lo h.2⟩]
  | signal d p =>
    have tc : words (.signal d (C.turn (X.ranks.call p e))) = words (.signal d p) := by rw [show C.turn (X.ranks.call p e) = p from turn_call p e]
    rcases h with ⟨s, h⟩ | h | h
    exacts [⟨_, _, h.1, tc ▸ ad h.2.1⟩, ⟨_, _, h.1, tc ▸ lo h.2.looks⟩, ⟨_, _, h.1, lo h.2⟩]

theorem Act.generic {j r : Nat} {x : X.E} {sc : Scope} (h : X.Act j r x) (hs : X.H.scope? x = some sc) : X.H.proxy x = .generic := by
  obtain ⟨t, ht, ⟨q, k, b, e⟩, -⟩ := h
  exact proxy_own e (by rintro fp v h; cases h; simp [scope?, acc?, e, Op.scope?] at hs)

/-- A rank names a word at one address. -/
theorem same_address {j j' : Nat} {r : Fin 8} {d off n : Nat} {x y : X.E} (hd : d < 8) (hn : 0 < n) (hx : X.Act j r x) (hy : X.Act j' r y) (fx : X.H.fp x = wordAt d off n) (fy : X.H.fp y = wordAt d off n) : X.H.address x = X.H.address y := by
  obtain ⟨t, ht, ⟨q, k, b, ex⟩, -⟩ := hx
  obtain ⟨t', ht', ⟨q', k', b', ey⟩, -⟩ := hy
  rw [X.address_word r.isLt hd hn ht ex fx, X.address_word r.isLt hd hn ht' ey fy]

/-- **All uses of a word for all devices are morally strong**, by whatever address each rank names it. -/
theorem strong {j j' : Nat} {r r' : Fin 8} {d off n : Nat} {x y : X.E} (hd : d < 8) (hn : 0 < n) (hx : X.Act j r x) (hy : X.Act j' r' y) (fx : X.H.fp x = wordAt d off n) (fy : X.H.fp y = wordAt d off n) (sx : X.H.scope? x = some .sys) (sy : X.H.scope? y = some .sys) : X.H.MorallyStrong x y := by
  have hx' := hx
  have hy' := hy
  obtain ⟨t, ht, ⟨q, k, ⟨l, o⟩, ex⟩, -⟩ := hx
  obtain ⟨t', ht', ⟨q', k', ⟨l', o'⟩, ey⟩, -⟩ := hy
  refine strong_of ex ey (sc := .sys) (sc' := .sys) (by simpa [scope?, acc?, ex] using sx) (by simpa [scope?, acc?, ey] using sy) (fx.trans fy.symm) (.inl ⟨rfl, rfl, fun e => ?_⟩)
  subst e
  obtain ⟨-, h⟩ := kernel_inj r.isLt r'.isLt (ht.symm.trans ht')
  obtain rfl := Fin.ext h
  exact same_address hd hn hx' hy' fx fy

variable (L : X.Lone)
include L

theorem Lone.kept : X.ranks.board.Kept where
  ne ω := by rw [board_fp]; cases ω <;> exact word_ne (by decide)
  bytes ω := by rw [board_fp]; cases ω <;> exact space_word
  adds {ω e s a} h := by
    cases ω with
    | total d q => exact h.2
    | ready d s' => cases s <;> exact h.2
    | signal d p => obtain ⟨-, h1, h2⟩ := h; rw [show C.turn (X.ranks.call p e) = p from turn_call p e] at h1; exact ⟨h1, h2⟩
  hears {ω e r} h := by
    cases ω with
    | total d q =>
      obtain ⟨-, n, h1, h2⟩ := h
      refine ⟨n, h1, fun (T : Finset (Fin 8)) _ hn => high (f := fun s => C.sent e s d q) (fun s => X.sent_le e s d q) ?_⟩
      have hn : n = (0 + ∑ s ∈ T, (2 ^ 32 + C.sent e s d q)) % 2 ^ (8 * (words (.total d q)).length) := hn
      rw [words_len] at hn
      rw [← hn]; exact h2
    | ready d s =>
      refine ⟨0, h.2, fun (T : Finset Bool) hs h0 => ?_⟩
      have h0 : 0 = (0 + ∑ s ∈ T, if s = true then 1 else 2 ^ 64 - 1) % 2 ^ (8 * (words (.ready d s)).length) := h0
      rw [words_len] at h0
      exact both_there T (hs false rfl) h0
    | signal d p =>
      obtain ⟨-, h1⟩ := h
      rw [show C.turn (X.ranks.call p e) = p from turn_call p e] at h1
      refine ⟨_, h1, fun (T : Finset (Fin 8)) _ hn => all_eight (u := C.up (X.ranks.call p e)) ?_⟩
      have hn : _ = ((if C.up (X.ranks.call p e) then 0 else 8) + ∑ _s ∈ T, if C.up (X.ranks.call p e) then 1 else 2 ^ 32 - 1) % 2 ^ (8 * (words (.signal d p)).length) := hn
      rw [words_len] at hn
      exact hn
  looks {ω e r} h := by cases ω <;> exact h.2
  surely {ω e r} h s hs := by
    cases ω with
    | ready d s' =>
      obtain rfl : s = false := hs
      obtain ⟨a, ha, hp, hm⟩ := L.surely h
      have h1 := adds_scope ha.2.1
      have h2 := looks_scope h.2.looks
      have hr : X.H.Reaches a r := ⟨hp, .inl (same_address d.isLt (by decide) ha.1 h.1 h1.2 h2.2.1)⟩
      exact ⟨a, ha, hr.cause X.ha (ha.1.generic h1.1) (h.1.generic h2.1), hm⟩
    | _ => exact hs.elim
  clears {ω e z} h := by
    cases ω with
    | total d q => exact ⟨h.2, by rw [board_fp, words_len]; exact Nat.two_pow_pos _⟩
    | _ => exact h.elim
  one {ω e s a a'} h h' := by
    cases ω with
    | total d q => exact L.announced h h'
    | ready d s' => cases s; exacts [L.owed h h', L.did h h']
    | signal d p => exact L.left h h'
  own {ω e e' s s' a} h h' := by
    cases ω with
    | total d q => exact h.1.unique h'.1
    | ready d s0 =>
      cases s <;> cases s' <;> obtain ⟨h1, h2, -⟩ := h <;> obtain ⟨h1', h2', -⟩ := h'
      · exact ⟨(h1.unique h1').1, rfl⟩
      · exact absurd (adds_inj h2 h2') (by decide)
      · exact absurd (adds_inj h2 h2') (by decide)
      · exact ⟨(h1.unique h1').1, rfl⟩
    | signal d p =>
      obtain ⟨h1, h2⟩ := h.1.unique h'.1
      exact ⟨by have : 2 * e + (p.val + C.before) % 2 = 2 * e' + (p.val + C.before) % 2 := h1; omega, h2⟩
  ear_once {ω e e' r} h h' := by
    cases ω with
    | total d q => exact ((h.elim (·.1) (·.1) : X.Act e d r).unique (h'.elim (·.1) (·.1) : X.Act e' d r)).1
    | ready d s0 => exact ((h.elim (·.1) (·.1) : X.Act e d r).unique (h'.elim (·.1) (·.1) : X.Act e' d r)).1
    | signal d p =>
      have h1 := ((h.elim (·.1) (·.1) : X.Act (X.ranks.call p e) d r).unique (h'.elim (·.1) (·.1) : X.Act (X.ranks.call p e') d r)).1
      have : 2 * e + (p.val + C.before) % 2 = 2 * e' + (p.val + C.before) % 2 := h1; omega
  wipe_once {ω e e' r} h h' := by
    cases ω with
    | total d q => exact ((show X.Act e d r from h.1).unique (show X.Act e' d r from h'.1)).1
    | _ => exact h.elim
  writes {ω w l} hl hw hwl := by
    by_cases hi : X.H.IsInit w
    · exact .inl hi
    right
    obtain ⟨n, hn⟩ := of_some hi
    rw [board_fp] at hl
    obtain ⟨j, r, -, hu⟩ := L.sites hn hw hl hwl
    have no {l} (h : Looks X.H .sys l w) : False := (looks_scope h).2.2 hw
    cases ω with
    | total d q =>
      rcases hu with h | ⟨rfl, h | h | h⟩
      exacts [.inl ⟨j, r, h⟩, (no h.2.choose_spec.1.looks).elim, (no h.2).elim, .inr ⟨j, h⟩]
    | ready d s =>
      rcases hu with ⟨rfl, h⟩ | ⟨rfl, h | h | h⟩
      exacts [.inl ⟨j, true, h⟩, .inl ⟨j, false, h⟩, (no h.2.looks).elim, (no h.2).elim]
    | signal d p =>
      rcases hu with ⟨⟨e, rfl⟩, h | ⟨rfl, h | h⟩⟩
      exacts [.inl ⟨e, r, h⟩, (no h.2.looks).elim, (no h.2).elim]
  init {ω x} _ w l i hi hl hwl := by
    rw [board_fp] at hl
    cases ω with
    | total d q =>
      obtain ⟨h1, rfl⟩ := word_get hl
      exact X.starts_byte (X.zeros d.isLt (by unfold At.sum; omega) (by have := q.isLt; simp only [At.sum, At.words]; omega)) h1 hi hwl
    | ready d s =>
      obtain ⟨h1, rfl⟩ := word_get hl
      exact X.starts_byte (X.zeros d.isLt (by unfold At.back; omega) (by have := s.isLt; simp only [At.back, At.words]; omega)) h1 hi hwl
    | signal d p =>
      obtain ⟨h1, rfl⟩ := word_get hl
      exact X.starts_byte (X.before_signal d.isLt p) h1 hi hwl
  strong {ω e e' x y} hx hy := by
    obtain ⟨j, r, ax, sx, fx⟩ := uses_act hx
    obtain ⟨j', r', ay, sy, fy⟩ := uses_act hy
    cases ω with
    | total d q => exact Run.strong d.isLt (by decide) ax ay fx fy sx sy
    | ready d s => exact Run.strong d.isLt (by decide) ax ay fx fy sx sy
    | signal d p => exact Run.strong d.isLt (by decide) ax ay fx fy sx sy

theorem Lone.alone : X.ranks.Alone where
  announces h := h.1
  polls h := h.1
  clears h := h.1
  opens h := h.1
  dones h := h.1
  fetches h := h.1
  leaves h := h.1
  waits h := h.1
  looks h := h.1
  after {j r y} hy := by
    refine ⟨L.ended (hy.of.there (earlier r.isLt (Nat.lt_succ_self j))) fun t ht => ?_, fun x hx => crosses r.isLt hx hy⟩
    exact Run.ended (t := t) hy.of (by rw [ht]; exact earlier r.isLt (Nat.lt_succ_self j))
  cleared := L.cleared
  opened := L.opened
  finished := L.finished
  polled := L.polled
  begun := L.begun
  word j := ⟨C.turn j, j / 2, call_turn j⟩
  turns p := strictMono_nat_of_lt_succ fun e => by show 2 * e + _ < 2 * (e + 1) + _; omega
  sums p e d := by
    rw [show (X.ranks.signal d p).length = 4 from word_length]; exact rounds p e
  even d s := by rw [show (X.ranks.ready d s).length = 8 from word_length]; exact (by decide : (2 ^ 64 - 1 + 1) % 2 ^ (8 * 8) = 0)

/-- **The rounds of all words of all ranks**, in every call. -/
theorem Lone.good : (X.ranks.board.tally X.fin).Good X.ranks.board.full := Ranks.good L.kept L.alone X.ha X.timely (by decide)

end Run
end Lachesis.MegaMoeEightGpus
