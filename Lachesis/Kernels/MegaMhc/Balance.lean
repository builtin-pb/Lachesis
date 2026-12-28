import Kernels.MegaMhc.Tally

/-!
# A counter that each launch brings back to zero

Launch `j` adds to the word at seats `0 … n j`: one at each seat below `n j` (an arrival or a registration) and `2^32 − n j` at the last, the subtraction. A launch may be cut short, or not touch the word. Once a later launch adds, though, all seats of an earlier one that touched it are filled, each before that addition (`Balance.earlier`). So a sum over a coherence prefix is zero only where the launch it ends in is whole (`Balance.zero`): a poll that follows one unit of its own launch and reads zero has seen every seat of its launch. A word on which every launch is whole says zero to a poll that waits (`Balance.settled`).

In the kernel `n j = 20 + r j`: seats below 20 are the arrivals, and the next `r j` the registrations.
-/

namespace Lachesis.MegaMhc
open Exec Classical

variable {I : Ids} {E : Type} {G : Exec I E} {ls : List I.Loc} {A S : Finset E} {amount : E → Nat} {seat : Nat → Nat → E → Prop} {n : Nat → Nat} {a b q : E} {i j k p : Nat}

/-- What seat `p` of `n + 1` adds. -/
def share (n p : Nat) : Nat := if p = n then 2 ^ 32 - n else 1

theorem share_units (n : Nat) {P : Finset Nat} (hn : n ∉ P) : ∑ p ∈ P, share n p = P.card := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun p hp => ite_eq_right (by rintro rfl; exact hn hp)

theorem share_all (hn : n j < 2 ^ 32) : ∑ p ∈ Finset.range (n j + 1), share (n j) p = 2 ^ 32 := by
  rw [Finset.sum_range_succ, share_units _ (by simp), Finset.card_range, share, ite_eq_left rfl]
  omega

/-- With a unit among them, only all the seats add up to zero. -/
theorem share_zero {m : Nat} (hm : m < 2 ^ 32) {P : Finset Nat} (hP : P ⊆ Finset.range (m + 1)) (hp : p ∈ P) (lt : p < m) (h : 2 ^ 32 ∣ ∑ p ∈ P, share m p) : P = Finset.range (m + 1) := by
  have sub : P.erase m ⊆ Finset.range m := fun x hx => by
    have := Finset.mem_range.1 (hP (Finset.mem_of_mem_erase hx))
    have := Finset.ne_of_mem_erase hx
    exact Finset.mem_range.2 (by omega)
  have pos := Finset.card_pos.2 ⟨p, Finset.mem_erase.2 ⟨lt.ne, hp⟩⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_range] at le
  by_cases hmP : m ∈ P
  · rw [← Finset.add_sum_erase _ _ hmP, share_units _ (Finset.notMem_erase _ _), share, ite_eq_left rfl] at h
    obtain ⟨x, hx⟩ := h
    have : x = 1 := by omega
    have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_range]; omega)
    rw [← Finset.insert_erase hmP, e, Finset.range_add_one]
  · rw [Finset.erase_eq_of_notMem hmP] at pos le
    rw [share_units _ hmP] at h
    have := Nat.le_of_dvd pos h
    omega

/-- All seats of launch `i` are filled by additions of which `Q` holds. -/
def Whole (seat : Nat → Nat → E → Prop) (n : Nat → Nat) (i : Nat) (Q : E → Prop) : Prop := ∀ p ≤ n i, ∃ a, seat i p a ∧ Q a

/-- The additions `A` to a word that starts at zero, each at its launch's seat. -/
structure Balance (G : Exec I E) (ls : List I.Loc) (A : Finset E) (amount : E → Nat) (seat : Nat → Nat → E → Prop) (n : Nat → Nat) : Prop where
  tally : Tally G ls A amount 0
  mem : ∀ a, a ∈ A ↔ ∃ j p, seat j p a
  bound : ∀ {j p a}, seat j p a → p ≤ n j
  small : ∀ {j p a}, seat j p a → n j < 2 ^ 32
  unique : ∀ {j p a b}, seat j p a → seat j p b → a = b
  same : ∀ {j p k r a}, seat j p a → seat k r a → j = k ∧ p = r
  amount : ∀ {j p a}, seat j p a → amount a = share (n j) p
  earlier : ∀ {i j p r a b}, i < j → seat i p a → seat j r b → Whole seat n i (G.co · b)

namespace Balance
variable (B : Balance G ls A amount seat n)
include B

/-- What the seats `P` of launch `j` in `S` add. -/
theorem part (S : Finset E) (j : Nat) : ∃ P : Finset Nat, P ⊆ Finset.range (n j + 1) ∧ (∀ p, p ∈ P ↔ ∃ a ∈ S, seat j p a) ∧ ∑ a ∈ S with ∃ p, seat j p a, amount a = ∑ p ∈ P, share (n j) p := by
  let at_ : E → Nat := fun a => if h : ∃ p, seat j p a then h.choose else 0
  have spec : ∀ {p a}, seat j p a → at_ a = p := fun {p a} h => by
    have ex : ∃ p, seat j p a := ⟨p, h⟩
    rw [show at_ a = ex.choose from dite_eq_left ex]
    exact (B.same ex.choose_spec h).2
  have mem : ∀ p, p ∈ (S.filter fun a => ∃ p, seat j p a).image at_ ↔ ∃ a ∈ S, seat j p a := fun p => by
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, r, hr⟩, rfl⟩
      exact ⟨a, ha, by rwa [spec hr]⟩
    · rintro ⟨a, ha, hp⟩
      exact ⟨a, ⟨ha, p, hp⟩, spec hp⟩
  refine ⟨_, fun p hp => ?_, mem, ?_⟩
  · obtain ⟨a, -, ha⟩ := (mem p).1 hp
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (B.bound ha))
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨-, p, hp⟩ := Finset.mem_filter.1 ha
      rw [B.amount hp, spec hp]
    · intro a ha b hb e
      obtain ⟨-, p, hp⟩ := Finset.mem_filter.1 ha
      obtain ⟨-, r, hr⟩ := Finset.mem_filter.1 hb
      rw [spec hp, spec hr] at e
      exact B.unique hp (e ▸ hr)

/-- A whole launch adds nothing. -/
theorem whole (h : ∀ a ∈ S, ∀ p, seat i p a → Whole seat n i (· ∈ S)) : 2 ^ 32 ∣ ∑ a ∈ S with ∃ p, seat i p a, amount a := by
  by_cases ex : ∃ a ∈ S, ∃ p, seat i p a
  · obtain ⟨a, ha, p, hp⟩ := ex
    obtain ⟨P, sub, mem, e⟩ := B.part S i
    have : P = Finset.range (n i + 1) := Finset.Subset.antisymm sub fun r hr =>
      have ⟨b, hb, hb'⟩ := h a ha p hp r (Nat.le_of_lt_succ (Finset.mem_range.1 hr))
      (mem r).2 ⟨b, hb', hb⟩
    rw [e, this, share_all (j := i) (B.small hp)]
  · rw [Finset.filter_eq_empty_iff.2 fun a ha hp => ex ⟨a, ha, hp⟩, Finset.sum_empty]
    exact Nat.dvd_zero _

/-- The launches below `j` split off a sum over the launches up to `j`. -/
theorem split (hS : S ⊆ A) (le : ∀ a ∈ S, ∀ i p, seat i p a → i ≤ j) (h : ∀ i < j, ∀ a ∈ S, ∀ p, seat i p a → Whole seat n i (· ∈ S)) :
    ∃ x, ∑ a ∈ S, amount a = 2 ^ 32 * x + ∑ a ∈ S with ∃ p, seat j p a, amount a := by
  let lab : E → Nat := fun a => if h : ∃ i p, seat i p a then h.choose else 0
  have spec : ∀ {i p a}, seat i p a → lab a = i := fun {i p a} h => by
    have ex : ∃ i p, seat i p a := ⟨i, p, h⟩
    rw [show lab a = ex.choose from dite_eq_left ex]
    exact (B.same ex.choose_spec.choose_spec h).1
  have iff : ∀ i, ∀ a ∈ S, lab a = i ↔ ∃ p, seat i p a := fun i a ha => by
    obtain ⟨k, p, hp⟩ := (B.mem a).1 (hS ha)
    exact ⟨fun e => ⟨p, by rwa [← e, spec hp]⟩, fun ⟨p, hp⟩ => spec hp⟩
  have maps : ∀ a ∈ S, lab a ∈ Finset.range (j + 1) := fun a ha => by
    obtain ⟨k, p, hp⟩ := (B.mem a).1 (hS ha)
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (spec hp ▸ le a ha k p hp))
  have fib : ∀ i, ∑ a ∈ S with lab a = i, amount a = ∑ a ∈ S with ∃ p, seat i p a, amount a := fun i => by
    rw [Finset.filter_congr (iff i)]
  have d : 2 ^ 32 ∣ ∑ i ∈ Finset.range j, ∑ a ∈ S with lab a = i, amount a := Finset.dvd_sum fun i hi => by
    rw [fib]
    exact B.whole (h i (Finset.mem_range.1 hi))
  obtain ⟨x, hx⟩ := d
  refine ⟨x, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.sum_range_succ, hx, fib]

/-- Where every launch that touched the word is whole, nothing is left. -/
theorem total (h : ∀ i p a, seat i p a → Whole seat n i fun _ => True) : 2 ^ 32 ∣ ∑ a ∈ A, amount a := by
  have all : ∀ i, ∀ a ∈ A, ∀ p, seat i p a → Whole seat n i (· ∈ A) := fun i a _ p hp r hr =>
    have ⟨b, hb, _⟩ := h i p a hp r hr
    ⟨b, hb, (B.mem b).2 ⟨i, r, hb⟩⟩
  choose! lab p' hlab using fun a => (B.mem a).1
  obtain ⟨x, hx⟩ := B.split (j := A.sup lab) (Finset.Subset.refl A) (fun a ha i p hp => (B.same hp (hlab a ha)).1 ▸ Finset.le_sup ha) fun i _ => all i
  rw [hx]
  exact (Nat.dvd_mul_right _ _).add (B.whole (all _))

variable (h : G.Admitted)
include h

/-- **Zero means all.** A poll of launch `j` that reads zero, after a unit of its launch and all of the launches before, has seen every seat of its launch. -/
theorem zero (R : Reader G ls A 0 q) (own : seat j p a) (lt : p < n j) (after : a ≠ q ∧ G.Cause a q ∨ G.po a q)
    (past : ∀ i < j, ∀ p a, seat i p a → Whole seat n i fun b => b ≠ q ∧ G.Cause b q ∨ G.po b q) (hz : G.rv q = .num 0) :
    Whole seat n j (· ∈ seen G A q) := by
  have T := B.tally
  have inA : ∀ {i p a}, seat i p a → a ∈ A := fun h => (B.mem _).2 ⟨_, _, h⟩
  have sub : seen G A q ⊆ A := Finset.filter_subset _ _
  by_cases later : ∃ k p b, j < k ∧ seat k p b ∧ b ∈ seen G A q
  · obtain ⟨k, r, b, jk, hb, sb⟩ := later
    intro p hp
    obtain ⟨c, hc, co⟩ := B.earlier jk own hb p hp
    exact ⟨c, hc, Reader.down T h sb (inA hc) co⟩
  obtain ⟨x, hx⟩ := B.split sub (j := j) (fun b hb i p hp => Nat.le_of_not_lt fun lt => later ⟨i, p, b, lt, hp, hb⟩)
    fun i hi b _ p hp r hr => have ⟨c, hc, k⟩ := past i hi p b hp r hr; ⟨c, hc, R.has T h (inA hc) k⟩
  have v := R.value T h
  rw [hz, Val.num.injEq, Nat.zero_add] at v
  have d := Nat.dvd_of_mod_eq_zero v.symm
  rw [hx, Nat.dvd_add_right (Nat.dvd_mul_right _ _)] at d
  obtain ⟨P, sP, mP, e⟩ := B.part (seen G A q) j
  rw [e] at d
  have := share_zero (B.small own) sP ((mP p).2 ⟨a, R.has T h (inA own) after, own⟩) lt d
  intro r hr
  obtain ⟨c, hc, hc'⟩ := (mP r).1 (this ▸ Finset.mem_range.2 (Nat.lt_succ_of_le hr))
  exact ⟨c, hc', hc⟩

/-- What the zero establishes: every seat's addition is before the poll, and a releasing one synchronizes with it where the two are morally strong. -/
theorem arrived (R : Reader G ls A 0 q) (head : G.HeadsAcquire q) (acq : G.acq q) (own : seat j p a) (lt : p < n j) (after : a ≠ q ∧ G.Cause a q ∨ G.po a q)
    (past : ∀ i < j, ∀ p a, seat i p a → Whole seat n i fun b => b ≠ q ∧ G.Cause b q ∨ G.po b q) (hz : G.rv q = .num 0) :
    Whole seat n j fun b => G.Before b q ∧ (G.MorallyStrong b q → G.Obs b q ∧ (G.rel b → G.Sync b q)) := fun r hr =>
  have ⟨b, hb, sb⟩ := B.zero h R own lt after past hz r hr
  ⟨b, hb, R.before B.tally h sb, fun ms => ⟨R.obs B.tally h sb ms, fun rel => R.sync B.tally h sb ms rel head acq⟩⟩

/-- **The word ends at zero** where every launch that touched it is whole. -/
theorem last (ne : A.Nonempty) (all : ∀ i p a, seat i p a → Whole seat n i fun _ => True) : ∃ f ∈ A, (∀ a ∈ A, a ≠ f → G.co a f) ∧ G.wv f = .num 0 := by
  obtain ⟨f, hf, top, v⟩ := B.tally.last h ne
  exact ⟨f, hf, top, by rw [v, Nat.zero_add, Nat.mod_eq_zero_of_dvd (B.total all)]⟩

/-- **A poll cannot wait** where every launch that touched the word is whole: its last writes say zero (`Exec.Blocked`). -/
theorem settled (ne : A.Nonempty) (all : ∀ i p a, seat i p a → Whole seat n i fun _ => True) {v : Val}
    (hv : G.Returns (fun w l => l ∈ ls ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ls v) : v = .num 0 := by
  rw [B.tally.settled h ne hv, Nat.zero_add, Nat.mod_eq_zero_of_dvd (B.total all)]

end Balance
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Balance.arrived
#print axioms Lachesis.MegaMhc.Balance.last
#print axioms Lachesis.MegaMhc.Balance.settled
