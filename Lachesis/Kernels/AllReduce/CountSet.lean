import Kernels.AllReduce.CountRound
import Kernels.AllReduce.Ring.Initial
import Kernels.MegaMoeEightGpus.Ranks.Word
import Proofs.Kit.Cut

/-! # The increments in a counter round

There is at most one per block, so reaching the grid size in this unsigned 32-bit counter is possible only by including them all. -/

namespace Lachesis.AllReduce.History.Counter
open Front Exec Classical Finset

variable {S : Launches} {C : Calls} {H : History S C} {r j b : Nat}
variable (B : H.Counter r) {x y p a z : H.E}

noncomputable def tally : Tally H.X Unit where
  fp _ := globalBytes (8+r) 32 4
  add _ j := H.graph.finite_noninitial.toFinset.filter fun a => ∃ b, B.inc j b a
  wipe _ := B.reset
  wait _ := B.poll
  look _ _ _ := False
  weight _ := 1
  base _ _ := 0
  time := CountTime.time H.X B.prior
  prior := B.prior

def full (_ : Unit) (j : Nat) (s : Finset H.E) : Prop :=
  ∀ b < C.rows.getD j 0, ∃ a ∈ s, B.inc j b a

theorem mem_add : a ∈ B.tally.add () j ↔ ∃ b, B.inc j b a :=
  ⟨fun h => (mem_filter.mp h).2,fun ⟨b,h⟩ => mem_filter.mpr
    ⟨H.graph.finite_noninitial.mem_toFinset.mpr (Reads.not_init (B.add_mem h).1),b,h⟩⟩

theorem wrap : B.tally.wrap () = 2^32 := by
  change 2 ^ ((globalBytes (8+r) 32 4).map fun l => (H.X.space l).bits).sum = _
  rw [width_sum (globalBytes.eight H.graph), globalBytes.length]

theorem sum (s : Finset H.E) : B.tally.sum () j s = s.card % 2^32 := by
  rw [Tally.sum,B.wrap]
  simp [tally]

private def number (H : History S C) (a : H.E) : Nat := ((H.X.thOf a).map (fun t => t.2.1.val)).getD 0

private theorem inc_number (ha : B.inc j b a) : number H a = b := by
  rw [number,(B.block ha).1]
  rfl

private theorem image (j : Nat) : (B.tally.add () j).image (number H) ⊆ range (C.rows.getD j 0) ∧
    ((B.tally.add () j).image (number H)).card = (B.tally.add () j).card := by
  constructor
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨_,h⟩ := B.mem_add.mp ha
    rw [B.inc_number h]
    exact mem_range.mpr (B.block h).2
  · apply card_image_of_injOn
    intro a ha a' ha' eq
    obtain ⟨b,h⟩ := B.mem_add.mp ha
    obtain ⟨b',h'⟩ := B.mem_add.mp ha'
    obtain rfl : b = b' := (B.inc_number h).symm.trans (eq.trans (B.inc_number h'))
    exact B.once h h'

theorem card_le (j : Nat) : (B.tally.add () j).card ≤ C.rows.getD j 0 := by
  obtain ⟨maps,inj⟩ := B.image j
  simpa only [inj,card_range] using card_le_card maps

theorem full_iff : B.full () j (B.tally.add () j) ↔ C.rows.getD j 0 ≤ (B.tally.add () j).card := by
  obtain ⟨maps,inj⟩ := B.image j
  constructor
  · intro h
    have sub : range (C.rows.getD j 0) ⊆ (B.tally.add () j).image (number H) := by
      intro b hb
      obtain ⟨a,ha,inc⟩ := h _ (mem_range.mp hb)
      exact mem_image.mpr ⟨a,ha,B.inc_number inc⟩
    simpa only [card_range,inj] using card_le_card sub
  · intro h b hb
    have eq : (B.tally.add () j).image (number H) = range (C.rows.getD j 0) :=
      eq_of_subset_of_card_le maps (by rwa [card_range,inj])
    obtain ⟨a,ha,hb'⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr hb : b ∈ (B.tally.add () j).image (number H))
    obtain ⟨k,hk⟩ := B.mem_add.mp ha
    obtain rfl : b = k := hb'.symm.trans (B.inc_number hk)
    exact ⟨a,ha,hk⟩

theorem full_sum (h : B.full () j (B.tally.add () j)) (small : C.rows.getD j 0 < 2^32) :
    B.tally.sum () j (B.tally.add () j) = C.rows.getD j 0 := by
  rw [B.sum, Nat.le_antisymm (B.card_le j) (B.full_iff.mp h), Nat.mod_eq_of_lt small]

theorem tight (hp : B.poll j p) {s : Finset H.E} (sub : s ⊆ B.tally.add () j)
    (hv : H.X.rv p = .num (B.tally.sum () j s)) :
    B.full () j (B.tally.add () j) ∧ s = B.tally.add () j := by
  rw [B.sum] at hv
  have le := B.target hp (Nat.mod_lt _ (Nat.two_pow_pos _)) hv
  have ge := le.trans (Nat.mod_le _ _)
  exact ⟨B.full_iff.mpr (ge.trans (card_le_card sub)),eq_of_subset_of_card_le sub ((B.card_le j).trans ge)⟩

end Lachesis.AllReduce.History.Counter
