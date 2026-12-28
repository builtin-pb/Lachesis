import Kernels.FA4SplitContext.CombineCompare
import Kernels.FA4SplitContext.CombineWitness
import Kernels.FA4SplitContext.CombineButterfly

/-! # All lanes compute the same real maximum -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Flow Finset
open FA4Causal (value negInf ex_negInf value_zero G)
open Lachesis.Float (f32 MaxInput)
local notation "v[" x "]" => value f32 x
variable {x y z i j k d : Nat} {log : Nat → Nat} {peaks : Nat → Nat → Nat}
  {S T : Finset Nat} {ks : List Nat} {R : Replies}

structure Highest (log : Nat → Nat) (S : Finset Nat) (x : Nat) : Prop where
  valid : MaxInput x
  member : ∃ j ∈ S, log j = x
  le : ∀ j ∈ S, (f32.ex false (log j)).Below (f32.ex false x)

theorem Highest.join (a : Highest log S x) (b : Highest log T y)
    (chosen : z = x ∨ z = y)
    (hx : (f32.ex false x).Below (f32.ex false z))
    (hy : (f32.ex false y).Below (f32.ex false z)) : Highest log (S ∪ T) z := by
  refine ⟨?_,?_,?_⟩
  · rcases chosen with rfl|rfl
    · exact a.valid
    exact b.valid
  · rcases chosen with rfl|rfl
    · obtain ⟨j,hj,eq⟩ := a.member
      exact ⟨j,mem_union.mpr (.inl hj),eq⟩
    obtain ⟨j,hj,eq⟩ := b.member
    exact ⟨j,mem_union.mpr (.inr hj),eq⟩
  intro j hj
  rcases mem_union.mp hj with s|t
  · exact (a.le j s).trans hx
  exact (b.le j t).trans hy

theorem Highest.pick (a : Highest log S x) (b : Highest log T y)
    (pick : G (.pick true false 2) [x,y] z) : Highest log (S ∪ T) z := by
  obtain ⟨chosen,le⟩ := FA4Causal.V.pick_greatest pick (by simp)
    (by simpa using And.intro a.valid b.valid)
  exact a.join b (by simpa using chosen) (le x (by simp)) (le y (by simp))

def Leaders (log : Nat → Nat) (peaks : Nat → Nat → Nat) (ks : List Nat) (k : Nat) :=
  ∀ i < 32, ∀ x, peak log peaks i ks x → Highest log (bucket k i) x

theorem Leaders.start (peaks) (ok : ∀ i < 32, MaxInput (log i)) :
    Leaders log peaks [] 16 := by
  have first (i) (hi : i < 32) : Highest log (bucket 32 i) (log i) := by
    rw [bucket32 hi]
    exact ⟨ok i hi,⟨i,mem_singleton_self _,rfl⟩,by
      intro j h
      rw [mem_singleton.mp h]; exact .refl _⟩
  intro i hi x hx
  change x = pairPeak (log i) (log (other 16 i)) at hx
  subst x
  have hy := partner_bound i 16
  obtain ⟨chosen,a,b⟩ := pair_choice (ok i hi) (ok _ hy)
  rw [(branches hi (k:=16) (by simp)).1]
  exact (first _ hi).join (first _ hy) chosen a b

theorem Leaders.next (prev : Leaders log peaks ks (2*k)) (hk : k ∈ [16,8,4,2,1])
    (sent : ∀ i < 32, peak log peaks i ks (peaks k i)) :
    Leaders log peaks (ks ++ [k]) k := by
  intro i hi x hx
  rw [peak,List.foldl_append] at hx
  obtain ⟨y,hy,step⟩ := hx
  have right := partner_bound i k
  rw [(branches hi hk).1]
  exact (prev _ hi _ hy).pick (prev _ right _ (sent _ right)) step

structure Logs (R : Replies) (d : Nat) (κ : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 9
  live : ∀ i < d, (f32.ex false (R.padded d i)).fin ∧ |v[R.padded d i]| ≤ κ + 13

variable {κ : ℝ}

theorem Logs.visited (h : Logs R d κ) : R.trips d = d := by
  have lim := h.small
  have pos := h.pos
  have lo := (R.trips_le h.small).2 (d-1) (by omega) (by
    rw [votes,a_sel,vote_self (h.live _ (by omega)).1]
    rfl)
  exact le_antisymm (R.trips_le h.small).1 (by omega)

theorem Logs.valid (h : Logs R d κ) (i) (hi : i < 32) : MaxInput (R.padded d i) := by
  refine ⟨R.fit d i hi,?_⟩
  rcases lt_or_ge i d with lt|ge
  · exact .inl (h.live _ lt).1
  exact .inr (R.pad d i hi ge)

theorem Logs.maximum (h : Logs R d κ) (all : ∀ i < 32, Contributions R d i) :
    Leaders (R.padded d) R.max [8,4,2,1] 1 := by
  have s := Leaders.start R.max h.valid
  have a := s.next (k:=8) (by simp) (fun i hi => (all i hi).p8)
  have b := a.next (k:=4) (by simp) (fun i hi => (all i hi).p4)
  have c := b.next (k:=2) (by simp) (fun i hi => (all i hi).p2)
  exact c.next (k:=1) (by simp) (fun i hi => (all i hi).p1)

end Lachesis.FA4SplitContext.Combine
