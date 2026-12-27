import Kernels.SparseAttention.OutputProjectionRow
import Kernels.SparseAttention.OutputFootprint
import Kernels.SparseAttention.SoftTraceFinal

/-! # A byte determines the writing row, and within the CTA the lane -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {p q : Port} {r s j : Nat} {l : Loc}

theorem member (hp : p ∈ ports t) : t.2.val < 64 ∧
    ∀ j, p = .send j → wp t < 2 ∧ elected t ∧ j < 4 := by
  rcases List.mem_append.mp hp with left | right
  · split at left
    · refine ⟨by assumption,?_⟩
      simp at left
      rcases left with rfl|rfl <;> simp
    · cases left
  · unfold bulkPorts at right
    split at right
    · rename_i h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp right
      have ht := h.1
      unfold wp at ht
      refine ⟨by omega,?_⟩
      intro i hi
      cases hi
      exact ⟨h.1,h.2,List.mem_range.mp hj⟩
    · cases right

def Port.buffer : Port → Arr | .maximum => .mx | .lse => .lse | .send _ => .out

theorem Port.output (p : Port) : p.buffer ∈ [Arr.out,.mx,.lse] := by
  cases p <;> simp [buffer]

theorem Port.atByte (H : Setup k d) (hr : r < rows k) (hp : p ∈ ports t)
    (h : l ∈ p.bytes t r) :
    ∃ i < p.buffer.size k, k.allocLoc 1 (p.buffer.addr k+i) = some l := by
  have ht := (member hp).1
  cases p with
  | maximum => exact Soft.stat_inside (which := .mx) H (.inl rfl) hr ht h
  | lse => exact Soft.stat_inside (which := .lse) H (.inr rfl) hr ht h
  | send j =>
    obtain ⟨hw,_,hj⟩ := (member hp).2 j rfl
    exact inside H hr hw hj h

private theorem stat_equal (H : Setup k d) {b : Arr} (size : b.size k = rows k * 256)
    (hr : r < rows k) (hs : s < rows k) (ht : t.2.val < 64) (hu : u.2.val < 64)
    (left : l ∈ (wordsAt k (b.addr k+4*(64*r+t.2.val)) 4 1).flatten)
    (right : l ∈ (wordsAt k (b.addr k+4*(64*s+u.2.val)) 4 1).flatten) :
    r = s ∧ (t.1 = u.1 → t = u) := by
  change l ∈ (List.range 4).map (fun y => hostAt k (b.addr k+4*(64*r+t.2.val)+y)) at left
  change l ∈ (List.range 4).map (fun y => hostAt k (b.addr k+4*(64*s+u.2.val)+y)) at right
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp left
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp right
  have := List.mem_range.mp hx
  have := List.mem_range.mp hy
  have a := Box.buffer H (H.host.buffers b) (a := b.addr k+4*(64*r+t.2.val)+x) (by omega)
  have b := Box.buffer H (H.host.buffers b) (a := b.addr k+4*(64*s+u.2.val)+y) (by omega)
  rw [eq] at b
  have := Front.allocLoc_inj a b
  exact ⟨by omega,fun c => Prod.ext c (Fin.ext (by omega))⟩

theorem Port.resolve (H : Setup k d) (hr : r < rows k) (hs : s < rows k)
    (hp : p ∈ ports t) (hq : q ∈ ports u) (left : l ∈ p.bytes t r) (right : l ∈ q.bytes u s) :
    r = s ∧ p = q ∧ (t.1 = u.1 → t = u) := by
  have eq : p.buffer = q.buffer := by
    by_contra ne
    obtain ⟨_,hi,a⟩ := Port.atByte H hr hp left
    obtain ⟨_,hj,b⟩ := Port.atByte H hs hq right
    have apart := H.host.apart _ p.output _ ne
    have := Front.allocLoc_inj a b
    unfold Apart at apart
    omega
  have ht := (member hp).1
  have hu := (member hq).1
  cases p <;> cases q <;> cases eq
  · have e := stat_equal H (b := .mx) rfl hr hs ht hu left right
    exact ⟨e.1,rfl,e.2⟩
  · have e := stat_equal H (b := .lse) rfl hr hs ht hu left right
    exact ⟨e.1,rfl,e.2⟩
  · obtain ⟨wt,et,hj⟩ := (member hp).2 _ rfl
    obtain ⟨wu,eu,hi⟩ := (member hq).2 _ rfl
    obtain ⟨a,b,c⟩ := same_writer H t hr wt hj hs wu hi left right
    refine ⟨a,congrArg Port.send c,fun ct => Prod.ext ct (Fin.ext ?_)⟩
    unfold elected at et eu
    rw [ct,b] at et
    unfold wp ln at *
    omega

end Lachesis.SparseAttention.Output
