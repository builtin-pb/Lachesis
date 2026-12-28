import Kernels.FA4SplitContext.Tile
import Kernels.FA4SplitContext.TileScan

/-! # Forward selection and visits

The scan from zero is used in every role. The scan from the selected
request is used by warp 15. Both produce the same total, including when
the host rounded up the physical grid. -/

namespace Lachesis.FA4SplitContext
open Front

variable {c : Call} {p f a : Launched}
variable {b i h s x start : Nat}

namespace Call

theorem tickets_exact (c : Call) (b : Nat) : c.tickets b / 16 * 16 = c.tickets b := by
  induction b with
  | zero => simp [tickets]
  | succ b ih =>
    rw [tickets_succ, Nat.mul_assoc]
    omega

/-- F286 and F681. The lane holding the final prefix contributes zero. -/
def contribution (c : Call) (start i : Nat) :=
  if i ≠ 31 ∧ start + i < c.batch then c.count (start+i) * c.pairs (start+i) else 0

theorem in_ticket (hb : b < c.batch) (lo : c.tickets b ≤ x)
    (hi : x < c.tickets (b+1)) (i : Nat) :
    c.tickets (min (i+1) c.batch) ≤ x ↔ i < b := by
  constructor
  · intro old
    by_contra! later
    have lower := c.tickets_mono (show b+1 ≤ min (i+1) c.batch by omega)
    exact hi.not_ge (lower.trans old)
  · intro early
    exact (c.tickets_mono (show min (i+1) c.batch ≤ b by omega)).trans lo

end Call

namespace Host
variable (H : Host c p f a)
include H

/-- A lane's actual end, including the offset of a suffix scan. -/
theorem scan_end (hs : start ≤ c.batch) (hi : i < 32) :
    let v := c.contribution start
    let r := up 16 (up 8 (up 4 (up 2 (up 1 v)))) i
    r * 16 + c.tickets start = c.tickets (min (start + (i+1)) c.batch) ∧ r ≤ 9 := by
  let last := fun n => min (start+n) c.batch
  let P := fun n => c.tickets (last n) / 16 - c.tickets start / 16
  have z : P 0 = 0 := by simp only [P,last,Nat.add_zero,min_eq_left hs,Nat.sub_self]
  have eq (n : Nat) : P n * 16 + c.tickets start = c.tickets (last n) := by
    have le := c.tickets_mono (show start ≤ last n by dsimp [last]; omega)
    have := c.tickets_exact (last n)
    have := c.tickets_exact start
    dsimp only [P]
    omega
  have inc (j : Nat) (_ : j < 32) : P (j+1) = P j + c.contribution start j := by
    have x := eq j
    have y := eq (j+1)
    unfold Call.contribution
    by_cases live : start+j < c.batch
    · have hB := H.batch_le
      rw [if_pos ⟨by omega,live⟩]
      rw [show last j = start+j by dsimp [last]; omega] at x
      rw [show last (j+1) = start+j+1 by dsimp [last]; omega, Call.tickets_succ,
        Nat.mul_assoc] at y
      unfold Call.pairs
      omega
    · rw [if_neg (fun h => live h.2), Nat.add_zero]
      exact congrArg (fun b => c.tickets b / 16 - c.tickets start / 16)
        (show last (j+1) = last j by dsimp [last]; omega)
  try dsimp only
  rw [scanFive z inc hi]
  have le := H.tickets_le (show last (i+1) ≤ c.batch from min_le_right _ _)
  exact ⟨eq _, by have := eq (i+1); omega⟩

theorem scan_total (hs : start ≤ c.batch) :
    let v := c.contribution start
    up 16 (up 8 (up 4 (up 2 (up 1 v)))) 31 * 16 + c.tickets start = c.tickets c.batch := by
  have h := (H.scan_end hs (i := 31) (by decide)).1
  rw [min_eq_right (by have := H.batch_le; omega)] at h
  exact h

/-- F387–395. All trailing zero lanes test an end strictly above x. -/
theorem request_ballot {ins : Offers} (hb : b < c.batch)
    (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (voted : ∀ i : Fin 32, (ins i).any (·.arg != 0) = true ↔
      up 16 (up 8 (up 4 (up 2 (up 1 (c.contribution 0))))) i.val * 16 ≤ x) :
    voteOf .ballot ins = 2^b - 1 ∧ (AluOp.popc 32).apply [voteOf .ballot ins] = b := by
  apply vote_popc (hb.le.trans H.batch_le)
  intro j
  have e := (H.scan_end (Nat.zero_le _) j.isLt).1
  rw [show c.tickets 0 = 0 from rfl, Nat.add_zero, Nat.zero_add] at e
  rw [voted j, e]
  exact Call.in_ticket hb lo hi _

/-- The physical block index fixes the request, pair, head and split.
Within a pair the row is determined separately by stage and lane. -/
theorem same_owner {b' i' h' s' : Nat}
    (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b)
    (hb' : b' < c.batch) (hi' : i' < c.nq b') (hh' : h' < 16) (hs' : s' < c.count b')
    (same : c.owner b i h s = c.owner b' i' h' s') :
    b = b' ∧ i/256 = i'/256 ∧ h = h' ∧ s = s' := by
  have l := H.decode_owner hb hi hh hs
  have r := H.decode_owner hb' hi' hh' hs'
  try dsimp only at l r
  rw [← same] at r
  have live := l.2.1.trans_le (c.tickets_mono hb)
  have eq := (Call.request_of_ticket live).unique ⟨hb,l.1,l.2.1⟩ ⟨hb',r.1,r.2.1⟩
  subst b'
  exact ⟨rfl, l.2.2.1.symm.trans r.2.2.1, l.2.2.2.1.symm.trans r.2.2.2.1,
    l.2.2.2.2.symm.trans r.2.2.2.2⟩

/-- Existence and uniqueness of the CTA for a requested partial row,
using precisely the divisions at F402 and F410. -/
theorem one_cta (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b) :
    ∃! x, x < c.grid ∧ c.tickets b ≤ x ∧ x < c.tickets (b+1) ∧
      (x - c.tickets b) % c.pairs b = i / 256 ∧
      (x - c.tickets b) / c.pairs b / c.count b = h ∧
      (x - c.tickets b) / c.pairs b % c.count b = s := by
  refine ⟨c.owner b i h s, ⟨H.owner_lt_grid hb hi hh hs,H.decode_owner hb hi hh hs⟩, ?_⟩
  rintro y ⟨-,lo,up,m,h',s'⟩
  have e := (H.ticket_owner hb lo up).2.2.2
  rw [m,h',s'] at e
  unfold Call.owner at e ⊢
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 256)] at e
  exact e.symm

/-- The interval bounds produced by F1174–1199 fit 32 bits even before
clamping. The other roles repeat the same computation. -/
theorem block_bounds (hb : b < c.batch) (hs : s < c.count b) :
    let d := c.count b
    let w := c.width b d
    let lo := s*w
    let hi := min (lo+w) (c.n b)
    0 < c.n b ∧ c.n b ≤ 1024 ∧ d + c.n b ≤ 1033 ∧
    0 < w ∧ w ≤ 1024 ∧ lo < hi ∧ hi ≤ 1024 ∧ lo+w ≤ 1032 := by
  obtain ⟨kn,kx⟩ := H.nk_bounds hb
  have n : 0 < c.n b ∧ c.n b ≤ 1024 := by unfold Call.n; omega
  have d := (H.count_bounds b).1
  have d' := (H.count_bounds b).2.trans H.splits_bounds.2
  have cover := (H.cut hb).1
  have pos : 0 < c.width b (c.count b) := by
    by_contra! bad
    rw [show c.width b (c.count b) = 0 by omega, Nat.mul_zero] at cover
    omega
  have upper : c.width b (c.count b) ≤ c.n b := by
    have := Nat.le_mul_of_pos_right (c.n b) d
    unfold Call.width
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul d).mpr
    rw [Nat.succ_mul]
    omega
  have pre := Nat.mul_le_mul_right (c.width b (c.count b)) (show s+1 ≤ c.count b from hs)
  rw [Nat.succ_mul, Nat.mul_comm (c.count b)] at pre
  have high : c.width b (c.count b)*c.count b ≤ c.n b + c.count b - 1 := Nat.div_mul_le_self _ _
  have inside := (H.cut hb).2 s hs
  try dsimp only
  omega

end Host

/-- The reverse traversal visits each key's block exactly once, even
when its final block is only partly filled. -/
theorem Call.visits {j d : Nat} :
    j ∈ c.piece b d s ↔
      let w := c.width b d
      let lo := s*w
      let hi := min (lo+w) (c.n b)
      j < c.nk b ∧ ∃! t, t < hi-lo ∧ hi-1-t = j/64 := by
  simp only [Call.piece, Finset.mem_Ico, Nat.mul_left_comm s 64, Nat.mul_left_comm (s+1) 64,
    Nat.succ_mul s, Call.n]
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨by omega, ⟨min (s*c.width b d + c.width b d) ((c.nk b+63)/64) - 1 - j/64,
      ⟨by omega,by omega⟩,?_⟩⟩
    rintro t ⟨lt,eq⟩
    omega
  · rintro ⟨hj,⟨t,⟨lt,eq⟩,-⟩⟩
    omega

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Host.request_ballot
#print axioms Lachesis.FA4SplitContext.Host.one_cta
#print axioms Lachesis.FA4SplitContext.Call.visits
