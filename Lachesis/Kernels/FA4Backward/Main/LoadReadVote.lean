import Kernels.FA4Backward.Main.LoadReadTiming

/-! # Rank-one votes

The extra seat posts to the even word after a local acquire. A
restricted release lies between them for Q, G and the final Qᵗ.
The intervening ordinal is retained for the data path. -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup Exec Main.Issuer

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {t : S.Thread} {c i j k : Nat} {z : Feed}

def voteSlot (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) :=
  z.slot false D t i + (if z.releases (work D t) i then 3 else 2)

theorem vote_index (odd : block t%2 ≠ 0) (chosen : lane t = leader D t)
    (tensor : z.localWord = false) (turn : i < work D t) (kt : z = .kt → i = 0) :
    ((z.book false D t).turn (z.sectionNo (work D t) i))[z.voteSlot D t i]? =
      some (Odd.vote t z.ready) := by
  simp only [book,voteSlot,slot,tensor,odd,Bool.false_eq_true,or_false,↓reduceIte,
    oddBook,oddSlot,pickWidth,chosen]
  by_cases qt : z = .qt
  · subst z
    rw [sectionNo,ite_eq_left rfl,min_eq_left (show i+1 ≤ work D t from turn),Book.sandwich]
    by_cases last : i < work D t-1
    · simp [last,releases,last.ne,Odd.step,Odd.report,picked,gate,chosen,oddSlot,pickWidth,ready]
    have same : work D t-1 = i := by omega
    simp [last,same,releases,oddSlot,pickWidth,Odd.endTile,Odd.report,picked,gate,chosen,ready]
  rw [sectionNo,ite_eq_right qt]
  cases i with
  | zero =>
    cases z <;> try contradiction
    all_goals simp [oddSlot,pickWidth,Book.sandwich,Odd.start,Odd.report,picked,gate,chosen,releases,ready]
  | succ i =>
    have ne : z ≠ .kt := fun e => Nat.succ_ne_zero i (kt e)
    rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    cases z <;> try contradiction
    all_goals simp [oddSlot,pickWidth,Odd.step,Odd.report,picked,gate,chosen,releases,ready]

theorem vote_ord (odd : block t%2 ≠ 0) (chosen : lane t = leader D t)
    (tensor : z.localWord = false) (lt : i < j) (turn : j < work D t) (kt : z = .kt → i = 0) :
    z.voteAt D t i < z.voteAt D t j := by
  have bound := (List.getElem?_eq_some_iff.mp (vote_index odd chosen tensor (lt.trans turn) kt)).1
  have eq (m : Nat) : z.voteAt D t m = z.pageStart false D t m + z.voteSlot D t m := by
    rw [voteAt,pollAt,voteSlot,Nat.add_assoc]
  rw [eq,eq]
  exact lt_of_lt_of_le (Book.apart _ (z.advancing lt turn) bound) (Nat.le_add_right _ _)

theorem Ticket.odd (h : z.Ticket true D t c i k) (v : z.extra c k) :
    block t = c+1 ∧ block t%2 ≠ 0 ∧ z.localWord = false ∧ k = 1 := by
  have src := h.blockEq
  simp only [fromBlock,v,↓reduceIte] at src
  obtain ⟨localEq,even,eq⟩ : z.localWord = false ∧ c%2 = 0 ∧ k = 1 := of_decide_eq_true v
  exact ⟨src,by omega,localEq,eq⟩

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.vote_ord
