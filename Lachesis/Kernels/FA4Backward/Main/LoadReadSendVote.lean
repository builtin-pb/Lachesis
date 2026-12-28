import Kernels.FA4Backward.Main.LoadReadWitness
import Kernels.FA4Backward.Main.LoadReadBridge
import Kernels.FA4Backward.Main.ComputeValuePosters

/-! # The restricted releases on the odd issuer

A local wait, an election, a release and an arrival occupy four
consecutive positions on the Q, G and last Qᵗ paths. -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup Exec Main.Issuer

set_option maxHeartbeats 640000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {c i j k : Nat} {z : Feed}

theorem release_index (odd : block t%2 ≠ 0) (chosen : lane t = leader D t)
    (tensor : z.localWord = false) (turn : i < work D t)
    (release : z.releases (work D t) i) :
    ((z.book false D t).turn (z.sectionNo (work D t) i))[z.slot false D t i+2]? =
      some (fixed residentRelease) := by
  obtain ⟨ne,endAt⟩ := of_decide_eq_true release
  simp only [book,slot,tensor,odd,Bool.false_eq_true,or_false,↓reduceIte,oddBook]
  by_cases qt : z = .qt
  · subst z
    have last := endAt.resolve_left (not_not.mpr rfl)
    rw [sectionNo,ite_eq_left rfl,min_eq_left (show i+1 ≤ work D t from turn),Book.sandwich]
    simp [last,oddSlot,Odd.endTile,Odd.report,picked,gate,chosen]
  rw [sectionNo,ite_eq_right qt]
  cases i with
  | zero =>
    cases z <;> try contradiction
    all_goals simp [oddSlot,pickWidth,Book.sandwich,Odd.start,Odd.report,picked,gate,chosen]
  | succ i =>
    rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    cases z <;> try contradiction
    all_goals simp [oddSlot,pickWidth,Odd.step,Odd.report,picked,gate,chosen]

theorem Ticket.vote_sites (ticket : z.Ticket true D t c i 1)
    (peer : z.extra c 1) (release : z.releases (work D t) i) :
    (Main.actions D t)[z.postAt true D t c i 1]? =
      some (.signal (sharedBytes c z.ready 8) .cluster .relaxed 0) ∧
    (Main.actions D t)[z.pollAt false D t i+2]? = some (fixed residentRelease) ∧
    z.pollAt false D t i+2 < z.postAt true D t c i 1 := by
  obtain ⟨bl,odd,kind,_⟩ := ticket.odd peer
  have role : z.roleOf false t := by
    have h := ticket.role
    simpa only [side,peer,Bool.not_true,↓reduceIte] using h
  have kt : z = .kt → i = 0 := fun e => (ticket.kt e).2
  have ok : z.Valid false (work D t) i := ⟨ticket.turn,fun e => ⟨rfl,kt e⟩⟩
  have actual := book_exact D role
  have vote := actual.get ok.bound (vote_index odd ticket.chosen kind ticket.turn kt)
  have f := actual.get ok.bound (release_index odd ticket.chosen kind ticket.turn release)
  have lowered : block t - block t%2 = c := by omega
  rw [postAt,ite_eq_left (show (true && z.extra c 1) = true by simp [peer])]
  refine ⟨?_,?_,?_⟩
  · rw [Odd.vote,lowered,voteSlot,← Nat.add_assoc] at vote
    exact vote
  · rw [← Nat.add_assoc] at f
    exact f
  rw [voteAt,ite_eq_left release]
  omega

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.vote_sites
