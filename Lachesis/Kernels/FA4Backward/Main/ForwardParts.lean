import Kernels.FA4Backward.Main.ForwardArm
import Kernels.FA4Backward.Main.ForwardOdd
import Kernels.FA4Backward.Main.LoadReadTileGet

/-! # Split and rank of each nonzero seat in the loader phases -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Load.Feed
variable {z : Load.Feed}

theorem by_part (tile : z.localWord = false) (kt : z = .kt → i = 0)
    (r : Nat) (hi : k < (parts z.ready i).length) :
    ∃ (f : Tile.Plane) (j : Nat), j < 2 ∧ channel f = z ∧ tileNo f i = i ∧
      copySeat f i (splitNo f j) r = 2-r+k := by
  cases z
  case log => cases tile
  case dot => cases tile
  case kt =>
    obtain rfl := kt rfl
    change k < 1 at hi
    obtain rfl : k = 0 := by omega
    exact ⟨.kt,0,by decide,rfl,rfl,rfl⟩
  case qt =>
    change k < 1 at hi
    obtain rfl : k = 0 := by omega
    exact ⟨.qt,0,by decide,rfl,rfl,rfl⟩
  case q =>
    cases i
    case zero =>
      change k < 4 at hi
      by_cases few : k < 2
      · exact ⟨.k,k,few,rfl,rfl,rfl⟩
      exact ⟨.q,k-2,by omega,rfl,rfl,congrArg (2-r+·) (show 2+(k-2) = k by omega)⟩
    exact ⟨.q,k,hi,rfl,rfl,congrArg (2-r+·) (Nat.zero_add _)⟩
  case g =>
    cases i
    case zero =>
      change k < 5 at hi
      by_cases few : k < 2
      · exact ⟨.v,k,few,rfl,rfl,rfl⟩
      by_cases center : k = 2
      · subst k
        exact ⟨.g,0,by decide,rfl,rfl,rfl⟩
      exact ⟨.gt,k-3,by omega,rfl,rfl,congrArg (2-r+·) (show 2+1+(k-3) = k by omega)⟩
    change k < 3 at hi
    by_cases first : k = 0
    · subst k
      exact ⟨.g,0,by decide,rfl,rfl,rfl⟩
    exact ⟨.gt,k-1,by omega,rfl,rfl,congrArg (2-r+·) (show 0+1+(k-1) = k by omega)⟩

theorem Clock.piece (f : Tile.Plane) (ctx : Clock σ D pos
    (due (channel f).ready (tileNo f i))) (h : Active D t)
    (hw : warp t = 13) (el : lane t = leader D t) (hi : i < work D t) (hj : j < 2) :
    ∃ a, (plan D σ.H pos).arr (.mb (block t) f.barrier)
      (tileNo f i) (Load.Feed.seat t f i j) a := by
  have tick := plane_ticket h hw el hi hj f
  let g := f.load D t (firstTile D t+i) j
  obtain ⟨v,o,a,hr,own,sig⟩ := copied ctx.before h
    (ls:=Tile.sources D g) (ld:=Tile.copied D.c t g (f.start j))
    (f:=sharedBytes (block t) f.barrier 8)
    (lf:=Tile.filled D.c t g (f.start j)) (k:=128*f.rows)
    (x:=fun v => v.unit 0 1) (y:=fun v => v.unit 0 2)
    (ctx.sent tick hw) (tile_get el hw hi hj f) (fun {_ _} sh => sh.1)
  exact ⟨a,.inl (tile_arrival (u:=v) h hw el hi hj f rfl hr own sig)⟩

theorem Clock.oddVote (ctx : Clock σ D pos (8*z.sectionNo (work D t) i+1))
    (h : Active D t) (hw : warp t = 12) (el : lane t = leader D t)
    (odd : block t%2 ≠ 0) (tile : z.localWord = false)
    (hi : i < work D t) (kt : z = .kt → i = 0) :
    ∃ a, (plan D σ.H pos).arr (.mb (block t-block t%2) z.ready) i 1 a := by
  have limit : z.sectionNo (work D t) i ≤ work D t := by unfold sectionNo; split <;> omega
  have site := vote_index odd el tile hi kt
  simp only [Load.Feed.book,tile,odd,Bool.false_eq_true,↓reduceIte] at site
  have atI := (odd_exact D hw odd).get
    (i:=z.sectionNo (work D t) i) (x:=z.voteSlot D t i)
    (show z.sectionNo (work D t) i < work D t-1+2 by omega) site
  have lt := (oddBook D t).apart (Nat.lt_succ_self (z.sectionNo (work D t) i))
    (x:=z.voteSlot D t i) (List.getElem?_eq_some_iff.mp site).1
  obtain ⟨_,a,hr,ev⟩ := fired
    (crossed ctx.before ctx.emb h ((ctx.voted h hw odd limit).less lt)) atI
  have ticket := vote_ticket h hw odd el hi tile kt
  have peer : z.extra (block t-block t%2) 1 := by
    simp [extra,tile,show (block t-block t%2)%2 = 0 by omega]
  refine ⟨a,.inl (ticket.vote peer ?_ hr ev)⟩
  simp only [voteAt,voteSlot,pollAt,pageStart,Load.Feed.book,tile,odd,Bool.false_eq_true,
    ↓reduceIte,Nat.add_assoc]

theorem Clock.tensorFull (ctx : Clock σ D pos (due z.ready i (block t)))
    (h : Active D t) (tile : z.localWord = false)
    (hi : i < work D t) (kt : z = .kt → i = 0) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) z.ready) i := by
  have time : due z.ready i (block t) = 8*z.sectionNo (work D t) i +
      (if block t%2=0 then 1 else 0) := by
    cases z <;> simp [Load.Feed.ready,Load.Feed.localWord,due,sectionNo,min_eq_left (show i+1 ≤ work D t from hi)] at tile ⊢
  have base : due z.ready i = 8*z.sectionNo (work D t) i := by
    cases z <;> simp [Load.Feed.ready,due,sectionNo,min_eq_left (show i+1 ≤ work D t from hi)]
  have now := ctx.lower (s:=due z.ready i) (by rw [base,time]; omega)
  intro k bound
  by_cases first : k = 0
  · subst k
    exact now.armed h hi kt
  by_cases vote : block t%2 = 0 ∧ k = 1
  · obtain ⟨even,rfl⟩ := vote
    rw [time,ite_eq_left even] at ctx
    have same : Pulse.base (block t+1) = Pulse.base (block t) := by unfold Pulse.base; omega
    obtain ⟨u,hu,c,w,el,we⟩ := chosen_at h same (show 12 < 16 by decide)
    rw [← we] at ctx
    have paid := ctx.oddVote hu w el (by omega) tile (hi.trans_eq we.symm) kt
    rwa [show block u-block u%2 = block t by omega] at paid
  have lim : k < 2-block t%2+(parts z.ready i).length := by
    change k < (Word.mode (.mb (block t) (z.offset true)) i).slots at bound
    rw [z.slots true _ _ (fun _ => rfl)] at bound
    simpa only [Load.Feed.count,↓reduceIte,nFull_eq,tile,Bool.false_eq_true] using bound
  obtain ⟨f,j,hj,channelEq,turn,seat⟩ := by_part tile kt (block t%2)
    (k:=k-(2-block t%2)) (by omega)
  rw [show 2-block t%2+(k-(2-block t%2)) = k by omega] at seat
  obtain ⟨u,hu,c,w,el,we⟩ := chosen_at (c:=block t) h rfl (show 13 < 16 by decide)
  have ck : Clock σ D pos (due (channel f).ready (tileNo f i)) := by
    rw [turn,channelEq]; exact now
  have paid := Clock.piece f ck hu w el (hi.trans_eq we.symm) hj
  unfold Load.Feed.seat at paid
  rw [turn,c,seat,← ready_channel,channelEq] at paid
  exact paid

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.tensorFull
