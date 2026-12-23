import Proofs.Snapshot.Shared.Project.Segments
import Proofs.Snapshot.Shared.Project.Finish

/-! # A trace window as one piece of a longer sequence -/
namespace Lachesis.Project
open Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {i j k a b c n m off : Nat} {inv : Nat → Values} {p : Nat → Nat}
  {spec : Nat → Segment → Prop} {hit : Nat → Prop}

def rows (p : Nat → Nat) (off m : Nat) : Segment := ⟨p (m-off),p (m-off+1)-1⟩

theorem Trace.Window.number (w : x.Window i j a b n inv p) (off : Nat)
    (mk : ∀ m < n, x.reach (p m) a (inv m) → x.Passage (p m) (p (m+1)-1) a b →
      spec (off + m) ⟨p m,p (m+1)-1⟩) :
    Segments rs.length i j off (off+n) (fun k => a ≤ (x.st k).pc ∧ (x.st k).pc ≤ b)
      spec (rows p off) := by
  have lt (r : Nat) : p (r+1) - 1 < p (r+1) :=
    Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) (w.grows (Nat.lt_succ_self r))) Nat.zero_lt_one
  refine ⟨?_,?_,?_⟩
  · intro m l h
    obtain ⟨lo,hi,ent,part⟩ := w.visit (m-off) (by omega)
    have post := mk (m-off) (by omega) ent part
    rw [Nat.add_sub_of_le l] at post
    have := part.le
    exact ⟨lo,this,fun _ => (lt _).trans_le hi,post⟩
  · intro m q lo h _ _
    have le := w.grows.monotone (show m-off+1 ≤ q-off by omega)
    exact (lt _).trans_le le
  intro k lo hi live between
  obtain ⟨m,lt,start,last⟩ := w.locate lo hi live between.1 between.2
  exact ⟨off+m,by omega,by omega,by simp only [Segment.contains,rows,Nat.add_sub_cancel_left]; omega⟩

theorem Segments.through [DecidableEq L] {keep : List Nat} {f : Nat → Segment}
    (s : Segments rs.length i j m n hit spec f)
    (path : x.Passage i j a b) (le : i ≤ k)
    (back : k ≤ rs.length → (x.st k).pc = c)
    (prior : ∀ r, i ≤ r → r < k → r ≤ rs.length → (x.st r).pc < c)
    (tail : intact b c keep e.code)
    (low : ∀ r, hit r → (x.st r).pc < b) :
    Segments rs.length i (k+1) m n hit spec f := by
  obtain ⟨above,cross⟩ := path.cut le back prior tail
  refine ⟨?_,s.order,?_⟩
  · intro q l h
    obtain ⟨y,z,post,atQ⟩ := s.row q l h
    exact ⟨y,z,fun live => by have := above (by omega); have := post (by omega); omega,atQ⟩
  intro r l h ok mem
  refine s.find r l ?_ ok mem
  by_contra! hi
  have endAt := low r mem
  have lt : r < k := by
    by_contra! le
    have := (cross (by omega)).ordered
    have := back (by omega)
    rw [show r = k by omega] at endAt
    omega
  exact endAt.not_ge ((cross (by omega)).inside hi lt ok).1

end Lachesis.Project
