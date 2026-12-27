import Kernels.DeepSeekRouter.Producer.Actual
import Kernels.DeepSeekRouter.Producer.Bound

/-! # Joining a prefix of the expert loop

For a private store, the last low reduction has returned. Some peers
may still be waiting at that reduction. Their *offers* suffice. We
use none of their replies at this final low site. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}

def Groups.proposals (d : Groups t) : List (Nat × Pair) :=
  let z := groupKey t d.sum
  let p := Key.reset (groupTag t)
  let y := replace d.a p z
  let x := replace d.b p y
  [(z,d.a),(y,d.b),(x,d.c),(replace d.c p x,d.d)]

def Pass.proposals (p : Pass) (q : Quad) (pad : Nat) (hp : pad < 2^64) : List (Nat × Pair) :=
  let x := q.next p.a.winner pad hp
  let y := x.next p.b.winner pad hp
  let z := y.next p.c.winner pad hp
  [(q.a,p.a),(x.a,p.b),(y.a,p.c),(z.a,p.d)]

def Decision.proposal (d : Decision g t) (i : Nat) : Nat × Pair :=
  (d.groups.proposals ++
    d.low.proposals d.members.sorted d.members.pad d.members.fits ++
    d.high.proposals d.rest d.members.pad d.members.fits).getD i (0,d.low.a)

def toLane (t : S.Thread) : Fin 32 := ⟨lane t,Nat.mod_lt _ (by decide)⟩

theorem Groups.valid (d : Groups t) {i : Nat} (hi : i < 4) :
    Key.Group (toLane t) ((d.proposals.getD i (0,d.a)).1) := by
  have h : 8 ≤ (toLane t).val → d.sum = 4286578688 := by
    intro hl
    have hs := d.load
    rw [ite_eq_right (not_lt.mpr (show 8 ≤ lane t from hl))] at hs
    exact hs
  let p := Key.reset (groupTag t)
  have step (r : Pair) (x : Nat) (hx : Key.Group (toLane t) x) :
      Key.Group (toLane t) (replace r p x) := (Key.Group.reset _).selp hx
  have h0 : Key.Group (toLane t) (groupKey t d.sum) := Key.Group.pack h
  have h1 := step d.a _ h0
  have h2 := step d.b _ h1
  have h3 := step d.c _ h2
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem Pass.valid (p : Pass) (q : Quad) (pad : Nat) (hp : pad < 2^64)
    (b : Key.Bounded q.entries) (h : Key.Good 287 pad) :
    Key.Bounded (p.after4 q pad hp).entries ∧
      ∀ i < 4, Key.Good 287 ((p.proposals q pad hp).getD i (0,p.a)).1 := by
  have step (r : Pair) (s : Quad) (hs : Key.Bounded s.entries) :
      Key.Bounded (s.next r.winner pad hp).entries := by
    rw [Quad.next_entries]
    exact hs.step h _
  have b1 := step p.a _ b
  have b2 := step p.b _ b1
  have b3 := step p.c _ b2
  refine ⟨step p.d _ b3,?_⟩
  intro i hi
  interval_cases i
  · exact b.head
  · exact b1.head
  · exact b2.head
  · exact b3.head

theorem Decision.group (d : Decision g t) {i : Nat} (hi : i < 4) :
    Key.Group (toLane t) (d.proposal i).1 := by
  have h := d.groups.valid hi
  interval_cases i <;> exact h

private theorem four_each {α : Type} (a b c d e f g h i j k l v w : α)
    {n : Nat} (hn : n < 8) :
    (([a,b,c,d] ++ [e,f,g,h]) ++ [i,j,k,l]).getD (4+n) v =
      if n < 4 then [e,f,g,h].getD n v else [i,j,k,l].getD (n-4) w := by
  interval_cases n <;> rfl

theorem Decision.expert_eq (d : Decision g t) {n : Nat} (hn : n < 8) :
    d.proposal (4+n) =
    if n < 4 then (d.low.proposals d.members.sorted d.members.pad d.members.fits).getD n (0,d.low.a)
    else (d.high.proposals d.rest d.members.pad d.members.fits).getD (n-4) (0,d.high.a) := by
  unfold proposal Groups.proposals Pass.proposals
  exact four_each _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn

set_option maxHeartbeats 450000 in
theorem Decision.expert_good (d : Decision g t)
    (hh : ∀ i < 4, (d.proposal i).2.value ≤ 8)
    {n : Nat} (hn : n < 8) : Key.Good 287 (d.proposal (4+n)).1 := by
  have index (p : Pair) (hp : p.value ≤ 8) : memberId t p ≤ 287 := by
    unfold memberId lane; omega
  have a := index d.groups.a (hh 0 (by decide))
  have b := index d.groups.b (hh 1 (by decide))
  have c := index d.groups.c (hh 2 (by decide))
  have e := index d.groups.d (hh 3 (by decide))
  have init : Key.Bounded d.members.sorted.entries :=
    Key.Bounded.sort (Key.Good.pack (Key.score d.members.u.score) a)
      (Key.Good.pack (Key.score d.members.v.score) b)
      (Key.Good.pack (Key.score d.members.w.score) c)
      (Key.Good.pack (Key.score d.members.x.score) e)
  have hp : Key.Good 287 d.members.pad := Key.Good.reset e
  obtain ⟨hl,l⟩ := d.low.valid d.members.sorted _ d.members.fits init hp
  obtain ⟨_,r⟩ := d.high.valid d.rest _ d.members.fits hl hp
  rw [d.expert_eq hn]
  split
  · exact l n (by assumption)
  · exact r (n-4) (by omega)

end Lachesis.Router.Producer
