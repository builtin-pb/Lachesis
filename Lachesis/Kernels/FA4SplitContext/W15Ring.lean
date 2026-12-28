import Kernels.FA4SplitContext.W15Roles

/-! # A completed full wait identifies a release

Only the successful wait is assumed. It implies that the count-one
word was released, so even a partial graph contains the initial states
of both words. A malformed list of visits need not be completed.
-/

namespace Lachesis.FA4SplitContext.W15.Cycle
open Front Exec Classical
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread} {x i j k : Nat}
  {H : History c S p f a} {e w z q : H.E} {ord : S.Thread → Nat → Nat}
  {seq : Nat → Nat} {turn : Nat → Prop} {odd : Bool}

theorem first_heard (C : Consumer H u (ord u)) (h : Hearing H u i odd q) :
    ∃ j w, Hearing H u j false w := by
  induction i using Nat.strong_induction_on generalizing q odd with
  | ind i ih =>
    cases val : ord u i with
    | zero =>
      have eq := C.parity h
      rw [val] at eq
      subst odd
      exact ⟨_,_,h⟩
    | succ k =>
      obtain ⟨j,lt,b,w,hj,_⟩ := C.earlier h val
      exact ih j lt hj

theorem release (G : Setup H) (hu : u.1.val = 1)
    (C : Consumer H u (ord u)) (h : Hearing H u i odd q) :
    (arrivals H u.2.1.val false).Nonempty := by
  obtain ⟨_,_,_,ev⟩ := first_heard C h
  obtain ⟨_,hw,_⟩ := full_wait G hu rfl ev
  exact ⟨_,mem_arrivals.mpr hw⟩

abbrev RingAt (H : History c S p f a) (t : S.Thread)
    (ord : S.Thread → Nat → Nat) (seq : Nat → Nat) (turn : Nat → Prop) (zF zE : H.E) :=
  H.X.Ring (arrivals H t.2.1.val false) (arrivals H t.2.1.val true) zF zE
    (capacity false) (capacity true) (fun _ => ()) (member H) (useAt H t.2.1.val ord seq)
    (taking H t seq turn) (waiting H t.2.1.val ord)

theorem ring (G : Setup H) (pick : Chosen S f t.2.1.val t)
    (C : ∀ u : S.Thread, u.1.val = 1 → Consumer H u (ord u))
    (P : Producer H t seq turn) (he : e ∈ arrivals H t.2.1.val false) :
    ∃ zF zE, RingAt H t ord seq turn zF zE := by
  have hx := (Tile.limits H pick.1).1
  obtain ⟨zF,hF,_⟩ := G.ready _ hx false e (.inl (mem_arrivals.mp he))
  obtain ⟨i,pushed,_⟩ := sender (ord:=ord) (seq:=seq) pick he
  obtain ⟨j,_,_,d,stored⟩ := P.issue pushed
  obtain ⟨_,k,_,_,b,w,⟨v,hw⟩,_⟩ := P.load stored
  have read : Sampled H t.2.1.val true w := ⟨t,k,1,.acquire,.wait (.parity b),v,pick.1,rfl,hw⟩
  obtain ⟨zE,hE,_⟩ := G.ready _ hx true w (.inr read)
  exact ⟨zF,zE,mailbox G hx hF,mailbox G hx hE,roles_prod hE pick P,roles_cons hF C⟩

theorem tag_of_consumers (R : Consumers H) :
    ∃ ord : S.Thread → Nat → Nat, ∀ u : S.Thread, u.1.val = 1 → Consumer H u (ord u) := by
  have ex (u : S.Thread) : ∃ b, u.1.val = 1 → Consumer H u b := by
    by_cases hu : u.1.val = 1
    · obtain ⟨b,h⟩ := R u hu
      exact ⟨b,fun _ => h⟩
    exact ⟨fun _ => 0,fun h => (hu h).elim⟩
  exact Classical.axiomOfChoice ex

end Lachesis.FA4SplitContext.W15.Cycle

#print axioms Lachesis.FA4SplitContext.W15.Cycle.ring
