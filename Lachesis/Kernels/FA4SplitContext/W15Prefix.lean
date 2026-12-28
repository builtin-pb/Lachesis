import Kernels.FA4SplitContext.W15Packet
import Kernels.FA4SplitContext.FInspect

/-! # One issuance counter for the producer and consumer

Count returns in the issuing lane's record list. Within each round, the
empty wait, store, publication, full wait and return have strictly
increasing positions. An unelected lane skips the middle two actions.
A final empty wait can be present without another cycle.
-/

namespace Lachesis.FA4SplitContext.W15.Check
open Exec Front
open Dispatch (Record Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j n h g x : Nat} {r : Record}

def number : List Location → Nat
  | (_, .byte _ _ k) :: _ => k
  | _ => 0

def index : Op Empty .thread → Nat → Nat
  | .read _ (.test _) _, o => if o == 2376 then 0 else 3
  | .write .weak _, _ => 1
  | .rmw _ (.mb ..) .., o => if o == 2376 then 5 else 2
  | _, _ => 6

def tag (r : Record) : Nat :=
  match r.own with
  | (.acc b :: _) :: _ => index b.op (number b.fp)
  | _ => 6

def stage (H : History c S p f a) (t : S.Thread) (i : Nat) :=
  if 33 ≤ i then ((H.runs t)[i]?.map tag).getD 6 else 6

def ord (H : History c S p f a) (t : S.Thread) : Nat → Nat
  | 0 => 0
  | i+1 => ord H t i + (if stage H t i = 5 then 1 else 0)

theorem order (H : History c S p f a) (t : S.Thread) : Monotone (ord H t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [ord]
  exact Nat.le_add_right _ _

theorem phase (le : 33 ≤ i) (hr : (H.runs t)[i]? = some r) :
    stage H t i = tag r := by simp [stage,le,hr]

def anyTake (H : History c S p f a) (t : S.Thread) (i n : Nat) :=
  ∃ j < i, ord H t j = n ∧ ∃ b w, Taking H t j b w

def anyHear (H : History c S p f a) (t : S.Thread) (i n margin : Nat) :=
  ∃ j, j+margin < i ∧ ord H t j = n ∧ ∃ b w, Hearing H t j b w

structure Ready (H : History c S p f a) (t : S.Thread) (i n h : Nat) : Prop where
  start : 33 ≤ i
  count : ord H t i = n
  prior : ∀ j < i, stage H t j < 6 → 6 * ord H t j + stage H t j < 6*n + h
  past : ∀ m, n = m+1 → anyTake H t i m ∧ anyHear H t i m 0
  waited : 0 < h → anyTake H t i n
  sent : h = 2 → ∃ j < i, ord H t j = n ∧ ∃ d, Stored H t j d
  read : 4 ≤ h → anyHear H t i n (h-4)

theorem start (H : History c S p f a) (t : S.Thread) : Ready H t 33 0 0 := by
  refine ⟨le_rfl,?_,?_,by omega,by omega,by omega,by omega⟩
  · have eq (j : Nat) (hj : j ≤ 33) : ord H t j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [ord,ih (by omega),stage,if_neg (show ¬33 ≤ j by omega)]; rfl
    exact eq _ le_rfl
  intro j hj
  simp [stage,hj.not_ge]

theorem anyTake.later (r : anyTake H t i n) : anyTake H t (i+1) n := by
  obtain ⟨j,lt,w⟩ := r
  exact ⟨j,by omega,w⟩

theorem anyHear.later (r : anyHear H t i n h) (le : g ≤ h+1) : anyHear H t (i+1) n g := by
  obtain ⟨j,lt,w⟩ := r
  exact ⟨j,by omega,w⟩

variable (P : Ready H t i n h)

include P

private theorem Ready.past' (m : Nat) (eq : n = m+1) :
    anyTake H t (i+1) m ∧ anyHear H t (i+1) m 0 :=
  ⟨(P.past m eq).1.later,(P.past m eq).2.later (by decide)⟩

private theorem Ready.rank (le : h ≤ g) (tag : stage H t i < 6 → stage H t i < g) :
    ∀ j < i+1, stage H t j < 6 → 6 * ord H t j + stage H t j < 6*n + g := by
  intro j lt small
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|lt
  · rw [P.count]
    exact Nat.add_lt_add_left (tag small) _
  have := P.prior j lt small
  omega

theorem Ready.skip (tag : stage H t i = 6) : Ready H t (i+1) n h := by
  refine ⟨by have := P.start; omega,by rw [ord,tag,P.count]; rfl,P.rank le_rfl (by omega),
    P.past',fun e => (P.waited e).later,?_,fun e => (P.read e).later (by omega)⟩
  intro e
  obtain ⟨j,lt,w⟩ := P.sent e
  exact ⟨j,by omega,w⟩

theorem Ready.next (tag : stage H t i = h) (small : h < 5)
    (wait : h = 0 → ∃ b w, Taking H t i b w)
    (store : h = 1 → ∃ d, Stored H t i d)
    (hear : h = 3 → ∃ b w, Hearing H t i b w) :
    Ready H t (i+1) n (h+1) := by
  refine ⟨by have := P.start; omega,by rw [ord,tag,if_neg (by omega),P.count,Nat.add_zero],
    P.rank (by omega) (by omega),P.past',?_,?_,?_⟩
  · intro _
    rcases Nat.eq_zero_or_pos h with eq|pos
    · exact ⟨i,by omega,P.count,wait eq⟩
    exact (P.waited pos).later
  · exact fun _ => ⟨i,by omega,P.count,store (by omega)⟩
  intro e
  rcases (show 3 ≤ h by omega).eq_or_lt with eq|lt
  · exact ⟨i,by omega,P.count,hear eq.symm⟩
  exact (P.read lt).later (by omega)

theorem Ready.omit (eq : h = 1) : Ready H t i n 3 :=
  ⟨P.start,P.count,fun j lt sm => by have := P.prior j lt sm; omega,
   P.past,fun _ => P.waited (by omega),by omega,by omega⟩

theorem Ready.fetched (eq : h = 4) (tag : stage H t i = 6) :
    Ready H t (i+1) n 5 := by
  refine ⟨by have := P.start; omega,by rw [ord,tag,P.count]; rfl,
    P.rank (by omega) (by omega),P.past',fun _ => (P.waited (by omega)).later,
    by omega,fun _ => (P.read (by omega)).later (by omega)⟩

theorem Ready.ret (eq : h = 5) (tag : stage H t i = 5) : Ready H t (i+1) (n+1) 0 := by
  refine ⟨by have := P.start; omega,by rw [ord,tag,if_pos rfl,P.count],?_,?_,
    by omega,by omega,by omega⟩
  · intro j lt sm
    have := P.rank (g:=6) (by omega) (by omega) j lt sm
    omega
  intro m hm
  obtain rfl : m = n := by omega
  exact ⟨(P.waited (by omega)).later,(P.read (by omega)).later (by omega)⟩

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.Ready.ret
