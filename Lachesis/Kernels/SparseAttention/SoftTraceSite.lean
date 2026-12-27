import Kernels.SparseAttention.SoftTile

/-! # Locating an input to a numerical calculation

Positions count recorded items, including the empty arithmetic records.
The meeting index counts only actions which rendezvous. A site names
the original tree node, ignoring its continuation. -/

namespace Lachesis.SparseAttention
open Front Lachesis.SparseAttention.Tree

structure Soft.Observed (m : Nat) (a : Action) (x : Tree.Item) : Prop where
  mt : x.m = m
  act : x.act = a
  effect : a.effect m x.told x.pick x.recd
  good : x.Good

theorem Tree.Trace.uncons {m n : Nat} {a : Action} {next : Told → Pick → Tree} {xs : List Tree.Item}
    (tr : Trace m (.ask a next) xs n .done) :
    ∃ x ys, xs = x :: ys ∧ Soft.Observed m a x ∧
      Trace (m+a.meets) (next x.told x.pick) ys n .done := by
  cases tr with
  | cons ha he good rest => exact ⟨_,_,rfl,⟨rfl,ha,he,good⟩,rest⟩

namespace Soft

def Site (xs : List Tree.Item) (i m : Nat) (q : Tree) (P : Tree.Item → Prop := fun _ => True) : Prop :=
  ∃ x, xs[i]? = some x ∧ (match q with
    | .done => False
    | .ask a _ => Observed m a x) ∧ P x

variable {k : KLaunch} {t : Thread k} {xs ys : List Tree.Item} {i m : Nat} {q : Tree} {P : Tree.Item → Prop}

theorem Site.split (h : Site xs i m q P) :
    ∃ pre x post, xs = pre ++ x :: post ∧ pre.length = i ∧
      (match q with
       | .done => False
       | .ask a _ => Observed m a x) ∧ P x := by
  obtain ⟨x,hx,he,hp⟩ := h
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hx
  exact ⟨xs.take i,x,xs.drop (i+1),by rw [← e,List.cons_getElem_drop_succ,List.take_append_drop],
    by rw [List.length_take, Nat.min_eq_left hi.le],he,hp⟩

theorem Site.append (h : Site xs i m q P) (ys : List Tree.Item) : Site (xs ++ ys) i m q P := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1,hx],he⟩

theorem Site.after (h : Site ys i m q P) (xs : List Tree.Item) {j : Nat}
    (idx : j = xs.length + i) : Site (xs ++ ys) j m q P := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,by rw [idx,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hx],he⟩

/-- The first 32 cells followed by the second 32. Which block is
kept locally depends on the warp. -/
structure Fetched (t : Thread k) (m : Nat) (xs : List Tree.Item) (own sent : Nat → Nat) : Prop where
  beginTile : Site xs 0 m (bar t 179 (sync (wp t)) .done)
  lo : Site xs 4 (m+1) (scoreRead t (if wp t < 2 then 196 else 201) 400 fun _ => .done)
    (fun x => tensorWord x.told x.pick = if wp t < 2 then own else sent)
  hi : Site xs 5 (m+2) (scoreRead t (if wp t < 2 then 198 else 203) 432 fun _ => .done)
    (fun x => tensorWord x.told x.pick = if wp t < 2 then sent else own)

/-- The eight 16-byte stores and the eight pairs of 8-byte loads on
opposite sides of the barrier at PC 415. -/
structure Exchange (t : Thread k) (m : Nat) (xs : List Tree.Item) (sent recv : Nat → Nat) : Prop where
  ready : Site xs 6 (m+3) (tcWait t 220 false .done)
  send : ∀ l < 8, Site xs (10+l) (m+4)
    (store 16 [smBytesAt t.1 (exchange (peer (wp t)) (ln t) l) 16] [quad sent l] .done)
  barrier : Site xs 18 (m+4) (bar t 415 (sync (wp t)) .done)
  read : ∀ l < 8, Site xs (19+l) (m+5) (softRead t l fun _ _ => .done) fun x =>
    recv (2*l) = values 8 x.told x.pick 0 ∧ recv (2*l+1) = values 8 x.told x.pick 1

/-- A lane together with the words it received or sent. The probability
pairs q are the actual inputs to the next shared stores. -/
structure Tile where
  lane : Lane
  moves : Bool
  mask : Nat
  own : Nat → Nat
  sent : Nat → Nat
  recv : Nat → Nat
  otherPeak : Nat
  q : Nat → Nat

def MaskRead (t : Thread k) (i m : Nat) (xs : List Tree.Item) (word : Nat) : Prop :=
  Site xs 9 (m+4) (.ask (Tree.read [smBytesAt t.1 (maskAt t i) 4] (fun _ _ => True))
    fun _ _ => .done) (fun x => word = values 4 x.told x.pick 0)

structure Available (t : Thread k) (i m : Nat) (xs : List Tree.Item) : Prop where
  scores : Site xs 1 (m+1) (wait t.1 (229432+8*(i%3)) (i/3+1) .done)
  mask : Site xs 2 (m+1) (wait t.1 (229576+8*(i%3)) (i/3+1) .done)
  after : Site xs 3 (m+1) (fence .tcAfter .done)

structure Tile.Sites (t : Thread k) (i m : Nat) (xs : List Tree.Item) (a : Tile) : Prop where
  fetch : Fetched t m xs a.own a.sent
  beginScores : Available t i m xs
  before : Site xs 7 (m+4) (fence .tcBefore .done)
  doneScores : Site xs 8 (m+4) (arrive t.1 229544 i t.2 0 .done)
  mask : MaskRead t i m xs a.mask
  doneMask : Site xs 28 (m+5) (arrive t.1 (229600+8*(i%3)) (i/3) t.2 0 .done)
  paired : Exchange t m xs a.sent a.recv
  peak : Site xs 31 (m+5) (store 4 [smBytesAt t.1 (229664+4*t.2.val) 4] [a.lane.peak] .done)
  barrier : Site xs 32 (m+5) (bar t 517 .all .done)
  other : Site xs 33 (m+6)
    (.ask (Tree.read [smBytesAt t.1 (229664+Soft.other t) 4] (fun _ _ => True)) fun _ _ => .done)
    (fun x => a.otherPeak = values 4 x.told x.pick 0)
  vote : Site xs 35 (m+6)
    (Tree.vote t 526 (cmp ⟨false,false,true,false⟩ a.lane.change 0x40c00000) fun _ => .done)
    (fun x => a.moves = (voteOf .any x.told.ins != 0))

end Soft
end Lachesis.SparseAttention
