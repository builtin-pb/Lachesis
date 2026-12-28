import Kernels.FA4Backward.Main.LoadReadBuildTicket
import Kernels.FA4Backward.Main.LoadReadOff
import Kernels.FA4Backward.Main.LoadReadLoadPoll

/-! # Program positions of the sends

The labelled action determines the record shape at that instruction,
including the tensor, split and query tile. A multicast has a ticket
for each of the two physical counters updated by its units. -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches}

inductive Label (D : Setup S) (t : S.Thread) : Nat → Act → Prop where
  | arm {z : Feed} {i} (h : z.Ticket true D t (block t) i 0) :
      Label D t (z.sendAt true D t i 0)
        (.signal (sharedBytes (block t) z.ready 8) .cta .release (parts z.ready i).sum)
  | lse {i} (h : Feed.log.Ticket true D t (block t) i 1) :
      Label D t (Feed.log.sendAt true D t i 1)
        (bulk D t .log₂ (firstTile D t+i) 214016 32)
  | dot {i} (h : Feed.dot.Ticket true D t (block t) i 1) :
      Label D t (Feed.dot.sendAt true D t i 1)
        (bulk D t .dot (firstTile D t+i) 214528 48)
  | plane {i j} (z : Tile.Plane) (h : Active D t) (hw : warp t = 13)
      (elect : lane t = leader D t) (turn : i < work D t) (hj : j < 2) :
      Label D t ((Feed.channel z).sendAt true D t (Feed.tileNo z i)
        (copySeat z (Feed.tileNo z i) (Feed.splitNo z j) (block t%2)))
        (.tile D t (z.load D t (firstTile D t+i) j) (z.start j) z.barrier)
  | release {z : Feed} {i} (h : z.Ticket false D t (block t) i (warp t-4))
      (stat : z.localWord = true) :
      Label D t (z.sendAt false D t i (warp t-4))
        (.signal (sharedBytes (block t) (z.ready+8) 8) .cta .release 0)
  | report {z : Feed} {i} (h : ∀ r < 2, z.Ticket false D t (block t+r) i 0)
      (tile : z.localWord = false) :
      Label D t (z.sendAt false D t i 0) (.commitBoth t (z.ready+8))
  | vote {z : Feed} {i} (h : z.Ticket true D t (block t-block t%2) i 1)
      (peer : z.extra (block t-block t%2) 1) :
      Label D t (z.voteAt D t i) (Issuer.Odd.vote t z.ready)
  | probe {z : Feed} {i} (h : Active D t) (hw : warp t = 13)
      (ok : z.Probe (work D t) i) : Label D t (z.probeAt D t i) (z.probe t i)
  | poll {z : Feed} {b i} (h : Active D t) (hw : z.roleOf b t)
      (ok : z.Valid b (work D t) i) :
      Label D t (z.pollAt b D t i) (z.poll b t i)

end Lachesis.Backward.Main.Load

namespace Lachesis.Backward.Main
open Front Setup

variable {S : Launches} {t : S.Thread} {a : Act} {f g : List Act}
  {tag : Nat → Act → Prop} {ps : List Nat} {n j k pc : Nat}

def Tagged (ps : List Nat) (t : S.Thread) (tag : Nat → Act → Prop) (n : Nat) (g : List Act) :=
  ∀ ⦃j a⦄, g[j]? = some a → Off ps t a ∨ tag (n+j) a

namespace Tagged

theorem append (left : Tagged ps t tag n f) (right : Tagged ps t tag (n+f.length) g) :
    Tagged ps t tag n (f++g) := by
  intro j a h
  by_cases hit : j < f.length
  · rw [List.getElem?_append_left hit] at h
    exact left h
  rw [List.getElem?_append_right (by omega)] at h
  rw [show n+j=n+f.length+(j-f.length) by omega]
  exact right h

theorem cons (head : Off ps t a ∨ tag n a) (tail : Tagged ps t tag (n+1) g) :
    Tagged ps t tag n (a::g) := by
  rintro (_|j) y h
  · obtain rfl := Option.some.inj h
    exact head
  rw [show n+(j+1)=n+1+j by omega]
  exact tail (j:=j) h

theorem one (h : tag n a) : Tagged ps t tag n [a] :=
  cons (.inr h) (by intro x y h; simp at h)

theorem clear (h : ∀ a ∈ g, Off ps t a) : Tagged ps t tag n g :=
  fun {_ a} ha => .inl (h a (List.mem_of_getElem? ha))

theorem empty : Tagged ps t tag n [] := by
  intro i a h
  simp at h

theorem optional {q : Prop} [Decidable q] (h : q → Tagged ps t tag n g) :
    Tagged ps t tag n (gate q g) := by
  unfold gate
  split
  · exact h (by assumption)
  exact empty

theorem chosen {D : Setup S} (h : lane t = leader D t → tag (n+1) a) :
    Tagged ps t tag n (picked D t pc [a]) :=
  cons (.inl Off.elect) (optional fun e => one (h e))

theorem loop {b : Load.Book}
    (part : ∀ i < k, Tagged ps t tag (b.baseAt i) (b.turn i)) :
    Tagged ps t tag b.pre.length (b.page k) := by
  induction k with
  | zero =>
    change Tagged ps t tag b.pre.length []
    exact empty
  | succ k ih =>
    have eq : b.page (k+1) = b.page k ++ b.turn k := by
      rw [Load.Book.page,List.range'_concat,List.flatMap_append,List.flatMap_singleton,
        zero_add,one_mul]
      rfl
    rw [eq]
    exact append (ih fun i hi => part i (by omega)) (part k (by omega))

end Tagged
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Tagged.loop
