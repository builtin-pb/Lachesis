import Kernels.TopkMask.RadixJoin
import Kernels.TopkMask.ProtocolTape
import Kernels.TopkMask.RadixScanRecords

/-! # The four barrier intervals between building and scanning bins -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

structure Exchange where
  bin : Told × Pick
  old : Val
  before : Told
  mark : Val
  tested : Val
  poll : Val
  after : Told
  ready : Told
  source : Told × Pick
  done : Told

namespace Exchange
variable {S : Launches} (t : S.Thread)

def sent (j : Nat) (x : Told × Pick) (old : Val) : Actions :=
  let u := t.2.2.val
  if u < 256 then
    let n := loaded x 0
    (439,Action.reads [Lane.sharedWord t (4*u)] x.1) ::
      if AluOp.apply (.setp .eq 32 true) [n,0] = 0 then
        [(442,Action.add (stateWord t (Scan.offset t j)) n old true)]
      else []
  else []

def cleared (j : Nat) : Actions :=
  if t.2.1.val % 3 = 0 ∧ t.2.2.val < 256 then
    [(452,Action.writes .weak [stateWord t (Scan.offset t j)] [0])]
  else []

def seed (j : Nat) (x : Told × Pick) : Actions :=
  if t.2.2.val < 256 then
    [(466,Action.reads [stateWord t (Scan.offset t j)] x.1),
     (467,Action.writes .weak [Scan.word t t.2.2.val] [loaded x 0])]
  else []

def actions (x : Exchange) (t : S.Thread) (j u m : Nat) : Actions :=
  ((sent t (j%3) x.bin x.old ++ cleared t ((j+1)%3)) ++ Bar.item t Site.sent m x.before) ++
  ((Signal.actions t 456 462 (3*(u+2)) x.mark x.tested x.poll ++ Bar.item t Site.binWait (m+1) x.after) ++
  (Bar.item t Site.readBins (m+2) x.ready ++ (seed t (j%3) x.source ++ Bar.item t Site.scanReady (m+3) x.done)))

private theorem sent_eq (j : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ w, send t j tail m o = sent t j (o 0) ((o 1).1.own 0) ++ tail m w := by
  dsimp only [send,sent]
  by_cases hu : t.2.2.val < 256
  · simp only [hu,↓reduceIte,Script.ask]
    split
    · rename_i yes
      erw [ite_eq_left yes]
      exact ⟨advance (advance o),rfl⟩
    · rename_i no
      erw [ite_eq_right no]
      exact ⟨advance o,rfl⟩
  · exact ⟨o,by simp only [hu,↓reduceIte]; rfl⟩

private theorem seed_cut (j : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ v w, Cut (Scan.copy t j tail m o)
      ((Bar.item t Site.readBins m (o 0).1 ++ (seed t j (o 1) ++ Bar.item t Site.scanReady (m+1) v)) ++
        tail (m+2) w) := by
  let a := advance o
  let b := if t.2.2.val < 256 then advance a else a
  refine ⟨(b 0).1,advance b,?_⟩
  rw [List.append_assoc,Scan.copy]
  refine (Bar.cut t Site.readBins m _ o).trans (Cut.front _ ?_)
  refine Radix.before (o := b) (tail := tail) ?_ (Cut.refl _)
  unfold seed b
  split <;> rfl

theorem records (j u : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ (x : Exchange) (w : Replies),
      Cut (send t (j%3) (clear t ((j+1)%3) (wait t u (Scan.copy t (j%3) tail))) m o)
        (x.actions t j u m ++ tail (m+4) w) := by
  let e := S.prog.env t
  let copy := Scan.copy t (j%3) tail
  let after := Bar.sync e Site.binWait copy
  let sync := if t.2.2.val = 0 then Signal.mark t 456 (Signal.listen t 462 (3*(u+2)) after)
    else after
  obtain ⟨a,h1⟩ := sent_eq t (j%3) (clear t ((j+1)%3) (wait t u copy)) m o
  have h2 : clear t ((j+1)%3) (wait t u copy) m a =
      cleared t ((j+1)%3) ++ Bar.sync e Site.sent sync m a := by
    unfold clear cleared
    split <;> rfl
  obtain ⟨x,y,z,b,h3⟩ := Signal.records t 456 462 (3*(u+2)) after (m+1) (advance a)
  obtain ⟨v,c,h5⟩ := seed_cut t (j%3) tail (m+2) (advance b)
  refine ⟨⟨o 0,(o 1).1.own 0,(a 0).1,x,y,z,(b 0).1,
    (advance b 0).1,advance (advance b) 0,v⟩,c,?_⟩
  dsimp only [actions]
  rw [List.append_assoc]
  refine Radix.before (o := a) (tail := sync) ?_ ?_
  · rw [List.append_assoc]
    exact h1.trans (congrArg (_ ++ ·) h2)
  rw [List.append_assoc]
  exact Radix.before (o := b) (tail := copy) h3 h5

end Exchange
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Exchange.records
