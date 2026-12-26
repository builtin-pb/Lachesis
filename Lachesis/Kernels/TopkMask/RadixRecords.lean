import Kernels.TopkMask.RadixDigits
import Kernels.TopkMask.RadixExchange
import Kernels.TopkMask.RadixElectionRecords

/-! # A digit as 25 consecutive barrier intervals

The same index determines the barrier site and the actions immediately
before it. In particular interval 3 holds the counter operation while
4 contains no non-barrier action. Every memory event remains labeled by
the instruction number in the decoded text. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

structure PassData where
  pair : Told × Pick
  cleared : Told
  keys : Nat → Local.Data
  counted : Told
  exchange : Exchange
  scan : Nat → Scan.Data
  election : Election.Data

variable {S : Launches} (t : S.Thread)

def initial (x : Told) : Actions :=
  (374,Action.reads (Election.pair t 2048) x) ::
    if t.2.2.val < 256 then
      [(381,Action.writes .weak [Lane.sharedWord t (4*t.2.2.val)] [0])]
    else []

def barPC : Nat → Nat
  | 0 => Site.emptyBins
  | 1 => Site.localBins
  | 2 => Site.sent
  | 3 => Site.binWait
  | 4 => Site.readBins
  | 5 => Site.scanReady
  | 22 => Site.fallback
  | 23 => Site.voted
  | 24 => Site.prefixReady
  | b => if b%2 = 0 then Scan.readEnd ((b-6)/2) else Scan.writeEnd ((b-6)/2)

namespace PassData

def pivot (x : PassData) := loaded x.pair 0
def rank (x : PassData) := loaded x.pair 1

def bar (x : PassData) : Nat → Told
  | 0 => x.cleared
  | 1 => x.counted
  | 2 => x.exchange.before
  | 3 => x.exchange.after
  | 4 => x.exchange.ready
  | 5 => x.exchange.done
  | 22 => x.election.first
  | 23 => x.election.second
  | 24 => x.election.last
  | b => let z := x.scan ((b-6)/2)
         if b%2 = 0 then z.first else z.last

def segment (x : PassData) (t : S.Thread) (i phase d : Nat) : Nat → Actions
  | 0 => initial t x.pair.1
  | 1 => Local.entries t d x.pivot x.keys
  | 2 => Exchange.sent t ((4*i+d)%3) x.exchange.bin x.exchange.old ++
         Exchange.cleared t ((4*i+d+1)%3)
  | 3 => Signal.actions t 456 462 (3*(phase+d+2))
           x.exchange.mark x.exchange.tested x.exchange.poll
  | 4 => []
  | 5 => Exchange.seed t ((4*i+d)%3) x.exchange.source
  | 22 => Election.defaults t x.rank
  | 23 => Election.votes t x.rank x.election.self x.election.other
  | 24 => Election.tally t d x.pivot x.election.pair
  | b => let a := (b-6)/2
         let z := x.scan a
         if b%2 = 0 then Scan.loads t a z.self z.other
         else Scan.save t a (Scan.value t a z.self z.other)

def block (x : PassData) (t : S.Thread) (i phase d m b : Nat) :=
  x.segment t i phase d b ++ Bar.item t (barPC b) (m+b) (x.bar b)

def actions (x : PassData) (t : S.Thread) (i phase d m : Nat) : Actions :=
  (List.range 25).flatMap (x.block t i phase d m)

private theorem combine (x : PassData) (i phase d m : Nat) :
    x.actions t i phase d m =
      (initial t x.pair.1 ++ Bar.item t Site.emptyBins m x.cleared) ++
      ((Local.entries t d x.pivot x.keys ++ Bar.item t Site.localBins (m+1) x.counted) ++
      (x.exchange.actions t (4*i+d) (phase+d) (m+2) ++
      ((List.range 8).flatMap (fun a => (x.scan a).actions t a (m+6+2*a)) ++
      x.election.actions t d x.pivot x.rank (m+22)))) := by
  rw [actions, show List.range 25 =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] by decide,
    show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  have sent : x.segment t i phase d 2 =
      Exchange.sent t ((4*i+d)%3) x.exchange.bin x.exchange.old ++
      Exchange.cleared t ((4*i+d+1)%3) := rfl
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,block,Exchange.actions,
    Scan.Data.actions,Election.Data.actions,sent,List.append_assoc]
  rfl

end PassData

def Pass (i phase d m : Nat) (xs : Actions) : Prop :=
  ∃ x : PassData, xs = x.actions t i phase d m

theorem records (i phase d : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ xs w, Pass t i phase d m xs ∧ Cut (pass t i phase d tail m o) (xs ++ tail (m+25) w) := by
  let p := loaded (o 0) 0
  let rank := loaded (o 0) 1
  let elect := Election.script t d p rank tail
  let scan := Scan.script t elect 0 8
  let j := 4*i+d
  let reported := send t (j%3) (clear t ((j+1)%3) (wait t (phase+d) (Scan.copy t (j%3) scan)))
  let inc := Local.remaining t d p (Bar.sync (S.prog.env t) Site.localBins reported) 0
  have first : pass t i phase d tail m o =
      initial t (o 0).1 ++ Bar.sync (S.prog.env t) Site.emptyBins inc m (advance o) := by
    dsimp only [pass,Script.ask,Local.script,initial]
    split <;> rfl
  obtain ⟨keys,a,h₁⟩ := Local.records t d p (Bar.sync (S.prog.env t) Site.localBins reported)
    (m+1) (advance (advance o))
  obtain ⟨e,b,h₂⟩ := Exchange.records t j (phase+d) scan (m+2) (advance a)
  obtain ⟨s,c,h₃⟩ := Scan.records t elect (m+6) b
  obtain ⟨v,w,h₄⟩ := Election.records t d p rank tail (m+22) c
  let x : PassData := ⟨o 0,(o 1).1,keys,(a 0).1,e,s,v⟩
  refine ⟨_,w,⟨x,rfl⟩,?_⟩
  rw [PassData.combine,List.append_assoc]
  refine before (o := advance o) (tail := inc) first ?_
  rw [List.append_assoc]
  refine before (o := a) (tail := reported) h₁ ?_
  rw [List.append_assoc]
  refine h₂.trans (Cut.front _ ?_)
  rw [List.append_assoc]
  exact h₃.trans (Cut.front _ h₄)

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.records
