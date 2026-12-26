import Kernels.TopkMask.RadixElection
import Kernels.TopkMask.RadixScanRecords

/-! # K688–713 as three barrier intervals -/

namespace Lachesis.TopkMask.Radix.Election
open Front
set_option Elab.async false

structure Data where
  first : Told
  self : Told × Pick
  other : Told × Pick
  second : Told
  pair : Told × Pick
  last : Told

variable {S : Launches} (t : S.Thread)

def defaults (rank : Nat) : Actions :=
  if t.2.2.val = 0 then
    [(559, Action.writes .weak (pair t 2056) [0,rank])]
  else []

local instance (rank v w : Nat) : Decidable (fired rank v w) := by
  unfold fired
  infer_instance

def offered (rank v w : Nat) : Actions :=
  if fired rank v w then
    [(572, Action.writes .weak (pair t 2056)
      [t.2.2.val, AluOp.apply (.sub 32) [rank,w]])]
  else []

def votes (rank : Nat) (x y : Told × Pick) : Actions :=
  let u := t.2.2.val
  if u < 256 then
    (563,Action.reads [Scan.word t u] x.1) ::
      if u = 255 then offered t rank (loaded x 0) 0
      else (566,Action.reads [Scan.word t (u+1)] y.1) ::
        offered t rank (loaded x 0) (loaded y 0)
  else []

def tally (d p : Nat) (x : Told × Pick) : Actions :=
  if t.2.2.val = 0 then
    let shifted := AluOp.apply (.shl 32) [loaded x 0,24-8*d]
    let pivot := AluOp.apply (.or 32) [shifted,p]
    [(575,Action.reads (pair t 2056) x.1),
     (578,Action.writes .weak (pair t 2048) [pivot,loaded x 1])]
  else []

def Data.actions (x : Data) (t : S.Thread) (d p rank m : Nat) : Actions :=
  (defaults t rank ++ Bar.item t Site.fallback m x.first) ++
  ((votes t rank x.self x.other ++ Bar.item t Site.voted (m+1) x.second) ++
   (tally t d p x.pair ++ Bar.item t Site.prefixReady (m+2) x.last))

private theorem offer_eq (rank v w : Nat) (tail : Route) (m : Nat) (o : Replies) :
    offer t rank v w tail m o = offered t rank v w ++ tail m o := by
  unfold offer offered
  split <;> rfl

private theorem vote_eq (rank : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ w, vote t rank tail m o = votes t rank (o 0) (o 1) ++ tail m w := by
  dsimp only [vote,votes]
  by_cases hu : t.2.2.val < 256
  · simp only [hu,↓reduceIte]
    by_cases last : t.2.2.val = 255
    · refine ⟨advance o, ?_⟩
      simp only [last,↓reduceIte,Script.ask]
      rw [offer_eq]
      rfl
    · refine ⟨advance (advance o), ?_⟩
      simp only [last,↓reduceIte,Script.ask]
      rw [offer_eq]
      rfl
  · exact ⟨o,by simp only [hu,↓reduceIte]; rfl⟩

private theorem tally_eq (d p : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ w, lead t d p tail m o = tally t d p (o 0) ++ tail m w := by
  dsimp only [lead,tally]
  split
  · exact ⟨advance o,rfl⟩
  · exact ⟨o,rfl⟩

theorem records (d p rank : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ (x : Data) (w : Replies), Cut (script t d p rank tail m o) (x.actions t d p rank m ++ tail (m+3) w) := by
  let e := S.prog.env t
  let third := lead t d p (Bar.sync e Site.prefixReady tail)
  let second := vote t rank (Bar.sync e Site.voted third)
  have first : script t d p rank tail m o =
      defaults t rank ++ Bar.sync e Site.fallback second m o := by
    dsimp only [script,init,defaults,second,third,e]
    split <;> rfl
  obtain ⟨a,eq⟩ := vote_eq t rank (Bar.sync e Site.voted third) (m+1) (advance o)
  obtain ⟨b,h⟩ := tally_eq t d p (Bar.sync e Site.prefixReady tail) (m+2) (advance a)
  refine ⟨⟨(o 0).1,advance o 0,advance o 1,(a 0).1,advance a 0,(b 0).1⟩,advance b,?_⟩
  dsimp only [Data.actions]
  rw [List.append_assoc]
  refine before (o := o) (tail := second) first ?_
  rw [List.append_assoc]
  refine before (o := a) (tail := third) eq ?_
  exact before (o := b) (tail := tail) h (Cut.refl _)

end Lachesis.TopkMask.Radix.Election
#print axioms Lachesis.TopkMask.Radix.Election.records
