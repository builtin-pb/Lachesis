import Kernels.TopkMask.Tape
import Kernels.TopkMask.LaneMask
import Kernels.TopkMask.RangeOutput

/-! # The ordered actions after the radix passes

The first barrier is after the pivot read and initialization of the
count word. The second is after the five exchanges and the optional
increment. Both are present on the full list, even when the script
itself ends at a failed barrier. The pivot used for each output comes
from that first read.
-/

namespace Lachesis.TopkMask.Lane
open Front
variable {S : Launches}

def opening (t : S.Thread) (y : Told) : Actions :=
  (585,Action.reads [sharedWord t 2048] y) ::
    if t.2.2.val = 0 then [(588,Action.writes .weak [sharedWord t 1024] [0])] else []

def loads (t : S.Thread) (q : Replies) : Actions :=
  (List.range (countVisits t)).map fun i =>
    (countTag (countVisits t) i, Action.reads [keyWord t i] (q i).1)

def Mask (t : S.Thread) (r m : Nat) (xs : Actions) : Prop :=
  ∃ (y : Told) (k : Pick) (u : Told) (q : Replies) (steps extra : Actions)
      (w : Told) (o : Replies),
    steps.length = 5 ∧
    (∀ i < 5, ∃ a v l h, steps[i]? = some (Site.shuffle i,a) ∧
      Reply (S.prog.env t) (m+1+i) (Site.shuffle i) v (16 >>> i) a l h) ∧
    (extra = [] ∨ ∃ v z, (S.prog.env t).lane.val = 0 ∧ v < 2^32 ∧ v ≠ 0 ∧
        extra = [(644,atom t v z)]) ∧
    xs = opening t y ++ Bar.item t Site.pivot m u ++ loads t q ++ steps ++ extra ++
      Bar.item t Site.totals (m+6) w ++ masked t r (Radix.unkey ((y.own 0).loaded 4 (k.num 0) % 2^32))
        Script.finish 0 (m+7) o

private theorem start (t : S.Thread) (tail : Nat → Route) (m : Nat) (o : Replies) :
    pivot t tail m o =
      opening t (o 0).1 ++ counted t (tail (((o 0).1.own 0).loaded 4 ((o 0).2.num 0)))
        m (fun i => o (i+1)) := by
  by_cases h : t.2.2.val = 0 <;> simp only [pivot,Script.ask,opening,h,↓reduceIte] <;> rfl

theorem mask_cut (t : S.Thread) (r : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ xs o', Mask t r m xs ∧ Cut (maskPass t r tail m o) (xs ++ tail (m+7) o') := by
  let p := Radix.unkey (((o 0).1.own 0).loaded 4 ((o 0).2.num 0) % 2^32)
  let a := fun i => o (i+1)
  let b := fun i => a (i+1)
  let q := fun i => b (i+countVisits t)
  let post := masked t r p tail 0
  let last := Bar.sync (S.prog.env t) Site.totals post
  let body := countScript t (script t last)
  obtain ⟨steps,hlen,sites,extra,d,he,hs⟩ := records t last (m+1) q
  let e := fun i => d (i+1)
  let o' := fun j => e (j+VectorPass.count t)
  have ho := masked_split t r p tail (m+7) e
  let xs := opening t (o 0).1 ++ Bar.item t Site.pivot m (a 0).1 ++ loads t b ++ steps ++ extra ++
    Bar.item t Site.totals (m+6) (d 0).1 ++ masked t r p Script.finish 0 (m+7) e
  refine ⟨xs,o',⟨(o 0).1,(o 0).2,(a 0).1,b,steps,extra,(d 0).1,e,hlen,sites,he,rfl⟩,?_⟩
  rw [maskPass,start]
  simp only [xs,List.append_assoc]
  apply Cut.front
  refine (Bar.cut t Site.pivot m body a).trans (Cut.front _ ?_)
  change Cut (countScript t (script t last) (m+1) b) _
  rw [count_records]
  change Cut (loads t b ++ script t last (m+1) q) _
  simp only [hs,List.append_assoc]
  refine Cut.front _ (Cut.front _ (Cut.front _ ?_))
  refine (Bar.cut t Site.totals (m+6) post d).trans (Cut.front _ ?_)
  change Cut (masked t r p tail 0 (m+7) e) _
  rw [ho]
  exact Cut.refl _

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.mask_cut
