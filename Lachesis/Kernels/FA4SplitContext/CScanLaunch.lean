import Kernels.FA4SplitContext.CScanRead
import Kernels.FA4SplitContext.CScanIdle

/-! # Combine through C215, starting from its entry in the stream

The live path supplies exactly the request index, split bound, and
block start that the log stage expects. The excess CTAs go to exit
without even reading a split count.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n b : Nat} {tail : List (Entry (Option Nat × Loc))}

noncomputable def prefixScan (t : S.Thread) (c : FA4SplitContext.Call) (p a : Launched) :=
  let e := S.prog.env t
  start :: (args t a ++ (first e c (word c p.ℓ e.lane) ++
    Tile.rounds e 38 4 (Combine.contribution c)))

noncomputable def front (t : S.Thread) (c : FA4SplitContext.Call) (p a : Launched) (b : Nat) :=
  prefixScan t c p a ++ (choices (S.prog.env t) c b ++ reads c p.ℓ b)

noncomputable def back (t : S.Thread) (c : FA4SplitContext.Call) (p a : Launched) :=
  prefixScan t c p a ++ [Combine.exitEvent]

variable (H : History c S p f a) (ht : t.1.val = 2)
include H ht

theorem enter
    (next : Walk (S.prog.env t) n 59 8
      (scanned c t.2.2.val t.2.1.val (S.prog.env t).lane) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+61)
      (S.prog.env t).start (prefixScan t c p a ++ tail) := by
  simp only [prefixScan,List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine input H ht ?_
  exact rounds (text H ht) H.contract (grid_bound H ht) next

theorem idle (ended : 2*c.queries ≤ t.2.1.val) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 86
      (S.prog.env t).start (back t c p a) :=
  enter H ht (end_at (text H ht) H.contract (grid_bound H ht) ended)

theorem live (hb : b < c.batch) (lo : 2*c.q b ≤ t.2.1.val) (hi : t.2.1.val < 2*c.q (b+1))
    (next : Walk (S.prog.env t) n 169 (10 + (if b = 0 then 0 else 1))
      (Combine.before_logs c b t.2.2.val 1024 (c.count b) (8*(t.2.1.val-2*c.q b))) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+122)
      (S.prog.env t).start (front t c p a b ++ tail) := by
  obtain ⟨_,_,span,cap⟩ := Combine.block_span H.contract hb lo hi
  rw [show 10 + (if b = 0 then 0 else 1) = 8+1 + (if b = 0 then 0 else 1) + 1 by omega] at next
  simp only [front,List.append_assoc]
  refine enter H ht ?_
  refine select (text H ht) H.contract hb lo hi ?_
  refine divide (text H ht) H.contract hb lo hi ?_
  exact load_count H ht hb span cap next

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.live
#print axioms Lachesis.FA4SplitContext.CScan.idle
