import Kernels.FA4SplitContext.TileArgs
import Kernels.FA4SplitContext.TileExit
import Kernels.FA4SplitContext.PreparePath

/-! # W15 from stream entry to exit in an issued history

Every active CTA has exactly one selected interval. For any proposed
in-range counter rank, the script stops at the first mismatch with the
actual execution, including mismatch at the counter itself. No hypothesis
on the values read is needed to obtain the segment. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

def opening (c : FA4SplitContext.Call) (t : S.Thread) :=
  start :: (arguments c t ++ prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) 15)

noncomputable def working (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b j : Nat) :=
  opening c t ++ (visits (S.prog.env t) c (words c p.ℓ) (params t) b j ++
    send (S.prog.env t) (shared t.2.1.val) c.batch
      (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)))

noncomputable def resting (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :=
  opening c t ++ (initScan (S.prog.env t) c (words c p.ℓ) (params t) ++
    [observe 742 (shared t.2.1.val 2376 8) true,leave])

variable (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
include H ht warp

theorem enter {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 370 6 (first c (S.prog.env t).lane t.2.1.val) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+78)
      (S.prog.env t).start (opening c t ++ tail) := by
  simp only [opening,List.cons_append,List.append_assoc]
  refine Tile.startAfter H ht ?_
  refine load_args H ht ?_
  exact schedulerWarp (text H ht) (units H ht).2.2 (units H ht).1 (lane t) warp next

theorem issued_live {b j : Nat} (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val)
    (hi : t.2.1.val < c.tickets (b+1)) (hj : j < c.tickets c.batch) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 295
      (S.prog.env t).start (working c p f t b j) :=
  enter H ht warp (live (text H ht) H.contract (mail H ht) (layout H ht) hb lo hi hj (chosen H ht))

theorem issued_idle (ended : c.tickets c.batch ≤ t.2.1.val) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 164
      (S.prog.env t).start (resting c p t) :=
  enter H ht warp (skip (text H ht) H.contract (mail H ht) (layout H ht) (limits H ht).1 ended)

theorem path :
    ∃ z, (c.tickets c.batch ≤ t.2.1.val ∧
        Nonempty (Segment (S.prog.env t) (S.prog.env t).start (resting c p t) (H.runs t) z 164)) ∨
      ∃! b, b < c.batch ∧ c.tickets b ≤ t.2.1.val ∧ t.2.1.val < c.tickets (b+1) ∧
        ∀ j < c.tickets c.batch, Nonempty (Segment (S.prog.env t) (S.prog.env t).start
          (working c p f t b j) (H.runs t) z 295) := by
  obtain ⟨z,steps⟩ := H.issued.1 t
  refine ⟨z,?_⟩
  rcases le_or_gt (c.tickets c.batch) t.2.1.val with ended | active
  · exact .inl ⟨ended,segment (issued_idle H ht warp ended) steps⟩
  obtain ⟨b,⟨hb,lo,hi⟩,unique⟩ := Call.request_of_ticket active
  refine .inr ⟨b,⟨hb,lo,hi,fun j hj =>
    segment (issued_live H ht warp hb lo hi hj) steps⟩,?_⟩
  rintro y ⟨hy,start,stop,_⟩
  exact unique y ⟨hy,start,stop⟩

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.path
