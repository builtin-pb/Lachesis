import Kernels.FA4SplitContext.MatrixEnter
import Kernels.FA4SplitContext.MatrixExit
import Kernels.FA4SplitContext.MatrixIdle
import Kernels.FA4SplitContext.MatrixDivide
import Kernels.FA4SplitContext.MatrixInterval
import Kernels.FA4SplitContext.MatrixLoop
import Kernels.FA4SplitContext.MatrixMail
import Kernels.FA4SplitContext.PreparePath

/-! # W12 from stream start through the common exit

The actual count selects the first split interval. W15 posts an end
message after this ticket. Each path records all issued effects, up to
the end of the prefix or its first unexpected reply. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)

def iterations (c : FA4SplitContext.Call) (x b : Nat) :=
  Corr.Fix.turns c b ((x-c.tickets b)/c.pairs b%c.count b)

noncomputable def working (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  opening c p t ++ choices (S.prog.env t) c (params t) b ++ offsets c (words c p.ℓ) b ++
    visit (S.prog.env t) (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full))
      t.2.1.val 0 0 (iterations c t.2.1.val b) ++
    pickup t.2.1.val c.batch 0 ++ close (S.prog.env t) t.2.1.val

noncomputable def resting (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :=
  opening c p t ++ read 1517 (params t 17) c.batch :: close (S.prog.env t) t.2.1.val

include H ht warp

theorem issued_idle (ended : c.tickets c.batch ≤ t.2.1.val) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 201
      (S.prog.env t).start (resting c p t) := by
  refine enter H ht warp ?_
  refine idle (Tile.text H ht) H.contract (layout H ht) (limits H ht).1 ended ?_
  exact finish (n:=0) (Tile.text H ht) (device H ht) (allocator H ht) (units H ht).1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem issued_live {b : Nat} (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val)
    (hi : t.2.1.val < c.tickets (b+1)) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t))
      (108+259*iterations c t.2.1.val b+455) (S.prog.env t).start (working c p f t b) := by
  have code := Tile.text H ht
  have valid := H.contract
  have D := device H ht
  obtain ⟨_,_,split,_⟩ := valid.ticket_owner hb lo hi
  simp only [working,List.append_assoc]
  refine enter H ht warp ?_
  refine select code valid (layout H ht) hb lo hi ?_
  refine divide code valid hb lo hi ?_
  refine lengths code valid hb ?_ ?_
  · intro i hi
    have al : 4 ∣ c.base .cuK := (valid.arrays .cuK).1
    rw [Nat.dvd_iff_mod_eq_zero] at al
    have mem := H.array_bytes .cuK t (off:=4*i) (.inr rfl)
      (by decide : 0 < 4) (by omega) (by change _ ≤ 4*(c.batch+1); omega)
    rw [ht] at mem
    exact mem
  refine interval code valid hb split fun l h lt le eq => ?_
  refine visit_walk (n:=18) code D (chosen H ht) lt le eq ?_
  refine receive code valid.batch_le (mail H ht)
    (elements H ht (off:=2392) (k:=4) (n:=2) rfl rfl (by decide) (by decide)) ?_
  exact finish (n:=0) code D (allocator H ht) (units H ht).1

theorem path :
    ∃ z, (c.tickets c.batch ≤ t.2.1.val ∧
        Nonempty (Segment (S.prog.env t) (S.prog.env t).start (resting c p t) (H.runs t) z 201)) ∨
      ∃! b, b < c.batch ∧ c.tickets b ≤ t.2.1.val ∧ t.2.1.val < c.tickets (b+1) ∧
        Nonempty (Segment (S.prog.env t) (S.prog.env t).start (working c p f t b)
          (H.runs t) z (108+259*iterations c t.2.1.val b+455)) := by
  obtain ⟨z,steps⟩ := H.issued.1 t
  refine ⟨z,?_⟩
  rcases le_or_gt (c.tickets c.batch) t.2.1.val with ended | active
  · exact .inl ⟨ended,segment (issued_idle H ht warp ended) steps⟩
  obtain ⟨b,⟨hb,lo,hi⟩,unique⟩ := Call.request_of_ticket active
  refine .inr ⟨b,⟨hb,lo,hi,segment (issued_live H ht warp hb lo hi) steps⟩,?_⟩
  rintro y ⟨hy,start,stop,_⟩
  exact unique y ⟨hy,start,stop⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.issued_idle
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.issued_live
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.path
