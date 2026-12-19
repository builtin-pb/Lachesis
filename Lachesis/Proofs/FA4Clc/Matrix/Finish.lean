import Proofs.FA4Clc.Matrix.Classify
import Proofs.FA4Clc.Matrix.PassO

/-!
# Closing the Tensor Memory interval

Correction waits for both O commits before arriving at barrier 2.
Each lane transfer reaches its wait and before-fence on the path
to the same barrier. The allocator waits for these arrivals.
-/

namespace Lachesis.FA4Clc.Proof.Matrix.Execution

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Engine Lane LaneOp Link Received)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {i e : E} {j row col : Nat} {op : LaneOp}

variable (H : Execution w f tape G)

private theorem exit_free (w : Work ℓ) : w.drain 1353 < w.drain 1356 :=
  .inr ⟨rfl,.inr ⟨rfl,by change 1353 < 1356; decide⟩⟩

include H

private theorem leave {pc : Nat} (home : u.1 = w.home) (lead : u.2.val = 384)
    (ha : f.reached u (w.drain 1356)) (site : Site w f t (w.drain pc) (.bar 2 416 false 1 t.2.val)) :
    Link f G t (w.drain pc) u (w.drain 1353) :=
  H.bar site (.engineOut home (by rw [lead])) ha (exit_free w) le_rfl

private theorem matrix_end {o : Bool} {a : AsyncOp} (home : u.1 = w.home) (lead : u.2.val = 384)
    (ha : f.reached u (w.drain 1356)) (ht : Engine f w.home.val t)
    (hj : j < 8) (hp : At f G t (b.mul o j) 0 i)
    (hi : G.Issued e i a) (hc : a.committed = true) (he : G.obj e = false) :
    Received f G e u (w.drain 1353) := by
  obtain ⟨z,hz,hz'⟩ := H.lane 256 (by decide)
  have group : z.2.val/128 = 2 := by rw [hz']
  have out := H.leave home lead ha (.correctionOut hz group)
  have wait := Site.waitO (f := f) b hz group
  have lt : b.waitO < w.drain 6655 := Or.inl (b.before_drain _)
  have hn := H.notify (.commitO b (Fin.ext ht.cta) ht.warp ht.wins) wait
    (prior_reached (H.prior wait) out.sent lt) (Nat.lt_succ_self _)
  have before : b.mul o j < b.commitO := by
    cases o
    · exact Point.trans (Block.qk_commit (b := b) (b' := b) hj rfl le_rfl) (.inr ⟨rfl,.inl b.hz⟩)
    · exact Block.pv_commit hj rfl le_rfl
  exact H.forward (H.report hn hi hc he hp before) out lt

private theorem transfer_end (home : u.1 = w.home) (lead : u.2.val = 384)
    (ha : f.reached u (w.drain 1356)) (h : Move f G t i e b j op row col) (he : G.obj e = false) :
    Received f G e u (w.drain 1353) := by
  by_cases ho : op.output = false
  · have ht := h.soft ho
    have small : t.2.val < 256 := by have := ht.group; have := b.hg; omega
    have out := H.leave home lead ha (.softOut ht.home small)
    by_cases hj : op = .pack ∧ j = 3
    · obtain ⟨rfl,rfl⟩ := hj
      have prior := H.before ht.home (.warpP b ht.group)
      have hw := prior_reached prior out.sent (.inl (b.before_drain _))
      exact H.forward (h.late H he hw) out (.inl (b.before_drain _))
    · have early : op = .score ∨ op = .pack ∧ j < 3 := by
        have hv := h.valid
        cases op <;> simp [LaneOp.output,Lane.valid] at ho hj hv ⊢
        omega
      have prior := H.prior (.ready b ht.home ht.group)
      have hw := prior_reached prior out.sent (.inl (b.before_drain _))
      exact H.forward (h.early H he early hw) out (.inl (b.before_drain _))
  have hy : op.output = true := by simp_all
  have ht := h.correction hy
  have out := H.leave home lead ha (.correctionOut ht.home ht.group)
  have prior := H.prior (.releaseO b ht.home ht.group)
  have hp : b.releaseO < w.drain 6655 := Or.inl (b.before_drain _)
  obtain ⟨_,lt,hr⟩ := h.release H he hy (prior_reached prior out.sent hp)
  exact H.forward hr out (Point.trans lt hp)

theorem finish (iss : G.issueOf e = some i) (hl : G.In e (.cell w.home row col))
    {u : Thread ℓ} {n a x} (home : u.1.val = w.home.val) (lead : u.2.val = 384)
    (pc : ((tape u).st n).pc = 1356) (ev : G.ev a = .own u (u,n) 2 (.acc x)) : G.ReportedTo e a := by
  have lt := H.events.upTo.own_lt ev
  have hu := Fin.ext home
  have ha : At f G u (w.drain 1356) 2 a := ⟨n,_,lt,H.matrix.free hu lead lt pc,ev⟩
  obtain ⟨t,_,touch,-,-,b,-,cell⟩ := H.cell iss hl
  have hr : Received f G e u (w.drain 1353) := by
    rcases cell with ⟨_,h⟩|⟨_,_,h⟩|⟨_,_,_,h⟩
    · obtain ⟨_,hi⟩ := h.issue
      exact H.matrix_end hu lead ha.reached h.engine h.piece h.point hi rfl touch.edge.1
    · exact H.matrix_end hu lead ha.reached h.engine h.piece h.point h.issue rfl touch.edge.1
    · exact H.transfer_end hu lead ha.reached h touch.edge.1
  obtain ⟨_,_,hq,hrep,hs⟩ := hr
  exact hrep.trans (Exec.path_plain (hq.po H.events.upTo ha (exit_free w)) hs
    (by simp [Exec.tcgen05,ev]))

end Lachesis.FA4Clc.Proof.Matrix.Execution
