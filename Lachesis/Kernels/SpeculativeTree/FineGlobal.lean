import Kernels.SpeculativeTree.FineEffects
import Kernels.SpeculativeTree.WalkRun
import Kernels.SpeculativeTree.Exit

/-! # Every final store and the output of each exiting leader -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open Chunk (row)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E}
  (P : Plans H) (ok : P.Aligned) (ht : t.1.val%3 = 2)

include ok ht

theorem seen_global {q k ls op} (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩))
    (hw : op.writes) (hg : ∃ l ∈ H.X.fp e, H.X.space l = .global) :
    let x := calls (t.1.val/3)
    let j := (P.atThread t ht).d.outputAt x t
    t.2.2.val = 0 ∧ H.Stored e t j .predict (row x t.2.1.val) (result x t.2.1.val) ∧
      ∃ y, (H.runs t)[j]? = some ⟨[[y]],[]⟩ := by
  obtain ⟨i,j,rfl,hj⟩ := H.own he
  obtain ⟨l,hl,space⟩ := hg
  rw [fp_own he] at hl
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  have non : ¬Chunk.Raw.internal t b := by
    rintro ⟨a,rfl,h⟩
    rw [H.graph.space] at space
    exact h ((Launches.space_byte t.1 a).symm.trans space)
  let Q := P.atThread t ht
  have cut := ok t ht he (.inr (.inr ⟨_,rfl,hw,.inr ⟨_,hb,non⟩⟩))
  rw [ownAt,Q.lane.agree _ cut] at hj
  simp only [Option.bind_some] at hj
  rcases (Q.walk.path.at_step (Nat.zero_le i) (cut.trans_le Q.lane.before)).2 with silent|hr
  · rw [silent] at hj; cases k <;> cases hj
  obtain ⟨st,hs,hit⟩ := Option.bind_eq_some_iff.mp hj
  have bad : ¬Chunk.Raw.Local t (Q.lane.recd i) := fun h => non (h ⟨ls,op⟩
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hit⟩) hw b hb)
  obtain ⟨hz,eq,record⟩ := Trace.external Q.fit ((H.thread_lt t).2.2 ht).2 hr bad
  rw [record] at hj
  cases k <;> cases j <;> simp [tokenWrite,wordWrite] at hj
  obtain ⟨rfl,rfl⟩ := hj
  subst i
  refine ⟨hz,he,?_⟩
  rw [Q.lane.agree _ cut,record]
  exact ⟨_,rfl⟩

open private direct kind from Kernels.SpeculativeTree.Exit in
theorem issued_global (hz : t.2.2.val = 0) {q k} (he : H.X.ev e = .own t q k .exit) :
    let x := calls (t.1.val/3)
    ∃ w, H.Stored w t ((P.atThread t ht).d.outputAt x t) .predict (row x t.2.1.val)
      (result x t.2.1.val) := by
  intro x
  let Q := P.atThread t ht
  obtain ⟨i,rfl,hi,_,rfl,_⟩ := H.exit_pos he
  have cut := ok t ht he (.inr (.inl rfl))
  have record := Option.some.inj ((Q.lane.agree _ cut).symm.trans hi)
  have bound := cut.trans_le Q.lane.before
  have step := Q.lane.next i (Q.walk.path.at_step (Nat.zero_le _) bound).1
  obtain ⟨hn,hu⟩ := direct H t
  rcases kind hn hu step with common|⟨_,dead⟩
  · rw [record] at common
    exact ((by decide : true ≠ false) (common _ List.mem_cons_self _ List.mem_cons_self)).elim
  have end' : i+1 = (Q.d.plan x t).count := by
    apply (show i+1 ≤ (Q.d.plan x t).count from bound).eq_or_lt.resolve_right
    exact fun lt => (Q.walk.path.at_step (Nat.zero_le _) lt).1 dead
  have lt : Q.d.outputAt x t < i := by
    have := Q.d.output_lt x hz
    omega
  have seen := Q.walk.path.record (Q.d.output x hz)
  have ho : ownAt H.runs t (Q.d.outputAt x t) 0 0 = some
    (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t .predict
      (4*row x t.2.1.val) 4,.write .weak (result x t.2.1.val)⟩) :=
    by rw [ownAt,Q.lane.agree _ (lt.trans cut),seen.2.2]; rfl
  exact H.earlier he (.inl lt) ho

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.seen_global
#print axioms Lachesis.SpeculativeTree.Fine.issued_global
