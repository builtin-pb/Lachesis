import Kernels.FA4SplitContext.Handoff
import Kernels.FA4SplitContext.CombineBranches

/-! # Where combine's two kinds of reads get their bytes

Count loads are ordinary thread operations, partial loads are made by the
unit. The publication is the same in both cases. Use the writer of that
physical byte, the stream start of the consuming thread, and the absence
of any intervening writer. The complete-run assumption is unnecessary.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec Flow

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {y i : H.E} {q : S.Thread × Nat} {k : Nat} {v : Val} {l : Option Nat × Loc}

include H in
theorem combine_text (ht : t.1.val = 2) :
    OfText (S.prog.env t) combine.line 567 (S.prog.env t).window := by
  have ds := H.ds
  simp only [programs,List.cons.injEq] at ds
  exact Combine.text H.launches ds.2.2.1.symm H.contract.stream.2.2 ht

private theorem take_published {u x addr n w j : Nat} {event}
    (head : H.X.ev i = .own t q k event) (start : event ≠ .asyncWait .start)
    (edge : y = i ∨ H.X.issueOf y = some i) (plain : H.X.Plain y)
    (nt : H.X.proxy y ≠ .tensormap) (reads : H.X.Reads y) (atY : H.X.In y l)
    (lt : u < t.1.val) (once : Once f.ℓ H.X (u,x) addr n w)
    (hj : j < n) (at_ : AtByte f.ℓ (addr+j) l)
    (store : ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    ∃ z, H.X.rf z l y ∧ ¬H.X.IsInit z ∧ H.X.ctaOf z = (u,x) := by
  obtain ⟨z,wz,iz,hz,who,only⟩ := once.writer hj at_
  obtain ⟨s,r,a',step,ev⟩ := store z wz iz hz
  have prev : H.X.thOf z = some s := by simp [thOf,ev]
  have hs : s.1.val = u := by
    obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
    rw [ctaOf_own ev,cta] at who
    exact congrArg Prod.fst who
  exact ⟨z,H.handoff prev (hs ▸ lt) head start edge plain nt reads atY wz hz iz only,iz,who⟩

theorem combine_count {ls : List (Option Nat × Loc)} {b d j : Nat}
    (rd : H.X.ev y = .own t q k (.acc ⟨ls,.read .weak .ret v⟩)) (ht : t.1.val = 2)
    (atY : H.X.In y l)
    (once : Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 d)
    (hj : j < 4) (at_ : AtByte f.ℓ (c.base .counts+4*b+j) l)
    (store : ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    (H.X.ctaOf y).1 ∈ [1,2] ∧ ∃ z, H.X.rf z l y ∧ ¬H.X.IsInit z ∧ H.X.ctaOf z = (0,0) := by
  obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
  constructor
  · rw [ctaOf_own rd,cta]
    change t.1.val ∈ [1,2]
    simp [ht]
  exact H.take_published rd (by simp) (.inl rfl) (by simp [Plain,tcgen05,issueOf,rd])
    (by simp [proxy,rd]) (by simp [Exec.Reads,acc?,rd,Op.reads,Op.mapR]) atY
    (by omega) once hj at_ store

/-- A single access to a vector has four independent 4-byte publications.
Apply this result with the publication for the component containing l. -/
theorem combine_handoff {ls : List (Option Nat × Loc)} {x addr w j : Nat}
    (issue : H.X.ev i = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit i ⟨ls,.read .weak (.feed .src) v⟩) (ht : t.1.val = 2)
    (global : ∀ l ∈ ls, H.X.space l = .global) (atY : H.X.In y l)
    (once : Once f.ℓ H.X (1,x) addr 4 w) (hj : j < 4) (at_ : AtByte f.ℓ (addr+j) l)
    (store : ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    (H.X.ctaOf y).1 = 2 ∧ ∃ z, H.X.rf z l y ∧ ¬H.X.IsInit z ∧ (H.X.ctaOf z).1 = 1 := by
  have plain : H.X.Plain y := by
    refine ⟨by simp [tcgen05,rd],?_⟩
    intro a' ha
    have eq : i = a' := by simpa [issueOf,rd] using ha
    subst a'
    exact ⟨by simp [tcgen05,issue,AsyncOp.tcgen05,AsyncOp.committed],
      by simp [obj,acc?,rd,Op.obj]⟩
  have nt : H.X.proxy y ≠ .tensormap := by
    simp [proxy,rd,Op.operand?,asyncOp,issue,AsyncOp.asyncProxy,AsyncOp.bulk,
      AsyncOp.tcgen05,AsyncOp.committed]
  obtain ⟨z,rf,ini,who⟩ := H.take_published issue (by simp) (.inr (by simp [issueOf,rd]))
    plain nt (by simp [Exec.Reads,acc?,rd,Op.reads]) atY (by omega) once hj at_ store
  refine ⟨?_,z,rf,ini,congrArg Prod.fst who⟩
  have none : ls.find? (H.X.space · = .shared) = none :=
    List.find?_eq_none.mpr fun g hg => by rw [global g hg]; simp
  obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
  rw [Exec.ctaOf,rd,show H.X.thOf y = some t by simp [thOf,rd,issue]]
  simp only [none,Option.map_none,Option.getD_none,cta]
  exact ht

end Lachesis.FA4SplitContext.History
