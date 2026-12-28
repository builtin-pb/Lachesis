import Kernels.SpeculativeTree.Writer

/-! # Immutable inputs have only initialization as a source

No path through any of the three kernels can store into these views,
even on an issued prefix ending part way through a thread. -/
namespace Lachesis.SpeculativeTree
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
    {a : Tensor} {x : Batch}

theorem CanWrite.separate {g : Nat} (hw : CanWrite g a) :
    ¬InputView a ∧ a ≠ .finalCoin ∧ a ≠ .index := by
  cases a <;> simp [CanWrite,InputView] at hw ⊢

theorem initial_checks : Checks (Initial (S:=S) x t) := by
  intro r h
  by_contra bad
  apply h
  intro a i z y _ _ _ _ hr
  exact (bad ⟨_,_,hr⟩).elim

namespace History
variable (H : History S programs n calls) {e : H.E} {i z : Nat}

theorem immutable {q k s v}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) a.width,.read s .ret v⟩))
    (ha : InputView a ∨ a = .finalCoin ∨ a = .index)
    (hi : i < (calls (t.1.val/3)).length a)
    (hv : S.launches[t.1].ℓ.Holds ((calls (t.1.val/3)).addr a i) a.width z)
    (hz : z < 256^a.width) : v = .num z := by
  refine H.load_init he hi hv hz (H.read_from_init ?_)
  intro f hw hn ov
  have bound : a.width*i+a.width ≤ (calls (t.1.val/3)).bytes a := by
    rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  obtain ⟨_,_,_,_,_,can,_⟩ := H.writer_overlapping he bound hw hn ov
  obtain ⟨p,q,r⟩ := can.separate
  exact (ha.elim p (fun h => h.elim q r)).elim

namespace Prefix
variable {H : History S programs n calls}
  (P : H.Prefix t (Initial (S:=S) (calls (t.1.val/3)) t))

theorem walk_exact (ht : t.1.val%3 = 0) : P.Aligned := by
  apply P.walk_aligned ht initial_checks
  intro l v _ e he a i z y ha hi hz hv hr
  simp only [oneRead,wordRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at hr
  obtain ⟨rfl,rfl⟩ := hr
  exact H.immutable he (.inl ha) hi hv hz

end Prefix
end History
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.Prefix.walk_exact
