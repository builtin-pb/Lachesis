import Kernels.SpeculativeTree.ChunkFetchVisit

/-! # Ordering two visits to a shared cell -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
    {P : Plans H} {e a : H.E} {t u : S.Thread} {ht : t.1.val%3 = 2} {hu : u.1.val%3 = 2}
    {i k j m : Nat} {d f : Cell} {op op' : Op Empty .thread}

private theorem outlet {x y p} (h : Out x t y p d op) :
    (∃ v, op = .write .weak v ∧ Put x t.2.1.val y p d v ∧ p ≠ 8) ∨
    (p = 8 ∧ d = .word 2048 ∧ ∃ z old, op = .rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.min 32 true)) [z] 4) (some .ret) old) := by
  cases h with
  | plain h _ => exact .inl ⟨_,rfl,h,by cases h <;> decide⟩
  | minimum => exact .inr ⟨rfl,rfl,_,_,rfl⟩

namespace Visit
variable (r : Visit P e t ht i k d op) (z : Visit P a u hu j m d op')
include r

theorem valid : d.Valid :=
  r.action.elim (fun h => h.valid) (fun h => h.2.valid)

theorem not_tc : H.X.tcgen05 e = false := by
  rcases r.action with h|⟨⟨_,rfl⟩,_⟩
  · exact h.not_tc r.ev
  rw [tcgen05,r.ev]

theorem generic : H.X.proxy e = .generic := by
  rcases r.action with h|⟨⟨_,rfl⟩,_⟩
  · rcases outlet h with ⟨_,rfl,_⟩ | ⟨_,_,_,_,rfl⟩ <;> rw [proxy,r.ev]
  rw [proxy,r.ev]

theorem out (hw : H.X.Writes e) :
    Out (calls (t.1.val/3)) t (P.atThread t ht).d.y (H.barIndex t i) d op := by
  rcases r.action with h|⟨⟨_,rfl⟩,_⟩
  · exact h
  rw [Exec.Writes,acc?,r.ev] at hw
  contradiction

theorem numeric (full : Complete P) (hw : H.X.Writes e) :
    ∃ v, H.X.wv e = .num v := by
  rcases outlet (r.out hw) with ⟨v,rfl,_⟩ | ⟨_,rfl,q,_,rfl⟩
  · exact ⟨v,by rw [wv,acc?,r.ev];rfl⟩
  exact (full.onIndex t).numeric ht (i:=q) ⟨_,_,_,_,r.ev⟩

theorem prior (hr : H.X.Reads e) :
    ∃ s < H.barIndex t i, ∃ v,
      Put (calls (t.1.val/3)) t.2.1.val (P.atThread t ht).d.y s d v := by
  rcases r.action with h|h
  · have reads (o : Op Empty .thread) : (o.mapR (Empty.elim : Empty → H.E)).reads = o.reads := by
      cases o <;> rfl
    exact h.reads (by simpa [Exec.Reads,acc?,r.ev,reads] using hr)
  exact h.2.source

include z

theorem earlier (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : H.barIndex t i < H.barIndex u j) : H.X.Cause e a :=
  H.bar_cause r.ev z.ev hk hc lt r.no r.not_tc z.not_tc r.generic z.generic
    (by simp [Exec.address,r.ev,z.ev,Ev.fp,Cell.eq hk hc])

theorem simultaneous (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (eq : H.barIndex t i = H.barIndex u j) (hw : H.X.Writes e) :
    H.X.AtomicWith e a ∨ H.X.SameWrite e a := by
  have out := r.out hw
  have same := Cell.eq hk hc d
  rcases z.action with send|⟨_,need⟩
  · rcases outlet out with ⟨v,rfl,p,lt⟩|⟨le,rfl,w,_,rfl⟩ <;>
      rcases outlet send with ⟨v',rfl,p',lt'⟩|⟨le',hd,w',_,rfl⟩
    · have unif := P.uniform ht hu hk hc
      rw [unif,eq,hc,congrArg Fin.val hk] at p
      obtain rfl := p.unique p' rfl
      right
      refine ⟨⟨hw,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
      · rw [Exec.Reads,acc?,r.ev]; exact Bool.false_ne_true
      · rw [Exec.Writes,acc?,z.ev];rfl
      · rw [Exec.Reads,acc?,z.ev]; exact Bool.false_ne_true
      · rw [Cell.mapped r.ev,Cell.mapped z.ev,same]
      · rw [wv,wv,acc?,acc?,r.ev,z.ev];rfl
      · rw [wv,acc?,r.ev];rfl
    · exact (lt (eq.trans le')).elim
    · exact (lt' (eq.symm.trans le)).elim
    have x : H.MinAction u e w := ⟨_,_,_,_,by rw [r.ev,same];rfl⟩
    exact .inl (x.atomic (j:=w') ⟨_,_,_,_,z.ev⟩)
  rw [eq,congrArg Fin.val hk] at out
  have sameThread : t = u := AllReduce.thread_ext (congrArg Fin.val hk) hc (need.sync hc out)
  subst u
  exact .inl (synced r.ev z.ev r.generic z.generic)

end Visit
end Lachesis.SpeculativeTree.Fine
