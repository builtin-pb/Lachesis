import Kernels.SpeculativeTree.FinalTail
import Kernels.SpeculativeTree.FinalFrame

/-! # Every issued global store in final has its address in predictions -/
namespace Lachesis.SpeculativeTree.Last
open Front Exec Lachesis.Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}

namespace Raw
variable (H : History S programs n calls) (ht : t.1.val%3 = 2)
  {s z : State} {rs : List Record} {r : Record} {i w : Nat}

private theorem kept {x : Batch} (h : Knows s (location x t w))
    (eq : ∀ i ≤ 27, z.regs i = s.regs i) : Knows z (location x t w) := by
  intro i v hv
  have hi : i ≤ 27 := by
    by_contra hn
    have ne : ∀ n ≤ 27, (i == n) = false := by intro n h; simp [show i ≠ n by omega]
    simp only [location,List.lookup_cons,ne 10 (by decide),ne 15 (by decide),ne 27 (by decide)] at hv
    contradiction
  rw [eq _ hi]; exact h hv

include H ht in
theorem suffix (pc : reach t s) (kn : Knows s (location (calls (t.1.val/3)) t w))
    (run : Issues (S.prog.env t) s rs z)
    (hs : ∀ j ≤ i, ∀ u, rs[j]? = some u → Supplied (S:=S) t.1 u)
    (hr : rs[i]? = some r) : Bounded (calls (t.1.val/3)) t r := by
  induction rs generalizing s i with
  | nil => simp at hr
  | cons v rs ih =>
    rcases pc with ⟨lo,hi⟩|he
    · rcases hi.lt_or_eq with lt|eq
      · obtain ⟨u,step,rest⟩ := run
        obtain ⟨hlocal,hp,keep⟩ := next (H.final_text ht) lo lt step
        cases i with
        | zero =>
          cases hr
          exact Local.bounded hlocal
        | succ i =>
          exact ih hp (kept kn keep) rest (fun j hj => hs (j+1) (Nat.succ_le_succ hj)) hr
      · exact tail H ht eq kn run hs hr
    · obtain ⟨_,hv,_⟩ := run
      exact (live hv (by rw [Exited,he,List.getElem?_eq_none (by omega)])).elim

private theorem bounded {H : History S programs n calls} (ht : t.1.val%3 = 2)
    {e : H.E} {k y} (he : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    Bounded (calls (t.1.val/3)) t r := by
  rcases initial ht he hr with clear|⟨s,z,v,pc,kn,hi,run⟩
  · exact Local.bounded clear
  refine suffix H ht (i:=i-28) (.inl ⟨pc.ge,pc.le.trans (by decide)⟩) kn run ?_ ?_
  · intro j hj u hu
    rw [List.getElem?_drop] at hu
    exact Chunk.Raw.supplied_before he (by omega) hu
  · rw [List.getElem?_drop,Nat.add_sub_of_le hi,hr]

end Raw

open Raw

theorem write (H : History S programs n calls) (ht : t.1.val%3 = 2)
    {e : H.E} {q k op ls} (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩))
    (hw : op.writes) (hg : ∃ l ∈ H.X.fp e, H.X.space l = .global) :
    let x := calls (t.1.val/3)
    ∃ a i, (a = Tensor.predict) ∧ i < x.length a ∧
      ls = arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width := by
  obtain ⟨i,j,rfl,hm⟩ := H.own he
  simp only [ownAt,Option.bind_eq_some_iff] at hm
  obtain ⟨r,hr,st,hs,hj⟩ := hm
  rcases bounded ht he hr ⟨ls,op⟩
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) hw with h|h
  · obtain ⟨l,hl,hg⟩ := hg
    rw [fp_own he] at hl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
    obtain ⟨a,rfl,locality⟩ := h y hy
    rw [H.graph.space] at hg
    exact (locality ((Launches.space_byte t.1 a).symm.trans hg)).elim
  · exact h

#print axioms write
end Lachesis.SpeculativeTree.Last
