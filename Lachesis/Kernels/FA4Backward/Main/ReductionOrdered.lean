import Kernels.FA4Backward.Main.ReductionArea
import Kernels.FA4Backward.Main.ReductionReuse

/-! # Order for every pair of overlapping accesses involving a store -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


def Accessed (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) (x : H.E) :=
  (∃ t n j, Store D H pos t n j x) ∨ (∃ t n, Copy D H pos t n x)

theorem classify (path : Evidence D H pos) (large : 215040 ≤ p)
    (ni : ¬ H.X.IsInit x) (hi : H.X.In x (some 1,sm c p)) :
    Accessed D H pos x := by
  obtain ⟨t,i,a,m,r,h,hw,member,hr,form,here⟩ := locate path large ni hi
  cases member with
  | @store n j hn hj =>
    obtain ⟨_,rfl⟩ := form.1
    obtain ⟨s,k,e,he,own⟩ := here.direct hr rfl
    rcases s with _|s
    · simp only [Reduce.spill,AllReduce.writeVec,List.getElem?_cons_zero,Option.bind_some] at he
      obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? he)
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
      exact .inl ⟨t,n,j,h,hw,hn,hj,l,List.mem_range.mp hl,_,own⟩
    simp [Reduce.spill,AllReduce.writeVec] at he
  | @bulk n hn role el =>
    obtain ⟨_,rfl⟩ := form.1
    obtain ⟨o,own,ev⟩ := Load.reduce_read hr here hi
    exact .inr ⟨t,n,h,role,el,hn,o,_,own,ev⟩

theorem Accessed.writer (a : Accessed D H pos x) (wr : H.X.Writes x) :
    ∃ t n j, Store D H pos t n j x := by
  rcases a with w|⟨_,_,r⟩
  · exact w
  obtain ⟨_,_,_,ev⟩ := r.event
  simp [Writes,acc?,ev,Op.writes] at wr

theorem Accessed.order (a : Accessed D H pos x) (b : Accessed D H pos y)
    (path : Evidence D H pos) (wr : H.X.Writes x)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) (ne : x ≠ y) :
    H.X.Cause x y ∨ H.X.Cause y x := by
  obtain ⟨t,n,j,w⟩ := a.writer wr
  rcases b with ⟨u,m,k,f⟩|⟨u,m,r⟩
  · rcases lt_trichotomy n m with lt|eq|lt
    · exact .inl (w.order path f hx hy lt)
    · obtain ⟨rfl,rfl,_⟩ := w.meet_store f hx hy
      subst m
      exact (ne (w.unique f path hx hy)).elim
    exact .inr (f.order path w hy hx lt)
  rcases (show n ≤ m ∨ m < n by omega) with le|lt
  · exact .inl (r.from_store path w hy hx le)
  exact .inr (r.reuse path w hy hx lt)

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.Accessed.order
