import Kernels.FA4Backward.Main.ReductionOrdered
import Kernels.FA4Backward.Main.LifeOpen

/-! # Coverage and protection for the dQ ring -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


theorem Accessed.data (a : Accessed D H pos x) : H.X.Data x := by
  rcases a with ⟨_,_,_,w⟩|⟨_,_,r⟩
  · obtain ⟨_,_,_,ev⟩ := w.event
    exact Data.write ev
  obtain ⟨_,_,_,ev⟩ := r.event
  exact Data.unit_read ev

theorem Accessed.origin (a : Accessed D H pos x) (h : H.X.In x (some 1,sm c p)) :
    H.X.originCta x = H.X.home (some 1,sm c p) := by
  rw [Life.home_shared]
  rcases a with ⟨t,n,j,w⟩|⟨t,n,r⟩
  · obtain ⟨_,_,_,ev⟩ := w.event
    rw [Life.origin w.active (e:=x) ⟨_,_,_,ev,.inl rfl⟩,(w.page h).1.home]
  obtain ⟨_,_,iss,ev⟩ := r.event
  have eq := Life.origin r.active (e:=x) ⟨_,_,_,iss,.inr (by rw [issueOf,ev])⟩
  rw [eq,(r.page h).home]

theorem Accessed.number (a : Accessed D H pos x) (wr : H.X.Writes x) :
    ∃ n, H.X.wv x = .num n := by
  obtain ⟨_,_,_,w⟩ := a.writer wr
  obtain ⟨_,_,v,ev⟩ := w.event
  exact ⟨v,by rw [wv,acc?,ev]; rfl⟩

theorem Accessed.cover (a : Accessed D H pos x) (path : Evidence D H pos)
    (hit : H.X.In x (some 1,sm c p)) (rd : H.X.Reads x) :
    ∃ y, Accessed D H pos y ∧ H.X.Writes y ∧ H.X.In y (some 1,sm c p) ∧
      y ≠ x ∧ H.X.Cause y x := by
  rcases a with ⟨_,_,_,w⟩|⟨_,_,r⟩
  · obtain ⟨_,_,_,ev⟩ := w.event
    simp [Exec.Reads,acc?,ev,Op.reads] at rd
  obtain ⟨_,_,y,w,here⟩ := r.cover path hit
  refine ⟨y,.inl ⟨_,_,_,w⟩,w.writes,here,?_,r.from_store path w hit here le_rfl⟩
  obtain ⟨_,_,_,wr⟩ := w.event
  obtain ⟨_,_,_,read⟩ := r.event
  rintro rfl
  rw [wr] at read
  cases read

theorem query_safe {done : Prop} (path : Evidence D H pos) (large : 215040 ≤ p) :
    H.X.Protected (some 1,sm c p) done :=
  Protected.of_data (T:=Accessed D H pos) H.ok (fun ni _ => classify path large ni)
    (fun _ _ => Port.unused (c:=c) (p:=p) (mem_sharedBytes.mpr ⟨0,by decide,rfl⟩))
    Accessed.data Accessed.origin Accessed.number
    (fun a b hx hy wr ne _ => a.order b path wr hx hy ne)
    (fun a => a.cover path)

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.query_safe
