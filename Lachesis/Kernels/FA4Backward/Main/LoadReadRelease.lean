import Kernels.FA4Backward.Main.LoadReadEvidence

/-! # The loader's full-word acquisition before a new transfer

The post-initial tensor arms and the +328 release all follow a
local test for the preceding full phase. Even a blocked prefix
which reached such an instruction has already returned that test. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 500000
set_option maxRecDepth 14000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n : Nat} {z : Feed}
  {x : H.E} {d : Ev Place}

theorem Evidence.previous_full (path : Evidence D H pos) (ht : Active D t) (hw : warp t = 13)
    (ok : z.Probe (work D t) i)
    (own : H.X.ev x = .own t (t,pos t n) 0 d)
    (plain : H.X.tcgen05 x = false) (before : z.probeAt D t i < n) :
    ∃ q v, H.X.ev q = .own t (t,pos t (z.probeAt D t i)) 1
      (.acc ⟨sharedBytes (block t) z.ready 8,
        .read (.strong .acquire .cluster) (.wait (.parity (i%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block t) z.ready) i q ∧ H.X.BasePath q x := by
  have earlier := (path.emb ht).mono before
  obtain ⟨_,_,hr,form,_⟩ := (path.emb ht).prior (i:=pos t n)
    ⟨x,0,_,own⟩ earlier (Feed.probe_get ht hw ok)
  obtain ⟨u,rfl⟩ := form.1.1
  obtain ⟨q,ev⟩ := H.earlier own (n:=1) (j:=0)
    (z:=.acc ⟨sharedBytes (block t) z.ready 8,
       .read (.strong .acquire .cluster) (.wait (.parity (i%2 == 0))) (u.own 1)⟩)
    (.inl earlier) (by rw [ownAt,hr]; rfl)
  exact ⟨q,u.own 1,ev,.inl (.inr ⟨t,z,u.own 1,ht,hw,ok,rfl,ev⟩),
    (CausalPo.ordinary (H.po ev own (.inl earlier)) (by simp [tcgen05,ev]) plain).base⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.previous_full
