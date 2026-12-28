import Kernels.FA4Backward.Main.TensorVisit
import Kernels.FA4Backward.Main.ForwardTransfer
import Kernels.FA4Backward.Main.ForwardSites

/-! # The cell operation behind each allocation message

The even allocator puts a nonzero byte after its grant. The odd
allocator must see precisely such a write. Joins carries only the
grant through this relaxed handoff. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Forward Named

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {H : History S} {f g q e : H.E} {i j n k c : Nat} {pos : S.Thread → Nat → Nat}
  {b : BarId} {x : Ev Place}


open Alloc

theorem cells_stage (gnt : Handle.Grant H t i) (lead : lane t = 0)
    (even : block t%2 = 0) :
    ∃ b v, ownAt H.runs t i 3 0 = some
      (.acc ⟨cells (block t) ++ cells (block t+1),.rmw .weak (.alloc b 16) none v⟩) := by
  obtain ⟨m,r,hr,h,ok⟩ := gnt
  obtain ⟨u,p,_,rr⟩ := passed (grant_clean t m) h ok
  refine ⟨p.num 0,u.own 4,?_⟩
  rw [ownAt,hr,rr]
  simp only [Alloc.grant,lead,even,↓reduceIte]
  rfl

theorem even_handoff (gnt : Handle.Grant H t i) (lead : lane t = 0)
    (even : block t%2 = 0)
    (write : H.X.ev e = .own t (t,i) k
      (.acc ⟨[hand (block t)],.write (.strong .relaxed .cluster) n⟩))
    (lt : 2 < k) : 3 < k := by
  by_contra bad
  have eq : k = 3 := by omega
  subst k
  obtain ⟨z,j,eq,atJ⟩ := H.own write
  obtain rfl : z = i := (Prod.mk.inj eq).2.symm
  obtain ⟨m,r,hr,h,ok⟩ := gnt
  obtain ⟨u,p,_,rr⟩ := passed (grant_clean t m) h ok
  cases j <;> simp [ownAt,hr,rr,Alloc.grant,lead,even,syncEvs] at atJ

theorem message
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ok : H.Sound) {v : Val}
    (read : H.X.ev e = .own t (t,i) k
      (.acc ⟨[hand (block t)],.read (.strong .relaxed .cluster)
        (.wait (.cmp .ne 8 false 0 false)) v⟩))
    (after : H.X.po e q) :
    ∃ g, GrantCells D H pos (block t) g ∧ H.X.Joins g q := by
  have ev := Handle.handEvents D ok (block t)
  obtain ⟨w,hw,hl,nw,nz,rf⟩ := nonzero (Handle.census D ok) D read
  have fp : H.X.fp e = [hand (block t)] := by rw [fp_own read]; rfl
  have hit : H.X.In e (hand (block t)) := by simp [In,fp]
  have hop : H.X.Hop w e := by
    refine ⟨⟨⟨_,rf⟩,?_⟩,ev.strong D nw ?_ hl hit⟩
    · intro l h
      obtain rfl : l = hand (block t) := by simpa [In,fp] using h
      exact rf
    rintro ⟨_,_,no⟩
    rw [read] at no
    contradiction
  obtain ⟨u,j,b,y,ht,write,gnt⟩ := ev w nw hl
  have hu : Active D u := ⟨ht⟩
  obtain ⟨hw12,rfl⟩ := grant_position (emb u hu) ⟨_,_,_,write⟩ gnt
  obtain ⟨lead,same,⟨_,_,rfl,_⟩|⟨n,rfl,lt,odd⟩⟩ := hand_event gnt write hl
  · simp [Writes,acc?,write,Op.writes] at hw
  have even : block u%2 = 0 := by
    by_contra no
    exact nz (by simp [wv,acc?,write,odd (by omega)])
  have early := even_handoff gnt lead even write lt
  obtain ⟨s,v',stage⟩ := cells_stage gnt lead even
  obtain ⟨g,hg⟩ := H.earlier write (.inr ⟨rfl,early⟩) stage
  have ct : block t-block t%2 = block u-block u%2 := Loc.hand.inj (Prod.mk.inj same).2
  refine ⟨g,⟨u,hu,hw12,lead,by omega,s,v',hg⟩,?_,e,after,w,hop,u,_,3,b,_,_,hg,write,early⟩
  simp [upd?,acc?,hg]

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.message
