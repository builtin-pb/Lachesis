import Kernels.FA4Backward.Main.LoadReadBounds
import Kernels.FA4Backward.Main.LoadReadCover
import Kernels.FA4Backward.Main.LoadReadBridge
import Kernels.FA4Backward.Main.LoadReadEffect

/-! # Actual vector or scalar read of a statistics page -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


structure StatUse (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (z : Feed) (i : Nat) (x : H.E) : Prop where
  active : Active D t
  role : 4 ≤ warp t ∧ warp t < 12
  turn : i < work D t
  kind : z = .log ∨ z = .dot
  read : ∃ n l j v,
    z.pollAt false D t i < n ∧ n+1 < Compute.stage3 D t i (statGate z) ∧
    0 < l ∧ statBase z ≤ j ∧ j+l ≤ statBase z+512 ∧
    H.X.ev x = .own t (t,pos t n) 0 (.acc ⟨sharedBytes (block t) j l,.read .weak .ret v⟩)

theorem StatUse.region (read : StatUse D H pos t z i x)
    (hit : H.X.In x (some 1,sm c p)) :
    block t = c ∧ statBase z ≤ p ∧ p < statBase z+512 ∧ StatsByte p := by
  obtain ⟨_,l,_,_,_,_,_,lo,hi,own⟩ := read.read
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ l)] at hit
  obtain ⟨j,hj,eq⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at eq
  unfold StatsByte
  unfold statBase at lo hi ⊢
  split_ifs at lo hi ⊢ <;> omega

theorem use_of_stat {a : Act} (ht : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (entry : (Compute.iteration D t i)[j]? = some a)
    (form : shape t a m r) (hr : (H.runs t)[pos t ((statBook D t).baseAt i+j)]? = some r)
    (here : AtIssue H t (pos t ((statBook D t).baseAt i+j)) x)
    (zone : TileByte p ∨ 214016 ≤ p) (live : H.X.In x (some 1,sm c p)) :
    ∃ z, StatUse D H pos t z i x := by
  obtain ⟨b,⟨g,hg,k,hk,rfl⟩,lo,up⟩ := stat_sites entry form hr here zone live
  obtain ⟨fp,mem,v,own⟩ := stats_read form hr here
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  have bound := List.mem_range.mp hy
  refine ⟨slotFeed b,ht,hw,hi,by cases b <;> simp [slotFeed],_,
    Compute.Stats.laneWidth b,_,v,lo,up,?_,?_,?_,own⟩
  all_goals cases b <;>
    simp [Compute.Stats.laneWidth,Compute.Stats.count,Compute.Stats.loc,Compute.Stats.start,
      Compute.Stats.off,Final.group,statBase,slotFeed] at bound ⊢ <;> omega

theorem stat_wait (path : Evidence D H pos) (ht : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (kind : z = .log ∨ z = .dot)
    (own : H.X.ev x = .own t (t,pos t n) 0 d) (lt : z.pollAt false D t i < n) :
    ∃ q v, H.X.ev q = .own t (t,pos t (z.pollAt false D t i)) 1
      (.acc ⟨sharedBytes (block t) z.ready 8,
        .read (.strong .acquire .cta) (.wait (.parity ((i+1)%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block t) z.ready) (i+1) q := by
  have role : z.roleOf false t := by rcases kind with rfl|rfl <;> exact hw
  have valid : z.Valid false (work D t) i := ⟨hi,by rcases kind with rfl|rfl <;> nofun⟩
  have earlier := (path.emb ht).mono lt
  obtain ⟨r,m,hr,form,_⟩ := (path.emb ht).prior (i:=pos t n)
    ⟨x,0,_,own⟩ earlier (Feed.poll_get ht role valid)
  obtain ⟨u,rfl⟩ := form.1.1
  have scope : z.testScope false t = .cta := by rcases kind with rfl|rfl <;> rfl
  rw [scope] at hr
  obtain ⟨q,ev⟩ := H.earlier own (n:=1) (j:=0)
    (z:=.acc ⟨sharedBytes (block t) z.ready 8,
      .read (.strong .acquire .cta) (.wait (.parity ((i+1)%2 == 0))) (u.own 1)⟩)
    (.inl earlier) (by rw [ownAt,hr]; rfl)
  exact ⟨q,u.own 1,ev,.inl (.inl ⟨t,z,false,i,u.own 1,ht,role,valid,rfl,rfl,by rw [scope]; exact ev⟩)⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.use_of_stat
