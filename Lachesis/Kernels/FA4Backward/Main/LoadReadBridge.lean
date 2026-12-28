import Kernels.FA4Backward.Main.LoadReadEvidence
import Kernels.FA4Backward.Main.LoadReadPage
import Kernels.FA4Backward.Main.NamedSync

/-! # Counted barrier synchronization for a reduction source

Use the release from a specified seat, in the same phase as the
consumer's return. All arguments are script ordinals, including
the action beyond the barrier that witnesses its return. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


variable {b : BarId} {d : Ev Place}

theorem Evidence.checked (path : Evidence D H pos)
    (ht : Active D t) (seat : Named.Seat t b)
    (tag : Named.Tag D t b i true)
    (own : H.X.ev x = .own t (t,pos t n) k d)
    (before : i < n) :
    ∃ q u v, H.X.ev q = .own t (t,pos t i) 3 (Named.waitFor (block t) b u v) ∧
      Named.Wait D H pos (.bar (block t) b) (Named.phase D t b i+1) q := by
  have lt := (path.emb ht).mono before
  obtain ⟨pc,hp⟩ := tag.2
  obtain ⟨r,m,hr,sh,reply⟩ := (path.emb ht).prior (i:=pos t n) ⟨x,k,d,own⟩ lt hp
  have vis : Named.Visit D H pos t b i true := ⟨tag,pc,m,r,hr,sh.1,reply _ rfl⟩
  obtain ⟨u,v,arr,test⟩ := vis.stages ht
  obtain ⟨q,hq⟩ := H.earlier own (.inl lt) test
  exact ⟨q,u,v,hq,t,i,u,v,ht,rfl,seat,vis,rfl,arr,hq⟩

theorem Evidence.publishes (path : Evidence D H pos)
    (ht : Active D t) (hu : Active D u) (cta : block t = block u)
    (ts : Named.Seat t b) (us : Named.Seat u b)
    (send : Named.Tag D t b i true) (test : Named.Tag D u b j true)
    (phase : Named.phase D t b i ≤ Named.phase D u b j)
    (own : H.X.ev x = .own u (u,pos u n) k d)
    (ordinary : H.X.tcgen05 x = false)
    (later : j < n) :
    ∃ a v, H.X.ev a = .own t (t,pos t i) 2 (Named.arrive (block u) b v) ∧
      H.X.BasePath a x := by
  obtain ⟨q,v,w,wait,hq⟩ := path.checked hu us test own later
  obtain ⟨a,r,ev,via⟩ := hq.from_tag send (Nat.lt_succ_of_le phase)
    path.proto plan.named_arr (.inr (.inr hq)) ht cta ts
  have edge := CausalPo.ordinary (H.po wait own (.inl ((path.emb hu).mono later)))
    (by simp [tcgen05,wait,Named.waitFor]) ordinary
  exact ⟨a,r,ev,via.trans edge.base⟩

theorem Evidence.prior_fixed (path : Evidence D H pos)
    (ht : Active D t) (own : H.X.ev x = .own t (t,pos t n) k d)
    {z : Ev Place} (hit : (Main.actions D t)[i]? = some (fixed ⟨[[z]],[]⟩))
    (lt : i < n) :
    ∃ e, H.X.ev e = .own t (t,pos t i) 0 z := by
  have earlier := (path.emb ht).mono lt
  obtain ⟨r,m,hr,form,_⟩ := (path.emb ht).prior (i:=pos t n) ⟨x,k,d,own⟩ earlier hit
  obtain rfl := form.1.1
  exact H.earlier own (n:=0) (j:=0) (z:=z) (.inl earlier) (by rw [ownAt,hr]; rfl)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.publishes
