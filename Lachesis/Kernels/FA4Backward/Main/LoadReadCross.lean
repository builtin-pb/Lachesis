import Kernels.FA4Backward.Main.LoadReadNotify
import Kernels.FA4Backward.Main.LoadReadPage

/-! # Passing from the asynchronous proxy to the epilogue's ordinary stores

An MMA can read the other CTA's copy. The proxy fence must be at
the *data* CTA and is not the fence of the issuing lane. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

variable {d : Grad} {s port : Nat}

theorem Spill.before_store (w : Spill D H pos u d s k y)
    (path : Evidence D H pos) (early : j < Final.waitAt D u .v+3)
    (wait : H.X.ev q = .own u (u,pos u j) 1
      (.acc ⟨sharedBytes (block u) port 8,
        .read (.strong .acquire .cluster) (.wait (.parity false)) v⟩)) :
    ∃ f, H.X.ev f = .own u (u,pos u (Final.waitAt D u .v+3)) 0
        (.fence (.proxy (.sp .shared))) ∧
      H.X.ctaOf f = (1,block u) ∧ H.X.BasePath q f ∧ H.X.BasePath f y := by
  have earlier := (path.emb w.active).mono early
  have upper := (path.emb w.active).mono w.past_proxy
  obtain ⟨_,_,_,own⟩ := w.event
  obtain ⟨r,m,hr,form,_⟩ := (path.emb w.active).prior (i:=pos u (spillAt D u d s k))
    ⟨y,0,_,own⟩ upper (Final.proxy_at D w.role)
  obtain rfl := form.1.1
  obtain ⟨f,hf⟩ := H.earlier own (n:=0) (j:=0) (z:=.fence (.proxy (.sp .shared)))
    (.inl upper) (by rw [ownAt,hr]; rfl)
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  exact ⟨f,hf,by rw [ctaOf_own hf,ct]; exact Prod.ext w.active.launch rfl,
    (CausalPo.ordinary (H.po wait hf (.inl earlier))
      (by simp [tcgen05,wait]) (by simp [tcgen05,hf])).base,
    (CausalPo.ordinary (H.po hf own (.inl upper))
      (by simp [tcgen05,hf]) (by simp [tcgen05,own])).base⟩

theorem Spill.cross (w : Spill D H pos u d s k y)
    (path : Evidence D H pos) (early : j < Final.waitAt D u .v+3)
    (wait : H.X.ev q = .own u (u,pos u j) 1
      (.acc ⟨sharedBytes (block u) port 8,
        .read (.strong .acquire .cluster) (.wait (.parity false)) v⟩))
    (page : Page H (block u) x) (prior : H.X.ReportedTo x q) : H.X.ProxyPreserved x y := by
  obtain ⟨f,hf,ct,left,right⟩ := w.before_store path early wait
  obtain ⟨_,_,_,own⟩ := w.event
  obtain ⟨e,done,edge⟩ := prior.trans left
  have earlier := done.reach.path edge
  have ne : x ≠ y := by
    rintro rfl
    cases page.proxy.symm.trans (proxy_own own)
  have addr : H.X.address y = some 0 := by
    rw [Exec.address_own own]
    simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
    exact Launches.address_own (by simp [FA4Causal.sm_eq]) _
  refine .cross ne earlier (.inr (.inl ?_)) (.inl (proxy_own own))
    right (page.address.trans addr.symm)
  exact .shared hf page.proxy (page.cta.trans ct.symm) (by rw [ct]; exact page.shared)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Spill.cross
