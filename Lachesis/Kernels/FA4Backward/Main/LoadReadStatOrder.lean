import Kernels.FA4Backward.Handoff
import Kernels.FA4Backward.Main.LoadReadStatGate

/-! # Statistics pages may be reused only after all their consumers -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


theorem StatFill.page (w : StatFill D H pos u z j y) (all : S.prog.Executes H.runs H.X)
    {l : Place} (live : H.X.In y l) : Page H (block u) y := by
  obtain ⟨_,_,_,_,own,ev⟩ := w.body all
  refine page_unit D own ev rfl ?_ live rfl (by simp [Op.operand?])
  intro l mem
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp mem
  exact ⟨_,eq.symm⟩

theorem StatFill.overwrite (a : StatFill D H pos t z i x) (w : StatFill D H pos u z j y)
    (path : Evidence D H pos) (same : block t = block u)
    {l : Place} (hx : H.X.In x l) (hy : H.X.In y l) (ne : x ≠ y) (lt : i < j) :
    H.X.Cause x y := by
  obtain ⟨b,_,_,_,issue,copy⟩ := w.body path.runs
  obtain ⟨v,e,r,hv,cta,role,lane0,turn,rel,_,_,left,right⟩ := w.release path lt issue
  have localEq : z.localWord = true := by rcases w.kind with rfl|rfl <;> rfl
  have hw : 4 ≤ warp v ∧ warp v < 12 := by omega
  have back := Feed.release_ticket hv hw lane0 turn localEq
  rw [show warp v-4 = 0 by omega] at back
  have earlier : z.pollAt false D v i < z.sendAt false D v i 0 := by
    unfold Feed.pollAt Feed.sendAt
    apply Nat.add_lt_add_left
    exact back.bounds.1
  obtain ⟨q,_,wait,ask⟩ := stat_wait path hv hw turn w.kind rel earlier
  obtain ⟨o,d,s,r',hr,own,_,cp,sig,pay⟩ := a.signal path
  have eq := same.trans cta.symm
  rw [eq] at sig pay
  obtain ⟨obs,_,sync⟩ := completion hv rfl own sig wait path.proto pay ask i.lt_succ_self
  have recv := copy_heard H.ok (x:=x) ⟨a.numeric,by rw [issueOf,cp]⟩ sig ⟨obs,sync⟩
  have before := CausalPo.ordinary (H.po wait rel (.inl ((path.emb hv).mono earlier)))
    (by simp [tcgen05,wait]) (by simp [tcgen05,rel])
  have page := a.page path.runs hx
  rw [same] at page
  exact page.overwrite (w.page path.runs hy) ne (recv.trans (before.base.trans (left.trans right)))
    ⟨w.numeric,by rw [issueOf,copy]⟩

theorem StatUse.before_fill (r : StatUse D H pos t z i x) (w : StatFill D H pos u z j y)
    (path : Evidence D H pos) (same : block t = block u) {l : Place} (hy : H.X.In y l)
    (lt : i < j) : H.X.Cause x y := by
  obtain ⟨b,_,_,_,issue,copy⟩ := w.body path.runs
  obtain ⟨a,e,h,ha,cta,role,lane0,turn,rel,f,cut,edge,out⟩ := w.release path lt issue
  have before := stat_bridge path r ha (same.trans cta.symm) role lane0 turn rel
  obtain ⟨n,l,p,_,_,_,posL,_,_,read⟩ := r.read
  have tail : H.X.IssueEdge b y := ⟨w.numeric,by rw [issueOf,copy]⟩
  have page := w.page path.runs hy
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  have atFence : H.X.ctaOf f = (1,block u) := by
    rw [ctaOf_own cut,ct]
    exact Prod.ext w.ticket.active.launch rfl
  refine .inl (.cross ?_ (BasePath.reach (before.trans edge)) (.inl (proxy_own read))
    (.inr (.shared cut page.proxy (page.cta.trans atFence.symm) (by rw [atFence]; exact page.shared)))
    (out.trans tail.base) ?_)
  · rintro rfl; cases page.proxy.symm.trans (proxy_own read)
  rw [page.address,Exec.address_own read]
  cases l
  · omega
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact Launches.address_own (by simp [sm_eq]) _

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.StatFill.overwrite
#print axioms Lachesis.Backward.Main.Load.StatUse.before_fill
