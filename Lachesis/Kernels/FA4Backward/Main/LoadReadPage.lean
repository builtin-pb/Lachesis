import Kernels.FA4Backward.Main.LoadReadWriter
import Kernels.FA4Backward.Handoff

/-! # Shared proxy common to a refill and a tensor read

The barrier word can be remote. The data, however, have one home,
the CTA doing the copy. Use any overlapping byte to witness the
nonempty footprint when determining the proxy. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open FA4Causal (sm sm_eq)

structure Page (H : History S) (c : Nat) (x : H.E) : Prop where
  proxy : H.X.proxy x = .async
  cta : H.X.ctaOf x = (1,c)
  address : H.X.address x = some 0
  shared : ∀ l, H.X.In x l → H.X.space l = .shared ∧ H.X.home l = (1,c)

theorem page_unit {c : Nat} {l : Place} {e : Lachesis.Access Place H.E .unit} (D : Setup S)
    (own : H.X.ev x = .own u (u,n) 0 (.issue op))
    (ev : H.X.ev y = .unit x e)
    (kind : op.asyncProxy = true)
    (dom : ∀ l ∈ e.fp, ∃ p, l = (some 1,sm c p)) (live : H.X.In y l)
    (numeric : e.op.obj = false) (plain : ∀ b, e.op.operand? ≠ some (.map b)) :
    Page H c y := by
  have ident := shared_identity S (ls:=e.fp) (fun b h => ⟨c,dom b h⟩)
  rw [In,fp_unit ev,ident] at live
  obtain ⟨ct,ad,nt⟩ := shared_unit D own ev dom (List.ne_nil_of_mem live)
  refine ⟨proxy_async ev numeric (by rw [asyncOp,own]) kind nt plain,ct,ad,?_⟩
  intro l hit
  rw [In,fp_unit ev,ident] at hit
  obtain ⟨p,rfl⟩ := dom _ hit
  refine ⟨shared_space D H c p,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [home]
  simp [sm_eq,Launches.prog,Loc.home]

theorem Writer.page (w : Writer D H pos u a i j y) (all : S.prog.Executes H.runs H.X)
    {l : Place} (live : H.X.In y l) :
    Page H (block u) y := by
  obtain ⟨_,_,hr,own,part⟩ := w.event
  obtain ⟨b,ev,num,map,inside⟩ := tile_body all hr own part w.writes w.numeric
  refine page_unit D own ev rfl ?_ live num (by simp [map])
  intro l hit
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp (inside _ hit)
  exact ⟨_,eq.symm⟩

theorem mma_page {l : Place} {rows : Nat} {g : Nat → Nat → Nat → Nat} (ht : Active D t)
    (rank : block u = block t+h)
    (own : H.X.ev x = .own t (t,n) 0 (.issue op)) (kind : op.asyncProxy = true)
    (read : H.X.ev y = .unit x ⟨sharedFp t h rows g,.read .weak (.feed .src) v⟩)
    (live : H.X.In y l) :
    Page H (block u) y := by
  refine page_unit D own read kind ?_ live rfl (by simp [Op.operand?])
  intro l hit
  obtain ⟨i,_,j,_,k,_,rfl⟩ := mem_sharedFp.mp hit
  exact ⟨g i j k,by rw [ht.launch,rank]⟩

theorem Page.overwrite {o : H.E} {c : Nat} (left : Page H c x) (right : Page H c y)
    (diff : x ≠ y) (chain : H.X.ReportedTo x o) (last : H.X.IssueEdge o y) : H.X.Cause x y :=
  .inl ((chain.base last.1 last.2).one_proxy diff (left.proxy.trans right.proxy.symm)
    (.inr (left.cta.trans right.cta.symm)) (left.address.trans right.address.symm))

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.page
