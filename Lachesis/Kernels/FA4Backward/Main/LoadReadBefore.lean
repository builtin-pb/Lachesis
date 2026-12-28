import Kernels.FA4Backward.Main.LoadReadSignal
import Kernels.FA4Backward.Main.LoadReadPrior

/-! # A resident TMA write published to one paired MMA read

Both units use the asynchronous proxy at the same CTA. The payload
path can include a restricted release and need only carry this write. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm)

set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {a : Tile} {y : Told} {l : Place}
    {o x s q f m r : H.E} {k n p b d h rows z : Nat}
    {v w : Val} {bit : Bool} {op : AsyncOp} {sc : Scope}
    {g : Nat → Nat → Nat → Nat}

theorem tile_body (all : S.prog.Executes H.runs H.X)
    (atSite : (H.runs u)[n]? = some (Tile.record D u a p b y))
    (own : H.X.ev o = .own u (u,n) 0 (.issue .bulkMb))
    (fromIssue : H.X.issueOf x = some o) (wr : H.X.Writes x) (obj : H.X.obj x = false) :
    ∃ e, H.X.ev x = .unit o e ∧ e.op.obj = false ∧ e.op.operand? = none ∧
       ∀ l ∈ e.fp, l ∈ sharedBytes (block u) p a.credit := by
  obtain ⟨e,ev⟩ := unitOf_some fromIssue
  unfold Tile.record at atSite
  obtain ⟨o',rd,cp,sg,z,_,read,copy,sig,zero,only,covers⟩ := tile_events all atSite
  have eq := only o _ own
  subst o'
  rcases covers x e ev with rfl|rfl|rfl|⟨ne,rfl⟩
  · simp [Writes,acc?,read,Op.writes] at wr
  · exact ⟨_,copy,rfl,rfl,fun _ hit => Tile.footprint.mp (.inl hit)⟩
  · rw [obj_unit sig] at obj
    cases obj
  exact ⟨_,zero ne,rfl,rfl,fun _ hit => Tile.footprint.mp (.inr hit)⟩

theorem published (ht : Active D t)
    (cta : block u = block t+h)
    (all : S.prog.Executes H.runs H.X)
    (atSite : (H.runs u)[n]? = some (Tile.record D u a p b y))
    (own : H.X.ev o = .own u (u,n) 0 (.issue .bulkMb))
    (fromIssue : H.X.issueOf x = some o) (wr : H.X.Writes x) (obj : H.X.obj x = false)
    (seen : H.X.BaseCause x m)
    (issue : H.X.ev m = .own t (t,z) 0 (.issue op))
    (tc : op.tcgen05 = true)
    (read : H.X.ev r = .unit m ⟨sharedFp t h rows g,.read .weak (.feed .src) w⟩)
    (left : H.X.In x l) (right : H.X.In r l) : H.X.Cause x r := by
  classical
  obtain ⟨e,ev,plain,nomap,region⟩ := tile_body all atSite own fromIssue wr obj
  have leftDom : ∀ l ∈ e.fp, ∃ j, l = (some 1,sm (block u) j) := by
    intro loc hit
    obtain ⟨j,_,eq⟩ := mem_sharedBytes.mp (region loc hit)
    exact ⟨_,eq.symm⟩
  have rightDom : ∀ l ∈ sharedFp t h rows g, ∃ j, l = (some 1,sm (block u) j) := by
    intro loc hit
    obtain ⟨a,_,b,_,c,_,rfl⟩ := mem_sharedFp.mp hit
    exact ⟨g a b c,by rw [ht.launch,cta]⟩
  rw [In,fp_unit ev] at left
  rw [In,fp_unit read] at right
  obtain ⟨lc,la,ls⟩ := shared_unit D own ev leftDom (by intro eq; simp [eq] at left)
  obtain ⟨rc,ra,rs⟩ := shared_unit D issue read rightDom
    (by intro eq; rw [eq] at right; cases right)
  have issueR : H.X.IssueEdge m r :=
    ⟨(obj_unit read).trans rfl,by rw [issueOf,read]⟩
  have leftProxy := proxy_async (c:=.bulkMb) ev plain (by rw [asyncOp,own]) rfl ls
    (by simp [nomap])
  have rightProxy := proxy_async (c:=op) read rfl (by rw [asyncOp,issue])
    (by simp [AsyncOp.asyncProxy,tc]) rs
  have ne : x ≠ r := by
    rintro rfl
    simp [Writes,acc?,read,Op.writes] at wr
  exact .inl ⟨ne,.inl ⟨seen.path issueR.base,leftProxy.trans rightProxy.symm,
    lc.trans rc.symm,la.trans ra.symm⟩⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.published
