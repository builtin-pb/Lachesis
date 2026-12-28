import Kernels.FA4SplitContext.CorrLowStep
import Kernels.FA4SplitContext.CorrOverlayFinal
import Kernels.FA4SplitContext.MatrixStanding

/-! # Isolating matrix commits in every visible prefix -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {i k n : Nat} {s z : State}
  {d : H.E} {v : Ev Location} {r : Record}

open Matrix.Gate in
theorem onPath (ht : t.1.val=1) (start : body s.pc)
    (reg : Live.Known Visit.gates (t.2.2.val/32) s)
    (ok : allowed (t.2.2.val/32) (region s.pc))
    (run : Corr.Route H t i s n z) (small : z.pc<5309) :
    allowed (t.2.2.val/32) (region z.pc) := by
  induction run with
  | done => exact ok
  | @step i s n z y r step vis tail ih =>
    have lim := (limits H ht).2
    have ys := inside H ht step start
    have ly : y.pc<5309 := by
      cases tail with
      | done => exact small
      | step h _ _ => exact Matrix.Gate.limit ys H ht h
    exact ih ys (Live.propagate H ht Visit.closed (Visit.births (by omega)) start reg step)
      (Matrix.Gate.move H ht reg step (Matrix.Gate.limit start H ht step) ly ok).1 small

theorem resting :
    ∀ y ∈ Matrix.resting c p t, Site (S.prog.env t) (elect f t) t.2.1.val false y := by
  unfold Matrix.resting Matrix.opening Matrix.acquire Matrix.scan Matrix.inputs Matrix.countRead
    fetch Matrix.close
  simp only [arguments,prologue,Tile.rounds,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true]
  simp

theorem guard_events
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1)
    (ev : H.X.ev d = .own t (t,i) k v)
    (hr : (H.runs t)[i]?=some r) :
    (∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → Meets b) ∧
    ((t.2.2.val/32=12 ∧ Bottom t.2.1.val r) ∨ ∀ us ∈ r.unit, ∀ b ∈ us, Meets b) := by
  by_cases quiet : Seed.Quiet r
  · refine ⟨?_,.inr (by simp [quiet.1])⟩
    intro st hs b hb x j _ hit
    rcases quiet.2 st hs _ hb _ hit with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> cases eq
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  obtain ⟨own,source⟩ := (guard_criterion H ht).route ht pc kn run next
  rcases source with matrix|other
  swap
  · exact ⟨own,.inr other⟩
  have start : body b.pc := by rw [pc]; rfl
  have small := Matrix.Gate.limit (syncAlong ht (syncSeed pc kn) start run).2 H ht next
  have allow := onPath ht start (Visit.seed pc kn) (by rw [pc]; rfl) run small
  rw [matrix] at allow
  have warp : t.2.2.val/32=12 := Nat.beq_eq.mp allow
  refine ⟨own,.inl ⟨warp,?_⟩⟩
  by_cases unit : r.unit=[]
  · simp [Bottom,unit]
  obtain ⟨xs,z,n,P,exact_,path⟩ :=
    Matrix.visible F D G R ht warp (Matrix.handles F t.2.1.val)
  obtain ⟨j,y,pt,get,shape⟩ :=
    Combine.at_point P (exact_.checked.seen ev) hr (by rintro rfl; exact unit rfl)
  have mem := List.mem_of_getElem? get
  rcases path with ⟨_,eq⟩|⟨b,_,_,_,eq⟩
  · rw [eq] at mem
    exact (resting (f:=f) y mem shape unit).2.2.2
  obtain ⟨left,right,split,pre,post,_⟩ := parts c p f t b
  rw [eq,split] at mem
  rcases List.mem_append.mp mem with here|here
  · exact (pre y here shape unit).2.2.2
  exact (post y here shape unit).2.2.2

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.guard_events
