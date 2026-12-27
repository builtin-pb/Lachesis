import Kernels.SparseAttention.SoftAlign
import Kernels.SparseAttention.SoftProgram
import Kernels.SparseAttention.Visit
import Kernels.SparseAttention.NamedInitial
import Kernels.SparseAttention.NamedOutput

/-! # Every scheduled row has observations for all four softmax warps

Select the same visit in all lanes of a warp. At each earlier row the
warp's two votes determine a common advance of the meeting clock.
There is no cross-warp equality assumption on the counter. -/

namespace Lachesis.SparseAttention
open Front
variable {k : KLaunch} {d : KDecoded} {rs : List Rec} {runs : Thread k → List Rec}
  {c : Fin k.nctas} {t : Thread k} {s q L raw r p I m : Nat} {jobs : List Nat}

namespace Tree.Traced
open Soft

private theorem row {mark : Nat → MbOp → Prop} (tr : Traced rs mark m (softRows t s q L (raw::jobs))) :
    ∃ w : Profile, w.Valid t rs s L m ∧ w.Stamped k s mark ∧
      Traced rs mark (w.after t s) (response t.1 q t.2 raw
        (softRows t ((clcAnswer k.clusters raw).bind id |>.getD 0) (q+1) (L+tiles k s) jobs)) := by
  rw [softRows] at tr
  obtain ⟨xs,f,n,h,tr⟩ := tr
  obtain ⟨w,ys,g,valid,stamp,rest,tail⟩ := tr.softRow h
  exact ⟨w,valid,stamp,ys,g,n,rest,tail⟩

private theorem visit {mark : Thread k → Nat → MbOp → Prop} {H : History k d} (v : Visit k s q L jobs r p I) (met : (k.prog d).Met H.runs)
    (tr : ∀ u : Thread k, u.1 = t.1 → wp u = wp t →
      Traced (H.runs u) (mark u) m (softRows u s q L jobs) ∧ Named.Clock H u m (2*L) (L+5*q)) :
    ∃ count, ∀ u : Thread k, u.1 = t.1 → wp u = wp t →
      ∃ w : Profile, w.Valid u (H.runs u) r I count ∧ Named.Clock H u count (2*I) (I+5*p) ∧
        w.Stamped k r (mark u) := by
  induction v generalizing m with
  | here =>
    refine ⟨m,fun u c hw => ?_⟩
    obtain ⟨w,h,stamp,_⟩ := (tr u c hw).1.row
    exact ⟨w,h,(tr u c hw).2,stamp⟩
  | @later s q L raw j r p I xs ans _ ih =>
    obtain ⟨x,hx,_⟩ := (tr t rfl rfl).1.row
    refine ih (m := x.after t s) fun u c hw => ?_
    obtain ⟨w,h,_,tail⟩ := (tr u c hw).1.row
    have clock := (tr u c hw).2.row h
    have eq := (h.sync hx met c hw).2.2.2
    rw [ans,eq] at tail
    rw [eq,show 2*L+2*tiles k s = 2*(L+tiles k s) by omega,
      show L+5*q+tiles k s+5 = L+tiles k s+5*(q+1) by omega] at clock
    exact ⟨tail.next.next.next,clock⟩

end Tree.Traced

theorem Visit.profiles {mark : Thread k → Nat → MbOp → Prop} (v : Visit k c 0 0 jobs r p I) (H : History k d) (met : (k.prog d).Met H.runs)
    (paths : ∀ t : Thread k, t.1 = c → Tree.Traced (H.runs t) (mark t) 0 (Tree.program t jobs)) :
    ∀ w < 4, ∃ m, ∀ t : Thread k, t.1 = c → wp t = w →
      ∃ x : Soft.Profile, x.Valid t (H.runs t) r I m ∧ Named.Clock H t m (2*I) (I+5*p) ∧
        x.Stamped k r (mark t) := by
  intro w hw
  let a : Thread k := (c,⟨32*w,by rw [H.setup.nthreads]; omega⟩)
  have ha : wp a = w := by change 32*w/32 = w; omega
  have start : ∀ u : Thread k, u.1 = a.1 → wp u = wp a →
      Tree.Traced (H.runs u) (mark u) (initialMeetings a) (Tree.softRows u c 0 0 jobs) ∧
      Named.Clock H u (initialMeetings a) 0 0 := by
    intro u cu wu
    have small : wp u < 4 := by omega
    have path := paths u cu
    have h := path.program small
    have same : initialMeetings u = initialMeetings a := by unfold initialMeetings; rw [wu]
    rw [same,cu] at h
    exact ⟨h,same ▸ Named.Clock.initial (H := H) path⟩
  obtain ⟨m,all⟩ := Tree.Traced.visit (H := H) v met start
  exact ⟨m,fun t ct ht => all t ct (ht.trans ha.symm)⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.profiles
