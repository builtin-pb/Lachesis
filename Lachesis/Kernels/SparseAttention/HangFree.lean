import Kernels.SparseAttention.HangPool
import Kernels.SparseAttention.SoftProfile
import Kernels.SparseAttention.SoftProgram
import Kernels.SparseAttention.OutputCoverage

/-! # A complete CTA returns all columns

The jobs need not all be successful. Following each response through
the row trace reaches the final drain and warp three's return. -/

namespace Lachesis.SparseAttention
open Front
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {rs : List Rec} {jobs : List Nat} {m r p I c : Nat} {x : H.E}

open Tree in
private theorem Tree.Traced.drain_all {mark : Nat → MbOp → Prop}
    (tr : Traced rs mark m (Tree.softRows t r p I jobs)) :
    ∃ n, Traced rs mark n (Tree.softExit t) := by
  induction jobs generalizing m r p I with
  | nil => exact ⟨m,tr⟩
  | cons raw jobs ih =>
    rw [softRows] at tr
    obtain ⟨xs,f,n,place,path⟩ := tr
    obtain ⟨w,ys,g,_,_,rest,tail⟩ := path.softRow place
    have more : Traced rs mark (w.after t r) (response t.1 p t.2 raw
        (softRows t ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (I+tiles k r) jobs)) :=
      ⟨_,_,_,rest,tail⟩
    exact ih more.next.next.next

namespace History
open Progress

theorem returned_all (he : (k.prog d).Executes H.runs H.X)
    (full : (k.prog d).Complete H.runs) (paths : H.Paths)
    (live : H.runs t ≠ []) : ∃ y, H.Pool t.1 2 y := by
  let u : Thread k := (t.1,⟨96,by rw [H.setup.nthreads]; decide⟩)
  have hw : wp u = 3 := by simp [wp,u]
  have hl : ln u = 0 := by simp [ln,u]
  obtain ⟨_,_,path⟩ := paths u (active_lane full live rfl)
  have tr := Tree.Traced.of_path path (mark := fun _ _ => True) (by intros; trivial)
  obtain ⟨n,drain⟩ := (tr.program (by omega)).drain_all
  rw [Tree.softExit,ite_eq_left hw] at drain
  obtain ⟨xs,f,j,placed,stop⟩ := drain.next
  obtain ⟨a,ys,rfl,obs,_⟩ := stop.uncons
  have hr := placed.placed.hit (i := 0) (x := a) rfl
  have eq : a.recd = Tree.meetRecord u n 2150 (Nat.pair 512 0) false
      (ArgOk (Nat.pair 512 0) a.told.ins) (if ln u = 0 then
        [[.acc ⟨[.alloc u.1 1],.rmw .weak (.dealloc 0 0 16) none (a.told.own 2)⟩,
          .acc ⟨rectangle u.1 0 128 512,.rmw .weak (.dealloc 0 0 16) none (a.told.own 3)⟩]]
        else []) true a.told := obs.effect
  have clean := obs.good.1
  rw [eq] at clean
  have site : (H.runs u)[f 0]? = some (returnRecord u n a.told) := by
    rw [hr,eq,(Tree.meetRecord_ok clean).2.2.2,ite_eq_left hl]
    rfl
  obtain ⟨y,ev⟩ := he.own_event (t := u) (i := f 0) (k := 2) (j := 0)
    (x := .acc ⟨[.alloc u.1 1],.rmw .weak (.dealloc 0 0 16) none (a.told.own 2)⟩)
    (by rw [own_at site]; rfl)
  have last := allocator_at site (H.past_of ev) (m := n)
    (o := ⟨2150,Nat.pair 512 0⟩) (ins := a.told.ins) ⟨0,0,rfl⟩ (.inr (.inr rfl))
  exact ⟨y,.free hw hl rfl site (.inl rfl) (last.resolve_left (by rintro ⟨w,_⟩; omega)).2.2 ev⟩

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.returned_all
