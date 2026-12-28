import Kernels.FA4SplitContext.MatrixLifetimeBook
import Kernels.FA4SplitContext.MatrixLifetimeSite

/-! # The leader's three allocator records in visible prefixes -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

variable {b : Access Location Empty .thread} {u : Told}

noncomputable def gift (t : S.Thread) (s : State) (u : Told) (d : Nat) : Record :=
  let l := (S.prog.env t).meet full s.meets
  ⟨syncEvs (S.prog.env t) s full (Nat.pair 512 1336) false u ++
    [[Room.ask t.2.1.val d (u.own 2)],
     [.acc ⟨Matrix.cells t.2.1.val 0 512,.rmw .weak (.alloc d 16) none (u.own 4)⟩],
     [.acc ⟨shared t.2.1.val 312 4,.write .weak (32*d)⟩],
     [.acc ⟨[l],.rmw .weak .rendezvousArrive none (u.own 5)⟩],
     [.acc ⟨[l],.read .weak (.wait (.reached ((S.prog.env t).peers full + 1))) (u.own 6)⟩]],[]⟩

noncomputable def permit (t : S.Thread) (s : State) (u : Told) : Record :=
  ⟨syncEvs (S.prog.env t) s full 0 false u ++
    [[.acc ⟨[Room.word t.2.1.val],.rmw .weak (.relinquish 0) none (u.own 2)⟩]],[]⟩

noncomputable def drop (t : S.Thread) (s : State) (u : Told) : Record :=
  ⟨syncEvs (S.prog.env t) s full (Nat.pair 512 0) false u ++
    [[.acc ⟨[Room.word t.2.1.val],.rmw .weak (.dealloc 0 0 16) none (u.own 2)⟩,
      .acc ⟨Matrix.cells t.2.1.val 0 512,.rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩]],[]⟩

theorem grant_ok (H : History c S p f a) (ht : t.1.val=1) (lead : (S.prog.env t).leads)
    (hs : (initialGrant t).shape m r) (eff : Ev.acc b ∈ r.own.flatten) :
    ∃ s u d, r = gift t s u d ∧
      ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits d 16) := by
  obtain ⟨s,u,d,rest,_,_,step,rfl|⟨rfl,_⟩⟩ := hs
  swap
  · simp [StepOut.fail,meetEv] at eff
  unfold grant at step
  rw [if_pos lead] at step
  obtain ⟨_,fits,go⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨cs,span,events⟩ := Option.bind_eq_some_iff.mp go
  have zero := full_span span
  have all : (S.prog.env t).span (32*d.num 0) 128 512 = some (Matrix.cells t.2.1.val 0 512) := by
    rw [← (device H ht).tile 0 512 (by decide)]
    unfold Env.span
    rw [show tmemAt (32*d.num 0) = tmemAt 0 by funext r c; unfold tmemAt; omega]
  cases Option.some.inj (all.symm.trans span)
  cases events
  rw [if_pos lead]
  refine ⟨s,u,d.num 0,rfl,?_⟩
  simp only [Option.guard_eq_some'] at fits
  exact fits

theorem shape (B : Book H t) (ev : H.X.ev w = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some r) (hit : (r.own[m]?).bind (·[j]?) = some (.acc b))
    (site : Site t pc r) :
    (Combine.Point B.path i (requesting c t).length ∧ ∃ s u d, r = gift t s u d ∧
      ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits d 16)) ∨
    (Combine.Point B.path i B.rest.length ∧ ∃ s u, r = permit t s u) ∨
    (Combine.Point B.path i (B.rest.length+2) ∧ ∃ s u, r = drop t s u) := by
  obtain ⟨lead,which,l,arg,ins,mark⟩ := site
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  have eff : Ev.acc b ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  rcases B.locate ev hr which mark with pt|pt|pt
  · exact .inl ⟨pt,grant_ok H B.launch lead (pt.shape B.grant_get hr) eff⟩
  · obtain ⟨s,u,d,rest,_,_,step,rfl|⟨rfl,_⟩⟩ := pt.shape B.hand_get hr
    · simp only [relinquish,if_pos lead,Option.some.injEq] at step
      exact .inr (.inl ⟨pt,s,u,by rw [←step]; rfl⟩)
    simp [StepOut.fail,meetEv] at eff
  obtain ⟨s,u,d,rest,_,_,step,rfl|⟨rfl,_⟩⟩ := pt.shape B.free_get hr
  · simp only [Matrix.free,if_pos lead,Option.some.injEq] at step
    exact .inr (.inr ⟨pt,s,u,by rw [←step]; rfl⟩)
  simp [StepOut.fail,meetEv] at eff

theorem actor (F : Frame H) (ht : t.1.val = 1)
    (ev : H.X.ev w = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (hit : (r.own[m]?).bind (·[j]?) = some (.acc b))
    (mem : (some 1,Loc.cell x row col) ∈ b.fp) :
    t.2.2.val = 384 ∧ ∃ pc, Site t pc r := by
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
  have hst := List.mem_of_getElem? hs
  have hb := List.mem_of_getElem? ha
  have noisy : ¬Seed.Quiet r := by
    intro quiet
    rcases quiet.2 st hst _ hb _ mem with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> cases eq
  obtain ⟨s,z,pos,next⟩ := Gate.standing F ht ev hr noisy
  have site := issued H ht (Gate.limit pos.body H ht next) next ⟨st,hst,_,hb,x,row,col,mem⟩
  have warp : t.2.2.val/32 = 12 := by
    have reg := pos.ok
    rcases site.2.1 with h|h|h <;> rw [h] at reg <;> exact Nat.beq_eq.mp reg
  have := (leads H ht).mp site.1
  exact ⟨by omega,_,site⟩

theorem raw_acc (H : History c S p f a) {l : Location}
    (hit : ownAt H.runs t i k j = some y) (mem : l ∈ y.fp)
    (away : ∀ μ m, (S.prog.env t).meet μ m ≠ l) : ∃ b, y = .acc b := by
  cases y with
  | acc => exact ⟨_,rfl⟩
  | meet =>
    obtain ⟨r,hr,mark⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,run⟩ := H.issued.1 t
    obtain ⟨s,z,_,next,_⟩ := Dispatch.issues_at run hr
    obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance next ⟨k,j,mark⟩
    exact (away _ _ (eq.symm.trans (List.mem_singleton.mp mem).symm)).elim
  | _ => contradiction

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.shape
