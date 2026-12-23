import Proofs.Snapshot.Fp8Gemm.Iterations.Visits
import Proofs.Snapshot.Fp8Gemm.Iterations.Common

/-! # A register across one visit

What a role's loop holds at the top of a visit it still holds at any line of the visit before the register changes. -/
namespace Lachesis.Gemm
open Front Project Flow Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t : Thread ℓ} {i k q : Nat} {d : Client} {ds : List Nat}

/-- Record `k` lies in visit `i` of its thread. -/
structure View.Within (t : Thread ℓ) (i k : Nat) : Prop where
  bound : i ≤ (v.book t).last
  lo : v.head t i ≤ k
  hi : k < v.head t (i+1)

theorem View.Within.unique {j : Nat} (x : v.Within t i k) (y : v.Within t j k) : i = j := by
  have m := (v.grows t).monotone
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have := m (show i+1 ≤ j from lt); have := x.hi; have := y.lo; omega
  have := m (show j+1 ≤ i from gt); have := y.hi; have := x.lo; omega

theorem View.within (role : View.assigned t d) (pos : v.entry t ≤ k) (live : k ≤ (runs t).length)
    (lo : (Reader.sites d).header ≤ ((v.run t).st k).pc) (hi : ((v.run t).st k).pc ≤ (Reader.sites d).branch) :
    ∃ i, v.Within t i k := by
  obtain ⟨i,x,y,z⟩ := v.segment t role pos live lo hi
  exact ⟨i,x,y,z⟩

theorem View.Within.keeps (x : v.Within t i k) (role : View.assigned t d) (live : k ≤ (runs t).length)
    (ok : intact (Reader.sites d).header q ds program.body = true) (ending : intact q (Reader.sites d).branch [] program.body = true)
    (pc : ((v.run t).st k).pc < q) (e : Nat) (he : e ∈ ds) :
    ((v.run t).st k).regs e = ((v.run t).st (v.head t i)).regs e := by
  have at_ := (v.header t role x.bound (x.lo.trans live)).1
  obtain ⟨z,eq,atZ,_,before⟩ := v.boundary t role x.bound ((v.lower t i).trans (x.lo.trans live))
  have hz := x.hi
  refine (intact.carry (x := v.run t) ok (fun _ => at_.ge) (fun m l r le => ?_) x.lo live).2 e he
  by_contra! high
  have low : ((v.run t).st m).pc < (Reader.sites d).branch := before m l (by omega) le
  obtain ⟨j,path,_⟩ := (v.run t).cross ending (fun _ => ⟨high,low.le⟩)
  have : k ≤ j := by
    by_contra! far
    exact (before j (l.trans path.le) (by omega) (by omega)).ne (path.endAt (by omega))
  exact (path.bounds r.le this live).1.not_gt pc

/-- A line past the loop comes after the last visit. -/
theorem View.finished (role : View.assigned t d) (pos : v.entry t ≤ k) (live : k ≤ (runs t).length)
    (pc : (Reader.sites d).branch < ((v.run t).st k).pc) : v.head t ((v.book t).last+1) ≤ k := by
  obtain ⟨_,s,_⟩ := v.turns t role (pos.trans live)
  by_contra! early
  have lo : v.head t 0 ≤ k := by
    by_contra! lt
    have := (s.setup.inside pos lt live).2
    have : (Reader.sites d).header < (Reader.sites d).branch := by cases d <;> decide
    omega
  obtain ⟨i,hi,low,up⟩ := s.visits.locate lo early
  obtain ⟨q,eq,atQ,_,before⟩ := v.boundary t role hi (pos.trans live)
  rcases Nat.lt_or_ge k q with lt|ge
  · exact absurd (before k low lt live) (by omega)
  obtain rfl : k = q := by omega
  have := atQ live
  omega

variable {u : Fin ℓ.nctas} {x : Thread ℓ} {j : Nat} {d' : Client}

/-- Every visit that a thread of the cluster has begun is among those of a thread that has finished. -/
theorem View.among (sch : (ℓ.prog program).Scheduled runs) (all : Total (ℓ.prog program) runs v.name)
    (ct : InCluster ℓ u t) (cx : InCluster ℓ u x) (rt : View.assigned t d) (rx : View.assigned x d')
    (done : v.head t ((v.book t).last+1) ≤ (runs t).length) (at_ : v.Within x i j) (live : j ≤ (runs x).length) : i ≤ (v.book t).last := by
  obtain ⟨stream,D⟩ := CLC.responses v u sch
  have a := (Iterations.common v sch all D ct rt _ le_rfl done).mp rfl
  rw [a]
  by_contra! gt
  have := (v.grows x).monotone (show stream.extra+1 ≤ i from gt)
  have := (Iterations.common v sch all D cx rx stream.extra (gt.le.trans at_.bound) (this.trans (at_.lo.trans live))).mpr rfl
  have := at_.bound
  omega

end Lachesis.Gemm
