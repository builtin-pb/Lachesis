import Kernels.FA4SplitContext.History
import Kernels.FA4SplitContext.Sites
import Proofs.Kit.Flow.Rules

/-! # The forward environment under stream launch 1 -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1)

include H in
theorem kernel : f.d = forward.program := by
  have ds := H.ds
  simp only [programs,List.cons.injEq] at ds
  exact ds.2.1.symm

include H ht

theorem second : S.launches[t.1] = f :=
  Option.some.inj (calc
    some S.launches[t.1] = S.launches[t.1.val]? := (List.getElem?_eq_getElem t.1.isLt).symm
    _ = some f := by rw [ht,H.launches]; rfl)

theorem geometry : S.launches[t.1].ℓ.grid = (c.grid,1,1) ∧
    S.launches[t.1].ℓ.block = (512,1,1) ∧ S.launches[t.1].ℓ.cluster = (1,1,1) := by
  rw [second H ht]
  exact ⟨H.contract.forward.1,H.contract.forward.2.1,(H.contract.device f (by simp)).2.2.2.2.2⟩

theorem limits : t.2.1.val < c.grid ∧ t.2.2.val < 512 := by
  have x : S.launches[t.1].ℓ.nctas = c.grid := by
    rw [KLaunch.nctas,(geometry H ht).1]
    simp [PTX.vol]
  have j : S.launches[t.1].ℓ.nthreads = 512 := by
    rw [KLaunch.nthreads,(geometry H ht).2.1]
    rfl
  exact ⟨lt_of_lt_of_eq t.2.1.isLt x,lt_of_lt_of_eq t.2.2.isLt j⟩

theorem code :
    (S.prog.env t).code = forward.program.body ++ [(none,.asyncWait .start),(none,.bra 0)] ∧
    (S.prog.env t).start.pc = 5309 := by
  have late : (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = false := by
    rw [second H ht,H.contract.stream.2.1]
    rfl
  rw [Launches.env_own,Launches.late,ite_eq_right (by rw [late]; decide)]
  change S.launches[t.1].d.body ++ [(none,.asyncWait .start),(none,.bra 0)] = _ ∧
    S.launches[t.1].d.body.length = _
  rw [second H ht,kernel H,forward.body]
  exact ⟨rfl,by simp⟩

theorem text : OfText (S.prog.env t) forward.line 5309 0 := by
  refine ⟨fun {pc} hp => ?_,?_⟩
  · have h : pc < 5309 := Nat.blt_eq.mp hp
    rw [(code H ht).1,List.getElem?_append_left (by rw [forward.body]; simpa),forward_at h]
  · rw [Launches.env_own,Launches.late]
    split <;> change S.launches[t.1].ℓ.clusters.rank t.2.1.val * PTX.ctaSharedWindow = 0 <;>
      change Clusters.rank ⟨_,S.launches[t.1].ℓ.cluster⟩ _ * _ = 0 <;>
      rw [(geometry H ht).2.2,Clusters.rank_one,Nat.zero_mul]

omit H ht in
theorem lane (t : S.Thread) : (S.prog.env t).lane.val = t.2.2.val % 32 := by
  rw [Launches.env_own,Launches.late]
  split <;> rfl

omit H ht in
def initial (tid x g : Nat) : Regs := [(0,tid),(1,x),(2,tid%32),(3,g),(4,0),(5,0),(6,1)]

theorem beginAt :
    At (fun _ => True) (S.prog.env t).start 5309 0 (initial t.2.2.val t.2.1.val c.grid) := by
  have init (j : Nat) : (S.prog.env t).start.regs j =
      S.launches[t.1].d.sregs[j]?.map (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  have regs : S.launches[t.1].d.sregs =
      [.tid .x,.ctaid .x,.laneid,.nctaid .x,.ctaid .y,.ctaid .z,.nctaid .y] := by
    rw [second H ht,kernel H]
    rfl
  refine ⟨(code H ht).2,rfl,?_,trivial⟩
  intro j v hv
  have mem : (j,v) ∈ initial t.2.2.val t.2.1.val c.grid := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    rw [eq]
    simp
  rw [init,regs]
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change some (t.2.2.val % S.launches[t.1].ℓ.block.1) = _
    rw [(geometry H ht).2.1,Nat.mod_eq_of_lt (limits H ht).2]
  · change some (t.2.1.val % S.launches[t.1].ℓ.grid.1) = _
    rw [(geometry H ht).1,Nat.mod_eq_of_lt (limits H ht).1]
  · rfl
  · change some S.launches[t.1].ℓ.grid.1 = _
    rw [(geometry H ht).1]
  · change some (t.2.1.val / S.launches[t.1].ℓ.grid.1 % S.launches[t.1].ℓ.grid.2.1) = _
    rw [(geometry H ht).1,Nat.mod_one]
  · change some (t.2.1.val / (S.launches[t.1].ℓ.grid.1 * S.launches[t.1].ℓ.grid.2.1)) = _
    rw [(geometry H ht).1,Nat.mul_one,Nat.div_eq_of_lt (limits H ht).1]
  · change some S.launches[t.1].ℓ.grid.2.1 = _
    rw [(geometry H ht).1]

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.beginAt
