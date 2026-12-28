import Kernels.FA4SplitContext.History
import Proofs.Kit.Flow.Rules

/-! # Entering the scheduler's one warp -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

abbrev tid (t : S.Thread) := t.2.2.val
abbrev row (t : S.Thread) := t.2.1.val

theorem kernel (H : History c S p f a) : p.d = scheduler.program := by
  have hd := H.ds
  simp only [programs,List.cons.injEq] at hd
  exact hd.1.symm

theorem first (H : History c S p f a) (ht : t.1.val = 0) : S.launches[t.1] = p :=
  Option.some.inj (calc
    some S.launches[t.1] = S.launches[t.1.val]? := (List.getElem?_eq_getElem t.1.isLt).symm
    _ = some p := by rw [ht,H.launches]; rfl)

theorem shape (H : History c S p f a) (ht : t.1.val = 0) :
    S.launches[t.1].ℓ.grid = (1,1,1) ∧ S.launches[t.1].ℓ.cluster = (1,1,1) ∧
    S.launches[t.1].ℓ.block = (32,1,1) := by
  rw [first H ht]
  exact ⟨H.contract.prepare.1,(H.contract.device p (by simp)).2.2.2.2.2,H.contract.prepare.2.1⟩

theorem limits (H : History c S p f a) (ht : t.1.val = 0) :
    row t < 1 ∧ tid t < 32 := by
  have c := t.2.1.isLt
  have u := t.2.2.isLt
  change row t < S.launches[t.1].ℓ.nctas at c
  change tid t < S.launches[t.1].ℓ.nthreads at u
  rw [KLaunch.nctas,(shape H ht).1] at c
  rw [KLaunch.nthreads,(shape H ht).2.2] at u
  simpa [row,tid,PTX.vol] using And.intro c u

theorem launch_code (H : History c S p f a) (ht : t.1.val = 0) :
    (S.prog.env t).code = scheduler.program.body ∧ (S.prog.env t).start.pc = 0 := by
  have h : (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = true := by
    rw [first H ht,H.contract.stream.1,(H.contract.device p (by simp)).1]; rfl
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split
  · change S.launches[κ].d.body = _ ∧ (0:Nat) = _
    rw [first H ht,kernel H]
    exact ⟨rfl,rfl⟩
  · contradiction

theorem text (H : History c S p f a) (ht : t.1.val = 0) :
    OfText (S.prog.env t) scheduler.line 117 0 := by
  refine ⟨fun {pc} hp => ?_,?_⟩
  · have h : pc < 118 := Nat.lt_succ_of_lt (Nat.blt_eq.mp hp)
    rw [(launch_code H ht).1,scheduler.body,List.getElem?_map,List.getElem?_range h, Option.map_some]
  · have he : S.launches[t.1].ℓ.clusters.rank (row t) = 0 := by
      change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ _ = 0
      rw [(shape H ht).2.1]
      exact Clusters.rank_one _ _
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;>
      rw [show S.launches[κ].ℓ.clusters.rank c.val = 0 from he, Nat.zero_mul]

def initial (b : Nat) : Regs := [(0,b),(1,b),(2,0),(3,1)]

theorem registers (H : History c S p f a) (ht : t.1.val = 0) :
    Knows (S.prog.env t).start (initial (tid t)) := by
  have init (r : Nat) : (S.prog.env t).start.regs r = S.launches[t.1].d.sregs[r]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have regs : S.launches[t.1].d.sregs =
      [.tid .x,.laneid,.ctaid .x,.nctaid .x] := by rw [first H ht,kernel H]; rfl
  intro x y hv
  have mem : (x,y) ∈ initial (tid t) := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    rw [eq]
    simp
  rw [init,regs]
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change some (tid t % S.launches[t.1].ℓ.block.1) = _
    rw [(shape H ht).2.2,Nat.mod_eq_of_lt (limits H ht).2]
  · change some (tid t % 32) = _
    rw [Nat.mod_eq_of_lt (limits H ht).2]
  · change some (row t % S.launches[t.1].ℓ.grid.1) = _
    rw [(shape H ht).1]
    exact congrArg some (Nat.mod_one _)
  · change some S.launches[t.1].ℓ.grid.1 = _
    rw [(shape H ht).1]

theorem beginAt (H : History c S p f a) (ht : t.1.val = 0) :
    At (fun _ => True) (S.prog.env t).start 0 0 (initial (tid t)) :=
  ⟨(launch_code H ht).2,by obtain ⟨κ,c,u⟩ := t; simp only [Launches.prog]; split <;> rfl,
    registers H ht,trivial⟩

theorem lane (H : History c S p f a) (ht : t.1.val = 0) :
    (S.prog.env t).lane.val = tid t := by
  have h := Nat.mod_eq_of_lt (limits H ht).2
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> exact h

end Lachesis.FA4SplitContext.Prepare
