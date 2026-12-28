import Kernels.DeepSeekRouter.Prefix
import Proofs.Kit.Flow.Arith

/-! # The eight-CTA launch

The spare two instructions implementing the start dependency follow the
decoded body in memory. Rank is the x coordinate of the CTA in the grid. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}

abbrev rank (t : S.Thread) := t.2.1.val
abbrev tid (t : S.Thread) := t.2.2.val
abbrev slot (t : S.Thread) := 256 * rank t + tid t
abbrev window (t : S.Thread) := rank t * 16777216
abbrev Events := List (Nat × Record)

def initial (t : S.Thread) : Regs :=
  [(0,tid t),(1,rank t),(2,8),(3,tid t % 32)]

def startWait : Record := ⟨[[.asyncWait .start]],[]⟩

/-- The decoded variable, including its original parameter name. -/
noncomputable def param := cluster.program.params.head (by decide)

theorem kernel (H : History g S a b) : b.d = cluster.program := by
  have hd := H.ds
  simp only [programs,List.cons.injEq] at hd
  exact hd.2.1.symm

theorem second (H : History g S a b) (ht : t.1.val = 1) : S.launches[t.1] = b :=
  Option.some.inj (calc
    some S.launches[t.1] = S.launches[t.1.val]? := (List.getElem?_eq_getElem t.1.isLt).symm
    _ = some b := by rw [ht,H.launches]; rfl)

theorem shape (H : History g S a b) (ht : t.1.val = 1) :
    S.launches[t.1].ℓ.grid = (8,1,1) ∧ S.launches[t.1].ℓ.cluster = (8,1,1) ∧
    S.launches[t.1].ℓ.block = (256,1,1) := by
  rw [second H ht]
  exact ⟨H.contract.cluster.1,H.contract.cluster.2, (H.contract.blocks b (by simp)).1⟩

theorem limits (H : History g S a b) (ht : t.1.val = 1) :
    rank t < 8 ∧ tid t < 256 := by
  have c : rank t < S.launches[t.1].ℓ.nctas := t.2.1.isLt
  have u : tid t < S.launches[t.1].ℓ.nthreads := t.2.2.isLt
  rw [KLaunch.nctas,(shape H ht).1] at c
  rw [KLaunch.nthreads,(shape H ht).2.2] at u
  exact ⟨c,u⟩

theorem argument (H : History g S a b) (ht : t.1.val = 1) :
    S.launches[t.1].d.params[0]? = some param := by
  rw [second H ht,kernel H]
  rfl

theorem launch_code (H : History g S a b) (ht : t.1.val = 1) :
    (S.prog.env t).code = cluster.program.body ++ [(none,.asyncWait .start),(none,.bra 0)] ∧
    (S.prog.env t).start.pc = cluster.program.body.length := by
  have h : (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = false := by
    rw [second H ht,H.contract.stream.2.2.2]; simp
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split
  · rename_i he; exact absurd he (by rw [h]; decide)
  · change S.launches[κ].d.body ++ [(none,.asyncWait .start),(none,.bra 0)] = _ ∧ S.launches[κ].d.body.length = _
    rw [second H ht,kernel H]
    exact ⟨rfl,rfl⟩

theorem text (H : History g S a b) (ht : t.1.val = 1) :
    OfText (S.prog.env t) cluster.line 2254 (window t) := by
  refine ⟨fun {pc} hp => ?_,?_⟩
  · have h : pc < 2254 := Nat.blt_eq.mp hp
    rw [(launch_code H ht).1,cluster.body,List.getElem?_append_left (by simpa)]
    simp [h]
  · have he : S.launches[t.1].ℓ.clusters.rank (rank t) = rank t := by
      have hr := (limits H ht).1
      simp only [Clusters.rank,Clusters.place,pos,(shape H ht).1,
        (shape H ht).2.1]
      simp [Nat.mod_eq_of_lt hr]; omega
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = _ <;>
      rw [show S.launches[κ].ℓ.clusters.rank c.val = c.val from he] <;> rfl

theorem registers (H : History g S a b) (ht : t.1.val = 1) :
    Knows (S.prog.env t).start (initial t) := by
  have init (r : Nat) : (S.prog.env t).start.regs r = S.launches[t.1].d.sregs[r]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have regs : S.launches[t.1].d.sregs =
      [.tid .x,.ctaid .x,.clusterNctarank,.laneid] := by rw [second H ht,kernel H]; rfl
  intro x y hv
  have mem : (x,y) ∈ initial t := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    rw [eq]
    simp
  rw [init,regs]
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change some (tid t % S.launches[t.1].ℓ.block.1) = _
    rw [(shape H ht).2.2,Nat.mod_eq_of_lt (limits H ht).2]
  · change some (rank t % S.launches[t.1].ℓ.grid.1) = _
    rw [(shape H ht).1,Nat.mod_eq_of_lt (limits H ht).1]
  · change some (PTX.vol S.launches[t.1].ℓ.cluster) = _
    rw [(shape H ht).2.1]; rfl
  · rfl

/-- The regular walk plus the thread's count of cluster arrive and wait instructions. -/
structure Segment {e : Env Reg Location} {good : Record → Prop} (T : Track e good)
    (i j pc m c : Nat) (b : Regs) (rs : Events) : Prop extends T.Walk i j pc m b rs where
  phase : (T.state j).clu = c

theorem beginAt (H : History g S a b) (ht : t.1.val = 1)
    {allow : Record → Prop} {T : Track (S.prog.env t) allow}
    (start : T.state 0 = (S.prog.env t).start) :
    Segment T 0 2 0 0 0 (initial t) [(0,startWait)] := by
  obtain ⟨code,pc⟩ := launch_code H ht
  have l₀ : (S.prog.env t).code[(T.state 0).pc]? = some (none,.asyncWait .start) := by
    rw [start,pc,code,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨_,_,eq⟩ := T.took l₀ ⟨.all,.all,_,_,rfl⟩
  have eq₀ : some (startWait,(T.state 0).adv) = _ := eq
  obtain ⟨hr₀,hz₀⟩ := Prod.mk.inj (Option.some.inj eq₀)
  have l₁ : (S.prog.env t).code[(T.state 1).pc]? = some (none,.bra 0) := by
    rw [← hz₀,start]
    change _[(S.prog.env t).start.pc + 1]? = _
    rw [pc,code,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨_,_,eq⟩ := T.took l₁ ⟨.all,.all,_,_,rfl⟩
  have eq₁ : some ((⟨[],[]⟩ : Record),{T.state 1 with pc := 0}) = _ := eq
  obtain ⟨hr₁,hz₁⟩ := Prod.mk.inj (Option.some.inj eq₁)
  have last : T.state 2 = {(S.prog.env t).start.adv with pc := 0} := by
    change T.state (1+1) = _
    rw [← hz₁,← hz₀,start]
  refine ⟨⟨.silent (.act .nil (fun he => by cases l₀.symm.trans he) hr₀.symm)
    (fun he => by cases l₁.symm.trans he) hr₁.symm,?_⟩,by rw [last]; rfl⟩
  rw [last]
  exact ⟨rfl,rfl,registers H ht,trivial⟩

end Lachesis.Router.Cluster
