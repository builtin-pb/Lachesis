import Kernels.DeepSeekRouter.Producer.Permit

/-! # Entering the selection grid -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}

abbrev tid (t : S.Thread) := t.2.2.val
abbrev row (t : S.Thread) := t.2.1.val
abbrev group (t : S.Thread) := tid t / 32
abbrev lane (t : S.Thread) := tid t % 32
abbrev slot (t : S.Thread) := 256 * row t + tid t

noncomputable def program : Gate → KDecoded
  | .fp32 => fp32.program
  | .bf16 => bf16.program

noncomputable def arg (g : Gate) := ((program g).params[0]?).getD default

theorem kernel (H : History g S a b) : a.d = program g := by
  have hd := H.ds
  simp only [programs,List.cons.injEq] at hd
  cases g <;> exact hd.1.symm

theorem first (H : History g S a b) (ht : t.1.val = 0) : S.launches[t.1] = a :=
  Option.some.inj (calc
    some S.launches[t.1] = S.launches[t.1.val]? := (List.getElem?_eq_getElem t.1.isLt).symm
    _ = some a := by rw [ht,H.launches]; rfl)

theorem shape (H : History g S a b) (ht : t.1.val = 0) :
    S.launches[t.1].ℓ.grid = (rows a.ℓ,1,1) ∧ S.launches[t.1].ℓ.cluster = (1,1,1) ∧
    S.launches[t.1].ℓ.block = (256,1,1) := by
  rw [first H ht]
  exact ⟨H.contract.main.1,H.contract.main.2,(H.contract.blocks a (by simp)).1⟩

theorem limits (H : History g S a b) (ht : t.1.val = 0) :
    row t < rows a.ℓ ∧ tid t < 256 := by
  have c := t.2.1.isLt
  have u := t.2.2.isLt
  change row t < S.launches[t.1].ℓ.nctas at c
  change tid t < S.launches[t.1].ℓ.nthreads at u
  rw [KLaunch.nctas,(shape H ht).1] at c
  rw [KLaunch.nthreads,(shape H ht).2.2] at u
  simpa [row,tid,PTX.vol] using And.intro c u

theorem argument (H : History g S a b) (ht : t.1.val = 0) :
    S.launches[t.1].d.params[0]? = some (arg g) := by
  rw [first H ht,kernel H]
  cases g <;> rfl

theorem address (g : Gate) :
    (arg g).base = 262144 ∧ (arg g).size = 224 ∧ (arg g).align = 8 := by
  cases g <;> exact ⟨rfl,rfl,rfl⟩

theorem launch_code (H : History g S a b) (ht : t.1.val = 0) :
    (S.prog.env t).code = (program g).body ∧ (S.prog.env t).start.pc = 0 := by
  have h : (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = true := by
    rw [first H ht,H.contract.stream.1,H.contract.stream.2.1]; rfl
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split
  · change S.launches[κ].d.body = _ ∧ (0:Nat) = _
    rw [first H ht,kernel H]
    exact ⟨rfl,rfl⟩
  · contradiction

theorem text (H : History g S a b) (ht : t.1.val = 0) :
    OfText (S.prog.env t) (line g) (size g) 0 := by
  refine ⟨fun {pc} hp => ?_,?_⟩
  · have h : pc < size g := Nat.blt_eq.mp hp
    have body : (program g).body = (List.range (size g)).map (line g) := by
      cases g
      · exact fp32.body
      · exact bf16.body
    rw [(launch_code H ht).1,body,List.getElem?_map,List.getElem?_range h, Option.map_some]
  · have he : S.launches[t.1].ℓ.clusters.rank (row t) = 0 := by
      change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ _ = 0
      rw [(shape H ht).2.1]
      exact Clusters.rank_one _ _
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;>
      rw [show S.launches[κ].ℓ.clusters.rank c.val = 0 from he, Nat.zero_mul]

def initial (t : S.Thread) (n : Nat) : Regs := [(0,tid t),(1,row t),(2,256),(3,n)]

theorem registers (H : History g S a b) (ht : t.1.val = 0) :
    Knows (S.prog.env t).start (initial t (rows a.ℓ)) := by
  have init (r : Nat) : (S.prog.env t).start.regs r = S.launches[t.1].d.sregs[r]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have regs : S.launches[t.1].d.sregs =
      [.tid .x,.ctaid .x,.ntid .x,.nctaid .x] := by rw [first H ht,kernel H]; cases g <;> rfl
  intro x y hv
  have mem : (x,y) ∈ initial t (rows a.ℓ) := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    rw [eq]
    simp
  rw [init,regs]
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change some (tid t % S.launches[t.1].ℓ.block.1) = _
    rw [(shape H ht).2.2,Nat.mod_eq_of_lt (limits H ht).2]
  · change some (row t % S.launches[t.1].ℓ.grid.1) = _
    rw [(shape H ht).1,Nat.mod_eq_of_lt (limits H ht).1]
  · change some S.launches[t.1].ℓ.block.1 = _
    rw [(shape H ht).2.2]
  · change some S.launches[t.1].ℓ.grid.1 = _
    rw [(shape H ht).1]

theorem beginAt (H : History g S a b) (ht : t.1.val = 0)
    {T : LaneTrack (S := S) t} (start : T.state 0 = (S.prog.env t).start) :
    W T g 0 0 0 0 (initial t (rows a.ℓ)) [] := by
  refine ⟨text H ht,.nil,?_⟩
  rw [start]
  have pc : pos g 0 = 0 := by cases g <;> rfl
  have hr : bank g (initial t (rows a.ℓ)) = initial t (rows a.ℓ) := by cases g <;> rfl
  rw [pc,hr]
  exact ⟨(launch_code H ht).2,by obtain ⟨κ,c,u⟩ := t; simp only [Launches.prog]; split <;> rfl,
    registers H ht,trivial⟩

end Lachesis.Router.Producer
