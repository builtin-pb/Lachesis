import Kernels.FA4Backward.Text
import Kernels.FA4Backward.Stream
import Proofs.Kit.Flow.Rules

/-! # The text and launch of each thread

Use the program's thread type throughout. A cluster is indexed by its even
block in the grid, whereas the cluster special register counts pairs along
the first axis. The window in a shared address includes the CTA rank. -/

namespace Lachesis.Backward
open Front Flow

structure Setup (S : Launches) where
  c : Call
  A : Launched
  M : Launched
  Q : Launched
  K : Launched
  V : Launched
  ls : S.launches = [A,M,Q,K,V]
  codes : programs = [A.d,M.d,Q.d,K.d]
  last : V.d = K.d
  inv : Invocation c A M Q K V
  adm : S.Admits programs

variable {S : Launches}

theorem setup (ha : S.Admits programs) (hc : Contract S programs) : Nonempty (Setup S) := by
  obtain ⟨c,A,M,Q,K,V,hs,codes,hv,hi⟩ := hc
  exact ⟨⟨c,A,M,Q,K,V,hs,codes,hv,hi,ha⟩⟩

namespace Setup

variable (D : Setup S) (t : S.Thread)

abbrev job (t : S.Thread) : Launched := S.launches[t.1]
abbrev block (t : S.Thread) := t.2.1.val
abbrev tid (t : S.Thread) := t.2.2.val
abbrev warp (t : S.Thread) := tid t / 32
abbrev lane (t : S.Thread) := tid t % 32

include D

theorem jobs : t.1.val < 5 := by
  exact lt_of_lt_of_eq t.1.isLt (congrArg List.length D.ls)

theorem admitted : (job t).ℓ.Admits (job t).d :=
  (D.adm.2.1 _ (List.getElem_mem t.1.isLt)).2.1

theorem chosen {k : Nat} (hk : t.1.val = k) {g : Launched}
    (pick : [D.A,D.M,D.Q,D.K,D.V][k]? = some g) : job t = g := by
  rw [← D.ls, ← hk, List.getElem?_eq_getElem t.1.isLt] at pick
  exact Option.some.inj pick

theorem entries : D.A.d = prepare.program ∧ D.M.d = backward.program ∧
    D.Q.d = finishQ.program ∧ D.K.d = finishKV.program ∧ D.V.d = finishKV.program := by
  have h := D.codes
  simp only [programs,List.cons.injEq,and_true] at h
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm,D.last.trans h.2.2.2.symm⟩

theorem pre (h : t.1.val = 0) : job t = D.A := D.chosen t h rfl
theorem main (h : t.1.val = 1) : job t = D.M := D.chosen t h rfl
theorem dq (h : t.1.val = 2) : job t = D.Q := D.chosen t h rfl
theorem dk (h : t.1.val = 3) : job t = D.K := D.chosen t h rfl
theorem dv (h : t.1.val = 4) : job t = D.V := D.chosen t h rfl

theorem prereqs : (job t).prereqs = List.range t.1.val :=
  History.prerequisites D.inv D.ls t.1

theorem common : (job t).inFlight = [] ∧ (job t).device = 0 ∧ (job t).ℓ.arch = Env.b300 ∧
    (job t).memory = id ∧ (job t).multi = [] ∧ (job t).ℓ.allocs = D.A.ℓ.allocs :=
  D.inv.common _ (by rw [← D.ls]; exact List.getElem_mem t.1.isLt)

theorem dispatch :
    let e := S.prog.env t
    let b := (job t).d.body
    (e.code = if t.1.val = 0 then b else b ++ [(none,.asyncWait .start),(none,.bra 0)]) ∧
    e.entry = if t.1.val = 0 then 0 else b.length := by
  have flight := (D.common t).1
  have deps := D.prereqs t
  rcases t with ⟨κ,c,i⟩
  simp only [job] at flight deps
  simp only [Launches.prog,job,flight,deps]
  by_cases hz : κ.val = 0
  · simp only [hz, List.range_zero,List.isEmpty_nil, Bool.and_self,↓reduceIte]; exact ⟨rfl,rfl⟩
  have ne : (List.range κ.val).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h; exact hz (by simpa using congrArg List.length h)
  simp only [ne,Bool.false_and, Bool.false_eq_true, hz, ↓reduceIte]
  exact ⟨rfl,rfl⟩

omit D in
theorem window :
    (S.prog.env t).window = (job t).ℓ.clusters.rank (block t) * PTX.ctaSharedWindow := by
  rcases t with ⟨κ,c,i⟩
  simp only [Launches.prog]; split <;> rfl

theorem text {N W : Nat} {line : Nat → Flow.Line}
    (body : (job t).d.body = (List.range N).map line)
    (hw : (job t).ℓ.clusters.rank (block t) * PTX.ctaSharedWindow = W) :
    OfText (S.prog.env t) line N W := by
  refine ⟨?_,(window t).trans hw⟩
  intro pc hp
  have h : pc < N := Nat.le_of_ble_eq_true hp
  rw [(D.dispatch t).1,body]
  split
  · rw [List.getElem?_map,List.getElem?_range h]; rfl
  rw [List.getElem?_append_left (by simpa using h),List.getElem?_map,List.getElem?_range h]; rfl

theorem preText (h : t.1.val = 0) : OfText (S.prog.env t) prepare.line 573 0 := by
  apply D.text t
  · rw [D.pre t h,D.entries.1]; exact prepare.body
  rw [D.pre t h]
  simp [Nat.mod_one,Clusters.rank,Clusters.place,D.inv.pre.shape.2.2.1]

theorem mainText (h : t.1.val = 1) :
    OfText (S.prog.env t) backward.line 3164 ((block t % 2) * PTX.ctaSharedWindow) := by
  apply D.text t
  · rw [D.main t h,D.entries.2.1]; exact backward.body
  rw [D.main t h]
  simp [Nat.mod_one,Clusters.rank,Clusters.place,pos,D.inv.main.shape.1,D.inv.main.shape.2.2.1]

theorem finishText {x : Grad} (shape : D.c.Finish (job t).ℓ x)
    (pr : (job t).d = if x = .q then finishQ.program else finishKV.program) :
    OfText (S.prog.env t) (if x = .q then finishQ.line else finishKV.line)
      (if x = .q then 602 else 558) 0 := by
  apply D.text t
  · rw [pr]; split
    · exact finishQ.body
    exact finishKV.body
  have shape₁ := shape.shape.2.2.1
  simp only [Clusters.rank,Clusters.place,shape₁,linearIndex,Nat.mod_one]
  simp

omit D in
theorem tid_lt {n : Nat} (hb : (job t).ℓ.block = (n,1,1)) : tid t < n := by
  have lim : tid t < (job t).ℓ.nthreads := t.2.2.isLt
  simpa only [KLaunch.nthreads,hb,PTX.vol,Nat.mul_one] using lim

omit D in
theorem initial (r : Nat) : (S.prog.env t).start.regs r =
    (job t).d.sregs[r]?.map (sregOf (job t).ℓ.clusters (job t).ℓ.block (job t).ℓ.gridid
      (block t) ((job t).ℓ.env (job t).d (block t) (tid t))) := by
  rcases t with ⟨κ,c,i⟩
  simp only [Launches.prog]; split <;> rfl

/- The preprocessor and both conversion passes use CTA coordinates. -/
omit D in
theorem single {x y z n : Nat} (grid : (job t).ℓ.grid = (x,y,z))
    (hb : (job t).ℓ.block = (n,1,1))
    (sr : (job t).d.sregs = [.tid .x,.ctaid .x,.ctaid .y,.ctaid .z]) :
    (S.prog.env t).start.regs = fun r =>
      [tid t, block t % x, block t / x % y, block t / (x*y)][r]? := by
  funext r
  rw [initial, sr]
  have ht := tid_lt t hb
  rcases r with _ | _ | _ | _ | r
  · change some (tid t % (job t).ℓ.block.1) = _
    rw [hb,Nat.mod_eq_of_lt ht]; rfl
  · change some (block t % (job t).ℓ.grid.1) = _
    rw [grid]; rfl
  · change some (block t / (job t).ℓ.grid.1 % (job t).ℓ.grid.2.1) = _
    rw [grid]; rfl
  · change some (block t / ((job t).ℓ.grid.1 * (job t).ℓ.grid.2.1)) = _
    rw [grid]; rfl
  simp

theorem preRegs (h : t.1.val = 0) :
    (S.prog.env t).start.regs = fun r =>
      [tid t, block t % D.c.tiles, block t / D.c.tiles % D.c.packs,
       block t / (D.c.tiles * D.c.packs)][r]? := by
  apply single t (z := D.c.batch) (n := 256)
  · rw [D.pre t h]; exact D.inv.pre.shape.1
  · rw [D.pre t h]; exact D.inv.pre.shape.2.1
  rw [D.pre t h,D.entries.1]; rfl

theorem mainRegs (h : t.1.val = 1) :
    let x := 2*D.c.pairs
    let y := D.c.packs
    (S.prog.env t).start.regs = fun r =>
      [tid t, block t % x, block t % x / 2, block t / x % y,
       block t / (x*y), 2, block t % 2][r]? := by
  intro x y
  have sr : (job t).d.sregs = [.tid .x,.ctaid .x,.clusterid .x,.clusterid .y,.clusterid .z,
      .clusterNctarank,.clusterCtarank] := by rw [D.main t h,D.entries.2.1]; rfl
  have grid : (job t).ℓ.grid = (x,y,D.c.batch) := by rw [D.main t h]; exact D.inv.main.shape.1
  have hb : (job t).ℓ.block = (512,1,1) := by rw [D.main t h]; exact D.inv.main.shape.2.1
  have hc : (job t).ℓ.cluster = (2,1,1) := by rw [D.main t h]; exact D.inv.main.shape.2.2.1
  funext r
  rw [initial,sr]
  have ht := tid_lt t hb
  rcases r with _ | _ | _ | _ | _ | _ | _ | r
  · change some (tid t % (job t).ℓ.block.1) = _
    rw [hb,Nat.mod_eq_of_lt ht]; rfl
  all_goals simp only [sregOf,coord,pos,Clusters.id,Clusters.rank,Clusters.place,
    grid,hc,PTX.vol,linearIndex,Nat.mod_one,Nat.div_one,
    Nat.mod_mod_of_dvd _ (show 2 ∣ x from dvd_mul_right _ _)]; simp

end Setup
end Lachesis.Backward

#print axioms Lachesis.Backward.Setup.mainText
#print axioms Lachesis.Backward.Setup.mainRegs
