import Kernels.FA4SplitContext.CScanArgs
import Kernels.FA4SplitContext.TileSetup

/-! # The stream start of the third launch -/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

variable {L : Type} {n : Nat}

def start : Entry L := {pc:=567, shape := fun _ out => out = ⟨[[.asyncWait .start]],[]⟩}

private noncomputable def lateLine (i : Nat) : Lachesis.Flow.Line :=
  if i < 567 then combine.line i
  else if i = 567 then (none,.asyncWait .start) else (none,.bra 0)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
include H ht


theorem grid_bound : t.2.1.val < a.ℓ.grid.1 := by
  have x : S.launches[t.1].ℓ.nctas = a.ℓ.grid.1 := by
    rw [KLaunch.nctas,H.third ht,H.contract.combine.1]
    simp [PTX.vol]
  exact lt_of_lt_of_eq t.2.1.isLt x

theorem code :
    (S.prog.env t).code = combine.program.body ++ [(none,.asyncWait .start),(none,.bra 0)] ∧
    (S.prog.env t).start.pc = 567 := by
  have late : (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = false := by
    rw [H.third ht,H.contract.stream.2.2]
    rfl
  rw [Launches.env_own,Launches.late,ite_eq_right (by rw [late]; decide)]
  change S.launches[t.1].d.body ++ [(none,.asyncWait .start),(none,.bra 0)] = _ ∧
    S.launches[t.1].d.body.length = _
  rw [H.third ht,kernel H,combine.body]
  exact ⟨rfl,by simp⟩

theorem text : OfText (S.prog.env t) combine.line 567 0 := by
  refine ⟨(H.combine_text ht).code,?_⟩
  have geom : S.launches[t.1].ℓ.cluster = (1,1,1) := by
    rw [H.third ht]; exact (H.contract.device a (by simp)).2.2.2.2.2
  rw [Launches.env_own,Launches.late]
  split <;> change S.launches[t.1].ℓ.clusters.rank t.2.1.val * PTX.ctaSharedWindow = 0 <;>
    change Clusters.rank ⟨_,S.launches[t.1].ℓ.cluster⟩ _ * _ = 0 <;>
    rw [geom,Clusters.rank_one,Nat.zero_mul]

theorem beginAt :
    At (fun _ => True) (S.prog.env t).start 567 0 (initial t.2.2.val t.2.1.val) := by
  have init (j : Nat) : (S.prog.env t).start.regs j =
      S.launches[t.1].d.sregs[j]?.map (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  have regs : S.launches[t.1].d.sregs =
      [.tid .x,.ctaid .x,.laneid] := by
    rw [H.third ht,kernel H]
    rfl
  refine ⟨(code H ht).2,rfl,?_,trivial⟩
  intro j v hv
  have mem : (j,v) ∈ initial t.2.2.val t.2.1.val := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    rw [eq]
    simp
  rw [init,regs]
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ )
  · change some (t.2.2.val % S.launches[t.1].ℓ.block.1) = _
    rw [congrArg (fun z : Launched => z.ℓ.block) (H.third ht),H.contract.combine.2.1,Nat.mod_eq_of_lt (H.combine_thread ht).1]
  · change some (t.2.1.val % S.launches[t.1].ℓ.grid.1) = _
    rw [congrArg (fun z : Launched => z.ℓ.grid) (H.third ht),Nat.mod_eq_of_lt (grid_bound H ht)]
  · rfl

theorem lateText : OfText (S.prog.env t) lateLine 569 0 := by
  refine ⟨fun {i} hi => ?_,(CScan.text H ht).window⟩
  have bound := Nat.blt_eq.mp hi
  unfold lateLine
  by_cases early : i < 567
  · rw [ite_eq_left early]
    exact (CScan.text H ht).code (Nat.blt_eq.mpr early)
  · rw [ite_eq_right early,(code H ht).1]
    have len : combine.program.body.length = 567 := by rw [combine.body]; simp
    rw [List.getElem?_append_right (by omega),len]
    rcases (show i = 567 ∨ i = 568 by omega) with rfl|rfl <;> rfl

theorem startAfter {xs : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 0 0 (initial t.2.2.val t.2.1.val) xs) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+2)
      (S.prog.env t).start (start :: xs) := by
  suffices Walk (S.prog.env t) (n+2) 567 0 (initial t.2.2.val t.2.1.val) (start :: xs)
    from this _ (beginAt H ht)
  refine act (lateText H ht) rfl (i:=.asyncWait .start) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s out z hs ⟨_,_,step⟩
  cases step
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,Go.jump (lateText H ht) rfl rfl next⟩⟩

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.startAfter
