import Proofs.Kit.Realizable.Front.LayoutDecode
import Proofs.FA4Clc.Output.Plan

/-!
# Decoded output sites

The path check follows both branch successors. The operand check
retains the lane number alongside the destination of each store.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow Flow.Barriers
open FA4 (Profile Thread)

private theorem checkedCode :
    (decodeKernelText text).toOption.map code = some true := by native_decide

private theorem checkedVectors :
    (decodeKernelText text).toOption.map (fun d =>
      watch.sweep description.crew d.body 50000 description.control budget.liveness) = some true := by
  native_decide

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {g r pc : Nat} {z : Bool}

theorem Chart.context {s : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat} (chart : Chart w d f)
    (run : Matrix.Execution w f tape G) (flow : Routing.Handoffs f (Routing.Site w f) G)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (ready : Checked d s) (hr : (ℓ.prog d).Runs runs) : Context w f tape G :=
  ⟨run,block,flow,chart,FA4.of_decode checkedCode hd,
    (Watch.certified (FA4.of_decode checkedVectors hd)).passes (ready.blocks ℓ block single) ready.ready hr⟩

theorem vector_mem (hg : g < 2) (hr : r < 16) (z : Bool) :
    (vectorPC g r z,g,r) ∈ vectors :=
  List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,List.mem_flatMap.mpr
    ⟨r,List.mem_range.mpr hr,List.mem_map.mpr ⟨z,by cases z <;> simp,rfl⟩⟩⟩

theorem vector_of (h : vectors.lookup pc = some (g,r)) :
    g < 2 ∧ r < 16 ∧ ∃ z, pc = vectorPC g r z := by
  have hm := Realizable.Layout.lookup_mem h
  simp only [vectors,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq] at hm
  obtain ⟨_,hg,_,hr,z,_,eq,rfl,rfl⟩ := hm
  exact ⟨hg,hr,z,eq.symm⟩

theorem vector_bounds (hg : g < 2) (hr : r < 16) (z : Bool) :
    5873+352*g < vectorPC g r z ∧ vectorPC g r z < 6212+354*g := by
  unfold vectorPC
  split_ifs <;> omega

theorem store_eq {u : Nat} (h : (pc,g,u) ∈ [(249,0,0),(252,0,1),(257,1,0),(259,1,1)]) :
    pc = storePC g u ∧ pc ∈ stores := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

variable (test : code d)
include test

theorem lane_number {t : Thread ℓ} {n : Nat} (block : ℓ.block = (512,1,1))
    (hit : n < (runs t).length) :
    ((tape t).st n).regs 0 = some t.2.val := by
  simp only [code,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨start,keep⟩,_⟩,_⟩,_⟩ := test
  induction n with
  | zero =>
    rw [(tape t).start]
    change d.sregs[0]?.map (sregOf (ℓ.clusters) ℓ.block ℓ.gridid t.1 ((ℓ.prog d).env t)) = _
    rw [beq_iff_eq.mp start]
    change some (t.2.val % ℓ.block.1) = _
    have size : ℓ.nthreads = ℓ.block.1 := by
      simp [KLaunch.nthreads,block,PTX.vol]
    rw [Nat.mod_eq_of_lt (t.2.isLt.trans_eq size)]
  | succ n ih =>
    have lt : n < (runs t).length := by omega
    obtain ⟨_,_,i,line,facts⟩ := Warp.stepFacts ((tape t).step (List.getElem?_eq_getElem lt))
    have unchanged : 0 ∉ Warp.writesOf i := by
      simpa using List.all_eq_true.mp keep _ (List.mem_of_getElem? line)
    exact (facts.regs ((tape t).fault_free hit) _ unchanged).trans (ih lt)

theorem vector_line (hit : (pc,g,r) ∈ vectors) :
    vectors.lookup pc = some (g,r) ∧ ∃ a b c x y,
      d.body[pc]? = some (none,Instr.st .weak (.sp .shared) 4 a [b,c,x,y]) := by
  simp only [code,Bool.and_eq_true] at test
  have ok := List.all_eq_true.mp test.1.2 _ hit
  simp only [Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨eq,line,hl,acts⟩ := ok
  refine ⟨eq,?_⟩
  split at acts
  · exact ⟨_,_,_,_,_,hl⟩
  contradiction

theorem marked_line {x : Ev Loc} (hit : (pc,x) ∈ marks) :
    (d.body[pc]?).bind marker = some x := by
  simp only [code,Bool.and_eq_true] at test
  exact beq_iff_eq.mp (List.all_eq_true.mp test.1.1.2 _ hit)

theorem all_paths (hg : g < 2) (hr : r < 16) : path d.body g r := by
  simp only [code,Bool.and_eq_true] at test
  exact List.all_eq_true.mp (List.all_eq_true.mp test.2 _ (List.mem_range.mpr hg)) _ (List.mem_range.mpr hr)

#print axioms Chart.context
end Lachesis.FA4Clc.Proof.Output
