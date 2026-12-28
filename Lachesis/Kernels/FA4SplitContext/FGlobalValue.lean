import Kernels.FA4SplitContext.FData
import Kernels.FA4SplitContext.CombineGlobal
import Kernels.FA4SplitContext.PrepareArea

/-! # The other launches write only numbers to the heap -/
namespace Lachesis.FA4SplitContext.Numeric
open Front Exec Flow
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
    {t : S.Thread} {w : H.E} {l : Location}
    {s z : State} {r : Record} {e : Env Reg Location}
    {g : Guard Reg} {sem : Strength Wr} {k : Nat} {src : Src Reg} {vs : List (Src Reg)}
    {d : Access Location Empty .thread}

private theorem valid_store
    (line : e.code[s.pc]? = some (g,.st sem (.sp .global) k src vs))
    (hv : Valid e s r z) (mem : Ev.acc d ∈ r.own.flatten) :
    ∃ v, d.op = .write sem v := by
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨_,rfl⟩
  contradiction

theorem stored
    (line : e.code[s.pc]? = some (g,.st sem (.sp .global) k src vs))
    (step : Next e s r z) (hit : Ev.acc d ∈ r.own.flatten) :
    ∃ v, d.op = .write sem v := by
  rcases step with hv|h
  · exact valid_store line hv hit
  cases h with
  | error => simp [StepOut.fail] at hit
  | @unset _ _ _ _ full _ _ _ _ valid _ =>
    simp [StepOut.fail] at hit
    exact valid_store (s:={s with regs:=full}) line valid (List.mem_flatten.mpr hit)

theorem combine (ht : t.1.val = 2) (who : H.X.thOf w = some t)
    (wr : H.X.Writes w) (hit : H.X.In w l) (sp : H.X.space l = .global) :
    (H.X.wv w).obj = false := by
  obtain ⟨⟨u,q,k,y,ev⟩,_⟩ := H.combine_confined ht who wr hit sp
  have same : u=t := by simpa [thOf,ev] using who
  subst u
  obtain ⟨r,s,z,g,sem,width,ptr,vs,step,line,_,_,_,_,here,_⟩ := CScan.global H ht ev wr hit sp
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp here
  cases y with
  | acc d =>
    obtain ⟨v,eq⟩ := stored line step
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
    cases d
    cases eq
    rw [wv,acc?,ev]
    rfl
  | _ => simp [Writes,acc?,ev] at wr

theorem prepare (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf w = some t)
    (wr : H.X.Writes w) (hit : H.X.In w l) (sp : H.X.space l = .global) :
    (H.X.wv w).obj = false := by
  obtain ⟨_,_,y,ev,role⟩ := Prepare.observe F ht who
  cases role with
  | store | localW => rw [wv,acc?,ev]; rfl
  | arg | input | localR => simp [Writes,acc?,ev,Op.writes] at wr
  | localA =>
    obtain ⟨_,⟨_,no⟩|⟨_,no⟩,_⟩ := Prepare.heap F ht who hit sp
    · exact (no wr).elim
    exact (no (by rw [Exec.Reads,acc?,ev]; rfl)).elim
  | empty fp _ => simp [In,fp_own ev,fp] at hit
  | warp _ fp =>
    simp only [In,fp_own ev,fp,List.map_singleton,List.mem_singleton,History.meet] at hit
    subst l
    simp only [H.graph.space,ht,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp
  | bar fp =>
    simp only [In,fp_own ev,fp,List.map_singleton,List.mem_singleton,History.bar] at hit
    subst l
    simp only [H.graph.space,ht,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp

end Lachesis.FA4SplitContext.Numeric
#print axioms Lachesis.FA4SplitContext.Numeric.prepare
#print axioms Lachesis.FA4SplitContext.Numeric.combine
