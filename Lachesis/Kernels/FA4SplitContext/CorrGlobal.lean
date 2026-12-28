import Kernels.FA4SplitContext.CorrRoute
import Kernels.FA4SplitContext.TileStream
import Proofs.Kit.Separate

/-! # From the effective address to every written byte

Even if a source word was unset, completing registers preserves an
available address. This also covers the record of a failing step. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {n i j k width : Nat}
  {e : Env Reg Location} {r : Record} {g : Guard Reg} {ptr : Src Reg} {xs : List (Src Reg)}
  {b : Access Location Empty .thread}

private theorem valid
    (line : e.code[s.pc]? = some (g,.st .weak (.sp .global) width ptr xs))
    (val : s.val e ptr = some n)
    (step : Valid e s r z) (hit : Ev.acc b ∈ r.own.flatten) :
    ∃ ls, e.elems (.sp .global) width xs.length n = some ls ∧ b.fp ∈ ls := by
  unfold Valid at step
  rw [line] at step
  rcases post_of_step step with ⟨u,v,_,yes⟩|⟨_,rfl,_⟩
  · simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at yes
    obtain ⟨ls,mem,ns,_,rfl,_⟩ := yes
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hit
    obtain ⟨⟨row,w⟩,hr,h⟩ := List.mem_map.mp hit
    cases h
    exact ⟨ls,mem,(List.of_mem_zip hr).1⟩
  simp at hit

private theorem touched
    (line : e.code[s.pc]? = some (g,.st .weak (.sp .global) width ptr xs))
    (val : s.val e ptr = some n)
    (step : Next e s r z) (hit : Ev.acc b ∈ r.own.flatten) :
    ∃ ls, e.elems (.sp .global) width xs.length n = some ls ∧ b.fp ∈ ls := by
  rcases step with h|h
  · exact valid line val h hit
  cases h with
  | error => simp [StepOut.fail] at hit
  | @unset _ _ _ _ full _ _ _ fill run _ =>
    simp [StepOut.fail] at hit
    refine valid (s:={s with regs:=full}) line ?_ run (List.mem_flatten.mpr hit)
    cases ptr with
    | reg d => exact fill d n val
    | imm | shared => exact val
    | disp d w a =>
      cases hv : s.regs d with
      | none => simp [TState.val,hv] at val
      | some x => simpa [TState.val,fill d x hv] using (show some (ofInt w (x+a)) = some n from by
          simpa [TState.val,hv] using val)

variable (H : History c S p f a) {w : H.E} {l : Location} {y : Ev Location}

theorem confined
    (line : (S.prog.env t).code[s.pc]? = some (g,.st .weak (.sp .global) width ptr xs))
    (step : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (ev : H.X.ev w = .own t (t,i) k y) (wr : H.X.Writes w) (hit : H.X.In w l)
    (fit : Fits c (S.prog.env t) s) :
    ∃ x ∈ [Buffer.part,.logs], ∃ j < c.bytes x, AtByte f.ℓ (c.base x + j) l := by
  obtain ⟨_,_,eq,hx⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at hx
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  cases y with
  | acc b =>
    obtain ⟨x,o,hx,val,size⟩ := fit _ _ _ _ line
    obtain ⟨ls,mem,inLs⟩ := touched line val step
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
    rw [In,fp_own ev] at hit
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hit
    obtain ⟨u,hu,v,hv,loc⟩ := Env.elems_loc mem inLs hb'
    have upper := Nat.mul_le_mul_right width (show u+1 ≤ xs.length from hu)
    rw [Nat.succ_mul,Nat.mul_comm xs.length] at upper
    let j := o+u*width+v
    have bound : j < c.bytes x := by dsimp [j]; omega
    refine ⟨x,by rcases hx with rfl|rfl <;> simp,j,bound,arrayLoc c p.ℓ x j,?_,?_⟩
    · simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x j bound
    have one := H.array_bytes x t (sp:=.sp .global) (.inr rfl)
      (off:=j) (n:=1) Nat.one_pos (Nat.mod_one _) bound
    have at_ := (Env.bytes_get one.1).2 0 (some t.1.val,arrayLoc c p.ℓ x j) rfl
    rw [Nat.add_zero,show c.base x+j = c.base x+o+u*width+v by dsimp [j]; omega,loc] at at_
    rw [Option.some.inj at_]
    have names := H.heap_names t.1.isLt (ls:=[arrayLoc c p.ℓ x j])
      (fun _ h => bytesAt.heap (H.bytes x (off:=j) (n:=1) bound) (by
        rw [List.mem_singleton] at h
        rw [h]
        exact .head _))
    exact (List.cons.inj names).1
  | _ => simp [Writes,acc?,ev] at wr

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.confined
