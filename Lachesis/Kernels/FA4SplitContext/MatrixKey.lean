import Kernels.FA4SplitContext.MatrixGates
import Kernels.FA4SplitContext.MatrixProvision

/-! # The first taken load determines all later skip tests -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

variable {k n : Nat}

theorem compare_key (H : History c S p f a) (ht : t.1.val=1)
    (step : Next (S.prog.env t) s r z)
    (src : s.regs 3163 = some n) (cmp : compareAt k (lineAt s.pc)) :
    z.regs k = some (keyTest n) := by
  have line := (decoded_step H ht step).2.1
  unfold compareAt at cmp
  split at cmp <;> try contradiction
  rename_i d eq
  obtain rfl := Nat.beq_eq.mp cmp
  rw [eq] at line
  have kn : Knows s [(3163,n)] := by
    intro x w m
    simp at m
    obtain ⟨rfl,rfl⟩ := m
    exact src
  have hs : At (fun _ => True) s s.pc s.meets [(3163,n)] := ⟨rfl,rfl,kn,trivial⟩
  have ok : Can (S.prog.env t) s
      (.alu (.setp .eq 32 false) d [.reg 3163,.imm 0]) :=
    alu_can (Tile.text H ht) hs (ns:=[n,0]) rfl rfl (v:=keyTest n) ((gives_apply rfl).mpr rfl)
  obtain ⟨_,w,hw,after⟩ := alu_did (Tile.text H ht) hs (ns:=[n,0]) rfl rfl
    (took line rfl (real step (ok.valid line rfl)))
  have val : w = keyTest n := (gives_apply rfl).mp hw
  rw [← val]
  exact after.kn (by simp)

theorem Guarded.branch (h : Guarded s)
    (H : History c S p f a) (ht : t.1.val=1)
    (step : Next (S.prog.env t) s r z)
    (src : s.regs 3163 = some n) (cond : control s.pc (lineAt s.pc)) :
    z.pc = s.pc+1 ↔ OpenGate s := by
  have code := (decoded_step H ht step).2.1
  unfold control at cond
  split at cond <;> try contradiction
  rename_i k q line
  rw [line] at code
  simp only [Bool.and_eq_true,Bool.not_eq_true,Nat.beq_eq] at cond
  obtain ⟨⟨eq,nz⟩,ne⟩ := cond
  subst k
  have v := h.watch (by intro bad; rw [bad] at nz; contradiction)
  rw [src,Option.map_some] at v
  have inst (u : Told) (d : Pick) :
      Lachesis.step (S.prog.env t) s u d (some (Tensor.watch s.pc,true)) (.bra q) =
        some (⟨[],[]⟩,if keyTest n = 0 then s.adv else {s with pc:=q}) := by
    by_cases yes : keyTest n = 0 <;>
      simp [Lachesis.step,Guard.eval,TState.val,v,yes,Instr.step]
  have has : ∃ w y, Valid (S.prog.env t) s w y := by
    unfold Valid
    rw [code]
    exact ⟨_,_,.all,.all,inst ..⟩
  have go := real step has
  unfold Valid at go
  rw [code] at go
  obtain ⟨u,d,done⟩ := go
  rw [inst] at done
  rw [← (Prod.mk.inj (Option.some.inj done)).2]
  have far : q ≠ s.pc+1 := by intro bad; rw [bad] at ne; simp at ne
  by_cases ok : keyTest n = 0 <;> simp [ok,OpenGate,src,TState.adv,far]

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Guarded.branch

