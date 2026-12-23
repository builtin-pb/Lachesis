import Proofs.FA4.Output.Block.Finish
import Proofs.FA4.Output.Correction.Load
import Proofs.Kit.Value.Registers.Vector

/-! # The final normalization dependency

Between the statistics read and the proxy fence, each component of
each shared vector is a pair of converted halves. Its two inputs are
the two parts of a packed product. Identify the tensor read and the
staging write by their scheduled roles, and the sum by the destination
of the actual statistics load.
-/

namespace Lachesis.FA4.Out.Normalize

open Lachesis.Flow Lachesis.Front Lachesis.FA4.Matrix
open Softmax (pair packed convert imm)

def start (g : Nat) := Stats.Request.pc true ⟨false,128*g,false⟩

def width (g : Nat) := (Staging.Op.proxy false g).pc 0 - start g

def code (d : KDecoded) (g : Nat) := (d.body.drop (start g)).take (width g)

def load (g j : Nat) := (Lane.mk .drain g j).pc 0 - start g

def write (g j : Nat) := (Staging.Op.vector g j).pc 0 - start g

def argument (sum : Origin) : Origin :=
  .alu .selp [sum,imm 0x3f800000,.alu nonzero [sum,imm 0]]

def reciprocal (sum : Origin) : Origin := .approx .rcp true [argument sum]

/-- The same product, conversion and split work with two choices of origin.
Use the reciprocal expression on a sum, or `id` on its saved result. -/
def multiply (read : Nat → Nat) (q : Nat) (p : Origin) (inv : Origin → Origin := reciprocal) : Origin :=
  let input := fun j => Origin.tensor (read (q/8)) j
  .alu (packed .mul) [pair (input (2*(q%8))) (input (2*(q%8)+1)),pair (inv p) (inv p)]

def converted (read : Nat → Nat) (op : AluOp) (q : Nat) (p : Origin)
    (inv : Origin → Origin := reciprocal) : Origin :=
  let u := multiply read q p inv
  .alu op [.part u 32 32,.part u 0 32]

def source (g q : Nat) (s : Origin) (inv : Origin → Origin := reciprocal) : Origin :=
  let p := 2*(q/2)
  .part (pair (converted (load g) convert p s inv) (converted (load g) convert (p+1) s inv)) (32*(q%2)) 32

private def links (d : KDecoded) (g : Nat) : Bool :=
  let cs := code d g
  let t := Origin.tables (fun _ => false) cs
  (List.range 64).all fun q =>
    Origin.stored cs t (write g (q/4)) (q%4) 4 (source g q (Origin.result cs 0))

variable {d : KDecoded} {g q dst : Nat} {addr : Src Reg}

private theorem checked (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    Tape.straight d.body (start g) (width g) ∧ links d g := by
  have h : (decodeKernelText text).toOption.map (fun d => (List.range 2).all fun g =>
      Tape.straight d.body (start g) (width g) && links d g) = some true := by native_decide
  rw [hd] at h
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp (Option.some.inj h) g (List.mem_range.mpr hg)

theorem straight (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    Tape.straight d.body (start g) (width g) := (checked hd hg).1

theorem sum_source (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr)) :
    Origin.result (code d g) 0 = .source 1 (.reg dst) := by
  have hw : 0 < width g := by simp [width,Staging.Op.pc,start,Stats.Request.pc]
  have hs : (code d g)[0]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
    rw [code,List.getElem?_take_of_lt hw,List.getElem?_drop,Nat.add_zero]
    exact hl
  simp only [Origin.result,hs,Option.map_some,Option.getD_some,Instr.dsts,List.headD_cons]

theorem stored (hd : decodeKernelText text = .ok d) (hg : g < 2)
    (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr)) (hq : q < 64) :
    Origin.stored (code d g) (Origin.tables (fun _ => false) (code d g))
      (write g (q/4)) (q%4) 4 (source g q (.source 1 (.reg dst))) := by
  have hv := (checked hd hg).2
  simp only [links,List.all_eq_true,List.mem_range] at hv
  specialize hv q hq
  rwa [sum_source hl] at hv

theorem component {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
    {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t : Thread ℓ}
    {k n : Nat} {r : StepOut Loc} {sh : Nat}
    (events : (ℓ.prog d).Executes runs G) (hr : (runs t)[n]? = some r)
    (vec : Staging.Vector t.1 sh r) (hk : k < 4) :
    ∃ ev v, G.ev ev = .own t (t,n) 0 (.acc ⟨Staging.word t.1 sh k,.write .weak v⟩) ∧
      G.wv ev = .num v ∧
      r.own[0]?.bind (·[k]?) = some (.acc ⟨Staging.word t.1 sh k,.write .weak v⟩) := by
  obtain ⟨-,es,hes,-,hw⟩ := vec
  obtain ⟨v,hv⟩ := hw k hk
  have he : r.own[0]?.bind (·[k]?) = some
      (.acc ⟨Staging.word t.1 sh k,.write .weak v⟩) := by
    rw [hes]; exact hv
  obtain ⟨ev,hev⟩ := events.own_of hr he
  exact ⟨ev,v,hev,by simp [Exec.wv,Exec.acc?,hev],he⟩

#print axioms straight
#print axioms stored

end Lachesis.FA4.Out.Normalize
