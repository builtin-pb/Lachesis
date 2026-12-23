import Proofs.Snapshot.Fp8Gemm.Inputs.Decode
import Proofs.Snapshot.Fp8Gemm.Inputs.Placement
import Proofs.Snapshot.Fp8Gemm.Inputs.Read

/-! # Every matrix input byte has the writer of the right slot and generation -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {y : Actor} {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

local notation "X" => v.run t
local notation "S" => Trace.st X k
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {D D' : Box} {o : Nat}

namespace Matrix

variable {fp : List Loc} {v' : Val} {dst : Nat} {dims : Nat × Nat}
  {j' : Fin 4} {out : StepOut Loc} {unit : List (Access Loc Nat .unit)}

theorem consume (team : Workers v u win) (here : InCluster ℓ u t)
    (read : G.ev e = .unit f ⟨fp,.read .weak (.feed .src) v'⟩)
    (stamp : v.name e = .unit t k i j) (row : (runs t)[k]? = some out)
    (atI : out.unit[i]? = some unit) (atJ : unit[j]? = some ⟨fp,.read .weak (.feed .src) v'⟩)
    (issue : G.ev f = .own t (t,k) 0 (.issue (.mma dst dims)))
    (pc : (S).pc = (Mma.product j').pc)
    (step : Took Eₜ S (Mma.product j').instr out ((X).st (k+1))) :
    ∃ s n, ∃ d : Operand, ∃ r, ∀ a ∈ fp, ∃ (D : Box) (o : Nat), D.slot = s ∧ (∃ i, D.input = d.piece i) ∧ D.receiver = r ∧
      D.atByte ℓ u o = a ∧ UseByte v u win D n o e := by
  obtain ⟨_,_,low,high⟩ := Mma.lines j'
  have live := (List.getElem?_eq_some_iff.mp row).1
  have ne : out ≠ ⟨[],[]⟩ := by rintro rfl; simp at atI
  obtain ⟨start,role⟩ := Iterations.route v (d:=.mma) (k:=k) (t:=t)
    (by simp only [Reader.sites]; omega) (by simp only [Reader.sites]; omega) row ne
  have even := Mma.pair_leader v (t:=t) (k:=k) live.le (by omega) (by omega)
  have worker := team.multiply t here role even
  obtain ⟨n,hit⟩ := worker.visit start live.le pc (by unfold Mma.marked; omega)
  obtain ⟨p,who⟩ := asPair (t:=t) h even
  obtain ⟨op,ss,shape,sites,mult⟩ := hit.operation step atI
  obtain ⟨rd,atR,take⟩ := mult.input atJ
  obtain ⟨r,groupEq,d,all⟩ := covers h here who shape sites atR (List.mem_of_getElem? take)
  refine ⟨⟨n%8,by omega⟩,n/8,d,r,?_⟩
  intro a mem
  obtain ⟨D,recv,input,slot,o,lt,rfl⟩ := all a mem
  have same : D.pair = p := (congrArg group recv).trans groupEq
  have ord : turn D.slot (n/8) = n := by rw [slot]; simp only [turn]; omega
  have src : Sender u win (lead D.pair) t := ⟨here,by rw [same]; exact who,hit.words.1⟩
  refine ⟨D,o,slot,input,recv,rfl,lt,by simpa [Exec.In,Exec.fp,read] using mem,?_⟩
  refine ⟨t,worker,_,k,i,j,f,.mma dst dims,fp,v',src,low,high,by rw [ord]; exact hit,
    stamp,issue,rfl,read,?_⟩
  intro y hy
  obtain ⟨D',recv',_,_,o',_,rfl⟩ := all y hy
  rw [recv,← recv']
  exact Box.sharedAt v D' u o'

end Matrix

end Lachesis.Gemm.Inputs
