import Proofs.Snapshot.Fp8Gemm.Inputs.Distribute
import Proofs.Snapshot.Fp8Gemm.Inputs.Report

/-! # All bytes of one operand address the same receiving CTA -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

local notation "B" => ledger v u win
variable {D : Box} {o : Nat}

namespace Matrix
variable {side : Side Loc} {fp : List Loc} {j' : Fin 4}
  {ss : List (Side Loc)} {op : Lachesis.Mma} {rd : List (List Loc × AsyncOperand)}

variable {d : Operand}

private theorem locate (h : Host ℓ program a b c) (here : InCluster ℓ u t)
    (maps : ∀ a, side.sh a = ((Eₜ).mapa a r).map (.cluster, ·))
    (rowsAt : MatrixRows Eₜ .f8f6f4 side (word s j' d) false (rows d) fp)
    {a : Loc} (mem : a ∈ fp) :
    ∃ D : Box, D.receiver = r ∧ (∃ i, D.input = d.piece i) ∧ D.slot = s ∧
      ∃ o < 8192, a = D.atByte ℓ u o := by
  obtain ⟨D,recv,input,slot,o,lt,w,k,path,loc⟩ := division r _ _ _ rowsAt mem
  refine ⟨D,recv,input,slot,o,lt,?_⟩
  have room : D.start + o < 230400 := by have := D.bounds; omega
  rw [maps,← Nat.add_assoc _ 1024] at path
  change ((ℓ.env program t.1 t.2).mapa (base R (D.start+o)) r).map _ = _ at path
  rw [h.mapa (h.rank_lt t.1) r.isLt room,Option.map_some] at path
  cases Option.some.inj path
  have eq := h.located (t:=t.2) layout (.there (u:=t.1) r r.isLt) room (k:=1)
    (by decide) (Nat.mod_one _)
  unfold Box.atByte
  rw [recv,← region_eq h here r.isLt]
  exact Option.some.inj (loc.symm.trans eq)

theorem covers (h : Host ℓ program a b c) (here : InCluster ℓ u t)
    (sent : R = (lead p).val) (shape : Mma.Shape s j' op)
    (sites : (Eₜ).sides = some ss)
    (atR : (Eₜ).mmaReads op ss i = some rd) (read : (fp,.src) ∈ rd) :
    ∃ r : Fin 4, group r = p ∧ ∃ d : Operand,
      ∀ a ∈ fp, ∃ D : Box, D.receiver = r ∧ (∃ i, D.input = d.piece i) ∧ D.slot = s ∧
        ∃ o < 8192, a = D.atByte ℓ u o := by
  obtain ⟨side,mem,fetched⟩ := matrixRows atR read
  have size : PTX.vol ℓ.cluster ≤ 32 := by rw [h.cluster]; decide
  obtain ⟨len,mapped⟩ := pairedSides (d:=program) (u:=t.1) (t:=t.2) h.admits.tiles size
    layout.paired sites
  obtain ⟨j,hj,maps⟩ := mapped side mem
  let dest : Fin 4 := ⟨Lachesis.route true R j,by simp [Lachesis.route,sent,lead]; omega⟩
  refine ⟨dest,Fin.ext (by simp [group,dest,Lachesis.route,sent,lead]; omega),?_⟩
  simp only [shape.kind,shape.inst,shape.left,shape.right,len] at fetched
  rcases fetched with ⟨_,_,left⟩|right
  · exact ⟨.A,fun _ mem => locate (r:=dest) (j':=j') (s:=s) (d:=.A) h here maps left mem⟩
  exact ⟨.B,fun _ mem => locate (r:=dest) (j':=j') (s:=s) (d:=.B) h here maps right mem⟩

end Matrix

end Lachesis.Gemm.Inputs
