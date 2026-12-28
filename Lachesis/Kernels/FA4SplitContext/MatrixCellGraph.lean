import Kernels.FA4SplitContext.MatrixTensorPosition
import Kernels.FA4SplitContext.FValue
import Kernels.FA4SplitContext.MatrixPublication

/-! # Accesses to tensor cells in the execution

The issuing thread and its position in the instruction list are recovered
from the event names. A single-cell transfer cannot be a matrix operand. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k x row col : Nat} {e d : H.E}

def Issuance (H : History c S p f a) (d : H.E) (x : Nat) : Prop :=
  ∃ (u : S.Thread) (n : Nat) (r : Record) (s : State),
    u.1.val = 1 ∧ u.2.1.val = x ∧ Hot s.pc ∧ Track H u n s ∧
    H.X.ev d = .own u (u,n) 0 (.issue .tcLd) ∧
    (H.runs u)[n]? = some r ∧ 33 ≤ n ∧ Load r

theorem unit_cell (F : Frame H) {b} (he : H.X.ev e = .unit d b)
    (hl : H.X.In e (some 1,.cell x row col)) :
    (H.X.Writes e → ∃ y, H.X.wv e = .num y) ∧
    (∀ v, b = ⟨[(some 1,Loc.cell x row col)],.read .weak (.feed .tmem) v⟩ →
      Issuance H d x ∧ row < 128 ∧ col < 512) := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.cell x row col) := inferInstance
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit he,hb.1] at hl
  have raw := lone.mem.mp hl
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  have mem := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 1 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer he
  obtain ⟨n',m,eq,em,own⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n'
  cases em.symm.trans hi'
  have noisy : ¬Seed.Quiet r := by intro quiet; rw [quiet.1] at at_; contradiction
  obtain ⟨s,z',position,next⟩ := track F ht issue hr noisy
  have org := origin H ht (Gate.limit position.gate.body H ht next) next
  obtain ⟨wr,ld⟩ := org.unit _ at_ _ mem _ _ _ raw
  constructor
  · intro writes
    simp only [Writes,acc?,he,Option.any_some] at writes
    rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at writes
    obtain ⟨v,op⟩ := wr writes
    have actual := hb.2
    rw [op] at actual
    obtain ⟨_,op'⟩ := b
    cases op' <;> simp [Op.mapR] at actual
    rw [wv,acc?,he]
    exact ⟨_,rfl⟩
  rintro v rfl
  have exactY : y = ⟨[(some 1,Loc.cell x row col)],.read .weak (.feed .tmem) v⟩ := by
    obtain ⟨_,op⟩ := y
    cases op <;> simp [Op.mapR] at hb ⊢
    exact ⟨hb.1.symm,hb.2.1.symm,hb.2.2.1.symm,hb.2.2.2.symm⟩
  obtain ⟨cta,rows,cols,hot,first⟩ := ld _ exactY
  simp only [ownAt,hr,Option.bind_some,first] at own
  obtain ⟨_,_,_,ge,_⟩ := Seed.boot F ht issue (by
    intro r' hr'
    cases Option.some.inj (hr.symm.trans hr')
    exact noisy)
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? own)
  exact ⟨⟨_,_,_,_,ht,cta,hot,position,issue,hr,ge,_,at_,_,_,_,_,exactY ▸ mem⟩,rows,cols⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.unit_cell
