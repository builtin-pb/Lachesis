import Kernels.FA4Backward.Main.ComputeValueSuffix
import Kernels.FA4Backward.Main.ComputeValueBounds
import Kernels.FA4Backward.Main.ComputeValueWork

/-! # Tensor transfer units at a scripted position -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Reduce

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {e o : H.E}
  {c r d i k j m pc a n : Nat} {u : Told} {ws : List Nat} {op : AsyncOp}
  {xs : List (Lachesis.Access Place Nat .unit)}
  {fp : List Place} {v : Val} {z : Nat} {arg : AsyncOperand}

theorem payload_read (ev : H.X.ev e = .unit o ⟨fp,.read .weak (.feed arg) v⟩) :
    Payload H e := by
  refine ⟨Data.unit_read ev,?_,?_⟩ <;> simp [Writes,acc?,ev,Op.writes]

theorem payload_write (ev : H.X.ev e = .unit o ⟨fp,.write .weak z⟩) : Payload H e := by
  refine ⟨Data.unit_write ev,fun _ => ⟨z,by rw [wv,acc?,ev]⟩,?_⟩
  simp [Exec.Reads,acc?,ev,Op.reads]

theorem transfer (hr : (H.runs t)[i]? = some (issue t m pc a u op xs))
    (atI : AtIssue H t i e)
    (hit : H.X.In e (some 1,.cell c r d)) : Product.Work H t i op e := by
  rcases atI.raw hr with ⟨k,j,y,hx,ev⟩|⟨o,k,j,y,f,b,own,he,_,ev,_⟩
  · have loc := own_hit hit ev
    cases k with
    | zero =>
      cases j with
      | zero => simp [issue] at hx; subst y; simp [Ev.fp] at loc
      | succ j => simp [issue] at hx
    | succ k =>
      simp only [issue,List.getElem?_cons_succ] at hx
      obtain ⟨_,_,h⟩ := suffix hx loc
      simp at h
  cases k with
  | zero =>
    simp [issue] at own
    subst y
    exact ⟨o,he,by rw [issueOf,ev]⟩
  | succ k => simp [issue] at own

theorem transfer_name {name : H.E → Name S.Thread Place}
    (named : ∀ z, S.prog.evAt H.runs (name z) = some ((H.X.ev z).mapE name))
    (hr : (H.runs t)[i]? = some (issue t m pc a u op xs))
    (hw : Product.Work H t i op e) :
    ∃ o j f, ∃ b : Op H.E .unit, name e = .unit t i 0 j ∧
      xs[j]? = some f ∧ H.X.ev e = .unit o ⟨f.fp,b⟩ ∧ b.mapR name = f.op.mapR (.unit t i 0) := by
  obtain ⟨o,own,iso⟩ := hw
  obtain ⟨i',k,eq,no,hk⟩ := Prog.own_name named own
  obtain rfl : i' = i := (Prod.mk.inj eq).2.symm
  have idx : k = 0 := by
    cases k with
    | zero => rfl
    | succ k => simp [ownAt,hr,issue] at hk
  subst k
  obtain ⟨⟨fs,b⟩,ev⟩ := Exec.unitOf_some iso
  obtain ⟨t',n',u',j,r,f,atJ,eqR,hj,iss,eq⟩ := Prog.unit_name named ev
  rw [no] at iss
  simp only [Name.own.injEq] at iss
  obtain ⟨rfl,rfl,_,rfl⟩ := iss
  rw [hr] at eqR
  obtain rfl := Option.some.inj eqR
  obtain ⟨rfl,map⟩ := Lachesis.Access.mk.inj eq
  exact ⟨o,j,f,b,atJ,hj,ev,map⟩

theorem cell_at {l : Place} (mem : l ∈ cells t a n)
    (hit : (some 1,.cell c r d) ∈ [l]) :
    block t = c ∧ tid t%128 = r ∧ a ≤ d ∧ d < a+n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have hj' := List.mem_range.mp hj
  have eq := List.mem_singleton.mp hit
  cases eq
  unfold warp lane
  exact ⟨rfl,by omega,by omega,by omega⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.transfer_name
