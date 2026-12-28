import Kernels.FA4SplitContext.StreamVerified
import Kernels.FA4SplitContext.StreamOrdinaryStep
import Kernels.FA4SplitContext.PrepareArguments

/-! # Defined accesses to forward parameters and global memory
Recover each operation at the issuing instruction. Its read operand
is numeric by the execution's supply of ordinary values. Parameters
are read-only, hence the atomic exception cannot occur there. -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec Tile Payload
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r : H.E} {l : Location}
  (V : Verification H)

include V
private theorem operations (ht : t.1.val=1) (who : H.X.thOf r=some t)
    (hm : H.X.IsMemOp r) (hit : H.X.In r l)
    (sp : H.X.space l=.global ∨ H.X.space l=.param) :
    H.X.obj r=false ∧ (¬H.X.Writes r → ¬H.X.strong r) ∧
    ∀ op ∈ H.X.acc? r, (H.X.Reads r → ∃ n, H.X.rv r=.num n) → op.2.defined := by
  obtain ⟨a,ha⟩ : ∃ a, a ∈ H.X.acc? r := by
    cases eq : H.X.acc? r with
    | some a => exact ⟨a,rfl⟩
    | none =>
      unfold IsMemOp Reads Writes at hm
      split at hm
      · rename_i init
        simp [thOf,init] at who
      simp [eq] at hm
  suffices ok : Payload.Clean a.2 by
    obtain ⟨plain,weak,yes⟩ := ready ha ok
    refine ⟨plain,weak,?_⟩
    intro b hb
    cases Option.some.inj ((Option.mem_def.mp hb).symm.trans (Option.mem_def.mp ha))
    exact yes
  rw [H.graph.space] at sp
  rcases acc_cases ha with ⟨u,q,k,fp,x,he,rfl⟩|⟨i,b,he,rfl⟩
  · simp only [thOf,he,Option.some.injEq] at who
    subst u
    obtain ⟨_,_,_,hm⟩ := H.own he
    simp only [ownAt,Option.bind_eq_some_iff] at hm
    obtain ⟨row,hr,st,hs,hj⟩ := hm
    rw [In,fp_own he] at hit
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hit
    exact (Payload.map _).mpr ((Payload.record H ht hr).1 st
      (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj) y hy sp)
  obtain ⟨k,y,row,mark,hr,_⟩ := Input.Async.issued he who
  obtain ⟨name,_,_,hn,_⟩ := V.full.upTo
  obtain ⟨_,_,_,_,_,d,_,get,hy,link,hb⟩ := Prog.unit_name hn he
  obtain ⟨_,_,eq,named,_⟩ := Prog.own_name hn mark
  cases eq
  cases named.symm.trans link
  cases get.symm.trans hr
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit he,hb.1] at hit
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hit
  change Payload.Clean b.op
  rw [←Payload.map name,hb.2,Payload.map]
  exact (Payload.record H ht hr).2 st (List.mem_of_getElem? hs) d
    (List.mem_of_getElem? hj) l hl sp

theorem ordinary (ht : t.1.val=1) (who : H.X.thOf r=some t)
    (hm : H.X.IsMemOp r) (hit : H.X.In r l)
    (sp : H.X.space l=.global ∨ H.X.space l=.param) (hf : H.X.Fed) :
    ∀ op ∈ H.X.acc? r, op.2.defined := by
  obtain ⟨plain,_,defined⟩ := V.operations ht who hm hit sp
  exact fun op h => defined op h (fun rd => hf.value H.ok rd plain)

theorem param_data (ht : t.1.val=1) (who : H.X.thOf r=some t)
    (hm : H.X.IsMemOp r) (hit : H.X.In r l) (sp : H.X.space l=.param) : H.X.Data r := by
  obtain ⟨plain,weak,defined⟩ := V.operations ht who hm hit (.inr sp)
  refine ⟨plain,weak ?_,defined⟩
  intro wr
  obtain ⟨_,_,init⟩ := H.param_only sp wr hit
  simp [thOf,init] at who

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.ordinary
#print axioms Lachesis.FA4SplitContext.Verification.param_data
