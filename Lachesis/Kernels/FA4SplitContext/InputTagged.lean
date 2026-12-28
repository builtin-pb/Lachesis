import Kernels.FA4SplitContext.InputPlaced
import Kernels.FA4SplitContext.PrepareAcross

/-! # Tagged locations of forward are all internal to the image -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {l : Location} {b : Loc}
  {x n i al : Nat} {r : Record} {s z : TState Front.Reg} {op : Instr Front.Reg}
  {v : Pick} {u : Told} {w : Win} {wr : Bool}
variable {y : H.E}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

private theorem normalize {d : Loc} (good : Site d)
    (ht : t.1.val=1) (eq : (I).byte (some t.1.val,d)=(some 1,b)) :
    Site b ∧ ∀ x j, b≠.heap x j := by
  cases d with
  | heap => rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)] at eq;cases eq
  | _ =>
    change (some t.1.val,_)=(some 1,b) at eq
    cases (Prod.mk.inj eq).2
    exact ⟨good,by intros;nofun⟩

theorem tagged (ht : t.1.val=1) (who : H.X.thOf y=some t) (mem : H.X.IsMemOp y)
    (hit : H.X.In y (some 1,b)) : Site b ∧ ∀ x j, b≠.heap x j := by
  cases ev : H.X.ev y with
  | init => simp [thOf,ev] at who
  | own u q k a =>
    obtain rfl : u=t := by simpa [thOf,ev] using who
    obtain ⟨i,j,_,step⟩ := H.own ev
    obtain ⟨v,rfl⟩ : ∃ v,a=.acc v := by
      cases a <;> simp [IsMemOp,Reads,Writes,acc?,ev] at mem ⊢
    rw [In,fp_own ev] at hit
    obtain ⟨⟨κ,d⟩,raw,eq⟩ := List.mem_map.mp hit
    have tag := H.raw_owner step raw
    subst κ
    obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hk
    exact normalize ((limited H ht hr).1 st (List.mem_of_getElem? hs) _
      (List.mem_of_getElem? hj) _ raw) ht eq
  | unit i a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,j,k,r,x,_,hr,hx,hi,hb⟩ := Prog.unit_name hn ev
    obtain ⟨v,_,_,_,_,_,issue⟩ := H.issuer ev
    obtain rfl : v=t := by simpa [thOf,ev,issue] using who
    obtain ⟨_,_,_,name,_⟩ := Prog.own_name hn issue
    obtain rfl : u=v := (Name.own.inj (hi.symm.trans name)).1
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit ev,hb.1] at hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
    have places := (limited H ht hr).2 st (List.mem_of_getElem? hs) x (List.mem_of_getElem? hj)
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩ :
        x ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,raw,eq⟩ := List.mem_map.mp hit
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp raw
    exact normalize (places _ raw) ht eq

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.tagged
