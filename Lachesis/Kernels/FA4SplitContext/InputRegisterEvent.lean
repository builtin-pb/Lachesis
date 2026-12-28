import Kernels.FA4SplitContext.InputRegisterLoc
import Kernels.FA4SplitContext.InputRegisterPC
import Kernels.FA4SplitContext.InputUnitOrigin
import Kernels.FA4SplitContext.W15RegFile

/-! # A single dynamic adjustment per lane

Indices within an adjustment are forced by its two stages of warp
synchronization. For different records use strict increase at an
adjustment and monotonicity through the intervening instructions. -/

namespace Lachesis.FA4SplitContext.Tile.Input.Reg
open Front Exec Flow Prepare W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {i j k l d m x g pc : Nat}
  {v u : Val}

theorem locate {H : History c S p f a} {w : H.E} (F : Frame H) (ht : t.1.val=1)
    (who : H.X.thOf w = some t) (mem : H.X.IsMemOp w) (hit : H.X.In w (some 1,.wg x g)) :
    t.2.1.val=x ∧ t.2.2.val/128=g ∧ RegisterEvent H t (site (t.2.2.val/128)) w := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.wg x g) := inferInstance
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit z b =>
    obtain ⟨i,y,r,mark,hr,_⟩ := Async.issued ev who
    obtain ⟨_,us,hu,q,hq,fp,_⟩ := Async.raw ev mark hr
    obtain ⟨_,iss⟩ := H.issued.1 t
    obtain ⟨_,_,_,step,_⟩ := Dispatch.issues_at iss hr
    rw [In,fp_unit ev,fp,lone.mem] at hit
    exact ((shape H ht step).unit us hu q hq x g hit).elim
  | own a q k y =>
    obtain rfl : a=t := by simpa [thOf,ev] using who
    obtain ⟨i,j,rfl,raw⟩ := H.own ev
    obtain ⟨r,hr,got⟩ := Option.bind_eq_some_iff.mp raw
    cases y <;> try simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev] at mem
    case acc b =>
      rw [In,fp_own ev,lone.mem] at hit
      have use : ¬ Seed.Quiet r := by
        intro quiet
        obtain ⟨st,hk,hj⟩ := Option.bind_eq_some_iff.mp got
        have bad := quiet.2 _ (List.mem_of_getElem? hk) _ (List.mem_of_getElem? hj) _ hit
        simp at bad
      obtain ⟨_,s,_,pc,kn,path,step⟩ := inspect F ht ev hr use
      obtain ⟨ch,_,_,cx,cg,v,rfl⟩ := (shape H ht step).own got hit
      rw [atSite ht path pc kn step ch] at ev
      exact ⟨cx,cg,_,_,v,ev⟩

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

private theorem charge_at (step : Next (S.prog.env t) s r z)
    (raw : (r.own[k]?).bind (·[j]?) = some (.acc (charge t pc v))) :
    s.pc=pc ∧ (lineAt s.pc).2 = .setmaxnreg ∧ k=2 ∧ j=0 := by
  obtain ⟨ch,eq,rj,_,_,_,hv⟩ := (shape H ht step).own raw
    (x:=t.2.1.val) (g:=t.2.2.val/128) (.head _)
  simp [charge] at hv
  exact ⟨hv.1.symm,ch,eq,rj⟩

private theorem through {rs : List Record} (iss : Issues (S.prog.env t) s rs z) :
    part s.pc ≤ part z.pc := by
  induction rs generalizing s with
  | nil => obtain rfl := iss; exact le_rfl
  | cons _ _ ih =>
    obtain ⟨_,step,tail⟩ := iss
    exact (mono H ht step).trans (ih tail)

private theorem once
    (left : ownAt H.runs t i k l = some (.acc (charge t pc v)))
    (right : ownAt H.runs t j d m = some (.acc (charge t pc u))) :
    ¬i < j := by
  intro lt
  obtain ⟨_,iss⟩ := H.issued.1 t
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨q,hq,hy⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨_,_,_,step,tail⟩ := Dispatch.issues_at iss hr
  have at_j : ((H.runs t).drop (i+1))[j-(i+1)]? = some q := by
    rw [List.getElem?_drop,Nat.add_sub_of_le lt]
    exact hq
  obtain ⟨_,_,pre,step',_⟩ := Dispatch.issues_at tail at_j
  obtain ⟨eq,adj,_⟩ := charge_at H ht step hx
  have eq' := (charge_at H ht step' hy).1
  have bad := lt_of_lt_of_le (strict H ht step adj) (through H ht pre)
  rw [eq,eq'] at bad
  exact lt_irrefl _ bad

theorem single {e w : H.E} (left : RegisterEvent H t pc e) (right : RegisterEvent H t pc w) : e=w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {y} (pay : RegisterEvent H t pc y) :
      ∃ i v, ownAt H.runs t i 2 0 = some (.acc (charge t pc v)) ∧ name y = .own t i 2 0 := by
    obtain ⟨i,k,v,ev⟩ := pay
    obtain ⟨q,j,eq,tag,raw⟩ := Prog.own_name hn ev
    obtain rfl : i=q := (Prod.mk.inj eq).2
    obtain ⟨_,iss⟩ := H.issued.1 t
    obtain ⟨_,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨_,_,_,step,_⟩ := Dispatch.issues_at iss hr
    obtain ⟨_,_,rfl,rfl⟩ := charge_at H ht step (pc:=pc) (v:=v) hit
    exact ⟨_,_,raw,tag⟩
  obtain ⟨i,_,l,ei⟩ := one left
  obtain ⟨j,_,r,wj⟩ := one right
  obtain rfl : i=j := le_antisymm (le_of_not_gt (once H ht r l)) (le_of_not_gt (once H ht l r))
  exact inj (ei.trans wj.symm)

end Lachesis.FA4SplitContext.Tile.Input.Reg

#print axioms Lachesis.FA4SplitContext.Tile.Input.Reg.single
