import Kernels.AllReduce.Norm.Shuffle

/-! # One five-step butterfly reduction

Each exchange offers the previous subtotal. The result of its floating-point addition, including the last addition of the first pass, is retained for reasoning about offers in other lanes. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def src (second : Bool) : Nat := if second then 301 else 95
def temps (second : Bool) : Nat := if second then 305 else 280
def dest (second : Bool) : Nat := if second then 278 else 294

def stripe (second : Bool) (x y0 z0 y1 z1 y2 z2 y3 z3 y4 z4 : Nat) (i : Nat) : Nat :=
  if i = src second then x else if i = dest second then z4 else
    [y0,0,z0,y1,0,z1,y2,0,z2,y3,0,z3,y4].getD (i - temps second) 0

def keep (second : Bool) (u : Nat) (b : Regs) : Regs :=
  if second then b else (279,u%32)::b

variable {S : Launches} {C : Calls} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S := S) t.1)}
  {i n x u a d s q z v : Nat} {P : Nat → Nat} {second : Bool}

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

theorem run_pass (H : History S C) (hn : 8 ≤ t.1.val%16) (lane : t.2.2.val=u)
    (p : T.Walk i i (if second then 296 else 271) (if second then 7 else 1)
      ((src second,v)::keep second u (across n x u a d s q z P)) []) :
    ∃ (W : Nat → Nat) (U : Nat → Told),
      W (src second) = v ∧ WarpAdds W (src second) (temps second) (dest second) ∧
      Inputs u (temps second) W U ∧
      T.Walk i (i+10) (if second then 306 else 281) (if second then 12 else 6)
        ((dest second,W (dest second))::keep second u (across n x u a d s q z P))
        (shuffle (S := S) t i (if second then 7 else 1) (src second) (temps second) W U) := by
  subst u
  have h := H.norm_text t hn
  cases second
  all_goals
    obtain ⟨u0,y0,_,a0,p⟩ := butterfly (x := v) H hn p rfl rfl rfl rfl
    obtain ⟨z0,d0,p⟩ := p.float (ns := [v,y0]) h rfl rfl rfl rfl (by decide)
    obtain ⟨u1,y1,_,a1,p⟩ := butterfly (x := z0) H hn p rfl rfl rfl rfl
    obtain ⟨z1,d1,p⟩ := p.float (ns := [z0,y1]) h rfl rfl rfl rfl (by decide)
    obtain ⟨u2,y2,_,a2,p⟩ := butterfly (x := z1) H hn p rfl rfl rfl rfl
    obtain ⟨z2,d2,p⟩ := p.float (ns := [z1,y2]) h rfl rfl rfl rfl (by decide)
    obtain ⟨u3,y3,_,a3,p⟩ := butterfly (x := z2) H hn p rfl rfl rfl rfl
    obtain ⟨z3,d3,p⟩ := p.float (ns := [z2,y3]) h rfl rfl rfl rfl (by decide)
    obtain ⟨u4,y4,_,a4,p⟩ := butterfly (x := z3) H hn p rfl rfl rfl rfl
    obtain ⟨z4,d4,p⟩ := p.float (ns := [z3,y4]) h rfl rfl rfl rfl (by decide)
    let U := fun | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
    first
    | refine ⟨stripe false v y0 z0 y1 z1 y2 z2 y3 z3 y4 z4,U,rfl,?_,?_,?_⟩
    | refine ⟨stripe true v y0 z0 y1 z1 y2 z2 y3 z3 y4 z4,U,rfl,?_,?_,?_⟩
    · exact ⟨d0,d1,d2,d3,d4⟩
    · exact ⟨a0,a1,a2,a3,a4⟩
    · exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Norm
