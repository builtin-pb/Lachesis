import Kernels.FA4SplitContext.CombineReady
import Kernels.FA4SplitContext.CombinePublishedResult

/-! # Values delivered by the final two stores -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b h e : Nat}

def component (x y e : Nat) :=
  ((if e%4 < 2 then x else y) % 2^32).field (2*(e%2)) 2

variable (F : Frame H) (G : Supply H) (U : H.Units)
  (all : ∀ t, H.Present t) (access : Accesses c f.ℓ H.X c.count)
  (done : S.prog.Complete H.runs) (A : Active c t b)
include F G U all access done A

theorem delivered_lse :
    let R := expected H t b
    ∃ l w, Result (R.padded (c.count b)) R.max R.sums 0 l w ∧
      Once f.ℓ H.X (2,t.2.1.val)
        (c.base .lse + 4*c.logIndex (token c t b) (head c t b) 0) 4 (l%2^32) := by
  have lt := (H.combine_thread A.third).1
  obtain ⟨u,same,ux,uid⟩ := exists_tid H A.third (show 32*(t.2.2.val/32) < 256 by omega)
  have B := A.peer (u:=u) (congrArg Fin.val same) ux
  have warp : u.2.2.val/32 = t.2.2.val/32 := by omega
  have lead : u.2.2.val%32 = 0 := by omega
  obtain ⟨z,P,full⟩ := finished F G U all done B
  have at_ := lse_entry (R:=expected H u b) (c:=c) (p:=p) (a:=a) (b:=b) lead
  obtain ⟨r,hr,_,⟨l,⟨w,res⟩,rfl⟩,_⟩ := ran P
    (by rw [full]; exact (List.getElem?_eq_some_iff.mp at_).1) at_
  obtain ⟨ev,write⟩ := (History.Present.visible H (all u) hr) (k:=0) (j:=0) rfl
  have one := published F G U all access B (.lse lead) write (d:=0) (n:=4) le_rfl
  have row : token c u b = token c t b := by simp only [token,flat,startRow,ux,warp]
  have hd : head c u b = head c t b := by simp only [head,flat,startRow,ux,warp]
  rw [ux,row,hd,Nat.field,pow_zero,Nat.div_one,Nat.mod_eq_of_lt
    (show l%2^32 < 256^4 from Nat.mod_lt _ (by decide))] at one
  obtain ⟨_,peakEq,sumEq,_⟩ := expected_same H b ux warp
  simp only [answers,History.combine_lane,lead,padded_same H b ux warp,peakEq,sumEq] at res
  exact ⟨l,w,res,one⟩

theorem delivered_output (lane : t.2.2.val%32 = e/4) :
    let R := expected H t b
    ∃ x y, Rounded (blocks R c p t b) (R.trips (c.count b)) x y ∧
      Once f.ℓ H.X (2,t.2.1.val)
        (c.base .out + 2*c.vector (token c t b) (head c t b) e 0) 2 (component x y e) := by
  obtain ⟨z,P,full⟩ := finished F G U all done A
  have at_ := output_entry (t:=t) (p:=p) (a:=a) (c:=c) (b:=b) (trips_small H (expected H t b) b)
  obtain ⟨r,hr,_,⟨x,y,ok,rfl⟩,_⟩ := ran P
    (by rw [full]; exact (List.getElem?_eq_some_iff.mp at_).1) at_
  refine ⟨x,y,ok,?_⟩
  have vis := History.Present.visible H (all t) hr
  by_cases low : e%4 < 2
  · obtain ⟨ev,write⟩ := vis (k:=0) (j:=0) rfl
    have one := published F G U all access A (.out 0 (by decide)) write
      (d:=2*(e%2)) (n:=2) (by omega)
    rw [component,if_pos low]
    rw [show 2*c.vector (token c t b) (head c t b) e 0 =
      2*c.vector (token c t b) (head c t b) (4*(t.2.2.val%32)) 0 + 4*0 + 2*(e%2)
      by unfold Call.vector; omega]
    exact one
  obtain ⟨ev,write⟩ := vis (k:=0) (j:=1) rfl
  have one := published F G U all access A (.out 1 (by decide)) write
    (d:=2*(e%2)) (n:=2) (by omega)
  rw [component,if_neg low]
  rw [show 2*c.vector (token c t b) (head c t b) e 0 =
    2*c.vector (token c t b) (head c t b) (4*(t.2.2.val%32)) 0 + 4*1 + 2*(e%2)
    by unfold Call.vector; omega]
  exact one

end Lachesis.FA4SplitContext.Combine
