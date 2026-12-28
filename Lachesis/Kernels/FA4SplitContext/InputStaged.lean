import Kernels.FA4SplitContext.InputSeats

/-! # A paired read takes its four-byte components from the corresponding seats -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Tile Exec Exec.Ring2
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j m s g d k n o a' : Nat}
  {w e z : H.E} {v : Val} {B : Block c}
  (F : Frame H) (K : Certified H) (all : ∀ t, H.Present t)
open Output (atByte)
open Rows

include F K all in
theorem staged {r a b : Nat} (wait : At H u.2.1.val u s j) (gt : j < n)
    (ha : a<8) (hb : b<4) (hr : r<2)
    (read : H.X.ev e=.own u (u,n) 0
      (.acc ⟨shared u.2.1.val (pull u.2.2.val s a b+8*r) 8,.read .weak .ret v⟩))
    (hit : H.X.In e (atByte x o)) :
    ∃ t : S.Thread, t.1.val=1 ∧ t.2.2.val/128=2 ∧
      ∃ q w y g d k, H.X.ev w=.own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak y⟩) ∧
        H.X.In w (atByte x o) ∧ H.X.Cause w e ∧ w≠e := by
  rw [In,W15.shared_fp read] at hit
  obtain ⟨l,hl,eq⟩ := W15.shared_byte hit
  have row : bank u.2.2.val+16*a<128 := by unfold bank;omega
  obtain ⟨t,i,v',z,arr,seat,issue⟩ := reach F K all wait row
  let col := u.2.2.val%8+8*b
  have up : col<32 := by unfold col;omega
  obtain ⟨q,w,y,lt,write⟩ := from_seat K all arr issue
    (g:=col/2) (d:=col%2) (k:=2*r+l/4) (by omega) (by omega) (by omega)
  refine ⟨t,arr.launch,arr.group,q,w,y,_,_,_,write,?_,
    transfer_order F K all arr wait lt write gt read,?_⟩
  · rw [In,W15.shared_fp write,eq]
    apply List.mem_map.mpr
    refine ⟨l%4,List.mem_range.mpr (by omega),?_⟩
    rw [arr.cta,←seat,show 2*(col/2)+col%2=col by omega]
    unfold pull col
    simp only [Prod.mk.injEq,Loc.byte.injEq,true_and]
    omega
  intro eqWE
  subst e
  have wr : H.X.Writes w := by rw [Writes,acc?,write];rfl
  rw [Writes,acc?,read] at wr
  cases wr

include K all in
theorem read_protected (wait : At H u.2.1.val u s j) (gt : j < n)
    (read : H.X.ev e=.own u (u,n) 0 (.acc ⟨shared u.2.1.val o 8,.read .weak .ret v⟩)) :
    Protects H u s e := by
  obtain ⟨v',_,hv,_⟩ := wait.raw
  obtain ⟨a,ev⟩ := all u hv
  obtain ⟨q,w,y,lt,write⟩ := from_seat K all wait ev
    (g:=0) (d:=0) (k:=0) (by decide) (by decide) (by decide)
  obtain ⟨r,b,i,l,z,rd,hb,p,q',t⟩ := K.protects wait.launch wait.group wait.half
    (by decide) (by decide) (by decide) write
  have later := H.po write read (.inl (lt.trans gt))
  exact ⟨r,b,i,l,z,rd,hb,p,H.graph.po_trans q' later,H.graph.po_trans t later⟩

end Lachesis.FA4SplitContext.Corr.Fix.Transpose
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.staged
