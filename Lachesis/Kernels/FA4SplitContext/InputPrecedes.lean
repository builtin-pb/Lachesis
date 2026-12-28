import Kernels.FA4SplitContext.InputStaged
import Kernels.FA4SplitContext.InputOrdered
import Kernels.FA4SplitContext.CorrQueryFill

/-! # The last scalar store precedes the transpose read, as do all overlapping fills -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Tile Exec Exec.Ring2
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j m s g d k n o a' : Nat}
  {w e z : H.E} {v : Val} {B : Block c}
  (F : Frame H) (K : Certified H) (all : ∀ t, H.Present t)
open Rows
open Output (atByte)
variable (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  {h : H.E} {b' : Access Location H.E .unit}
include F K all D G R U

theorem delivered {r a' b : Nat} (wait : At H u.2.1.val u s j) (gt : j < n)
    (live : u.2.1.val<c.tickets c.batch)
    (ha : a'<8) (hb : b<4) (hr : r<2)
    (read : H.X.ev e=.own u (u,n) 0
      (.acc ⟨shared u.2.1.val (pull u.2.2.val s a' b+8*r) 8,.read .weak .ret v⟩))
    (hit : H.X.In e (atByte x o)) : KV.Delivered H (atByte x o) e := by
  obtain ⟨t,ht,grp,q,w,y,g,d,k,write,atW,before,ne⟩ := staged F K all wait gt ha hb hr read hit
  have raw := hit
  rw [In,W15.shared_fp read] at raw
  obtain ⟨l,hl,eq⟩ := W15.shared_byte raw
  simp [atByte] at eq
  obtain ⟨rfl,eq⟩ := eq
  have row : bank u.2.2.val+16*a'<128 := by unfold bank;omega
  have end_ := (pad_bound wait.half row (v:=u.2.2.val%8+8*b) (by omega)).2
  have lo : 3072≤o := by unfold pull pad at eq;omega
  have hi : o<134144 := by unfold pull at eq;omega
  constructor
  · exact ⟨w,by rw [Writes,acc?,write];rfl,not_init_own write,atW,ne,before⟩
  intro e' wr ni there
  left
  rcases output_owner F (x:=u.2.1.val) (j:=o) (by unfold Output.used;omega) wr ni there with
    ⟨a,_,_,_,_,ha',_,role,ev⟩|⟨_,_,_,unit⟩
  · have group : a.2.2.val/128=2 := (role.resolve_left (by rintro ⟨_,_⟩;omega)).2
    obtain rfl := K.pad_unique ha' ht group grp ev write there atW
    exact before
  have fill := Overlay.high_fill F D G R U live unit wr lo hi there
  have guard := read_protected K all wait gt read
  have waited : ∃ r, H.X.fp r = shared u.2.1.val (160+8*s) 8 ∧ H.X.Reads r ∧ H.X.obj r := by
    obtain ⟨r,_,_,_,_,ev,_⟩ := guard
    exact ⟨r,W15.shared_fp ev,by rw [Exec.Reads,acc?,ev];rfl,by rw [obj,acc?,ev];rfl⟩
  obtain ⟨A,z,last⟩ := Overlay.occupied F D G R live wait.half waited
  exact fill.before last wait.launch ⟨_,there⟩ (by rw [tcgen05,read]) (by rw [proxy,read])
    (by rw [Exec.address,read];rfl) guard

end Lachesis.FA4SplitContext.Corr.Fix.Transpose
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.delivered
