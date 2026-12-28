import Kernels.SpeculativeTree.Loose

/-! # One traversal of either link without assuming that it is in range -/

namespace Lachesis.SpeculativeTree.Loose
open Front Flow
variable {S : Launches} {t : S.Thread} {T : Unchecked (S:=S) t}
  {x : Batch} {b j r s k p i a c : Nat}
  (h : OfText (S.prog.env t) walkText.line 134 0)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
include h

theorem nextChild (hd : j+1 < x.depth) (hr : r < 2^32) (hs : s < 2^32)
    (P : T.Walk k k 51 0 (parent x b j r s c p) []) : Advances T x b k := by
  let o := (p+x.row b 0)%2^64
  let d := (o*8)%2^64
  let y := (x.ptr .child+d)%2^64
  have P := P.alu (ns:=[p,x.row b 0]) (w:=o) h rfl rfl rfl rfl rfl (a_add _ _)
  have P := P.alu (ns:=[o,3]) (w:=d) h rfl rfl rfl rfl rfl (a_shl (P:=8) rfl)
  have P := P.alu (ns:=[x.ptr .child,d]) (w:=y) h rfl rfl rfl rfl rfl (a_add _ _)
  obtain ⟨i,rr,P,read⟩ := History.arbitraryRead (x:=x) (y:=y) P h rfl rfl rfl
  have P := P.alu (ns:=[i,2^64-1]) h rfl rfl rfl rfl rfl (a_eq _ _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[2^64-1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=ind (i%2^64 = (2^64-1)%2^64)) h rfl rfl rfl
  split at P
  · exact ⟨k+8,_,_,_,by omega,P.keep (child x b j r s c i 0) (by repeat' first | refine ⟨rfl,?_⟩ | trivial),
      Confinement.one read _,.child hd hr hs⟩
  · exact ⟨k+8,_,_,_,by omega,P.keep (stopped x b j r s) (by repeat' first | refine ⟨rfl,?_⟩ | trivial),
      Confinement.one read _,.stopped hd hr hs⟩

theorem stop (hd : j+1 < x.depth) (hd32 : x.depth < 2^32)
    (hr : r < 2^32) (hs : s < 2^32)
    (P : T.Walk k k 106 0 (stopped x b j r s) []) : Advances T x b k := by
  have P := P.alu (ns:=[j+1,1]) (w:=j+2) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[j+2,x.depth]) (w:=ind (j+2 < x.depth)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt hd32])
  have P := P.alu (ns:=[0,ind (j+2 < x.depth)]) (w:=0) h rfl rfl rfl rfl rfl
    (by unfold ind; split <;> rfl)
  have P := P.branch (w:=0) h rfl rfl rfl
  exact ⟨k+4,_,_,_,by omega,P.keep (last x b j r s) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,
    by simp [Confinement],.last (by omega) hr hs⟩

theorem score (hd : j+1 < x.depth) (hr : r < 2^32) (hs : s < 2^32)
    (P : T.Walk k k 59 0 (child x b j r s c i a) []) : Advances T x b k := by
  let g := (i+x.row b 0)%2^64
  let o := (g*8)%2^64
  let u := (x.ptr .candidate+o)%2^64
  have P := P.alu (ns:=[i,x.row b 0]) (w:=g) h rfl rfl rfl rfl rfl (a_add _ _)
  have P := P.alu (ns:=[g,3]) (w:=o) h rfl rfl rfl rfl rfl (a_shl (P:=8) rfl)
  have P := P.alu (ns:=[x.ptr .candidate,o]) (w:=u) h rfl rfl rfl rfl rfl (a_add _ _)
  obtain ⟨z,rz,P,Rz⟩ := History.arbitraryRead (x:=x) (y:=u) P h rfl rfl rfl
  let d := (z+s)%2^64
  let off := d*4%2^64
  let pos := (x.ptr .target+off)%2^64
  have hd' : d < 2^64 := Nat.mod_lt _ (by decide)
  have P := P.alu (ns:=[s]) (w:=s) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt (hs.trans (by decide : 2^32 < 2^64))])
  have P := P.alu (ns:=[z,s]) (w:=d) h rfl rfl rfl rfl rfl (a_add _ _)
  have P := P.alu (ns:=[d,2]) (w:=off) h rfl rfl rfl rfl rfl (a_shl (P:=4) rfl)
  have P := P.alu (ns:=[x.ptr .target,off]) (w:=pos) h rfl rfl rfl rfl rfl (a_add _ _)
  obtain ⟨q,rq,P,Rq⟩ := History.arbitraryRead (x:=x) (y:=pos) P h rfl rfl rfl
  have ok := (Confinement.one Rz (k+3)).append (Confinement.one Rq (k+8))
  obtain ⟨w,_,P⟩ := P.any (ns:=[a,q]) h rfl rfl rfl rfl
    (AluOp.exists_gives_f32 .add .rn false false _)
  have P := P.alu (ns:=[q,0]) h rfl rfl rfl rfl rfl rfl
  have P := P.branch h rfl rfl rfl
  split at P
  · obtain ⟨y,_,P⟩ := P.any (ns:=[w,x.acc]) h rfl rfl rfl rfl
      (AluOp.exists_gives_f32 .div .rn false false _)
    have P := P.alu (ns:=[c,y]) h rfl rfl rfl rfl rfl rfl
    have P := P.alu (ns:=[q,x.single]) h rfl rfl rfl rfl rfl rfl
    have P := P.alu h rfl rfl rfl rfl rfl rfl
    have P := P.branch h rfl rfl rfl
    have P := P.keep (scores x b j r s c i w o z d q) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    split at P
    · exact ⟨k+17,_,_,_,by omega,P,ok,.accept hd hr⟩
    · exact ⟨k+17,_,_,_,by omega,P,ok,.reject hd hr hs hd'⟩
  · have P := P.keep (scores x b j r s c i w o z d q) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    exact ⟨k+12,_,_,_,by omega,P,ok,.reject hd hr hs hd'⟩

end Lachesis.SpeculativeTree.Loose
