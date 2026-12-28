import Kernels.FA4Backward.Main.FinalBursts

/-! # The four 16 KiB reductions

Only the first warp of each warpgroup takes the branch, and only
its elected lane issues. The first strip of each gradient is read
before reuse of its source. The second V issue joins the following
first K issue at 2846. The second K issue commits and drains
its own group before exit. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {x : Grad} {s : Nat}

def reduce (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  Act.cpReduce D t (src t x) (dest D t x s) 4096

def issue (D : Setup S) (t : S.Thread) (pc : Nat) (x : Grad) (s : Nat) :=
  let p := picked D t pc [reduce D t x s]
  gate (warp t%4 = 0) (if s = 0 ∨ x = .k then p ++ [fixed Reduce.commit,fixed (Reduce.wait 0)] else p)

theorem dstDisp (h : Active D t) (hx : x ≠ .q) (hs : s < 2) :
    some (ofInt 64 ((dest D t x s : Int)+0)) = some (dest D t x s) :=
  congrArg some (ofInt_add (by omega) (inside h hx hs).2.2.1)

theorem srcDisp (h : Active D t) (x : Grad) :
    some (ofInt 32 (((base t+src t x : Nat) : Int)+0)) = some (base t+src t x) := by
  have fit := (src_ok t x).1
  exact congrArg some (ofInt_add (by omega) (h.shared_lt (by omega)))

theorem s2806 (h : Active D t) : Piece t 2785 2793 (r2806 D t) (r2806 D t)
    (extra t) (issue D t 2786 .v 0) := by
  intro n m log f done cont
  refine Piece.skip (j:=2793) (f:=picked D t 2786 [reduce D t .v 0] ++
      [fixed Reduce.commit,fixed (Reduce.wait 0)]) h rfl rfl rfl (by decide) ?_ cont
  intro n m log f done cont
  rw [List.append_assoc]
  refine Piece.run (n:=n+2) (Piece.pick (j:=2791) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?endStep
  case endStep =>
    intro rs len _
    refine h.groupCommit rfl rfl ?_
    refine h.groupRead rfl rfl ?_
    have ok := cont (rs ++ [Reduce.commit,Reduce.wait 0]) (by simp only [List.length_append,len]; rfl) trivial
    rw [List.reverse_append,List.append_assoc] at ok
    exact ok
  intro n m log f done cont
  have hx : Grad.v ≠ .q := by decide
  obtain ⟨lo,hi,_,al⟩ := inside h hx (s:=0) (by decide)
  obtain ⟨fit,aligned⟩ := src_ok t .v
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=16384) rfl ?_
  refine h.cpReduce (k:=4096) rfl rfl (dstDisp h hx (s:=0) (by decide)) (srcDisp h .v) rfl
    lo hi al fit aligned (by decide) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont [Reduce.bulk D t (src t .v) (dest D t .v 0) 4096 u] rfl trivial)

theorem s2834 (h : Active D t) : Piece t 2812 2819 (r2821 D t) (r2821 D t)
    (extra t) (issue D t 2813 .v 1) := by
  intro n m log f done cont
  refine Piece.skip (j:=2819) (f:=picked D t 2813 [reduce D t .v 1]) h rfl rfl rfl (by decide) ?_ cont
  intro n m log f done cont
  refine Piece.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_ cont
  intro n m log f done cont
  have hx : Grad.v ≠ .q := by decide
  obtain ⟨lo,hi,lt,al⟩ := inside h hx (s:=1) (by decide)
  obtain ⟨fit,aligned⟩ := src_ok t .v
  have add : AluOp.apply (.add 64) [origin D t .v,16384] = dest D t .v 1 :=
    Nat.mod_eq_of_lt lt
  refine Go.alu h.text rfl rfl rfl rfl rfl add ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=16384) rfl ?_
  refine h.cpReduce (k:=4096) rfl rfl (dstDisp h hx (s:=1) (by decide)) (srcDisp h .v) rfl
    lo hi al fit aligned (by decide) rfl ?_
  intro u
  have keep (p q : Nat) : Keeps ((2601,q)::(2600,p)::r2821 D t) (r2821 D t) := by
    iterate 19 refine ⟨rfl,?_⟩
    exact True.intro
  exact Go.sel (keep (dest D t .v 1) 16384)
    (cont [Reduce.bulk D t (src t .v) (dest D t .v 1) 4096 u] rfl trivial)

theorem s2863 (h : Active D t) : Piece t 2840 2848 (r2851 D t) (r2851 D t)
    (extra t) (issue D t 2841 .k 0) := by
  intro n m log f done cont
  refine Piece.skip (j:=2848) (f:=picked D t 2841 [reduce D t .k 0] ++
      [fixed Reduce.commit,fixed (Reduce.wait 0)]) h rfl rfl rfl (by decide) ?_ cont
  intro n m log f done cont
  rw [List.append_assoc]
  refine Piece.run (n:=n+2) (Piece.pick (j:=2846) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?endStep
  case endStep =>
    intro rs len _
    refine h.groupCommit rfl rfl ?_
    refine h.groupRead rfl rfl ?_
    have ok := cont (rs ++ [Reduce.commit,Reduce.wait 0]) (by simp only [List.length_append,len]; rfl) trivial
    rw [List.reverse_append,List.append_assoc] at ok
    exact ok
  intro n m log f done cont
  have hx : Grad.k ≠ .q := by decide
  obtain ⟨lo,hi,_,al⟩ := inside h hx (s:=0) (by decide)
  obtain ⟨fit,aligned⟩ := src_ok t .k
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=16384) rfl ?_
  refine h.cpReduce (k:=4096) rfl rfl (dstDisp h hx (s:=0) (by decide)) (srcDisp h .k) rfl
    lo hi al fit aligned (by decide) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont [Reduce.bulk D t (src t .k) (dest D t .k 0) 4096 u] rfl trivial)

theorem s2888 (h : Active D t) : Piece t 2864 2873 (r2875 D t) (r2875 D t)
    (extra t) (issue D t 2865 .k 1) := by
  intro n m log f done cont
  refine Piece.skip (j:=2873) (f:=picked D t 2865 [reduce D t .k 1] ++
      [fixed Reduce.commit,fixed (Reduce.wait 0)]) h rfl rfl rfl (by decide) ?_ cont
  intro n m log f done cont
  rw [List.append_assoc]
  refine Piece.run (n:=n+2) (Piece.pick (j:=2871) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?endStep
  case endStep =>
    intro rs len _
    refine h.groupCommit rfl rfl ?_
    refine h.groupRead rfl rfl ?_
    have ok := cont (rs ++ [Reduce.commit,Reduce.wait 0]) (by simp only [List.length_append,len]; rfl) trivial
    rw [List.reverse_append,List.append_assoc] at ok
    exact ok
  intro n m log f done cont
  have hx : Grad.k ≠ .q := by decide
  obtain ⟨lo,hi,lt,al⟩ := inside h hx (s:=1) (by decide)
  obtain ⟨fit,aligned⟩ := src_ok t .k
  have add : AluOp.apply (.add 64) [origin D t .k,16384] = dest D t .k 1 :=
    Nat.mod_eq_of_lt lt
  refine Go.alu h.text rfl rfl rfl rfl rfl add ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=16384) rfl ?_
  refine h.cpReduce (k:=4096) rfl rfl (dstDisp h hx (s:=1) (by decide)) (srcDisp h .k) rfl
    lo hi al fit aligned (by decide) rfl ?_
  intro u
  have keep (p q : Nat) : Keeps ((2682,q)::(2681,p)::r2875 D t) (r2875 D t) := by
    iterate 22 refine ⟨rfl,?_⟩
    exact True.intro
  exact Go.sel (keep (dest D t .k 1) 16384)
    (cont [Reduce.bulk D t (src t .k) (dest D t .k 1) 4096 u] rfl trivial)

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.s2806
#print axioms Lachesis.Backward.Main.Final.s2888
