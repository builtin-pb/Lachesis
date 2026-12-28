import Kernels.FA4Backward.Main.FinalStore

/-! # The four TMEM load sites and their eight-store tails

The first site computes the common store pointer after the register
wait. Subsequent sites keep it live. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

def r2790 (D : Setup S) (t : S.Thread) : Regs :=
  [(2515,ind (warp t%4 ≠ 0)), (2514,warp t%4),
   (2513,Reduce.address t (column t .v 0)), (2512,common t), (2509,shifted t),
   (2508,base t + src t .v), (2507,start t), (2505,group t), (2503,tid t)] ++ r2764 D t

def r2803 (D : Setup S) (t : S.Thread) : Regs := (2554,ptr t)::r2790 D t

def r2806 (D : Setup S) (t : S.Thread) : Regs := (2555,(bid t).val)::r2803 D t

def r2821 (D : Setup S) (t : S.Thread) : Regs :=
  (2564,ind (warp t%4 ≠ 0))::(2563,Reduce.address t (column t .v 1))::r2806 D t

def r2851 (D : Setup S) (t : S.Thread) : Regs :=
  (2604,ind (warp t%4 ≠ 0))::(2603,Reduce.address t (column t .k 0))::
    (2602,base t + src t .k)::r2806 D t

def r2875 (D : Setup S) (t : S.Thread) : Regs :=
  (2645,ind (warp t%4 ≠ 0))::(2644,Reduce.address t (column t .k 1))::r2851 D t

theorem s2790 (h : Active D t) : Piece t 2769 2782
    (r2790 D t) (r2803 D t) 2 (burst t 2769 .v 0) (Captured t 2769 .v 0) := by
  intro n m log tail done cont
  refine h.tcLoad (d:=2520) rfl rfl rfl (column_bound t .v (s:=0) (by decide)) ?_
  intro u v
  refine h.tcWait rfl rfl ?_
  intro w
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.2.2 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (store_base h) ?_
  refine eight (pc:=2774) (d:=2520) (x:=.v) (u:=u) (v:=v) h (by decide) ?_ rfl ?_ ?_
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  refine Go.sel (b':=r2803 D t) (by trivial) ?_
  exact cont (readLog t 2769 .v 0 m u v w) rfl ⟨u,v,w,rfl⟩

theorem s2821 (h : Active D t) : Piece t 2800 2810
    (r2821 D t) (r2821 D t) 2 (burst t 2800 .v 1) (Captured t 2800 .v 1) := by
  intro n m log tail done cont
  refine h.tcLoad (d:=2565) rfl rfl rfl (column_bound t .v (s:=1) (by decide)) ?_
  intro u v
  refine h.tcWait rfl rfl ?_
  intro w
  refine eight (pc:=2802) (d:=2565) (x:=.v) (u:=u) (v:=v) h (by decide) ?_ rfl ?_ ?_
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  refine Go.sel (b':=r2821 D t) (by trivial) ?_
  exact cont (readLog t 2800 .v 1 m u v w) rfl ⟨u,v,w,rfl⟩

theorem s2851 (h : Active D t) : Piece t 2828 2838
    (r2851 D t) (r2851 D t) 2 (burst t 2828 .k 0) (Captured t 2828 .k 0) := by
  intro n m log tail done cont
  refine h.tcLoad (d:=2608) rfl rfl rfl (column_bound t .k (s:=0) (by decide)) ?_
  intro u v
  refine h.tcWait rfl rfl ?_
  intro w
  refine eight (pc:=2830) (d:=2608) (x:=.k) (u:=u) (v:=v) h (by decide) ?_ rfl ?_ ?_
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  refine Go.sel (b':=r2851 D t) (by trivial) ?_
  exact cont (readLog t 2828 .k 0 m u v w) rfl ⟨u,v,w,rfl⟩

theorem s2875 (h : Active D t) : Piece t 2852 2862
    (r2875 D t) (r2875 D t) 2 (burst t 2852 .k 1) (Captured t 2852 .k 1) := by
  intro n m log tail done cont
  refine h.tcLoad (d:=2646) rfl rfl rfl (column_bound t .k (s:=1) (by decide)) ?_
  intro u v
  refine h.tcWait rfl rfl ?_
  intro w
  refine eight (pc:=2854) (d:=2646) (x:=.k) (u:=u) (v:=v) h (by decide) ?_ rfl ?_ ?_
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  refine Go.sel (b':=r2875 D t) (by trivial) ?_
  exact cont (readLog t 2852 .k 1 m u v w) rfl ⟨u,v,w,rfl⟩

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.s2790
#print axioms Lachesis.Backward.Main.Final.s2875
