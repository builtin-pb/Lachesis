import Kernels.FA4Backward.Main.Amount
import Kernels.FA4Backward.Main.Trips

/-! # One turn of the producer

After dK we can advance the dS parity. Waiting for both exchange
signals before dQ permits dS reuse. The dP space is needed again
by dV. Its wait sees the advanced parity. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Lachesis.Flow Chunks Main.Bundle

variable {S : Launches} {D : Setup S} {t : S.Thread} {i n m : Nat}
  {f : List Act} {done : List Record → Prop} {log : List Record}

set_option maxRecDepth 24576
set_option maxHeartbeats 3200000

def mid (D : Setup S) (t : S.Thread) (i j k : Nat) : Regs :=
  [(800,i),(799,(i+1)%2),(798,(i+1)%2),(797,dqLow 148480 0),(796,dqLow 181248 0),
   (795,k%2),(794,j%2),(793,k%2),(792,k%2),(791,(k+1)%2),
   (766,acc i),(789,(1024+99328)/16),(786,more D t)] ++ saved D t

theorem midLive (D : Setup S) (t : S.Thread) (i j k : Nat) : Live 801 (mid D t i j k) :=
  ⟨rfl,by trivial⟩

def a1114 (D : Setup S) (t : S.Thread) (i : Nat) : List Act :=
  [waitAt t 0 ((i+1)%2)] ++
  [waitAt t 152 ((i+1)%2)] ++
  [after] ++
  a1117 D t ++
  report D t 1052 64 ++
  report D t 1057 8 ++
  [waitAt t 304 (i%2)] ++
  [waitAt t 88 (i%2)] ++
  [after] ++
  aK D t 1065 (acc i) ++
  report D t 1100 312

theorem s1114 (h : Active D t) (e : block t%2 = 0)
    (cont : ∀ l, (script t done).Walk t (round 2) n 1106 (m+8) (mid D t i (i+1) i) f l) :
    (script t done).Walk t (round 2) (n+104) 1002 m
      (cursor D t i) (a1114 D t i ++ f) log := by
  have live := cursorLive D t i
  simp only [a1114,List.append_assoc,List.cons_append,List.nil_append]
  refine waitAt_step h live rfl rfl (p:=0) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=152) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Span.run (n:=n+54) (s1117 h e (live.up (by decide)) (by trivial)) ?_
  intro _
  refine Span.run (n:=n+49) (multicast (pc:=1052) (j:=64) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Span.run (n:=n+44) (multicast (pc:=1057) (j:=8) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=304) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=88) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Span.run (n:=n+6) (s1172 h e (acc_small i) (live.up (by decide)) (by trivial)) ?_
  intro _
  refine Span.run (n:=n+1) (multicast (pc:=1100) (j:=312) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.sel (b':=mid D t i (i+1) i) (by trivial) ?_
  exact cont _

def a1208 (D : Setup S) (t : S.Thread) (i : Nat) : List Act :=
  [waitAt t 16 ((i+1)%2)] ++
  [after] ++
  a1210 D t ++
  report D t 1155 80 ++
  [waitAt t 96 (i%2)] ++
  [waitAt t 352 (i%2)] ++
  [after] ++
  a1280 D t 0 ++ a1280 D t 1 ++
  report D t 1275 144 ++
  report D t 1280 336

theorem s1208 (h : Active D t) (e : block t%2 = 0)
    (cont : ∀ l, (script t done).Walk t (round 2) n 1285 (m+20) (mid D t i (i+1) i) f l) :
    (script t done).Walk t (round 2) (n+287) 1106 m
      (mid D t i (i+1) i) (a1208 D t i ++ f) log := by
  have live := midLive D t i (i+1) i
  simp only [a1208,List.append_assoc,List.cons_append,List.nil_append]
  refine waitAt_step h live rfl rfl (p:=16) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Span.run (n:=n+238) (s1210 h e (live.up (by decide)) (by trivial)) ?_
  intro _
  refine Span.run (n:=n+233) (multicast (pc:=1155) (j:=80) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=96) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=352) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  rw [← List.append_assoc (a1280 D t 0) (a1280 D t 1)]
  refine s1276 (n:=n+10) h e (live.up (by decide)) (by trivial) ?_
  intro _
  refine Span.run (n:=n+5) (multicast (pc:=1275) (j:=144) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Span.run (n:=n+0) (multicast (pc:=1280) (j:=0) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  exact cont _

def a1398 (D : Setup S) (t : S.Thread) (i : Nat) : List Act :=
  [waitAt t 72 ((i+1)%2)] ++
  [after] ++
  a1404 D t ++
  report D t 1322 24

theorem s1398 (h : Active D t) (e : block t%2 = 0)
    (cont : ∀ l, (script t done).Walk t (round 2) n 1327 (m+2) (mid D t i (i+1) (i+1)) f l) :
    (script t done).Walk t (round 2) (n+42) 1285 m
      (mid D t i (i+1) i) (a1398 D t i ++ f) log := by
  have live := midLive D t i (i+1) (i+1)
  simp only [a1398,List.append_assoc,List.cons_append,List.nil_append]
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd (i+1)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.sel (b':=mid D t i (i+1) (i+1)) (by trivial) ?_
  refine waitAt_step h live rfl rfl (p:=72) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Span.run (n:=n+5) (s1404 h e (live.up (by decide)) (by trivial)) ?_
  intro _
  refine Span.run (n:=n+0) (multicast (pc:=1322) (j:=24) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  exact cont _

def a1446 (D : Setup S) (t : S.Thread) (i : Nat) : List Act :=
  report D t 1333 112 ++
  [waitAt t 304 (i%2)] ++
  [waitAt t 88 (i%2)] ++
  [after] ++
  aK D t 1341 (acc i) ++
  report D t 1376 312 ++
  report D t 1381 120 ++
  [waitAt t 96 (i%2)] ++
  [waitAt t 352 (i%2)] ++
  [waitAt t 152 ((i+1)%2)] ++
  [after] ++
  a1507 D t 0 ++ a1507 D t 1 ++
  report D t 1502 144 ++ report D t 1507 336 ++
  [waitAt t 152 ((i+2)%2),after]

theorem s1446 (h : Active D t) (e : block t%2 = 0)
    (cont : ∀ l, (script t done).Walk t (round 2) n 1595 (m+25) (held D t) f l) :
    (script t done).Walk t (round 2) (n+291) 1333 m
      (phase D t i) (a1446 D t i ++ f) log := by
  have live := phaseLive D t i
  simp only [a1446,List.append_assoc,List.cons_append,List.nil_append]
  refine Span.run (n:=n+286) (multicast (pc:=1333) (j:=112) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=304) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=88) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Span.run (n:=n+248) (s1454 h e (acc_small i) (live.up (by decide)) (by trivial)) ?_
  intro _
  refine Span.run (n:=n+243) (multicast (pc:=1376) (j:=312) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Span.run (n:=n+238) (multicast (pc:=1381) (j:=0) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=96) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=352) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine waitAt_step h live rfl rfl (p:=152) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  rw [← List.append_assoc (a1507 D t 0) (a1507 D t 1)]
  refine s1503 (n:=n+14) h e (live.up (by decide)) (by trivial) ?_
  intro _
  refine Span.run (n:=n+9) (multicast (pc:=1502) (j:=144) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Span.run (n:=n+4) (multicast (pc:=1507) (j:=0) h e live
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd (i+1)) ?_
  refine waitAt_step h (l:=1137) ⟨rfl,by trivial⟩ rfl rfl
    (p:=152) rfl rfl (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Go.jump h.text rfl rfl ?_
  refine Go.sel (b':=held D t) (by trivial) ?_
  exact cont _

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.s1446
