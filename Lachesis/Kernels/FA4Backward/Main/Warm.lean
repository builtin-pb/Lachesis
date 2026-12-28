import Kernels.FA4Backward.Main.Between
import Kernels.FA4Backward.Main.Issuer
import Kernels.FA4Backward.Main.Bundle

/-! # Initial products before the main loop

The issuer waits for K,Q and then V,G. It reports scores, releases
the Q buffer before waiting for V,G, reports dP and finally releases G after the first dV.
The broadcast descriptors survive into the loop. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Lachesis.Flow Chunks Main.Bundle

variable {S : Launches} {D : Setup S} {t : S.Thread}
set_option maxRecDepth 24576
set_option maxHeartbeats 3200000

def r887 (D : Setup S) (t : S.Thread) : Regs :=
  (661,0)::inputs D t

def r960 (D : Setup S) (t : S.Thread) : Regs :=
  (700,0)::(r944 ++ r887 D t)

def r1026 (D : Setup S) (t : S.Thread) : Regs :=
  (736,0)::(r1018 ++ r960 D t)

def saved (D : Setup S) (t : S.Thread) : Regs :=
  r1063 ++ r1026 D t

def warm (D : Setup S) (t : S.Thread) : List Act :=
  [waitAt t 0 0,waitAt t 72 1,after] ++ a887 D t ++ report D t 833 64 ++
  report D t 838 8 ++ [waitAt t 16 0] ++
  [waitAt t 88 1,after] ++ a960 D t ++ report D t 906 80 ++
  [waitAt t 72 0,after] ++ a1026 D t ++ report D t 951 24

theorem base_reg (e : block t%2 = 0) {b : Regs} (ha : b.lookup 32 = some (base t)) :
    b.lookup 32 = some 1024 := by rw [ha,base,e]; rfl

theorem scoreLive (D : Setup S) (t : S.Thread) : Live 665 (r887 D t) := ⟨rfl,by trivial⟩
theorem gradLive (D : Setup S) (t : S.Thread) : Live 704 (r960 D t) := ⟨rfl,by trivial⟩
theorem valLive (D : Setup S) (t : S.Thread) : Live 738 (r1026 D t) := ⟨rfl,by trivial⟩
theorem savedLive (D : Setup S) (t : S.Thread) : Live 758 (saved D t) := ⟨rfl,by trivial⟩

theorem s882 (h : Active D t) (e : block t%2 = 0) :
    Span t 771 956 2 2 (inputs D t) (saved D t) 16 (warm D t) := by
  have a := scoreLive D t
  have b := gradLive D t
  have c := valLive D t
  have da : Live 692 (r944 ++ r887 D t) := extend a (by decide) rfl rfl (by trivial)
  have db : Live 732 (r1018 ++ r960 D t) := extend b (by decide) rfl rfl (by trivial)
  intro n m log f done cont
  simp only [warm,List.append_assoc,List.cons_append,List.nil_append]
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine waitAt_step h (l:=662) ⟨rfl,by trivial⟩ rfl rfl (p:=0) rfl rfl
    (by decide) (by decide) rfl ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine waitAt_step h (l:=664) ⟨rfl,by trivial⟩ rfl rfl (p:=72) rfl rfl
    (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Go.sel (b':=r887 D t) (by trivial) ?_
  refine Span.run (n:=n+123) (s887 h e a ⟨base_reg e rfl,rfl,trivial⟩) ?_
  intro _
  refine Span.run (n:=n+118) (multicast (pc:=833) (j:=64) h e da
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Span.run (n:=n+113) (multicast (pc:=838) (j:=8) h e da
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine waitAt_step h (l:=701) ⟨rfl,by trivial⟩ rfl rfl (p:=16) rfl rfl
    (by decide) (by decide) rfl ?_
  intro _
  refine Go.sel (b':=r960 D t) (by trivial) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine waitAt_step h (l:=703) ⟨rfl,by trivial⟩ rfl rfl (p:=88) rfl rfl
    (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Go.sel (b':=r960 D t) (by trivial) ?_
  refine Span.run (n:=n+50) (s960 h e b ⟨base_reg e rfl,rfl,trivial⟩) ?_
  intro _
  refine Span.run (n:=n+45) (multicast (pc:=906) (j:=80) h e db
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine waitAt_step h (l:=737) ⟨rfl,by trivial⟩ rfl rfl (p:=72) rfl rfl
    (by decide) (by decide) rfl ?_
  intro _
  refine plain h rfl rfl ?_
  refine Go.sel (b':=r1026 D t) (by trivial) ?_
  refine Span.run (n:=n+5) (s1026 h e c ⟨base_reg e rfl,rfl,trivial⟩) ?_
  intro _
  refine Span.run (n:=n+0) (multicast (pc:=951) (j:=24) h e (savedLive D t)
    rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl) ?_
  intro _
  exact cont _

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.s882
