import Kernels.FA4Backward.Main.Bundle

/-! # The two dQ passes

The descriptor registers start halfway through the first 128 keys.
Adding 1024 in descriptor units moves both by 16384 bytes. The
separate counter goes from 896 to 1920 to 2944. Its first comparison
takes the back edge, and its second falls through. The enable test in
the first MMA of each pass sees the other counter, −16 then −8.
-/

namespace Lachesis.Backward.Main.Bundle
open Front Setup Script Lachesis.Flow Chunks

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {b : Regs}
  {v n m : Nat} {log : List Record} {f : List Act} {done : List Record → Prop}

private def tripRegs (loop q : Nat) : Regs :=
  (if loop = 0 then 870 else 1031,896+1024*q) :: dqArgs loop q

/-- Each pass has 102 instructions through the eighth multiply and six
more through its branch. A nonissuer spends less than that budget. -/
private theorem passes (h : Active D t) (he : block t%2 = 0)
    {loop : Nat} (hl : loop < 2) (hb : Live (if loop = 0 then 870 else 1029) b)
    (cont : ∀ l, (script t done).Walk t (round v) n (1275+227*loop) (m+16) b f l) :
    (script t done).Walk t (round v) (n+216) (dqPc loop 0) m (tripRegs loop 0 ++ b)
      ((Chunks.dq D t loop 0 ++ Chunks.dq D t loop 1) ++ f) log := by
  have body (q : Nat) (hq : q < 2) :
      Span t (dqPc loop 0) (dqPc loop 8) v v
        (tripRegs loop q ++ b) (tripRegs loop q ++ b) 8 (Chunks.dq D t loop q) := by
    intro steps meetings records acts finish next
    refine Chunks.half h he hl hq ?_ ?_ next
    · interval_cases loop <;> exact extend hb (by decide) rfl rfl (by trivial)
    interval_cases loop <;> trivial
  rw [List.append_assoc]
  interval_cases loop
  all_goals
    refine Span.run (n:=n+114) (@body 0 (by decide)) ?_
    intro l
    iterate 5 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine Go.taken h.text rfl rfl (w:=1) rfl (by decide) ?_
    refine Go.sel (retain hb (args:=[]) True.intro 9 rfl rfl ?_)
      (Span.run (n:=n+6) (@body 1 (by decide)) ?_)
    · trivial
    intro l'
    iterate 5 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past h.text rfl rfl (w:=0) rfl rfl ?_
    exact Go.sel (restore hb (args:=[]) True.intro 9 rfl rfl) (cont l')

/-- In the tile loop, PCs 991–992 have already added 512 to both bases. -/
theorem s1276 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 870 b) (args : Keeps b [(797,dqLow 148480 0),(796,dqLow 181248 0)])
    (cont : ∀ l, (script t done).Walk t (round v) n 1275 (m+16) b f l) :
    (script t done).Walk t (round v) (n+220) 1163 m b
      ((a1280 D t 0 ++ a1280 D t 1) ++ f) log := by
  refine expose hb args ?_
  iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (retain hb args 4 rfl rfl ?_) (passes h he (loop:=0) (by decide) hb cont)
  trivial

/-- The final query tile computes the same two midpoint addresses here. -/
theorem s1503 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 1029 b) (args : Keeps b [(657,11392),(660,9344)])
    (cont : ∀ l, (script t done).Walk t (round v) n 1502 (m+16) b f l) :
    (script t done).Walk t (round v) (n+220) 1390 m b
      ((a1507 D t 0 ++ a1507 D t 1) ++ f) log := by
  refine expose hb args ?_
  iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (retain hb args 4 rfl rfl ?_) (passes h he (loop:=1) (by decide) hb cont)
  trivial

end Lachesis.Backward.Main.Bundle
