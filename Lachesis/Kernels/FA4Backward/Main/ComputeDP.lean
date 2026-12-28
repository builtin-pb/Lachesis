import Kernels.FA4Backward.Main.ComputePublish

/-! # Tensor reads of dP and register pairs

Each half uses the waited-for dP in a separate 32-column transfer.
The second half keeps the first half's dS words, and the lane's place
and rank, for the shared stores after both transfers. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Final (Piece)
open Chunks (Live retain)
open Reduce (tcRead word)

variable {y z s : State}

def dsCols (d : Nat) := (List.range 16).map fun j => d + 3*j

def r2532 (D : Setup S) (t : S.Thread) (i : Nat) (z s : State) : Regs :=
  [(2059,bit128 (tid t)),(2058,tid t),(2057,ind (block t%2 ≠ 1))] ++
    values (dsCols 2187) (Segment.word s) ++ values (expCols 1909) (Segment.word z) ++ rest D t i

def a2375 (t : S.Thread) (i : Nat) : List Act :=
  [ctaWait t 48 (i%2),Issuer.waitAt t 80 (i%2),Issuer.after]

def dPair (d : Nat) (u : Told) (v : Pick) (r : Nat) :=
  cat 32 (word u v (2*(d-r)+1)) (word u v (2*(d-r)))

def r2392 (D : Setup S) (t : S.Thread) (i : Nat) (y z : State) : Regs :=
  [(2068,Reduce.address t (readCol t 1 0)),(2067,Reduce.address t (writeCol t 1 0)),
   (2059,bit128 (tid t)),(2058,tid t),(2057,ind (block t%2 ≠ 1))] ++ r2358 D t i y z

theorem s2375 (h : Active D t) :
    Piece t 2354 2371 (r2358 D t i y z) (r2392 D t i y z) 0 (a2375 t i) := by
  intro n m log f done cont
  have cmp : AluOp.apply (.setp .ne 32 false) [block t%2,1] = ind (block t%2 ≠ 1) := by
    rw [a_ne,Nat.mod_eq_of_lt (by omega : block t%2 < 2^32),Nat.mod_eq_of_lt (by decide : 1 < 2^32)]
  refine Go.alu h.text rfl rfl rfl rfl rfl cmp ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=bit128 (tid t)) rfl ?_
  iterate 7 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.2.2.2.2.2.1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.2.2.2.1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=48) (by decide)) ?_
  refine h.poll rfl rfl (addr:=base t+48) (Load.localDisp h (p:=48) (by decide)) rfl
    (h.shared_mbar (p:=48) (by decide) rfl) rfl ?_
  intro u
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=80) (by decide)) ?_
  refine h.poll rfl rfl (addr:=base t+80) (Load.localDisp h (p:=80) (by decide)) rfl
    (h.shared_mbar (p:=80) (by decide) rfl) rfl ?_
  intro v
  refine plain h rfl rfl ?_
  refine Go.sel (b':=r2392 D t i y z) (by trivial) ?_
  exact cont [pollRecord (sharedBytes (block t) 48 8) .cta (Phase.odd .parity (i%2)) u,
    pollRecord (sharedBytes (block t) 80 8) .cluster (Phase.odd .parity (i%2)) v .relaxed,tcAfter] rfl trivial

def r2544 (D : Setup S) (t : S.Thread) (i : Nat) (z s : State) : Regs :=
  [(2244,Reduce.address t (readCol t 1 1)),(2243,Reduce.address t (writeCol t 1 1)),
   (2235,bit128 (tid t)),(2234,tid t),(2233,ind (block t%2 ≠ 0))] ++ r2532 D t i z s

theorem s2532 (h : Active D t) :
    Piece t 2481 2493 (r2532 D t i z s) (r2544 D t i z s) 0 [] := by
  intro n m log f done cont
  have cmp : AluOp.apply (.setp .ne 32 false) [block t%2,0] = ind (block t%2 ≠ 0) := by
    rw [a_ne,Nat.mod_eq_of_lt (by omega : block t%2 < 2^32),Nat.mod_eq_of_lt (by decide : 0 < 2^32)]
  refine Go.alu h.text rfl rfl rfl rfl rfl cmp ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=bit128 (tid t)) rfl ?_
  iterate 7 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.2.2.2.2.2.2 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.2.2.2.2.1 ?_
  refine Go.sel (b':=r2544 D t i z s) (by trivial) ?_
  exact cont [] rfl trivial

def r2412 (D : Setup S) (t : S.Thread) (i : Nat) (y z : State) (u : Told) (v : Pick) : Regs :=
  values (halfCols 2105) (dPair 2120 u v) ++ r2392 D t i y z

def a2392 (t : S.Thread) : List Act :=
  [.tcLoad t 2371 (readCol t 1 0),.tcWait t 2388 false,fixed tcBefore,.barrier t 2390 3 256 true,
    fixed tcAfter]

theorem s2392 (h : Active D t)
    (cont : ∀ u v w x, (script t done).Walk t (round 2) n 2392 (m+3)
      (r2412 D t i y z u v) f (tcAfter :: joined t (m+2) 2390 x :: tcBefore ::
        sync t (m+1) 2388 0 false w [[.asyncWait (.tc false)]] ::
        tcRead t m 2371 (readCol t 1 0) u :: log)) :
    (script t done).Walk t (round 2) (n+21) 2371 m (r2392 D t i y z) (a2392 t ++ f) log := by
  have live : Live 2073 (r2392 D t i y z) := ⟨rfl,by trivial⟩
  refine h.tcLoad (d:=2073) rfl rfl rfl (read_bound t (by decide) (by decide)) ?_
  intro a b
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 31) (word a b 30)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 29) (word a b 28)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 27) (word a b 26)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 25) (word a b 24)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 23) (word a b 22)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 21) (word a b 20)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 19) (word a b 18)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 17) (word a b 16)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 15) (word a b 14)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 13) (word a b 12)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 11) (word a b 10)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 9) (word a b 8)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 7) (word a b 6)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 5) (word a b 4)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 3) (word a b 2)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 1) (word a b 0)) rfl ?_
  refine Go.sel (retain live (args:=[]) (save:=values (halfCols 2105) (dPair 2120 a b))
    True.intro 48 rfl rfl (by trivial)) ?_
  refine h.tcWait rfl rfl ?_
  intro w
  refine plain h rfl rfl ?_
  refine barrier h (bid:=3) (w:=true) rfl rfl rfl ?_
  intro x
  refine plain h rfl rfl ?_
  exact cont a b w x

def r2564 (D : Setup S) (t : S.Thread) (i : Nat) (z s : State) (u : Told) (v : Pick) : Regs :=
  values (halfCols 2277) (dPair 2292 u v) ++ r2544 D t i z s

def a2544 (t : S.Thread) : List Act :=
  [.tcLoad t 2493 (readCol t 1 1),.tcWait t 2510 false,.barrier t 2511 3 256 true]

theorem s2544 (h : Active D t)
    (cont : ∀ u v w x, (script t done).Walk t (round 2) n 2512 (m+3)
      (r2564 D t i z s u v) f (joined t (m+2) 2511 x ::
        sync t (m+1) 2510 0 false w [[.asyncWait (.tc false)]] ::
        tcRead t m 2493 (readCol t 1 1) u :: log)) :
    (script t done).Walk t (round 2) (n+19) 2493 m (r2544 D t i z s) (a2544 t ++ f) log := by
  have live : Live 2245 (r2544 D t i z s) := ⟨rfl,by trivial⟩
  refine h.tcLoad (d:=2245) rfl rfl rfl (read_bound t (by decide) (by decide)) ?_
  intro a b
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 31) (word a b 30)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 29) (word a b 28)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 27) (word a b 26)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 25) (word a b 24)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 23) (word a b 22)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 21) (word a b 20)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 19) (word a b 18)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 17) (word a b 16)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 15) (word a b 14)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 13) (word a b 12)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 11) (word a b 10)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 9) (word a b 8)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 7) (word a b 6)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 5) (word a b 4)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 3) (word a b 2)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 1) (word a b 0)) rfl ?_
  refine Go.sel (retain live (args:=[]) (save:=values (halfCols 2277) (dPair 2292 a b))
    True.intro 48 rfl rfl (by trivial)) ?_
  refine h.tcWait rfl rfl ?_
  intro w
  refine barrier h (bid:=3) (w:=true) rfl rfl rfl ?_
  intro x
  exact cont a b w x

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2392
#print axioms Lachesis.Backward.Main.Compute.s2544
