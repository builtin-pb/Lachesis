import Kernels.FA4Backward.Main.ReduceSetup
import Kernels.FA4Backward.Main.ReduceBulk
import Kernels.FA4Backward.Main.Between

/-! # Reading a dQ fragment

The two load tickets plus their two pick tables determine the 64
words. Keep the ticket records in the trace, including all the control
actions before and after each transfer. The packs change register order
but preserve the low 32 bits of each answer.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow Chunks

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

structure Fragment where
  u : Told
  v : Pick
  u' : Told
  v' : Pick

def Fragment.raw (p : Fragment) (j : Nat) :=
  if j < 32 then word p.u p.v j else word p.u' p.v' (j-32)

def Fragment.pair (p : Fragment) (j : Nat) := cat 32 (p.raw (j+1)) (p.raw j)

def Fragment.vector (p : Fragment) (j z : Nat) :=
  let k := j*8+z*4
  [p.raw k%2^32,p.raw (k+1)%2^32,p.raw (k+2)%2^32,p.raw (k+3)%2^32]

theorem Fragment.unpack (p : Fragment) (j : Nat) :
    bits (p.pair j) 0 32 = p.raw j%2^32 ∧ bits (p.pair j) 32 32 = p.raw (j+1)%2^32 := by
  unfold bits pair cat
  constructor <;> omega

def pairs (p : Fragment) : Regs :=
  ((List.range 16).map fun j => (2838-j,p.pair (32+2*j))) ++
    ((List.range 16).map fun j => (2790-j,p.pair (2*j)))

def bank (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) :=
  pairs p ++ frame D t i

theorem frame_live (D : Setup S) (t : S.Thread) (i : Nat) : Live 2742 (frame D t i) :=
  ⟨rfl,by trivial⟩

theorem bank_live (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) :
    Live 2839 (bank D t i p) :=
  extend (frame_live D t i) (save:=pairs p) (by decide) rfl rfl (by trivial)

def loadActs (t : S.Thread) (i : Nat) : List Act :=
  [Issuer.waitAt t 144 (i%2),Issuer.after,.tcLoad t 2940 64,.tcLoad t 2957 96]

def readLog (t : S.Thread) (i m : Nat) (p : Fragment) (u : Told) (l : List Record) :=
  tcRead t (m+1) 2957 96 p.u' :: tcRead t m 2940 64 p.u ::
    (⟨[[.fence .tcAfter]],[]⟩ : Record) ::
    pollRecord (sharedBytes (block t) 144 8) .cluster (Phase.odd .parity (i%2)) u .relaxed :: l

theorem reads (h : Active D t)
    (cont : ∀ p u, (script t done).Walk t (round 2) n 2974 (m+2) (bank D t i p) f
      (readLog t i m p u log)) :
    (script t done).Walk t (round 2) (n+36) 2938 m (frame D t i) (loadActs t i++f) log := by
  have live := frame_live D t i
  have addr : opd (block t%2*PTX.ctaSharedWindow) (frame D t i) (.disp 84 32 0) =
      some (base t+144) := by
    exact congrArg some (ofInt_add (a:=base t+144) (j:=0) (by omega) (h.shared_lt (by decide)))
  refine h.poll rfl rfl addr (parity:=i%2) rfl (h.shared_mbar (p:=144) (by decide) rfl) rfl ?_
  intro poll
  refine Go.sel (live.drop (by decide : 2742 ≤ 2742) 1) ?_
  refine plain h rfl rfl ?_
  refine h.tcLoad (d:=2743) rfl rfl rfl (by decide) ?_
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
  refine h.tcLoad (d:=2791) rfl rfl rfl (by decide) ?_
  intro c d
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 31) (word c d 30)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 29) (word c d 28)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 27) (word c d 26)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 25) (word c d 24)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 23) (word c d 22)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 21) (word c d 20)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 19) (word c d 18)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 17) (word c d 16)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 15) (word c d 14)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 13) (word c d 12)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 11) (word c d 10)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 9) (word c d 8)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 7) (word c d 6)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 5) (word c d 4)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 3) (word c d 2)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 1) (word c d 0)) rfl ?_
  let p : Fragment := ⟨a,b,c,d⟩
  exact Go.sel (retain live (args:=[]) (save:=pairs p) True.intro 96 rfl rfl
    (by trivial)) (cont p poll)

def release (t : S.Thread) : List Act :=
  [.signal (sharedBytes (block t-block t%2) 152 8) .cluster .relaxed 0]

def retire (D : Setup S) (t : S.Thread) : List Act :=
  .tcWait t 2974 false :: fixed ⟨[[.fence .tcBefore]],[]⟩ :: .warpBarrier t 2976 ::
    Issuer.after :: fixed ⟨[[.fence .tcBefore]],[]⟩ :: picked D t 2979 (release t)

def retireLog (D : Setup S) (t : S.Thread) (m : Nat) (u v w y : Told) (log : List Record) :=
  let l := sync t (m+2) 2979 0 false w [] ::
    ⟨[[.fence .tcBefore]],[]⟩ :: ⟨[[.fence .tcAfter]],[]⟩ :: sync t (m+1) 2976 0 true v [] ::
    (⟨[[.fence .tcBefore]],[]⟩ : Record) ::
    sync t m 2974 0 false u [[.asyncWait (.tc false)]] :: log
  if lane t = leader D t then
    signalRecord (sharedBytes (block t-block t%2) 152 8) .cluster .relaxed 0 y :: l
  else l

variable {p : Fragment}

theorem retired (h : Active D t)
    (cont : ∀ u v w y, (script t done).Walk t (round 2) n 2985 (m+3) (bank D t i p) f
      (retireLog D t m u v w y log)) :
    (script t done).Walk t (round 2) (n+11) 2974 m (bank D t i p) (retire D t++f) log := by
  have live := bank_live D t i p
  refine h.tcWait rfl rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine h.warpBarrier rfl rfl ?_
  intro v
  refine plain h rfl rfl ?_
  refine plain h rfl rfl ?_
  refine election h rfl rfl ?_
  intro w
  refine Go.alu h.text rfl rfl rfl rfl rfl ind_not ?_
  by_cases ok : lane t = leader D t
  · refine Go.past h.text rfl rfl (w:=ind (¬lane t = leader D t)) rfl (by simp [ind,ok]) ?_
    change (script t done).Walk t _ _ _ _ _ (gate (lane t = leader D t) (release t) ++ f) _
    rw [gate,ite_eq_left ok]
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
    refine h.arrive rfl rfl (addr:=1024+152) rfl rfl rfl
      (h.mbar_zero (p:=152) (by decide) rfl) (by decide) ?_
    intro y z
    have end' := cont u v w y
    rw [retireLog,ite_eq_left ok] at end'
    exact Go.sel (restore live (args:=[]) True.intro 6 rfl rfl) end'
  refine Go.taken h.text rfl rfl (w:=ind (¬lane t = leader D t)) rfl
    (by rw [ind_one ok]; decide) ?_
  change (script t done).Walk t _ _ _ _ _ (gate (lane t = leader D t) (release t) ++ f) _
  rw [gate,ite_eq_right ok]
  have end' := cont u v w .all
  rw [retireLog,ite_eq_right ok] at end'
  exact Go.sel (restore live (args:=[]) True.intro 3 rfl rfl) (end'.mono (by omega))

def first (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) : Regs :=
  (2852,origin D t i)::(2846,ind (warp t ≠ 0))::bank D t i p

theorem first_live (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) :
    Live 2853 (first D t i p) :=
  extend (bank_live D t i p) (save:=[(2852,origin D t i),(2846,ind (warp t ≠ 0))])
    (by decide) rfl rfl (by trivial)

theorem locate (h : Active D t) (hi : i < work D t)
    (cont : (script t done).Walk t (round 2) n 2993 m (first D t i p) f log) :
    (script t done).Walk t (round 2) (n+8) 2985 m (bank D t i p) f log := by
  obtain ⟨cmp,low,mul,add,shl,addr,_⟩ := frame_eq h hi
  refine Go.alu h.text rfl rfl rfl rfl rfl cmp ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=0) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl low ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=tile D t i) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl mul ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl add ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl shl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl addr ?_
  exact Go.sel (retain (bank_live D t i p) (args:=[]) True.intro 8 rfl rfl
    (save:=[(2852,origin D t i),(2846,ind (warp t ≠ 0))]) (by trivial)) cont

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.reads
#print axioms Lachesis.Backward.Main.Reduce.retired
