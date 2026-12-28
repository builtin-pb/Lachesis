import Kernels.FA4Backward.Pre.Clear

/-!
# The log output and exit at PCs 550–571

The branch at 560 tests the thread number against 128. A load that
reached the following tile at PC 48 therefore cannot lead to a store
there. Retain the exact multiplication, comparison and selection results
for `Prepared.of_trace`, including any choice of NaN payload.
-/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open AllReduce (writeVec)
open FA4Causal (G negInf)
open Lachesis.Float (f32)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}

theorem addr_log₂ (h : Active D t) (hi : tid t < 128) :
    let c := D.c
    let a := AluOp.apply (.mulLo 64) [c.stride .log₂,pack D t]
    let b := AluOp.apply (.mulLo 64) [c.plane .log₂,batch D t]
    let d := AluOp.apply (.add 64) [128*tile D t,tid t]
    let e := AluOp.apply (.add 64) [d,b]
    let f := AluOp.apply (.add 64) [e,a]
    let g := AluOp.apply (.shl 64) [f,2]
    AluOp.apply (.add 64) [c.base .log₂,g] = stat D t .log₂ (tid t) := by
  have mem := h.stat_access (x := .log₂) (.inr rfl) hi
  have group : head D t (tid t) / 4 = pack D t := by unfold head; omega
  have row : 4*token D t (tid t) + head D t (tid t)%4 = 128*tile D t + tid t := by
    unfold head token
    omega
  dsimp only
  rw [a_add,a_shl (P := 4) (by decide),a_add,a_add,a_add,a_mul,a_mul]
  simp only [Nat.add_mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt mem.lt]
  apply congrArg (· % 2^64)
  rw [stat,statistic,group,Nat.add_assoc _ (4*token D t (tid t)) _,row]
  ring

def logRecord (D : Setup S) (t : S.Thread) (w : Nat) : Record :=
  writeVec (D.vector t (stat D t .log₂ (tid t)) 4 1) .weak 4 [w]

/-- The records between the clears and the exit. All three results are
the ones permitted by the decoded instructions on the actual log word. -/
def LogStore (D : Setup S) (t : S.Thread) (x : Nat) (rs : List Record) : Prop :=
  if tid t < 128 then
    ∃ v b w, rs = [logRecord D t w] ∧ G .mul [x,0x3fb8aa3b] v ∧
      (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).gives [x,negInf] b = true ∧
      AluOp.selp.gives [v,0,b] w = true
  else rs = []

variable {A : Type} {p : Script A} {a e : A} {log : List Record}
  {m u x : Nat} {K : State → Prop}

private theorem write_log (h : Active D t) (hi : tid t < 128)
    (meet : p.meetings a = 0) (shape : ∀ w, p.shape a m (logRecord D t w))
    (exitMeet : p.meetings e = 0) (exitShape : p.shape e m Script.exitRecord)
    (exitOk : p.reply e m Script.exitRecord)
    (done : ∀ rs, LogStore D t x rs → p.finish (Script.exitRecord :: (rs ++ log))) :
    p.Walk t K 6 567 m [(677,stat D t .log₂ (tid t)),(39,x)] [a,e] log := by
  have tx := D.preText t h.launch
  have mem := h.stat_access (x := .log₂) (.inr rfl) hi
  refine Go.any tx rfl rfl rfl rfl
    (AluOp.exists_result (.flt .mul f32 1 .rn false false) (by decide +kernel) [x,0x3fb8aa3b]) ?_
  intro v hm
  refine Go.any tx rfl rfl rfl rfl
    (AluOp.exists_result (.fsetp ⟨true,false,true,true⟩ f32 false 1) rfl [x,negInf]) ?_
  intro b hb
  refine Go.any tx rfl rfl rfl rfl (AluOp.exists_result .selp rfl [v,0,b]) ?_
  intro w hw
  refine Script.store tx rfl rfl (addr := stat D t .log₂ (tid t)) (xs := [w]) ?_ rfl
    (mem.elems (w := 4) (n := 1) t (.inl rfl)) meet (shape w) ?_
  · exact congrArg some (ofInt_add (a := stat D t .log₂ (tid t)) (j := 0) (by simp) mem.lt)
  refine Script.exit tx rfl rfl exitMeet exitShape exitOk (done [logRecord D t w] ?_)
  rw [LogStore,ite_eq_left hi]
  exact ⟨v,b,w,rfl,hm,hb,hw⟩

theorem store_log (h : Active D t)
    (meet : p.meetings a = 0) (shape : ∀ w, p.shape a m (logRecord D t w))
    (exitMeet : p.meetings e = 0) (exitShape : p.shape e m Script.exitRecord)
    (exitOk : p.reply e m Script.exitRecord)
    (done : ∀ rs, LogStore D t x rs → p.finish (Script.exitRecord :: (rs ++ log))) :
    p.Walk t K 23 550 m (storeRegs D t x) (if tid t < 128 then [a,e] else [e]) log := by
  have tx := D.preText t h.launch
  have ht := h.bounds.1
  -- The two products feed the store pointer. The intervening calculation
  -- of the remaining rounded length (552–558) does not feed the branch.
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w := ind (128 ≤ tid t))
    (by rw [a_geu,Nat.mod_eq_of_lt (by decide : 128 < 2^32),
      Nat.mod_eq_of_lt (by omega : tid t < 2^32)]) ?_
  split
  · rename_i hi
    refine Go.past tx rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
    refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu tx rfl rfl rfl rfl rfl (addr_log₂ h hi) ?_
    refine Go.sel ?_ (write_log h hi meet shape exitMeet exitShape exitOk done)
    repeat' first | exact True.intro | exact rfl | constructor
  rename_i hi
  refine Go.taken tx rfl rfl rfl (ind_ne.mpr (by omega)) ?_
  refine Go.mono (n := 2) ?_ (by decide)
  exact Script.exit tx rfl rfl exitMeet exitShape exitOk (done [] (by simp [LogStore,hi]))

/-- From the join after the dot writes through the exit. `log` still
contains the earlier records, including any saved log read. -/
theorem stores {z : Nat → A} (h : Active D t)
    (zeroMeet : ∀ j < 16, p.meetings (z j) = 0)
    (zeroShape : ∀ j < 16, p.shape (z j) m (clearRecord D t j))
    (meet : p.meetings a = 0) (shape : ∀ w, p.shape a m (logRecord D t w))
    (exitMeet : p.meetings e = 0) (exitShape : p.shape e m Script.exitRecord)
    (exitOk : p.reply e m Script.exitRecord)
    (done : ∀ rs, LogStore D t x rs → p.finish (Script.exitRecord ::
      (rs ++ (((List.range 16).map (clearRecord D t)).reverse ++ log)))) :
    p.Walk t K 49 524 m (clearRegs D t u x)
      ((List.range 16).map z ++ (if tid t < 128 then [a,e] else [e])) log :=
  clears (n := 23) h zeroMeet zeroShape (store_log h meet shape exitMeet exitShape exitOk done)

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.store_log
#print axioms Lachesis.Backward.Pre.stores
