import Kernels.FA4Backward.Main.LoadReadStamp

/-! # Which unit of a multicast names the return?

The two issues have identical opcode and stage. Recover the
unit by its physical shared word, without distinguishing those
issues by an assumed issue order in the execution. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {t : S.Thread} {H : History S} {u : Told}
   {o a : H.E} {n p c k : Nat} {v : Val}

theorem Stamp.multicast (even : block t%2 = 0)
    (hr : (H.runs t)[n]? = some (reported t p u))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .commit))
    (ev : H.X.ev a = .unit o (.signal (sharedBytes c p 8) (.mb 1 0) v)) :
    (Stamp.commit (c%2)).here H a t n := by
  intro name named
  obtain ⟨m,i,eq,no,hi⟩ := Prog.own_name named own
  obtain rfl : m = n := (Prod.mk.inj eq).2.symm
  obtain ⟨t',n',r,j,y,b,pos,recEq,hit,iss,effect⟩ := Prog.unit_name named ev
  rw [no] at iss
  simp only [Name.own.injEq] at iss
  obtain ⟨eqT,eqN,_,eqI⟩ := iss
  subst t' n' r
  rw [hr] at recEq
  obtain rfl := Option.some.inj recEq
  have fp : sharedBytes c p 8 = b.fp := congrArg (fun x : Lachesis.Access Place (Name S.Thread Place) .unit => x.fp) effect
  have place : (some 1,FA4Causal.sm c (p+0)) ∈ b.fp := by
    rw [← fp]
    exact mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  have left : (some 1,FA4Causal.sm c (p+0)) ∈ sharedBytes c p 8 :=
    mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  rcases i with _|_|i
  · cases j with
    | zero =>
      obtain rfl := Option.some.inj hit
      have eq := (sharedBytes_overlap left (show _ ∈ sharedBytes (block t) p 8 from place)).1
      rw [eq,even]
      exact pos
    | succ j => simp [reported] at hit
  · cases j with
    | zero =>
      obtain rfl := Option.some.inj hit
      have eq := (sharedBytes_overlap left (show _ ∈ sharedBytes (block t+1) p 8 from place)).1
      rw [show c%2 = 1 by omega]
      exact pos
    | succ j => simp [reported] at hit
  simp [reported] at hit

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Stamp.multicast
