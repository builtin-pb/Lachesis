import Kernels.GemmFp4.Positions

/-! # Interpreting a phase history in the kernel

Each arrival is identified by the name of an event in one specific
instruction. A wait is the second read of a poll. Its phase number
counts the phases the thread needs to have been completed. -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc}
  {w : Word} {n k m : Nat} {t : Thread ℓ} {c : Slot} {C : Stall ℓ}

def ledger (stop : Thread ℓ → Nat) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (name : E → Name (Thread ℓ) Loc) : Ring.Plan Word E where
  mode := Word.mode
  arr w n j e := w.Real ℓ ∧ ∃ f ∈ due w, w.position f = j ∧
    ∃ (t : Thread ℓ) (m : Nat) (c : Slot) (r : Ref), m ≤ stop t ∧ (tape t (wins ℓ t))[m]? = some c ∧
      c.op.isSome ∧ Pays ℓ w n f t c.spot r ∧ name e = r.name t m
  wait w n e := w.Real ℓ ∧ ∃ (t : Thread ℓ) (m : Nat) (c : Slot), m ≤ stop t ∧
    (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧ Asks ℓ w n t c.spot ∧
    ∃ o sc y, X.ev e = .own t (t,m) 1 (.acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) y⟩)

theorem ledger_test {e : E} (wait : (ledger stop X name).wait w n e) :
    (ledger stop X name).Test X w n e := by
  obtain ⟨_,t,m,_,_,_,_,_,_,_,_,ev⟩ := wait
  exact .inl ⟨rfl,_,_,_,_,_,_,_,ev⟩

namespace Stall
variable {name : {x // C.D x} → Name (Thread ℓ) Loc}

theorem supplied (full : (ledger C.stop C.H name).Filled w n) : C.Supplied w n := by
  intro f hf
  obtain ⟨e,_,g,hg,eq,t,m,c,r,le,slot,op,pay,_⟩ := full _ (Word.position_lt hf)
  obtain rfl := Word.position_inj hg hf eq
  exact ⟨t,c.spot,r,pay,m,c,le,slot,op,rfl⟩

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

theorem returned_waits (rules : (ledger C.stop C.H name).Rules C.H) : C.Returned := by
  rintro w n k t p q real ask come ⟨c,mem,op,rfl⟩ before less
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  have lt := come.lt slot before
  obtain ⟨r,s,z,row,ok,took⟩ := C.window.passed h a C.run C.admitted lt (C.limit t) slot op
  obtain ⟨o,sc,x,y,shape,_⟩ := ask.record h real took
  obtain ⟨e,ev⟩ := C.window.done (k := 1) (j := 0)
    (x := .acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) y⟩) lt
    (by rw [ownAt,row,Option.bind_some,shape]; rfl)
  have here : (ledger C.stop C.H name).wait w n e := ⟨real,t,i,c,lt.le,slot,op,ask,o,sc,y,ev⟩
  apply supplied (name := name)
  intro j hj
  obtain ⟨u,arr,_⟩ := ((rules.good C.admitted e).wait here).reached k less j hj
  exact ⟨u,arr⟩

theorem First.filled (first : C.First t c k) (real : w.Real ℓ) (ask : Asks ℓ w (n+1) t c.spot)
    (occur : ∀ {u : Thread ℓ} {i : Nat} {d : Slot} {r : Ref} {f : Seat},
      i < C.stop u → (tape u (wins ℓ u))[i]? = some d → d.op.isSome →
      f ∈ due w → Pays ℓ w n f u d.spot r → ∃ e, name e = r.name u i) :
    (ledger C.stop C.H name).Filled w n := by
  intro j hj
  obtain ⟨f,hf,rfl⟩ := Word.position_onto (w := w) hj
  have use := used h real ask first.toPaused.made (Nat.lt_succ_self n)
  obtain ⟨u,_,r,pay,d,mem,op,rfl⟩ := payers h w n f real use hf
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  have lt := first.passed a h slot (sooner h real hf ask pay (Nat.lt_succ_self n) k)
  obtain ⟨e,pos⟩ := occur lt slot op hf pay
  exact ⟨e,real,f,hf,rfl,u,i,d,r,lt.le,slot,op,pay,pos⟩

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.returned_waits
