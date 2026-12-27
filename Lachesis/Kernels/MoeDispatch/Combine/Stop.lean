import Kernels.MoeDispatch.Combine.Spacing

/-! # Every stalled combine thread has a stage -/

namespace Lachesis.Dispatch.Stall
open Front Exec Combine

variable {S : Launches} {C : Calls} {σ : Stall S C} {route : Router}
    {n : Nat} {t : S.Thread} {b : σ.E}

def AfterPoll (σ : Stall S C) (n : Nat) : Prop :=
  ∀ {t : S.Thread} {b i k y}, t.1.val/8=n → t.1.val/8%6=5 →
    σ.X.WaitsAt σ.D b → σ.X.ev b = .own t (t,i) k y → barStep (S:=S) t ≤ i

def Halt (R : Combine.Replay σ.H route) (n m : Nat) : Prop :=
  ∃ (t : S.Thread), ∃ b i k x, t.1.val/8=n ∧ σ.Waiting t b ∧ σ.X.ev b = .own t (t,i) k x ∧
    i < (R.view t).cut ∧ Combine.Stage (S:=S) t C (forThread (S:=S) route t) m i k

private theorem interrupt {i k x} {r : Record}
    (block : σ.X.blocks b) (ev : σ.X.ev b = .own t (t,i) k x)
    (mem : x ∈ r.own.flatten) : interrupts r = true := by
  rw [interrupts,Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr ⟨x,mem,?_⟩)
  cases x with
  | acc a =>
    simp only [blocks,acc?,ev,Option.any_some] at block
    change a.op.blocks = true
    cases h : a.op with
    | read s u v => rw [h] at block; cases u <;> exact block
    | rmw s u use v =>
      rw [h] at block
      cases use with
      | none => exact block
      | some a => cases a <;> exact block
    | _ => rw [h] at block; exact block
  | _ => simp [blocks,acc?,ev] at block

theorem combine_stop (R : Combine.Replay σ.H route) (hc : n%6 = 5)
    (front : AfterPoll σ n) (ht : t.1.val/8 = n) (hw : σ.Waiting t b) :
    ∃ m i k x, σ.X.ev b = .own t (t,i) k x ∧ i < (R.view t).cut ∧
      Combine.Stage (S:=S) t C (forThread (S:=S) route t) m i k := by
  have kt : t.1.val/8%6 = 5 := by rw [ht,hc]
  have aligned := R.aligned (.inr (fun _ _ P => σ.accepts P)) kt
  obtain ⟨v,q,k,x,ev⟩ := blocks_thread hw.1.2.1
  have same : v = t := by simpa [thOf,ev] using hw.2
  subst v
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,_,rfl,_⟩ := Prog.own_name hn ev
  have inside := σ.wait_seen (R.view t) checks aligned hw.1 ev
  obtain ⟨j,hj⟩ := σ.wait_own (R.view t) checks aligned hw.1 ev
  obtain ⟨s,hs,hx⟩ := Option.bind_eq_some_iff.mp hj
  have mem : x ∈ ((R.view t).recd i).own.flatten :=
    List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hx⟩
  let p := R.path t kt
  have at_ := ((p.front.join p.back).path.at_step (Nat.zero_le _) (inside.trans_le p.last)).2
  have record : (σ.runs t)[i]? = some ((R.view t).recd i) := (R.view t).agree i inside
  have pause := p.only (at_.resolve_left (by intro eq; rw [eq] at mem; contradiction))
    (interrupt hw.1.2.1 ev mem)
  have late := front ht kt hw.1 ev
  generalize eq : (R.view t).recd i = r at pause record
  cases pause with
  | spin lane =>
    unfold barStep barAt acquireAt at late
    rw [ite_eq_left (show t.2.2.val < 32 by omega),ite_eq_left lane] at late
    omega
  | initial =>
    rcases σ.bar_wait hw.1 record ev with rfl|⟨rfl,_⟩
    · exact ⟨_,_,_,_,ev,inside,.initial⟩
    exact ⟨_,_,_,_,ev,inside,.start⟩
  | voted hn hw' =>
    obtain ⟨rfl,_⟩ := σ.vote_wait hw.1 record ev
    exact ⟨_,_,_,_,ev,inside,.vote hn hw'⟩
  | rows hn =>
    rcases σ.bar_wait hw.1 record ev with rfl|⟨rfl,_⟩
    · exact ⟨_,_,_,_,ev,inside,.rows hn⟩
    exact ⟨_,_,_,_,ev,inside,.compact hn⟩

end Lachesis.Dispatch.Stall
#print axioms Lachesis.Dispatch.Stall.combine_stop
