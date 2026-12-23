import Proofs.Router.Arithmetic

/-! # Branches, exits, and the approximate tanh feeding the sigmoid -/

namespace Lachesis.Router
open Flow Front

namespace Point

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {pc m k δ ε x v p q : Nat} {b : Regs}

theorem branch (h : Point y pc m k δ b) (hc : instruction pc = (some (x,true),.bra p))
    (hv : b.lookup x = some v) (hp : pc < 692) (hb : pc + δ ≤ 800)
    (dest : (if v = 0 then pc+1 else p) = q) (le : pc + δ + 1 ≤ q + ε) :
    Point y q m k ε b := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  by_cases hz : v = 0
  · rw [ite_eq_left hz] at dest
    obtain ⟨can,after⟩ := Flow.skip hl
      (by simp [Guard.eval,TState.val,hr hv,hz]) hs.clear
    exact hs.silent hb le ⟨_,_,can⟩ fun {r z} h => by
      obtain ⟨rfl,rfl⟩ := after _ _ h
      exact ⟨rfl,(congrArg Nat.succ hs.place).trans dest,hs.clear,hr⟩
  · rw [ite_eq_right hz] at dest
    have hg : Guard.eval y.env s (some (x,true)) = some true := by
      simp [Guard.eval,TState.val,hr hv,hz]
    exact hs.silent hb le (Can.valid hl hg hs.clear ⟨(),_,_,rfl⟩) fun {r z} h => by
      obtain ⟨c,hc⟩ := took hl hg hs.clear h
      cases c; cases hc
      exact ⟨rfl,dest,hs.clear,hr⟩

theorem jump (h : Point y pc m k δ b) (hc : instruction pc = (none,.bra p))
    (hp : pc < 692) (hb : pc + δ ≤ 800) (le : pc < p) : Point y p m k δ b := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  exact hs.silent hb (by omega) (Can.valid hl rfl hs.clear ⟨(),_,_,rfl⟩) fun {r z} h => by
    obtain ⟨c,hc⟩ := took hl rfl hs.clear h
    cases c; cases hc
    exact ⟨rfl,rfl,hs.clear,hr⟩

theorem predicatedOne (h : Point y 158 m k δ b) (hv : b.lookup 131 = some v)
    (hb : 158 + δ ≤ 800) :
    Point y 159 m k δ (if v = 0 then b else (129,1)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl : y.env.code[158]? = some (some (131,true),.alu .mov 129 [.imm 1]) :=
    y.fetch (by decide) rfl
  rw [← hs.place] at hl
  split
  next h0 =>
    obtain ⟨can,after⟩ := Flow.skip hl
      (by simp [Guard.eval,TState.val,hr hv,h0]) hs.clear
    exact hs.silent hb (by omega) ⟨_,_,can⟩ fun {r z} h => by
      obtain ⟨rfl,rfl⟩ := after _ _ h
      exact ⟨rfl,congrArg Nat.succ hs.place,hs.clear,hr⟩
  rename_i h0
  have hg : Guard.eval y.env s (some (131,true)) = some true := by
    simp [Guard.eval,TState.val,hr hv,h0]
  exact hs.silent hb (by omega) (Can.valid hl hg hs.clear ⟨1,_,_,rfl⟩) fun {r z} h => by
    obtain ⟨n,hn⟩ := took hl hg hs.clear h
    change Nat at n
    simp [Instr.step,TState.val,AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply,AluOp.arity,
      Option.guard_eq_some',Option.bind_eq_some_iff] at hn
    obtain ⟨rfl,rfl,rfl⟩ := hn
    exact ⟨rfl,congrArg Nat.succ hs.place,hs.clear,hr.add _ _⟩

theorem tanh (h : Point y 113 m k δ b) {a : Nat} (hv : b.lookup 80 = some a)
    (hb : 113 + δ ≤ 800) :
    ∃ n < 2^32, Point y 114 m k δ ((89,n)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl : y.env.code[113]? = some (none,.approx .tanh false 89 [.reg 80]) :=
    y.fetch (by decide) rfl
  rw [← hs.place] at hl
  obtain ⟨n,hn⟩ := Float.holds_total .tanh false [a]
  have can : Can y.env s (.approx .tanh false 89 [.reg 80]) := by
    refine ⟨⟨([a],n),hn⟩,⟨[],[]⟩,(s.set 89 n).adv,?_⟩
    simp [Instr.step,TState.val,hr hv,guard,Float.Fn.arity,Float.stepApprox]
  obtain ⟨z,hz,n,hn,hb⟩ := hs.silent (p := 114) (ε := δ)
    (P := fun z => ∃ n < 2^32, Knows z ((89,n)::b)) hb (by omega)
    (can.valid hl rfl hs.clear) (by
      intro r z hstep
      obtain ⟨ch,he⟩ := took hl rfl hs.clear hstep
      simp [Instr.step,TState.val,hr hv,guard,Float.Fn.arity,Option.bind_eq_some_iff] at he
      obtain ⟨v,hv',rfl,rfl⟩ := he
      unfold Float.stepApprox at hv'
      split at hv'
      · cases hv'
        exact ⟨rfl,congrArg Nat.succ hs.place,hs.clear,_,ch.2.1,hr.add _ _⟩
      · contradiction)
  exact ⟨n,hn,z,hz,hb⟩

theorem exit (h : Point y 690 m k δ b) (hm : m = rounds y.t.2.val)
    (hb : 692 + δ ≤ 800) : y.Finished := by
  obtain ⟨s,hs,_⟩ := h
  have hl : y.env.code[690]? = some (none,.exit) := y.fetch (by decide) rfl
  rw [← hs.place] at hl
  have len : y.env.code.length = 692 := y.decoded.2.2.2.2.2.1
  obtain ⟨i,r,he,hi,ha,ht,_,hr,hv⟩ := hs.step (by omega)
    (Can.valid hl rfl hs.clear ⟨(),_,_,rfl⟩)
  obtain ⟨rfl,hz⟩ := valid_exit hl hv
  have hj : i+1 ≤ y.rs.length := (List.getElem?_eq_some_iff.mp hr).1
  have endpc : (y.tape.st (i+1)).pc = y.env.code.length := by rw [hz]
  have done : Exited y.env (y.tape.st (i+1)) := List.getElem?_eq_none endpc.ge
  have meet : (y.tape.st (i+1)).meets = m := by rw [hz]; exact hs.count
  have live := y.next ha hr (by simp [Ordinary])
  have last : i+1 = y.rs.length := by
    apply hj.eq_of_not_lt
    intro lt
    have hv' := y.tape.step (List.getElem?_eq_getElem lt)
    unfold Valid at hv'
    rw [show ((ℓ.prog d).env y.t).code[(y.tape.st (i+1)).pc]? = none from done] at hv'
    exact hv'
  unfold Challenge.Finished
  rw [← last]
  exact ⟨meet.symm ▸ live,by omega,⟨k,ht.next hr .exit⟩,done,meet.trans hm⟩

end Point
end Lachesis.Router
