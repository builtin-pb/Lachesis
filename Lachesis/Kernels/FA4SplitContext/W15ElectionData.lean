import Kernels.FA4SplitContext.W15ElectionAction
import Kernels.FA4SplitContext.W15ElectionWrite

/-! # Uniform parameter loads, ballots and the indexed broadcasts -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Prepare Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i i' j j' pc d x k b : Nat} {o o' : Offer}
  {s z s' z' : State} {r r' : Record} {src arg : Src Reg}

private theorem par (all : ∀ t,H.Present t)
    (P : Journey H t m i o j s) (hi : k ∈ [16,17,18])
    (line : (S.prog.env t).code[s.pc]? =
      some (none,.ld .weak (.sp .param) 4 [d] (.imm (2^18*(k+1)))))
    (hr : (H.runs t)[j]? = some r)
    (step : Next (S.prog.env t) s r z) :
    z.regs d = some ((f.ℓ.arg k).field 0 4) := by
  have mem := (Tile.layout H P.ht).args k hi
  let op : Instr Reg := .ld .weak (.sp .param) 4 [d] (.imm (2^18*(k+1)))
  have action (u : Told) (q : Pick) :
      Instr.step (S.prog.env t) s u q op = some
        (⟨[[.acc ⟨Tile.params t k,.read .weak .ret (u.own 0)⟩]],[]⟩,
         (s.set d ((u.own 0).loaded 4 (q.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,TState.val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  have can : Can (S.prog.env t) s op := ⟨.all,.all,_,_,action .all .all⟩
  obtain ⟨u,q,h⟩ := took line rfl (real step (can.valid line rfl))
  rw [action] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have raw : ownAt H.runs t j 0 0 =
      some (.acc ⟨Tile.params t k,.read .weak .ret (u.own 0)⟩) := by rw [ownAt,hr]; rfl
  obtain ⟨e,read⟩ := all t raw
  have arg : S.launches[t.1].d.params[k]? = some (argVar forward.program k) := by
    rw [Tile.second H P.ht,Tile.kernel H]
    exact (Tile.arg_info hi).1
  have val := H.param_load arg read
  rw [Tile.second H P.ht] at val
  simp only [TState.adv,TState.set,↓reduceIte,val,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _)]

private theorem idx (l : Fin 32) (b : Nat) :
    shflSrc .idx l b 31 = (b%32,true) := by
  have small : ∀ i : Fin 32, ∀ j < 32, shflSrc .idx i j 31 = (j,true) := by decide +kernel
  simpa [shflSrc] using small l _ (Nat.mod_lt b (by decide : 0 < 32))

theorem indexed (all : ∀ t,H.Present t) (prior : Earlier H t.2.1.val m)
    (P : Journey H t m i o j s) (early : s.meets < m)
    (line : (S.prog.env t).code[s.pc]? =
      some (none,.shfl .idx d x src arg (.imm 31) (.imm full)))
    (hd : d ≠ x) (hs : known (Check.need s.pc) src)
    (ha : s.val (S.prog.env t) arg = some b)
    (hr : (H.runs t)[j]? = some r)
    (step : Next (S.prog.env t) s r z) :
    ∃ ins w, Offered H t s.meets s.pc ins ∧ ins ⟨b%32,Nat.mod_lt _ (by decide)⟩ = some w ∧
      z.regs d = some w.arg := by
  obtain ⟨_,a⟩ := given P hs
  have act := shuffle d x .idx a ha (cut:=.imm 31) (y:=31) rfl
  obtain ⟨v,pub,ok,exec⟩ := act.result rfl all prior P early line hr step
  obtain ⟨w,get⟩ := ok ⟨b%32,Nat.mod_lt _ (by decide)⟩
  have done := exec ((s.set d w.arg).set x 1) (by simp [gather,idx,get])
  exact ⟨v.ins,w,⟨j,_,pub⟩,get,by simp [done,TState.adv,TState.set,hd]⟩

theorem voted (all : ∀ t,H.Present t) (prior : Earlier H t.2.1.val m)
    (P : Journey H t m i o j s) (early : s.meets < m)
    (line : (S.prog.env t).code[s.pc]? =
      some (none,.vote .ballot d src false (.imm full)))
    (hs : known (Check.need s.pc) src)
    (hr : (H.runs t)[j]? = some r)
    (step : Next (S.prog.env t) s r z) :
    ∃ ins, Offered H t s.meets s.pc ins ∧ z.regs d = some (voteOf .ballot ins) := by
  obtain ⟨_,a⟩ := given P hs
  obtain ⟨v,pub,_,exec⟩ := (ballot d a).result rfl all prior P early line hr step
  exact ⟨v.ins,⟨j,_,pub⟩,by rw [exec _ rfl]; simp [TState.adv,TState.set]⟩

namespace Steps
variable (P : Steps H t u m i i' o o' j j' s s' r r' z z')
include P

theorem produce (all : ∀ t,H.Present t) (prior : Earlier H t.2.1.val m)
    (meeting : (Tile.lineAt s.pc).2.mask.isSome →
      issuing s.pc (Tile.lineAt s.pc) ∧ s.meets < m)
    (how : generated s.pc d (Tile.lineAt s.pc)) : same z z' d := by
  have cta := P.cta
  have first := P.left.ht.trans P.right.ht.symm
  have sameWarp := P.left.hw.trans P.right.hw.symm
  unfold generated at how
  split at how
  · rename_i op x args eq
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at how
    rcases how with ⟨rfl,pc|⟨⟨h,a⟩,w⟩⟩
    · exact P.select pc eq
    exact P.alu eq h a w
  · rename_i x a eq
    simp only [Bool.and_eq_true,Nat.beq_eq,paramAddr,List.any_eq_true] at how
    obtain ⟨rfl,k,hk,rfl⟩ := how
    obtain ⟨l,l'⟩ := P.lines eq
    exact ⟨_,par all P.left.toJourney hk l P.hr P.step,
      par all P.right.toJourney hk l' P.hr' P.step'⟩
  · rename_i x y src arg mask eq
    rw [eq] at meeting
    obtain ⟨iss,lim⟩ := meeting rfl
    simp only [issuing,Bool.and_eq_true,Nat.beq_eq] at iss
    obtain ⟨⟨⟨rfl,hsrc⟩,_⟩,_⟩ := iss
    obtain ⟨l,l'⟩ := P.lines eq
    simp only [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true'] at how
    obtain ⟨⟨rfl,ne⟩,harg⟩ := how
    have ne : d ≠ y := fun e => Bool.noConfusion (ne.symm.trans (Nat.beq_eq.mpr e))
    obtain ⟨_,ar,ar'⟩ := P.get harg
    obtain ⟨v,w,pub,get,out⟩ := indexed all prior P.left.toJourney lim l ne hsrc ar P.hr P.step
    rw [P.pc] at hsrc
    obtain ⟨v',w',pub',get',out'⟩ := indexed all (cta ▸ prior) P.right.toJourney (P.num ▸ lim)
      l' ne hsrc ar' P.hr' P.step'
    cases pub.same pub' first cta sameWarp P.num
    cases Option.some.inj (get.symm.trans get')
    exact ⟨_,out,out'⟩
  · rename_i x a mask eq
    rw [eq] at meeting
    obtain ⟨iss,lim⟩ := meeting rfl
    simp only [issuing,Bool.and_eq_true,Nat.beq_eq] at iss
    obtain ⟨rfl,ha⟩ := iss
    obtain ⟨l,l'⟩ := P.lines eq
    cases Nat.beq_eq.mp how
    obtain ⟨v,pub,out⟩ := voted all prior P.left.toJourney lim l ha P.hr P.step
    rw [P.pc] at ha
    obtain ⟨v',pub',out'⟩ := voted all (cta ▸ prior) P.right.toJourney (P.num ▸ lim) l' ha P.hr' P.step'
    cases pub.same pub' first cta sameWarp P.num
    exact ⟨_,out,out'⟩
  contradiction

end Steps
end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Steps.produce
