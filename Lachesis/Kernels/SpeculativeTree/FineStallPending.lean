import Kernels.SpeculativeTree.FineStallAnswer

/-! # Resolving stages of a pending meeting -/

namespace Lachesis.SpeculativeTree
open Front Exec
open Dispatch (barrier ballot rendezvous)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread} {i k m pc z : Nat} {v : Told}

namespace History.Posted
variable {H : History S programs n calls}

theorem barrier (post : H.Posted t i 0)
    (rec : (H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v)) :
    ∃ a q k s v, H.X.ev a = .own t q k
      (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨a,ev⟩ := post (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none (v.own 0)⟩) (by rw [ownAt,rec]; rfl)
  exact ⟨_,_,_,_,_,ev⟩

theorem ballot (post : H.Posted t i 0)
    (rec : (H.runs t)[i]? = some (Dispatch.ballot (S:=S) t m pc z v)) :
    ∃ a q k s v, H.X.ev a = .own t q k
      (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨a,ev⟩ := post (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none (v.own 0)⟩) (by rw [ownAt,rec]; rfl)
  exact ⟨_,_,_,_,_,ev⟩

end History.Posted

namespace Stall
variable (σ : Stall S n calls) {b : σ.E} {x : Ev Location}

theorem bar_wait (wait : σ.X.WaitsAt σ.D b)
    (rec : (σ.runs t)[i]? = some (barrier (S:=S) t m pc v))
    (ev : σ.X.ev b = .own t (t,i) k x) :
    k=3 ∨ k=1 ∧ σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) (v.own 1)⟩) := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,key,_,at_⟩ := Prog.own_name hn ev
  obtain rfl : i = n := (Prod.mk.inj key).2
  rw [ownAt,rec] at at_
  have block := wait.2.1
  match k,j with
  | 3, _ => exact .inl rfl
  | 1, 0 => exact .inr ⟨rfl,by rw [ev,← Option.some.inj at_]; rfl⟩
  | 0, 0 | 0, 1 | 2, 0 =>
    rw [← Option.some.inj at_] at ev
    simp [blocks,acc?,ev,Op.blocks] at block
  | 0, _+2 | 1, _+1 | 2, _+1 | _+4, _ => simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at at_

theorem vote_wait (wait : σ.X.WaitsAt σ.D b)
    (rec : (σ.runs t)[i]? = some (ballot (S:=S) t m pc z v))
    (ev : σ.X.ev b = .own t (t,i) k x) :
    k=1 ∧ σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) (v.own 1)⟩) := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,key,_,at_⟩ := Prog.own_name hn ev
  obtain rfl : i = n := (Prod.mk.inj key).2
  rw [ownAt,rec] at at_
  have block := wait.2.1
  match k,j with
  | 1, 0 => exact ⟨rfl,by rw [ev,← Option.some.inj at_]; rfl⟩
  | 0, 0 | 0, 1 =>
    rw [← Option.some.inj at_] at ev
    simp [blocks,acc?,ev,Op.blocks] at block
  | 0, _+2 | 1, _+1 | _+2, _ => simp [Dispatch.ballot,Dispatch.rendezvous] at at_

end Stall
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Stall.bar_wait
#print axioms Lachesis.SpeculativeTree.Stall.vote_wait
