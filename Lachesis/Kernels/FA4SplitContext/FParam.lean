import Kernels.FA4SplitContext.FSeed

/-! # Actual argument bytes at entry to the forward dispatch -/
namespace Lachesis.FA4SplitContext.Tile.Seed
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i j pc k : Nat} {y : Ev Location} {rs : Regs}
  (H : History c S p f a) (ht : t.1.val = 1) {d : H.E}
  (ev : H.X.ev d = .own t (t,i) k y) (use : ∀ r, (H.runs t)[i]? = some r → ¬ Quiet r)

include H ht in
private theorem argumentAt {idx : Nat} (hi : idx < 26) :
    S.launches[t.1].d.params[idx]? = some (argVar S.launches[t.1].d idx) := by
  have len : idx < S.launches[t.1].d.params.length := by rw [second H ht,Tile.kernel H]; exact hi
  simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]

include H ht ev use

theorem one {idx o size x : Nat}
    (prev : AtStep H t i j pc 0 rs)
    (hp : Nat.blt pc 5309 = true) (hi : idx < 26)
    (line : forward.line pc = (none,.ld .weak (.sp .param) size [x]
      (.imm (2^18*(idx+1)+o))))
    (mem : (S.prog.env t).bytes (.sp .param) size size (2^18*(idx+1)+o) =
        some (field t idx o size)) :
    AtStep H t i (j+1) (pc+1) 0 ((x,(S.launches[t.1].ℓ.arg idx).field o size)::rs) := by
  let ls := field t idx o size
  let op : Instr Reg := .ld .weak (.sp .param) size [x] (.imm (2^18*(idx+1)+o))
  have step (s : State) (u : Told) (d : Pick) :
      Instr.step (S.prog.env t) s u d op = some
        (⟨[[.acc ⟨ls,.read .weak .ret (u.own 0)⟩]],[]⟩,
         (s.set x ((u.own 0).loaded size (d.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,TState.val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine before H ev use (op:=op) prev
    (((text H ht).code hp).trans (congrArg some line))
    (fun s _ => ⟨.all,.all,_,_,step s _ _⟩) ?_
  rintro s r z hs ⟨u,p,ha⟩
  rw [step] at ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
  refine ⟨by simp [Quiet,Ev.fp,ls,field,paramBytes],?_⟩
  intro _ visible
  obtain ⟨e,read⟩ := visible (k:=0) (j:=0) rfl
  rw [H.param_load (argumentAt (H:=H) (ht:=ht) hi) read,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _)]
  exact (hs.set _ _).next

theorem two {idx x w : Nat}
    (prev : AtStep H t i j pc 0 rs)
    (hp : Nat.blt pc 5309 = true) (hi : idx < 26)
    (line : forward.line pc = (none,.ld .weak (.sp .param) 4 [x,w]
      (.imm (2^18*(idx+1)+8))))
    (mem : (S.prog.env t).elems (.sp .param) 4 2 (2^18*(idx+1)+8) =
        some [field t idx 8 4,field t idx 12 4]) :
    AtStep H t i (j+1) (pc+1) 0
      ((w,(S.launches[t.1].ℓ.arg idx).field 12 4)::(x,(S.launches[t.1].ℓ.arg idx).field 8 4)::rs) := by
  let op : Instr Reg := .ld .weak (.sp .param) 4 [x,w] (.imm (2^18*(idx+1)+8))
  have step (s : State) (u : Told) (d : Pick) :
      Instr.step (S.prog.env t) s u d op = some
        (⟨[[.acc ⟨field t idx 8 4,.read .weak .ret (u.own 0)⟩,
            .acc ⟨field t idx 12 4,.read .weak .ret (u.own 1)⟩]],[]⟩,
         ((s.set x ((u.own 0).loaded 4 (d.num 0))).set w ((u.own 1).loaded 4 (d.num 1))).adv) := by
    simp only [op,Instr.step,loadStep,TState.val,List.length_cons,List.length_nil,
      Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine before H ev use (op:=op) prev
    (((text H ht).code hp).trans (congrArg some line))
    (fun s _ => ⟨.all,.all,_,_,step s _ _⟩) ?_
  rintro s r z hs ⟨u,p,ha⟩
  rw [step] at ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
  refine ⟨by simp [Quiet,Ev.fp,field,paramBytes],?_⟩
  intro _ visible
  obtain ⟨e,read⟩ := visible (k:=0) (j:=0) rfl
  obtain ⟨e',read'⟩ := visible (k:=0) (j:=1) rfl
  rw [H.param_load (argumentAt (H:=H) (ht:=ht) hi) read,H.param_load (argumentAt (H:=H) (ht:=ht) hi) read',
     Val.loaded,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _),Nat.mod_eq_of_lt (field_small _ _ _)]
  exact ((hs.set _ _).set _ _).next

end Lachesis.FA4SplitContext.Tile.Seed
