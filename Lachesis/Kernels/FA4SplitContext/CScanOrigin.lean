import Kernels.FA4SplitContext.CScanStep

/-! # Every parameter has its host value before the first combine write -/

namespace Lachesis.FA4SplitContext.CScan
open Front Flow Prepare Exec

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i k j pc : Nat} {event : Ev (Option Nat × Loc)} {regs : Regs}

variable (H : History c S p f a) (ht : t.1.val = 2) {w : H.E}
  (ev : H.X.ev w = .own t (t,i) k event) (writes : H.X.Writes w)
include H ht ev writes

private theorem single {idx o size x : Nat}
    (prev : AtStep H t i j pc regs)
    (hp : Nat.blt pc 567 = true)
    (line : combine.line pc = (none,.ld .weak (.sp .param) size [x]
      (.imm ((argVar combine.program idx).base + o))))
    (decl : combine.program.params[idx]? = some (argVar combine.program idx))
    (fits : 0 < size ∧ (argVar combine.program idx).align % size = 0 ∧ o % size = 0 ∧
      o+size ≤ (argVar combine.program idx).size) :
    AtStep H t i (j+1) (pc+1) ((x,(a.ℓ.arg idx).field o size)::regs) := by
  let pvar := argVar combine.program idx
  let ls := paramBytes (S:=S) t.1 pvar o size
  let op : Instr Reg := .ld .weak (.sp .param) size [x] (.imm (pvar.base+o))
  have mem := param_mem H ht decl fits
  have step (s : State) (u : Told) (d : Pick) :
      Instr.step (S.prog.env t) s u d op = some
        (⟨[[.acc ⟨ls,.read .weak .ret (u.own 0)⟩]],[]⟩,
         (s.set x ((u.own 0).loaded size (d.num 0))).adv) := by
    simp only [op,pvar,Instr.step,loadStep,TState.val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine earlier H ev writes (op:=op) prev
    ((H.combine_text ht).code hp |>.trans (congrArg some line))
    (fun s => ⟨.all,.all,_,_,step s _ _⟩) ?_
  rintro s r z hs ⟨u,d,ha⟩
  rw [step] at ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
  refine ⟨by simp [Op.writes],?_⟩
  intro visible
  obtain ⟨e,read⟩ := visible (k:=0) (j:=0) rfl
  have arg : S.launches[t.1].d.params[idx]? = some pvar := by
    rw [H.third ht,kernel H]
    exact decl
  have value := H.param_load arg read
  rw [H.third ht] at value
  rw [value,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _)]
  exact (hs.set _ _).next

private theorem paired {idx x y : Nat}
    (prev : AtStep H t i j pc regs)
    (hp : Nat.blt pc 567 = true)
    (line : combine.line pc = (none,.ld .weak (.sp .param) 4 [x,y]
      (.imm ((argVar combine.program idx).base + 8))))
    (decl : combine.program.params[idx]? = some (argVar combine.program idx))
    (hi : idx = 2 ∨ idx = 3) :
    AtStep H t i (j+1) (pc+1)
      ((y,(a.ℓ.arg idx).field 12 4)::(x,(a.ℓ.arg idx).field 8 4)::regs) := by
  let pvar := argVar combine.program idx
  let ls := paramBytes (S:=S) t.1 pvar
  let op : Instr Reg := .ld .weak (.sp .param) 4 [x,y] (.imm (pvar.base+8))
  have mem := pair_mem H ht hi
  have step (s : State) (u : Told) (d : Pick) :
      Instr.step (S.prog.env t) s u d op = some
        (⟨[[.acc ⟨ls 8 4,.read .weak .ret (u.own 0)⟩,.acc ⟨ls 12 4,.read .weak .ret (u.own 1)⟩]],[]⟩,
         ((s.set x ((u.own 0).loaded 4 (d.num 0))).set y ((u.own 1).loaded 4 (d.num 1))).adv) := by
    simp only [op,pvar,Instr.step,loadStep,TState.val,List.length_cons,List.length_nil,
      Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine earlier H ev writes (op:=op) prev
    ((H.combine_text ht).code hp |>.trans (congrArg some line))
    (fun s => ⟨.all,.all,_,_,step s _ _⟩) ?_
  rintro s r z hs ⟨u,d,ha⟩
  rw [step] at ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
  refine ⟨?_,?_⟩
  · intro b mem
    simp at mem
    rcases mem with rfl|rfl <;> simp [Op.writes]
  intro visible
  obtain ⟨e,read⟩ := visible (k:=0) (j:=0) rfl
  obtain ⟨e',read'⟩ := visible (k:=0) (j:=1) rfl
  have arg : S.launches[t.1].d.params[idx]? = some pvar := by
    rw [H.third ht,kernel H]
    exact decl
  have left := H.param_load arg read
  have right := H.param_load arg read'
  rw [H.third ht] at left right
  rw [left,right,Val.loaded,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _),
    Nat.mod_eq_of_lt (field_small _ _ _)]
  exact ((hs.set _ _).set _ _).next

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2900000 in
theorem loaded_before :
    ∃ s z, At (fun _ => True) s 19 0 (loaded c t.2.2.val t.2.1.val) ∧
      21 ≤ i ∧ Issues (S.prog.env t) s ((H.runs t).drop 21) z := by
  have h0 := cursor H ev writes ht
  have h1 := single (idx:=0) (o:=40) H ht ev writes h0 rfl rfl rfl (by decide)
  have h2 := single (idx:=0) (o:=32) H ht ev writes h1 rfl rfl rfl (by decide)
  have h3 := single (idx:=0) (o:=24) H ht ev writes h2 rfl rfl rfl (by decide)
  have h4 := single (idx:=0) (o:=16) H ht ev writes h3 rfl rfl rfl (by decide)
  have h5 := single (idx:=0) (o:=0) H ht ev writes h4 rfl rfl rfl (by decide)
  have h6 := single (idx:=1) (o:=32) H ht ev writes h5 rfl rfl rfl (by decide)
  have h7 := single (idx:=1) (o:=24) H ht ev writes h6 rfl rfl rfl (by decide)
  have h8 := single (idx:=1) (o:=0) H ht ev writes h7 rfl rfl rfl (by decide)
  have h9 := single (idx:=2) (o:=24) H ht ev writes h8 rfl rfl rfl (by decide)
  have h10 := single (idx:=2) (o:=16) H ht ev writes h9 rfl rfl rfl (by decide)
  have h11 := paired (idx:=2) H ht ev writes h10 rfl rfl rfl (.inl rfl)
  have h12 := single (idx:=2) (o:=0) H ht ev writes h11 rfl rfl rfl (by decide)
  have h13 := single (idx:=3) (o:=16) H ht ev writes h12 rfl rfl rfl (by decide)
  have h14 := paired (idx:=3) H ht ev writes h13 rfl rfl rfl (.inr rfl)
  have h15 := single (idx:=3) (o:=0) H ht ev writes h14 rfl rfl rfl (by decide)
  have h16 := single (idx:=4) (o:=0) H ht ev writes h15 rfl rfl rfl (by decide)
  have h17 := single (idx:=5) (o:=0) H ht ev writes h16 rfl rfl rfl (by decide)
  have h18 := single (idx:=11) (o:=0) H ht ev writes h17 rfl rfl rfl (by decide)
  have h19 := single (idx:=13) (o:=0) H ht ev writes h18 rfl rfl rfl (by decide)
  obtain ⟨part,heads,f0,f1,f2,logs,g0,g1,out,rows,cols,k0,k1,lse,lr,lh,ls,q,d,batch,q'⟩ :=
    H.contract.combineArgs
  rw [batch_field H,part,heads,f0,f1,f2,logs,g0,g1,out,rows,cols,k0,k1,lse,lr,lh,ls,q,d,batch,q'] at h19
  obtain ⟨s,z,st,le,run⟩ := h19
  refine ⟨s,z,⟨st.pc,st.mt,?_,trivial⟩,le,run⟩
  intro x v lookup
  exact st.kn (Keeps.lookup (b':=loaded c t.2.2.val t.2.1.val) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ lookup)

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.loaded_before
