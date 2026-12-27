import Kernels.MoeDispatch.Combine.Trace
import Kernels.MoeDispatch.Combine.Bounds

/-! # An output store with arbitrary operands

Even when one of the four data registers is unset the address
register is available. Filling unset operands cannot redirect the
write to any of the shared allocations. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
  {T : Track (S.prog.env t) good}

private theorem store_step {pc v off : Nat} {xs : List (Src Reg)} {a : Src Reg} {b : Regs}
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (line : combineText.line pc = (none,.st .weak (.sp .global) 4 a xs))
    (lt : Nat.blt pc Site.combineEnd = true)
    (ha : opd 0 b a = some v)
    (mem : (S.prog.env t).elems (.sp .global) 4 xs.length v = some (heapVec t.1.val 8 off 4 4))
    {s z : State} {r : Record} (pos : s.pc = pc) (hk : Knows s b)
    (hv : Valid (S.prog.env t) s r z) :
    Local t.1.val r ∧ z.pc = pc+1 ∧ z.regs = s.regs := by
  rw [Valid,pos,h.code lt,line] at hv
  obtain ⟨u,p,hv⟩ := hv
  change Instr.step (S.prog.env t) s u p (.st .weak (.sp .global) 4 a xs) = some (r,z) at hv
  simp only [Instr.step,hk.opd h ha,mem,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hv
  obtain ⟨_,_,rfl,rfl⟩ := hv
  refine ⟨⟨rfl,?_⟩,congrArg (·+1) pos,rfl⟩
  intro st hs a he _
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp he
  cases eq
  obtain ⟨w,_,e⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  right
  exact ⟨off+w*4,p.2 % 2^32,by rw [← e]⟩

namespace Trace
variable {i j pc v off : Nat} {b : Regs}

theorem store (p : Trace (t:=t) T i j pc b)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    {a : Src Reg} {xs : List (Src Reg)}
    (lt : Nat.blt pc Site.combineEnd = true)
    (line : combineText.line pc = (none,.st .weak (.sp .global) 4 a xs))
    (ha : opd 0 b a = some v)
    (mem : (S.prog.env t).elems (.sp .global) 4 xs.length v = some (heapVec t.1.val 8 off 4 4)) :
    Trace (t:=t) T i (j+1) (pc+1) b := by
  have l := p.walk.here.fetch h lt line
  suffices hr : Local t.1.val (T.recd j) ∧ (T.state (j+1)).pc = pc+1 ∧
      (T.state (j+1)).regs = (T.state j).regs by
    refine ⟨p.le.trans (Nat.le_succ _),?_,hr.2.1,?_⟩
    · intro a lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
      · exact p.localOnly _ lo he
      exact hr.1
    · intro x y hy
      rw [hr.2.2]; exact p.kn hy
  rcases T.live l with v|f
  · exact store_step h line lt ha mem p.pos p.kn v
  generalize T.recd j = rr, T.state (j+1) = zz at f ⊢
  cases f with
  | error pick hc _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans l))
    exact ⟨quiet.fail,congrArg (·+1) p.pos,by funext x; simp [TState.past,Instr.dsts]⟩
  | @unset g op r z full regs hc _ fill does left =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans l))
    obtain ⟨hr,hz,_⟩ :=
      store_step (s:={T.state j with regs:=full}) h line lt ha mem p.pos (fun _ _ h' => fill _ _ (p.kn h')) does
    exact ⟨hr.fail,hz,funext fun x => left _ (by simp [Instr.dsts])⟩

end Trace
end Lachesis.Dispatch.Combine.Static
