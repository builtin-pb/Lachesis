import Kernels.DeepSeekRouter.Text
import Kernels.AllReduce.Actions

/-! # The tile and padding loops cannot write into shared memory

This argument applies *before* the read values are known. It includes the
continuation of a failed instruction. No bound on the number of iterations
is needed here. Stop at the end of the prefix or rejoin at the offset store. -/

namespace Lachesis.Router.Cluster
open Front Flow AllReduce

def GlobalOrFail (e : Env Reg Location) (r : Record) : Prop :=
  r = ⟨[],[]⟩ ∨ r = ⟨[[.fail]],[]⟩ ∨
  ∃ a w n ls sem xs, e.elems (.sp .global) w n a = some ls ∧
    (r = writeVec ls sem w xs ∨ r = (writeVec ls sem w xs).fail)

private def inside (pc : Nat) : Bool :=
  1070 ≤ pc && pc < 1532 || 2217 ≤ pc && pc < 2227

private def okPC (pc : Nat) : Bool := inside pc || pc == 1532

private def quiet (i : Instr Reg) : Bool :=
  match i with
  | .alu _ d _ => 830 ≤ d
  | .bra t => okPC t
  | .st _ (.sp .global) .. => true
  | _ => false

private def jump : Instr Reg → Bool
  | .bra _ => true
  | _ => false

private noncomputable def check (pc : Nat) : Bool :=
  let l := cluster.line pc
  !inside pc || (quiet l.2 && (okPC (pc+1) || l.1.isNone && jump l.2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem closed : (List.range 2228).all check = true := by decide +kernel

variable {e : Env Reg Location} {s z : State} {r : Record} {g : Guard Reg} {op : Instr Reg}

private theorem shape (h : quiet op = true) :
    (∃ o d as, op = .alu o d as ∧ 830 ≤ d) ∨
    (∃ t, op = .bra t ∧ okPC t = true) ∨
    ∃ sem w a xs, op = .st sem (.sp .global) w a xs := by
  unfold quiet at h
  split at h
  · exact .inl ⟨_,_,_,rfl,of_decide_eq_true h⟩
  · exact .inr (.inl ⟨_,rfl,h⟩)
  · exact .inr (.inr ⟨_,_,_,_,rfl⟩)
  · contradiction

private theorem instruction (hq : quiet op = true)
    (hf : okPC (s.pc+1) = true ∨ g = none ∧ jump op = true)
    (line : e.code[s.pc]? = some (g,op)) (hv : Valid e s r z) :
    (r = ⟨[],[]⟩ ∨ ∃ a w n ls sem xs,
      e.elems (.sp .global) w n a = some ls ∧ r = writeVec ls sem w xs) ∧
    okPC z.pc = true ∧ z.meets = s.meets ∧ z.clu = s.clu ∧
    ∀ x < 830, z.regs x = s.regs x := by
  unfold Valid at hv
  rw [line] at hv
  obtain ⟨u,v,h⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨on',hg,h⟩ := h
  cases on'
  · change some (⟨[],[]⟩,s.adv) = some (r,z) at h
    cases h
    have next := hf.resolve_right (by rintro ⟨rfl,_⟩; cases hg)
    exact ⟨.inl rfl,next,rfl,rfl,fun _ _ => rfl⟩
  change op.step e s u v = some (r,z) at h
  rcases shape hq with ⟨o,d,as,rfl,hd⟩|⟨t,rfl,ht⟩|⟨sem,w,a,xs,rfl⟩
  · have next := hf.resolve_right (by simp [jump])
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,rfl,rfl⟩ := h
    exact ⟨.inl rfl,next,rfl,rfl,fun x hx => by simp [TState.adv,TState.set,Nat.ne_of_lt (lt_of_lt_of_le hx hd)]⟩
  · cases h
    exact ⟨.inl rfl,ht,rfl,rfl,fun _ _ => rfl⟩
  · have next := hf.resolve_right (by simp [jump])
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨addr,_,ls,mem,ys,_,rfl,rfl⟩ := h
    exact ⟨.inr ⟨_,_,_,ls,sem,ys,mem,rfl⟩,next,rfl,rfl,fun _ _ => rfl⟩

private theorem advance (hq : quiet op = true)
    (hf : okPC (s.pc+1) = true ∨ g = none ∧ jump op = true)
    (line : e.code[s.pc]? = some (g,op)) (hv : Next e s r z) :
    GlobalOrFail e r ∧ okPC z.pc = true ∧ z.meets = s.meets ∧ z.clu = s.clu ∧
    ∀ x < 830, z.regs x = s.regs x := by
  rcases hv with hv | hv
  · obtain ⟨h,rest⟩ := instruction hq hf line hv
    refine ⟨?_,rest⟩
    rcases h with h|⟨a,w,n,ls,sem,xs,mem,h⟩
    · exact .inl h
    exact .inr (.inr ⟨a,w,n,ls,sem,xs,mem,.inl h⟩)
  have next := hf.resolve_right (by
    rintro ⟨rfl,h⟩
    rcases shape hq with ⟨_,_,_,rfl,_⟩ | ⟨t,rfl,_⟩ | ⟨_,_,_,_,rfl⟩ <;> try contradiction
    apply hv.noStep.2 ⟨[],[]⟩ { s with pc := t }
    unfold Valid
    rw [line]
    exact ⟨.all,.all,rfl⟩)
  have ops : op.holds = false ∧ ∀ x < 830, x ∉ op.dsts := by
    rcases shape hq with ⟨_,d,_,rfl,hd⟩|⟨_,rfl,_⟩|⟨_,_,_,_,rfl⟩ <;>
      simp [Instr.holds,Instr.dsts]
    exact fun x hx => Nat.ne_of_lt (lt_of_lt_of_le hx hd)
  cases hv with
  | error _ h =>
    cases line.symm.trans h
    exact ⟨.inr (.inl rfl),by simpa [TState.past,ops.1] using next,rfl,rfl,
      fun x hx => by simp [TState.past,ops.2 x hx]⟩
  | @unset _ _ _ _ full _ h _ _ does left =>
    cases line.symm.trans h
    obtain ⟨v,pc,meet,clu,_⟩ := instruction (s := {s with regs := full}) hq (.inl next) line does
    refine ⟨?_,pc,meet,clu,fun x hx => left _ (ops.2 x hx)⟩
    rcases v with rfl | ⟨a,w,n,ls,sem,xs,mem,rfl⟩
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨a,w,n,ls,sem,xs,mem,.inr rfl⟩)

variable {good : Record → Prop} {T : Track e good}
  {i j m c W : Nat} {rs : List (Nat × Record)} {b : Regs}

theorem isolated (p : T.Walk i j 1070 m b rs) (phase : (T.state j).clu = c)
    (h : OfText e cluster.line 2228 W) (reg : ∀ x ∈ b, x.1 < 830) (cap : Nat) :
    (∀ q, j ≤ q → q < cap → GlobalOrFail e (T.recd q)) ∨
    ∃ k ys, j ≤ k ∧ k ≤ cap ∧ T.Walk j k 1532 m b ys ∧ (T.state k).clu = c ∧
      ∀ y ∈ ys, GlobalOrFail e y.2 := by
  by_cases le : j ≤ cap
  · suffices ∀ k, j ≤ k → k ≤ cap → ∃ l ys, j ≤ l ∧ l ≤ k ∧ T.Path j l ys ∧
        okPC (T.state l).pc = true ∧ (T.state l).meets = m ∧ Knows (T.state l) b ∧
        (T.state l).clu = c ∧ (∀ y ∈ ys, GlobalOrFail e y.2) ∧
        (l = k ∨ (T.state l).pc = 1532) by
      obtain ⟨l,ys,jl,lc,path,_,mt,kn,clu,all,last⟩ := this cap le le_rfl
      rcases last with rfl | last
      · left
        intro q jq qc
        rcases (path.at_step jq qc).2 with eq|mem
        · exact .inl eq
        exact all _ mem
      exact .inr ⟨l,ys,jl,lc,⟨path,last,mt,kn,trivial⟩,clu,all⟩
    intro k lb
    induction k, lb using Nat.le_induction with
    | base =>
      intro _
      exact ⟨j,[],le_rfl,le_rfl,.nil,by rw [p.here.pc]; rfl,p.here.mt,p.here.kn,phase,by simp,.inl rfl⟩
    | succ k hle ih =>
      intro kl
      obtain ⟨l,ys,jl,lk,path,pc,mt,kn,clu,all,last⟩ := ih (by omega)
      by_cases done : (T.state l).pc = 1532
      · exact ⟨l,ys,jl,by omega,path,pc,mt,kn,clu,all,.inr done⟩
      have eq := last.resolve_right done
      subst l
      simp [okPC,done] at pc
      have lt : (T.state k).pc < 2228 := by simp [inside] at pc; omega
      have fact := List.all_eq_true.mp closed _ (List.mem_range.mpr lt)
      simp only [check,pc,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        Bool.or_eq_true,Option.isNone_iff_eq_none] at fact
      have line := h.code (Nat.blt_eq.mpr lt)
      have act : ¬Exited e (T.state k) := fun h => by cases line.symm.trans h
      obtain ⟨rec,pc',mt',clu',same⟩ :=
        advance fact.1 fact.2 line (T.next k act)
      refine ⟨k+1,ys ++ [(k,T.recd k)],by omega,le_rfl,path.act act rfl,pc',mt'.trans mt,?_,
        clu'.trans clu,?_,.inl rfl⟩
      · intro x v hv
        have hx : (x,v) ∈ b := by
          obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hv
          simp
        exact (same x (reg _ hx)).trans (kn hv)
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact all _ hy
        cases List.mem_singleton.mp hy
        exact rec
  · left
    intro q jq qc
    omega

end Lachesis.Router.Cluster
#print axioms Lachesis.Router.Cluster.isolated
