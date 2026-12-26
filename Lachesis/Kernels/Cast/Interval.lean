import Kernels.Cast.Pipeline.Failure
import Proofs.Kit.Warp.Slots

/-! # Registers carried past a possible failure

At an interval entered from only one line, read a register written at that line and unchanged inside it.
A step reporting failure either advances or ends this thread. A missing step can also follow a branch using
the values supplied for unset registers. All three edges are included in the check. -/

namespace Lachesis.Project
open Flow Warp Pipeline Front

variable {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State}
  {r : StepOut L} {g : Guard Nat} {i : Instr Nat}

structure Trace (e : Env Nat L) (rs : List (StepOut L)) where
  st : Nat → State
  step : ∀ ⦃i r⦄, rs[i]? = some r → Next e (st i) r (st (i+1))

  lines : (e.code.all fun l => plain l.2) = true

variable {rs : List (StepOut L)}

omit [DecidableEq L] in
theorem trace_of_run (pl : (e.code.all fun l => plain l.2) = true) (h : RunBy (Next e) s rs z) :
    ∃ x : Trace e rs, x.st 0 = s ∧ x.st rs.length = z := by
  induction rs generalizing s with
  | nil => subst z; exact ⟨⟨fun _ => s,by simp,pl⟩,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨u,hstep,h⟩ := h
    obtain ⟨x,hu,hz⟩ := ih h
    let st : Nat → State := fun j => match j with | 0 => s | i+1 => x.st i
    have step : ∀ ⦃i y⦄, (r :: rs)[i]? = some y → Next e (st i) y (st (i+1)) := by
      rintro (_|i) y hy
      · change some r = some y at hy
        cases hy
        change Next e s r (x.st 0)
        rwa [hu]
      · exact x.step (i := i) hy
    exact ⟨⟨st,step,pl⟩, rfl, hz⟩

def Follows (len p q : Nat) (g : Guard Nat) (i : Instr Nat) : Prop :=
  q = p+1 ∨ q = len ∨ q ∈ succs p g i

private theorem valid_next (pl : plain i) (line : e.code[s.pc]? = some (g,i)) (v : Valid e s r z) :
    Follows e.code.length s.pc z.pc g i ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
  obtain ⟨_,_,site,facts⟩ := stepFacts v
  cases line.symm.trans site
  refine ⟨?_,facts.regs⟩
  cases hf : r.fails with
  | true => exact (fault_cause line pl v hf).1.imp_right Or.inl
  | false =>
    have h := facts.pc hf
    unfold nextPc at h
    split at h
    · rename_i k _ _
      exact .inr (.inr (by simp [succs,Option.some.inj h]; split <;> simp))
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a,_,ha⟩ := h
      exact .inr (.inr (by simp only [succs]; split <;> simp [List.mem_of_getElem? ha]))
    · exact .inr (.inl (Option.some.inj h).symm)
    · contradiction
    · exact .inl (Option.some.inj h).symm
    · contradiction

theorem frame (pl : (e.code.all fun l => plain l.2) = true) (issued : Next e s r z) :
    ∃ g i, e.code[s.pc]? = some (g,i) ∧ Follows e.code.length s.pc z.pc g i ∧
      ∀ d ∉ i.dsts, z.regs d = s.regs d := by
  rcases issued with v | f
  · obtain ⟨g,i,line,-⟩ := stepFacts v
    exact ⟨g,i,line,valid_next (List.all_eq_true.mp pl _ (List.mem_of_getElem? line)) line v⟩
  cases f with
  | error pick line =>
    exact ⟨_,_,line,by simp only [TState.past]; split <;> simp [Follows],fun _ h => by simp [TState.past,h]⟩
  | @unset g i r b full regs line _ _ does left =>
    exact ⟨_,_,line,(valid_next (s := {s with regs := full}) (List.all_eq_true.mp pl _ (List.mem_of_getElem? line)) line does).1,left⟩

structure Interval where
  first : Nat
  last : Nat
  keep : List Nat

namespace Interval

def Inside (a : Interval) (p : Nat) := a.first ≤ p ∧ p ≤ a.last
instance (a : Interval) (p : Nat) : Decidable (a.Inside p) := by unfold Inside; infer_instance

def test (a : Interval) (p : Nat) (g : Guard Nat) (i : Instr Nat) : Bool :=
  if p+1 = a.first then true
  else if a.Inside p then a.keep.all (fun d => !(Instr.dsts i).contains d)
  else decide (¬ a.Inside (p+1)) && (succs p g i).all (fun q => decide (¬a.Inside q))

def check (a : Interval) (code : List Flow.Line) : Bool :=
  decide (a.last < code.length) && code.zipIdx.all fun ⟨(g,i),p⟩ => a.test p g i

variable {rs : List (StepOut L)} (a : Interval) (x : Trace e rs) {j : Nat}

theorem origin (cert : a.check e.code) (start : (x.st 0).pc = 0)
    (le : j ≤ rs.length) (hit : a.Inside (x.st j).pc) :
    ∃ k, k ≤ j ∧ ((k = 0 ∧ a.first = 0) ∨
      ∃ i, k = i+1 ∧ (x.st i).pc+1 = a.first ∧ a.Inside (x.st k).pc) ∧
      ∀ d ∈ a.keep, (x.st j).regs d = (x.st k).regs d := by
  obtain ⟨lim,checked⟩ := Bool.and_eq_true_iff.mp cert
  have small := of_decide_eq_true lim
  induction j with
  | zero =>
    have := hit.1
    exact ⟨0,le_rfl,.inl ⟨rfl,by omega⟩,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨g,i,line,follow,frame⟩ := frame x.lines (x.step (List.getElem?_eq_getElem
      (show j < rs.length from le)))
    have ok := List.all_eq_true.mp checked ((g,i),(x.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 line)
    change a.test (x.st j).pc g i = true at ok
    by_cases source : (x.st j).pc+1 = a.first
    · exact ⟨_,le_rfl,.inr ⟨j,rfl,source,hit⟩,fun _ _ => rfl⟩
    simp only [test,ite_eq_right source] at ok
    by_cases prev : a.Inside (x.st j).pc
    · rw [ite_eq_left prev] at ok
      obtain ⟨k,hk,why,eq⟩ := ih (by omega) prev
      refine ⟨k,by omega,why,fun d hd => (frame d ?_).trans (eq _ hd)⟩
      simpa using List.all_eq_true.mp ok d hd
    rw [ite_eq_right prev,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at ok
    rcases follow with he | he | hm
    · exact (ok.1 (he ▸ hit)).elim
    · have := hit.2
      omega
    exact ((of_decide_eq_true (ok.2 _ hm)) hit).elim

theorem initial {d p : Nat} (cert : check ⟨0,p,[d]⟩ e.code) (start : x.st 0 = e.start)
    (entry : e.entry = 0) (le : j ≤ rs.length) (hit : (x.st j).pc ≤ p) :
    (x.st j).regs d = e.initial d := by
  obtain ⟨k,_,why,eq⟩ := origin _ x cert (by rw [start]; exact entry) le ⟨Nat.zero_le _,hit⟩
  rcases why with ⟨rfl,_⟩ | ⟨_,_,bad,_⟩
  · rw [eq d List.mem_cons_self,start]; rfl
  cases bad

theorem source {p q : Nat} {ds : List Nat} (cert : check ⟨p+1,q,ds⟩ e.code)
    (start : (x.st 0).pc = 0) (le : j ≤ rs.length) (lo : p < (x.st j).pc) (hi : (x.st j).pc ≤ q) :
    ∃ i, i < j ∧ (x.st i).pc = p ∧ (x.st (i+1)).pc ∈ Set.Icc (p+1) q ∧
      ∀ d ∈ ds, (x.st j).regs d = (x.st (i+1)).regs d := by
  obtain ⟨k,hk,why,eq⟩ := origin _ x cert start le ⟨lo,hi⟩
  rcases why with ⟨_,bad⟩ | ⟨i,rfl,hp,hq⟩
  · cases bad
  exact ⟨i,hk,Nat.succ.inj hp,hq,eq⟩

end Interval

omit [DecidableEq L] in
theorem valid_of_can (step : Next e s r z) (can : ∃ r z, Valid e s r z) : Valid e s r z :=
  step.resolve_right fun h => can.elim fun _ hz => hz.elim fun _ hv => h.noStep.2 _ _ hv

namespace Trace
variable (x : Trace e rs) {j p q d n : Nat}

omit [DecidableEq L] in
theorem jump {dest v : Nat}
    (site : e.code[p]? = some (some (d,true),.bra dest))
    (pc : (x.st j).pc = p) (read : (x.st j).regs d = some v) (lt : j < rs.length) :
    (x.st (j+1)).pc = (if v = 0 then p+1 else dest) := by
  have test : Guard.eval e (x.st j) (some (d,true)) = some (v != 0) := by
    simp [Guard.eval,TState.val,read]
  rw [← pc] at site ⊢
  have step := x.step (List.getElem?_eq_getElem lt)
  by_cases hz : v = 0
  · simp [hz] at test
    have skip := Flow.skip site test
    rw [(skip.2 _ _ (valid_of_can step ⟨_,_,skip.1⟩)).2,ite_eq_left hz]; rfl
  rw [show (v != 0) = true from bne_iff_ne.mpr hz] at test
  have can : Can e (x.st j) (.bra dest) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,h⟩ := took site test (valid_of_can step (can.valid site test))
  simp [Instr.step] at h
  rw [← h.2,ite_eq_right hz]

theorem calculate {o : AluOp} {args : List (Src Nat)} {xs : List Nat} (start : x.st 0 = e.start)
    (entry : e.entry = 0) (le : j ≤ rs.length)
    (cert : Interval.check ⟨p+1,q,[d]⟩ e.code)
    (site : e.code[p]? = some (none,.alu o d args))
    (lo : p < (x.st j).pc) (hi : (x.st j).pc ≤ q)
    (read : ∀ k, k < j → (x.st k).pc = p → args.mapM ((x.st k).val e) = some xs)
    (ar : args.length = o.arity := by rfl)
    (det : o.unspec xs = none := by rfl) :
    (x.st j).regs d = some (o.apply xs) := by
  obtain ⟨k,prior,whereAt,_,carry⟩ := Interval.source x cert (by rw [start]; exact entry) le lo hi
  have operands := read _ prior whereAt
  have line : e.code[(x.st k).pc]? = some (none,.alu o d args) := by rwa [whereAt]
  have step := x.step (List.getElem?_eq_getElem (show k < rs.length by omega))
  have can : Can e (x.st k) (.alu o d args) := by
    refine ⟨.all,.all (o.apply xs),⟨[],[]⟩,((x.st k).set d (o.apply xs)).adv,?_⟩
    simp [Instr.step,operands,ar,AluOp.gives,det]
  obtain ⟨_,pick,h⟩ := took line rfl (valid_of_can step (can.valid line rfl))
  simp only [Instr.step,Option.bind_eq_bind,operands,Option.bind_some,Option.bind_eq_some_iff,
    Option.guard_eq_some',AluOp.gives,det,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,⟨_,eq⟩,_,res⟩ := h
  simp at eq
  rw [carry _ List.mem_cons_self,← res]
  simpa [TState.adv,TState.set] using eq

/-- Register `d` holds `n` whenever the thread is past line `p`, up to line `q`. -/
def Keeps (p q d n : Nat) : Prop := ∀ j ≤ rs.length, p < (x.st j).pc → (x.st j).pc ≤ q → (x.st j).regs d = some n

variable {x}

theorem Keeps.alu {o : AluOp} {args : List (Src Nat)} {vs : List Nat} (start : x.st 0 = e.start) (entry : e.entry = 0)
    (cert : Interval.check ⟨p+1,q,[d]⟩ e.code) (site : e.code[p]? = some (none,.alu o d args))
    (read : ∀ k ≤ rs.length, (x.st k).pc = p → args.mapM ((x.st k).val e) = some vs) (eq : o.apply vs = n)
    (ar : args.length = o.arity := by rfl) (det : o.unspec vs = none := by rfl) : x.Keeps p q d n := fun j le lo hi =>
  eq ▸ x.calculate start entry le cert site lo hi (fun k lt pc => read k (by omega) pc) ar det

/-- A parameter's load always has a step, and gives the argument. -/
theorem Keeps.param {ℓ : KLaunch} {D : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
    {x : Trace ((ℓ.prog D).env t) rs} {stride a : Nat} {sem : Strength Rd} (start : x.st 0 = ((ℓ.prog D).env t).start)
    (entry : ((ℓ.prog D).env t).entry = 0) (admits : ℓ.Admits D) (names : (D.V.vars.map (·.name)).Nodup)
    (inputs : ∀ i r z, rs[i]? = some r → Valid ((ℓ.prog D).env t) (x.st i) r z → ParamOk (paramVal D ℓ) ((ℓ.prog D).env t) (x.st i) r)
    (cert : Interval.check ⟨p+1,q,[d]⟩ D.body) (site : D.body[p]? = some (none,.ld sem (.sp .param) 8 [d] (.imm a)))
    (slot : slots stride D) (eq : ℓ.args.getD (a / stride - 1) 0 / 256^(a % stride) % 256^8 = n) : x.Keeps p q d n := by
  intro j le lo hi
  obtain ⟨k,lt,pc,-,carry⟩ := Interval.source x cert (by rw [start]; exact entry) le lo hi
  have line : ((ℓ.prog D).env t).code[(x.st k).pc]? = some (none,.ld sem (.sp .param) 8 [d] (.imm a)) := by rw [pc]; exact site
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp (slot_footprint (ℓ := ℓ) (t := t) slot site)
  simp only [List.length_singleton] at hls
  have ready : Can ((ℓ.prog D).env t) (x.st k) (.ld sem (.sp .param) 8 [d] (.imm a)) := by
    refine ⟨.all,.all 0,?_⟩
    simp [Instr.step,loadStep,TState.val,hls]
  have row := List.getElem?_eq_getElem (show k < rs.length by omega)
  have valid := valid_of_can (x.step row) (ready.valid line rfl)
  obtain ⟨told,pick,hc⟩ := took line rfl valid
  have hm := slot_load slot admits names (inputs _ _ _ row valid) line hc (j := 0) (by simp)
  simp only [Nat.zero_mul,Nat.add_zero] at hm
  simp only [Instr.step,loadStep,Env.elems_one,List.length_singleton,TState.val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Option.map_eq_some_iff] at hc
  obtain ⟨_,⟨fp,hb,rfl⟩,_,res⟩ := hc
  rw [carry d List.mem_cons_self,← res,← eq,← hm]
  simp [TState.set,TState.adv]

end Trace
end Lachesis.Project
