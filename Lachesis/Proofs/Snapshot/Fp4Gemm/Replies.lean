import Proofs.Snapshot.Fp4Gemm.View
import Proofs.Snapshot.Fp4Gemm.Static.Shape
import Proofs.Kit.Warp.Slots

/-! # A load of a parameter returns what the host passed

No instruction of the kernel writes a parameter, so a load of one that belongs to the execution reads the launch's own word,
which the contract gives. Every read of the load must be there: a pair of bytes is two events. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

section
set_option maxRecDepth 100000
theorem names_differ : (program.V.vars.map (·.name)).Nodup := by decide +kernel
theorem params_kept : program.body.all (fun gi => !writesParam gi.2) = true := by by_reduction

/-- The loads of parameters: line, bytes of a word, registers, the parameter and the offset in it. -/
def fetches : List (Nat × Nat × List Nat × Nat × Nat) := [(0,1,[8],0,2),(3,1,[11,12],0,0),(6,4,[15],0,8),(7,4,[16],0,4),
  (9,4,[18],3,4),(14,4,[23],12,0),(15,4,[24],13,0),(16,1,[25,26],14,8),(17,4,[27],14,4),(18,4,[28],14,0),(19,1,[29,30],15,8),
  (20,4,[31],15,4),(21,4,[32],15,0),(22,8,[33],20,0)]

theorem fetches_ok : fetches.all (fun (p,k,ds,i,o) =>
    program.body[p]? == some (none,.ld .weak (.sp .param) k ds (.imm (262144*(i+1)+o))) &&
      slotAt 262144 program k ds.length (262144*(i+1)+o) && decide (ds.Nodup ∧ o < 262144)) = true := by by_reduction
end

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {j p : Nat} {r : StepOut Loc}

/-- A load of parameter `i` at offset `o` gives its registers the launch's words. -/
theorem View.fetched (v : View ℓ runs G) (h : Host ℓ) {k : Nat} {ds : List Nat} {i o : Nat} (at_ : (p,k,ds,i,o) ∈ fetches)
    (row : (runs t)[j]? = some r) (pc : ((v.run t).st j).pc = p)
    (run : Took ((ℓ.prog program).env t) ((v.run t).st j) (fetch k ds (262144*(i+1)+o)) r ((v.run t).st (j+1)))
    (seen : ∀ m ev, ownAt runs t j 0 m = some ev → ∃ e, v.name e = .own t j 0 m) {m d : Nat} (hd : ds[m]? = some d) :
    ((v.run t).st (j+1)).regs d = some (word ℓ i (o+m*k) k) := by
  have ok := List.all_eq_true.mp fetches_ok _ at_
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨site,field⟩,once,small⟩ := ok
  rw [← pc] at site
  obtain ⟨(cs : List (Val × Nat)),step⟩ := run
  have real : Valid ((ℓ.prog program).env t) ((v.run t).st j) r ((v.run t).st (j+1)) := by
    rcases (v.run t).step row with real | ⟨_,rfl,_⟩
    · exact real
    simp [fetch,Instr.step,loadStep,Option.bind_eq_some_iff] at step
  have good := param_step h.admits names_differ params_kept v.issued v.index.part.events v.admitted row real
    (fun _ _ _ _ _ _ m _ _ _ occ => by
      obtain ⟨e,he⟩ := seen m _ occ
      exact ⟨e,Prog.ev_own v.index.atName he occ⟩)
  obtain ⟨len,values⟩ := slotAt.load field h.admits names_differ good site rfl step
  have lt : m < cs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hd).1
  have val := values m _ (List.getElem?_eq_getElem lt)
  simp only [fetch,Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,state⟩ := step
  rw [← state]
  refine ((congrArg (fun y : State => y.regs d) (Shape.fill_loads ds cs)).trans
    (Shape.loaded once hd (by simp [List.getElem?_eq_getElem lt]))).trans (congrArg some (val.trans ?_))
  rw [show (262144*(i+1)+o)/262144-1 = i by omega,show (262144*(i+1)+o)%262144 = o by omega,word,bits,
    show 2^(8*(o+m*k)) = 256^(o+m*k) by rw [Nat.pow_mul],show 2^(8*k) = 256^k by rw [Nat.pow_mul]]

/-- Part of a zero word is zero. -/
theorem word_zero {i n k : Nat} (z : word ℓ i n k = 0) {m l : Nat} (lo : n ≤ m) (hi : m + l ≤ n + k) : word ℓ i m l = 0 := by
  unfold word bits at z ⊢
  apply Nat.eq_of_testBit_eq
  intro b
  have := congrArg (Nat.testBit · (8*(m-n)+b)) z
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.zero_testBit,Bool.and_eq_false_iff,decide_eq_false_iff_not] at this ⊢
  by_cases small : b < 8*l
  · right
    rw [show b + 8*m = 8*(m-n)+b + 8*n by omega]
    exact this.resolve_left (by omega)
  exact .inl small

/-- **A load of the parameters gives its registers the numbers the role names.** -/
theorem View.param_reply (v : View ℓ runs G) (h : Host ℓ) {win : Bool} {i i' k : Nat}
    (mem : p ∈ fetches.map (·.1)) (row : (runs t)[j]? = some r) (pc : ((v.run t).st j).pc = p)
    (run : Took ((ℓ.prog program).env t) ((v.run t).st j) (prologue ℓ (rank t) t.2.val (pair t) i p) r ((v.run t).st (j+1)))
    (seen : ∀ m ev, ownAt runs t j 0 m = some ev → ∃ e, v.name e = .own t j 0 m) :
    Said (Instr.dsts (prologue ℓ (rank t) t.2.val (pair t) i p)) (Role.param' p)
      (rho ℓ (role t win).rank (role t win).w t.2.val (pair t) i' k) ((v.run t).st (j+1)) := by
  obtain ⟨⟨p',k₀,ds,q,o⟩,at_,eq⟩ := List.mem_map.mp mem
  obtain rfl : p = p' := eq.symm
  have same : prologue ℓ (rank t) t.2.val (pair t) i p = fetch k₀ ds (262144*(q+1)+o) := by
    clear * - at_
    simp only [fetches,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at at_
    rcases at_ with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e <;> rfl
  rw [same] at run ⊢
  intro m d tm hd hv
  refine (v.fetched h at_ row pc run seen hd).trans (congrArg some ?_)
  obtain ⟨zero,hm,hn,div⟩ := h.words
  obtain ⟨d1,m1,a1,b1⟩ := div _ (.head _)
  obtain ⟨d2,m2,a2,b2⟩ := div _ (.tail _ (.head _))
  have z {m l : Nat} (hi : m + l ≤ 12) : word ℓ 0 m l = 0 := word_zero zero (Nat.zero_le _) (by omega)
  clear * - at_ hv hd hm hn d1 m1 a1 b1 d2 m2 a2 b2 z
  simp only [fetches,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at at_
  rcases at_ with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e <;>
    rcases m with _ | _ | m <;> simp only [Role.param',List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
      Option.some.injEq,reduceCtorEq,Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at hv hd ⊢ <;> subst hv <;>
    first | exact z (by decide) | assumption | rfl

end Lachesis.Fp4
