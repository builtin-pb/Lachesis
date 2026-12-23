import Proofs.Snapshot.Fp8Gemm.Iterations.Source

/-! # The parameter block's words in registers

No instruction writes the parameter block, so a load of it that belongs to the execution returns the launch's word, on
any visit and at any address the thread computed. -/
namespace Lachesis.Gemm
open Front Project Flow Warp

/-- The last write of a register in a list of writes. -/
theorem fold_set {ds : List Nat} {cs : List (Val × Nat)} (once : ds.Nodup) {j d : Nat} {z : Val × Nat}
    (hd : ds[j]? = some d) (hz : cs[j]? = some z) (s : State) :
    ((ds.zip cs).foldl (fun t (p : Nat × Val × Nat) => t.set p.1 p.2.2) s).regs d = some z.2 := by
  induction ds generalizing cs s j with
  | nil => simp at hd
  | cons a ds ih =>
    cases cs with
    | nil => simp at hz
    | cons c cs =>
      obtain ⟨no,once⟩ := List.nodup_cons.mp once
      cases j with
      | zero =>
        cases Option.some.inj hd; cases Option.some.inj hz
        rw [List.zip_cons_cons,List.foldl_cons,
          fold_regs_out (g := Prod.fst) (fun t a y ne => by simp [TState.set,ne]) _ _
            (fun m => no (by obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp m; exact (List.of_mem_zip h).1))]
        simp [TState.set]
      | succ j => exact ih once hd hz _

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t : Thread ℓ} {i j k p off d : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The execution holds what the thread's records at `p` emit first. -/
def View.Shown (t : Thread ℓ) (p : Nat) : Prop :=
  ∀ i, ((v.run t).st i).pc = p → ∀ j ev, ownAt runs t i 0 j = some ev → ∃ e, v.name e = .own t i 0 j

theorem View.shown (all : Total (ℓ.prog program) runs v.name) (t : Thread ℓ) (p : Nat) : v.Shown t p :=
  fun i _ j ev at_ => all (.own t i 0 j) (by simp [Prog.evAt,at_])

/-- A load of the parameter block. -/
theorem View.loads {g : Guard Nat} {sem : Strength Rd} {ds : List Nat} {arg : Src Nat} (seen : v.Shown t p)
    (site : program.body[p]? = some (g,.ld sem (.sp .param) k ds arg))
    (field : slotAt 262144 program k ds.length (262144+off) = true) (once : ds.Nodup)
    (on : g.eval Eₜ ((v.run t).st i) = some true)
    (real : Valid Eₜ ((v.run t).st i) ((runs t)[i]?.getD ⟨[],[]⟩) ((v.run t).st (i+1))) (lt : i < (runs t).length)
    (pc : ((v.run t).st i).pc = p) (addr : ((v.run t).st i).val Eₜ arg = some (262144+off)) (hd : ds[j]? = some d) (small : off < 262144) :
    ((v.run t).st (i+1)).regs d = some (word ℓ (off+j*k) k) ∧ ((v.run t).st (i+1)).pc = p+1 := by
  have row := List.getElem?_eq_getElem lt
  rw [row,Option.getD_some] at real
  rw [← pc] at site
  have ok := param_step h.admits Iterations.unique Iterations.immutable v.issued v.index.part.events v.admitted row real
    (fun _ _ _ _ _ _ j _ _ _ occ => by
      obtain ⟨a,z⟩ := seen i pc j _ occ
      exact ⟨a,Prog.ev_own v.index.atName z occ⟩)
  obtain ⟨cs,step⟩ := took site on real.fault real
  obtain ⟨len,values⟩ := slotAt.load field h.admits Iterations.unique ok site addr step
  have lt' : j < cs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hd).1
  have val := values j _ (List.getElem?_eq_getElem lt')
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,state⟩ := step
  rw [← state]
  have fold := fold_set once hd (List.getElem?_eq_getElem lt') ((v.run t).st i)
  refine ⟨?_,?_⟩
  · refine fold.trans (congrArg some (val.trans ?_))
    rw [show (262144+off)/262144-1 = 0 by omega,show (262144+off)%262144 = off by omega,word,bits,
      show 2^(8*(off+j*k)) = 256^(off+j*k) by rw [Nat.pow_mul],show 2^(8*k) = 256^k by rw [Nat.pow_mul]]
  have keep : ∀ (l : List (Nat × Val × Nat)) (s : State),
      (l.foldl (fun t (p : Nat × Val × Nat) => t.set p.1 p.2.2) s).pc = s.pc := by
    intro l; induction l with
    | nil => intro s; rfl
    | cons a l ih => intro s; exact ih _
  exact congrArg (·+1) ((keep _ _).trans pc)

end Lachesis.Gemm
