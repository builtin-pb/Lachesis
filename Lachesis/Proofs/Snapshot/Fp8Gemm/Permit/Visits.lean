import Proofs.Snapshot.Fp8Gemm.Permit.Route

/-! # One offer from each rank-zero loader per visit -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {x : Actor} {i j k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable (zero : ℓ.clusters.rank t.1 = 0) (role : View.assigned t .loader)

include role

theorem room (hi : i ≤ (v.book t).last) (le : v.entry t ≤ L) :
    A i + 23 < A (i+1) := by
  obtain ⟨_,s,_⟩ := v.turns t role le
  obtain ⟨a,b⟩ := s.span hi
  omega

theorem init (le : A 0 ≤ L) : Entry 410 (fields 0) ((X).st (A 0)) := by
  obtain ⟨_,s,_⟩ := v.turns t role ((v.lower t 0).trans le)
  obtain ⟨j,trace,ok⟩ := Relay.valuesAt (X) (v.start t) setup plain (vs := fields 0)
    (ρ := fun _ => 0) rfl (i := v.entry t) (fun live =>
      ⟨s.entry,(X).clear (v.start t) s.entry live (by change unmasked program.body 373; by_reduction),trivial⟩)
  have eq : j = A 0 := trace.first s.setup le
  subst j
  exact ok le

include zero

theorem current (hi : i ≤ (v.book t).last) (live : A i ≤ L) :
    Entry 410 (fields i) ((X).st (A i)) := by
  induction i with
  | zero => exact init v role live
  | succ i ih =>
    have le := (v.lower t (i+1)).trans live
    have prev := Nat.le_of_succ_le hi
    have prior := room v role prev le
    obtain ⟨q,eq,atQ,_,before⟩ := v.boundary t role prev le
    have limit : q < L := by omega
    have past : A i + 15 ≤ q := by omega
    have z := (step v zero (i := i) (j := A i) (ih prev)).2 (past.trans limit.le)
    have keep := (intact.carry (x := X) untouched (i := A i+15) (j := q)
      (fun _ => z.1.ge) (fun k lo lt ok => before k ((Nat.le_add_right _ _).trans lo) lt ok)
      past limit.le).2
    obtain ⟨g,o,site,_,frame⟩ := ((X).step (List.getElem?_eq_getElem limit)).frame
    change program.body[_]? = _ at site
    rw [atQ limit.le] at site
    cases site.symm.trans (backedge .loader)
    obtain ⟨pc,good,_⟩ := v.header t role hi live
    refine ⟨pc,good,?_⟩
    rw [eq]
    have same (d) (mem : d ∈ [345,346]) : ((X).st (q+1)).regs d = ((X).st (A i+15)).regs d :=
      (frame d (by simp [Instr.dsts])).trans (keep _ mem)
    simp only [fields,Has,same _ List.mem_cons_self,same _ (by simp : 346 ∈ [345,346])]
    exact z.2.2

theorem offers (hi : i ≤ (v.book t).last) :
    (X).Replay (A i) (laws Eₜ (requests i)) ∧
    (A i+15 ≤ L → ((X).st (A i+15)).pc = 425) := by
  obtain ⟨r,e⟩ := step v zero (current v zero role hi)
  exact ⟨r,fun le => (e le).1⟩

end Lachesis.Gemm.Permit
