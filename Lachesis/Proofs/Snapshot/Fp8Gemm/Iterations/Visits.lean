import Proofs.Snapshot.Fp8Gemm.Reader.Coordinates
import Proofs.Snapshot.Shared.Project.Series
import Proofs.Snapshot.Shared.Project.Preserve

/-! # Carry a projection around an arbitrarily interrupted response loop -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {i j k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t

variable {d : Client} {p : Nat} {vs : Nat → Values}

theorem cyclic (role : View.assigned t d)
    (entry : (A 0 ≤ L → (X).reach (A 0) (Reader.sites d).header (vs 0)))
    (body : ∀ m ≤ (v.book t).last, (X).reach (A m) (Reader.sites d).header (vs m) →
      ∃ j, (X).Passage (A m) j (Reader.sites d).header p ∧ (X).reach j p (vs (m+1)))
    (gap : ∀ m, intact p (Reader.sites d).branch ((vs (m+1)).map Prod.fst) program.body)
    (hi : i ≤ (v.book t).last) :
    (X).reach (A i) (Reader.sites d).header (vs i) := by
  induction i with
  | zero => exact fun le => entry le le
  | succ i ih =>
    intro live
    have earlier := Nat.le_of_succ_le hi
    obtain ⟨j,path,post⟩ := body i earlier (ih earlier)
    have le := (v.lower t (i+1)).trans live
    obtain ⟨q,eq,atQ,_,before⟩ := v.boundary t role earlier le
    have lt : q < L := by omega
    have past : j ≤ q := by
      by_contra! bad
      have endLt := (path.inside (by have := v.grows t (Nat.lt_succ_self i); omega) bad lt.le).2
      have := of_decide_eq_true (Bool.and_eq_true_iff.mp (gap i)).1
      have := atQ lt.le
      omega
    obtain ⟨pc,hj⟩ := post (past.trans lt.le)
    have keep := (intact.carry (x := X) (gap i) (i := j) (j := q)
      (fun _ => pc.ge) (fun k lo l ok => before k (path.le.trans lo) l ok) past lt.le).2
    obtain ⟨g,o,site,_,frame⟩ := ((X).step (List.getElem?_eq_getElem lt)).frame
    change program.body[_]? = _ at site
    rw [atQ lt.le] at site
    cases site.symm.trans (backedge d)
    refine ⟨(v.header t role hi live).1,hj.transport ?_⟩
    intro reg mem
    rw [eq,frame reg (by simp [Instr.dsts]),keep reg mem]

theorem prepare (role : View.assigned t d)
    {init : Values}
    (setup : (X).reach (v.entry t) (Reader.sites d).first init →
      ∃ j, (X).Passage (v.entry t) j (Reader.sites d).first (Reader.sites d).header ∧
        (X).reach j (Reader.sites d).header (vs 0))
    (initial : ∀ k, k = v.entry t → k ≤ L → ((X).st k).pc = (Reader.sites d).first →
      Has ((X).st k) init)
    (live : A 0 ≤ L) : (X).reach (A 0) (Reader.sites d).header (vs 0) := by
  obtain ⟨_,s,_⟩ := v.turns t role ((v.lower t 0).trans live)
  obtain ⟨j,path,out⟩ := setup (fun le => ⟨s.entry,initial _ rfl le s.entry⟩)
  obtain rfl : j = A 0 := path.first s.setup live
  exact out

end Lachesis.Gemm.Iterations
