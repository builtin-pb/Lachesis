import Proofs.Snapshot.Fp8Gemm.Traffic.Writer
import Proofs.Snapshot.Fp8Gemm.Traffic.Placement
import Proofs.Snapshot.Shared.Project.Allocate

/-! # Spatial inversion for stores, allocations, requests and tensor transfers -/

namespace Lachesis.Gemm.Traffic

open Front Project Flow Warp

variable {ℓ : KLaunch} {a b c u k home j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
  {out : StepOut Loc} {z : State} (hit : Touch out (octet home j) true)
include h start le hit
local notation "E" => ℓ.env program u t
local notation "S" => x.st k
local notation "R" => ℓ.clusters.rank u

theorem put {g q w size dst xs}
    (site : program.body[(S).pc]? = some (g,.st q w size dst xs))
    (run : Took E S (.st q w size dst xs) out z) : Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨rfl,rfl,off,ha,shape⟩ := store h x start le site
  obtain ⟨lo,hi⟩ := shape.bounds
  obtain ⟨i,hi',l,hl,loc⟩ := hit.store run ha
  rw [base_add,base_add,h.located layout .here (by omega) (by decide) (Nat.mod_one _)] at loc
  cases loc
  exact .store shape rfl (by omega) (by omega)

omit hit in
theorem pointer_bounds {g dst n} {w : Bool} (access : Touch out (octet home j) w)
    (site : program.body[(S).pc]? = some (g,.alloc dst n))
    (run : Took E S (.alloc dst n) out z) :
    (S).pc = 813 ∧ home = u ∧ 384 ≤ j ∧ j < 388 := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,m,ha,_,rfl⟩ := mapM_two vals
  change ((S).pc == 813 && v == base R 384 && m == 512) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨hp,rfl⟩,rfl⟩ := ok
  rcases access.alloc run ha with loc | ⟨i,hi,loc⟩
  · rw [h.located layout .here (by decide) (by decide) (by decide)] at loc
    cases loc
    exact ⟨hp,rfl,le_rfl,by decide⟩
  · rw [base_add,h.located layout .here (by omega) (by decide) (Nat.mod_one _)] at loc
    cases loc
    exact ⟨hp,rfl,by omega,by omega⟩

theorem allocation {g dst n}
    (site : program.body[(S).pc]? = some (g,.alloc dst n))
    (run : Took E S (.alloc dst n) out z) : Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨pc,cta,lo,hi⟩ := pointer_bounds h x start le hit site run
  exact .alloc pc cta lo hi

omit hit in
theorem cancel {g dst m}
    (site : program.body[(S).pc]? = some (g,.tryCancel dst m true))
    (run : Took E S (.tryCancel dst m true) out z) : Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,n,ha,hb,rfl⟩ := mapM_two vals
  simp only [profile,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at ok
  obtain ⟨hp,i,hi,rfl,rfl⟩ := ok
  obtain ⟨raw,w,f,y,l,eq⟩ := (h.cancel (u := u) (t := t.val) (off := 352+16*i)
    (mb := 208+8*i) layout rfl (by omega) (by omega) (by omega) (by omega)).2 _ _
    (asCancel run ha hb)
  exact .reply hp hi eq

theorem commit {g addr cm}
    (site : program.body[(S).pc]? = some (g,.commit addr cm))
    (run : Took E S (.commit addr cm) out z) : Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,ha,rfl⟩ := mapM_one vals
  simp only [profile,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,in_slots] at ok
  obtain ⟨_,_,_,_,_,_,dest,send,mb,mem⟩ := hit.commit run ha
  rcases ok with ⟨hp,i,hi,rfl⟩ | ⟨hp,i,hi,rfl⟩
  all_goals
    obtain ⟨rfl,q,hq,rfl⟩ := delivered h dest (h.rank_lt u) (by omega) send
    rw [h.barrier layout (.there q hq) (by omega) (by omega)] at mb
    cases mb
    exact .commit (by omega) hq (by omega) mem

end Lachesis.Gemm.Traffic
