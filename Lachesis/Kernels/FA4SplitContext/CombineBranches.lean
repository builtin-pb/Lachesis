import Kernels.FA4SplitContext.Text
import Kernels.FA4SplitContext.CombineGather
import Proofs.Exist.Launches

/-! # The branch directions, at the decoded combine PCs

These are continuation rules. Starting with the known live row, count,
and loop counters, ask for the path through the copy only for an index
strictly below d. The bypass path skips the copy but keeps its commit.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow

theorem text {S : Launches} {p f a : Launched} {t : S.Thread}
    (stream : S.launches = [p,f,a]) (shape : a.d = combine.program) (deps : a.prereqs = [0,1])
    (ht : t.1.val = 2) :
    OfText (S.prog.env t) combine.line 567 (S.prog.env t).window := by
  have third : S.launches[t.1] = a :=
    Option.some.inj (calc
      some S.launches[t.1] = S.launches[t.1.val]? := (List.getElem?_eq_getElem t.1.isLt).symm
      _ = some a := by rw [ht,stream]; rfl)
  have code : (S.prog.env t).code =
      combine.program.body ++ [(none,.asyncWait .start),(none,.bra 0)] := by
    have h : (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = false := by
      rw [third,deps]; rfl
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split
    · rename_i he; exact absurd he (by rw [h]; decide)
    · change S.launches[κ].d.body ++ [(none,.asyncWait .start),(none,.bra 0)] = _
      rw [third,shape]
  refine ⟨fun {pc} hp => ?_,rfl⟩
  have h : pc < 567 := Nat.blt_eq.mp hp
  rw [code,combine.body,List.getElem?_append_left (by simpa)]
  simp [h]

variable {L Q T : Type} {e : Env Nat L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m W d : Nat} {b : Regs} {q : Q}
  (code : OfText e combine.line 567 W)
include code

/-- C216–217. The two continuations start with the address calculation
for the asynchronous copy and the immediate store, respectively. -/
theorem log_choice {s : Nat} (hs : s < 32) (hd : d ≤ 9)
    (split : b.lookup 156 = some s) (count : b.lookup 146 = some d)
    (copy : s < d → Go e Ok P K n 171 m ((164,0)::b) q)
    (pad : d ≤ s → Go e Ok P K n 184 m ((164,1)::b) q) :
    Go e Ok P K (n+2) 169 m b q := by
  refine Go.alu (ns := [s,d]) code rfl rfl ?_ rfl rfl (a_geu s d) ?_
  · simp [vals,opd,split,count]
  by_cases h : d ≤ s
  · rw [ind_one (by omega : d%2^32 ≤ s%2^32)]
    exact Go.taken code rfl rfl rfl (by decide : 1 ≠ 0) (pad h)
  · rw [ind_zero (by omega : ¬d%2^32 ≤ s%2^32)]
    exact Go.past code rfl rfl rfl rfl (copy (by omega))

/-- C275–277 and C284–286. The row is valid, so p36 is zero. -/
theorem initial_choice {s : Nat} (hs : s = 1 ∨ s = 2) (hd : d ≤ 9)
    (count : b.lookup 146 = some d) (row : b.lookup 208 = some 0)
    (copy : s < d → Go e Ok P K n (if s = 1 then 228 else 236) m
      (((if s = 1 then 213 else 218),0)::((if s = 1 then 212 else 217),0)::b) q)
    (skip : d ≤ s → Go e Ok P K n (if s = 1 then 232 else 241) m
      (((if s = 1 then 213 else 218),1)::((if s = 1 then 212 else 217),1)::b) q) :
    Go e Ok P K (n+3) (if s = 1 then 225 else 233) m b q := by
  have cmp : (AluOp.setp .lt 32 false).apply [d,s+1] = ind (d ≤ s) := by
    rw [a_ltu]
    unfold ind
    split <;> split <;> omega
  by_cases h : d ≤ s
  · rw [ind_one h] at cmp
    rcases hs with rfl | rfl
    all_goals
      refine Go.alu code rfl rfl ?_ rfl rfl cmp ?_
      · simp [vals,opd,count]
      refine Go.alu (ns := [1,0]) (w := 1) code rfl rfl ?_ rfl rfl rfl ?_
      · simp [vals,opd,List.lookup_cons,row]
      exact Go.taken code rfl rfl rfl (by decide : 1 ≠ 0) (skip h)
  · rw [ind_zero h] at cmp
    rcases hs with rfl | rfl
    all_goals
      refine Go.alu code rfl rfl ?_ rfl rfl cmp ?_
      · simp [vals,opd,count]
      refine Go.alu (ns := [0,0]) (w := 0) code rfl rfl ?_ rfl rfl rfl ?_
      · simp [vals,opd,List.lookup_cons,row]
      exact Go.past code rfl rfl rfl rfl (copy (lt_of_not_ge h))

/-- Starting PC, candidate register, row predicate for each copy in the
four-way unroll. The first copy uses p58 and the other three share p64. -/
def unrolled (j : Fin 4) : Nat × Nat × Nat :=
  if j.val = 0 then (356,337,326) else if j.val = 1 then (393,368,352)
  else if j.val = 2 then (428,397,352) else (463,426,352)

/-- C412–415, C451–454, C488–491, C525–528. Each test reads the last
index from r25. The source split is the visit number plus three. -/
theorem ahead_choice {k visits : Nat} (j : Fin 4) (count : visits ≤ d) (hd : d ≤ 9)
    (live : k+j.val < visits)
    (index : b.lookup 325 = some k) (last : b.lookup 311 = some (visits-1))
    (row : b.lookup (unrolled j).2.2 = some 0)
    (copy : k+j.val+3 < visits → k+j.val+3 < d →
      Go e Ok P K n ((unrolled j).1+4) m
        (((unrolled j).2.1+2,0)::((unrolled j).2.1+1,0)::((unrolled j).2.1,k+j.val+3)::b) q)
    (skip : visits ≤ k+j.val+3 →
      Go e Ok P K n ((unrolled j).1+9) m
        (((unrolled j).2.1+2,1)::((unrolled j).2.1+1,1)::((unrolled j).2.1,k+j.val+3)::b) q) :
    Go e Ok P K (n+4) (unrolled j).1 m b q := by
  have plus : (AluOp.add 32).apply [k,j.val+3] = k+j.val+3 := by rw [a_add]; omega
  have cmp : (AluOp.setp .gt 32 true).apply [k+j.val+3, visits-1] = ind (visits ≤ k+j.val+3) := by
    rw [a_gts, toInt_small (by omega), toInt_small (by omega)]
    unfold ind
    split <;> split <;> omega
  by_cases h : visits ≤ k+j.val+3
  · rw [ind_one h] at cmp
    fin_cases j
    all_goals
      refine Go.alu code rfl rfl ?_ rfl rfl plus ?_
      · simp [vals,opd,index]
      refine Go.alu code rfl rfl ?_ rfl rfl cmp ?_
      · simp [vals,opd,List.lookup_cons,last]
      refine Go.alu (ns := [1,0]) (w := 1) code rfl rfl ?_ rfl rfl rfl ?_
      · simp [unrolled] at row
        simp [vals,opd,List.lookup_cons,row]
      exact Go.taken code rfl rfl rfl (by decide : 1 ≠ 0) (skip h)
  · rw [ind_zero h] at cmp
    have hlt := lt_of_not_ge h
    have next := copy hlt (hlt.trans_le count)
    fin_cases j
    all_goals
      refine Go.alu code rfl rfl ?_ rfl rfl plus ?_
      · simp [vals,opd,index]
      refine Go.alu code rfl rfl ?_ rfl rfl cmp ?_
      · simp [vals,opd,List.lookup_cons,last]
      refine Go.alu (ns := [0,0]) (w := 0) code rfl rfl ?_ rfl rfl rfl ?_
      · simp [unrolled] at row
        simp [vals,opd,List.lookup_cons,row]
      exact Go.past code rfl rfl rfl rfl next

/-- C576–578. The remainder has length at most three. Thus the comparison
alone takes this branch, and the second test at C579 is never needed. -/
theorem tail_choice {k visits : Nat} (hd : visits ≤ 9)
    (lo : 4*(visits/4) ≤ k) (hi : k < visits)
    (index : b.lookup 322 = some k) (last : b.lookup 311 = some (visits-1))
    (skip : Go e Ok P K n 520 m ((462,1)::(461,k+3)::b) q) :
    Go e Ok P K (n+3) 509 m b q := by
  refine Go.alu (ns := [k,3]) (w := k+3) code rfl rfl ?_ rfl rfl ?_ ?_
  · simp [vals,opd,index]
  · rw [a_add]; omega
  refine Go.alu (ns := [k+3,visits-1]) (w := 1) code rfl rfl ?_ rfl rfl ?_ ?_
  · simp [vals,opd,List.lookup_cons,last]
  · rw [a_gts, toInt_small (by omega), toInt_small (by omega), ind_one (by omega)]
  exact Go.taken code rfl rfl rfl (by decide : 1 ≠ 0) skip

end Lachesis.FA4SplitContext.Combine
