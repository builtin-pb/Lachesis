import Kernels.GatedDelta.LoaderChunk
import Kernels.GatedDelta.HostLoader
import Kernels.GatedDelta.ProductLoop

/-! # The loader's chunks of one task

Pairs, then a single chunk when the count of chunks with real rows is
even, then the last of them, then a padded one when that count is odd. -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m i : Nat} {q : Tree}

/-- The copy of the loop that issues chunk `j`, `v` chunks having real rows. -/
def pieceOf (v j : Nat) : Piece :=
  if v ≤ j then .pad else if j+1 = v then .last else if j+2 = v ∧ v%2 = 0 then .single
  else if j%2 = 0 then .first else .second

/-- The registers where the copy for chunk `j` begins, or at the task's end. -/
def state (t : Thread k) (i j : Nat) : Regs :=
  let v := (rows k (seqNo k t.1 i) + 63)/64
  if j < chunks k t.1 i then
    (if v ≤ j then [(6949,AluOp.apply (.not 32) [rows k (seqNo k t.1 i)/64])] else []) ++ entry t i (pieceOf v j) j (prior k t.1 i + j)
  else rings (prior k t.1 i + j) ++ within t i

def site (k : KLaunch) (c i j : Nat) : Nat :=
  if j < chunks k c i then (lines (pieceOf ((rows k (seqNo k c i) + 63)/64) j)).1 else 6337

/-- The signed halves of a head's number. -/
theorem halves : ∀ h < 32,
    let s := AluOp.apply (.add 32) [h,AluOp.apply (.shr 32 false) [h,31]]
    AluOp.apply (.shr 32 true) [s,1] = h/2 ∧
      AluOp.apply (.sub 32) [h,AluOp.apply (.and 32) [s,4294967294]] = h%2 := by decide +kernel

theorem chunked (h : Setup k d) (hi : i < tasks k t.1) (f : Nat)
    (cont : ∀ m, Walk (env k d t) n 6337 m (rings (prior k t.1 (i+1)) ++ within t i) q) (m : Nat) :
    Walk (env k d t) (n + chunks k t.1 i * 200 + 40) 5478 m
      (rings (prior k t.1 i) ++ ((6481,headNo k t.1 i)::(6486,start k (seqNo k t.1 i))::(6488,rows k (seqNo k t.1 i))::(6495,1)::
        (6499,2*((rows k (seqNo k t.1 i)+127)/128))::(103,task k t.1 i)::kept t))
      ((List.range (chunks k t.1 i)).foldr (fun j =>
        chunk t (pieceOf ((rows k (seqNo k t.1 i) + 63)/64) j) (start k (seqNo k t.1 i)) f (headNo k t.1 i) j
          (prior k t.1 i + j)) q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have hs := h.seq_lt hc hi
  have hn := h.rows_pos hs
  have hN : chunks k t.1 i = 2*((rows k (seqNo k t.1 i)+127)/128) := by unfold chunks; omega
  have small : start k (seqNo k t.1 i) + rows k (seqNo k t.1 i) + 128 < 2^31 := by
    have : start k (seqNo k t.1 i+1) ≤ T k := h.start_le hs
    have := h.rows_end hs; have := h.total_le; omega
  have hh := head_lt k t.1 i
  refine Go.mono (n := n + (chunks k t.1 i - 0)*200 + 30) ?_ (by omega)
  have go := Walk.rounds (e := env k d t) (N := chunks k t.1 i) (F := fun j => n + (chunks k t.1 i - j)*200) (at_ := site k t.1 i) (R := state t i)
    (body := fun j => chunk t (pieceOf ((rows k (seqNo k t.1 i) + 63)/64) j) (start k (seqNo k t.1 i)) f (headNo k t.1 i) j
          (prior k t.1 i + j)) (q := q) (fun j hj q cont m => ?_) (fun m => ?_)
  · have pos : AluOp.apply (.setp .gt 32 true) [rows k (seqNo k t.1 i),4294967295] = 1 := by
      rw [a_gts,signed_nat (n := rows k _) (by omega),show toInt 32 4294967295 = -1 from rfl,ind_one (by omega)]
    obtain ⟨full,rest,_,count⟩ := ceil_count (n := rows k (seqNo k t.1 i)) (p := 6) (by omega) (.inl rfl) rfl rfl rfl rfl rfl rfl
      pos.symm rfl rfl rfl
    iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl full ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rest ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_sel_ind _ _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := (rows k (seqNo k t.1 i)+63)/64) ?_ ?_
    · rw [full,rest] at count; exact (congrArg (fun x => AluOp.apply (.add 32) [_,x]) (a_sel_ind _ _)).symm.trans count
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (halves _ hh).1 (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
    refine Go.alu ht rfl rfl rfl rfl rfl (halves _ hh).2 ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := ind ((rows k (seqNo k t.1 i)+63)/64 < 2)) ?_ ?_
    · rw [a_lts,signed_nat (by omega),signed_nat (by omega)]; unfold ind; split <;> split <;> omega
    have go := go m
    unfold site state at go
    simp only [show 0 < chunks k t.1 i by omega,↓reduceIte,Nat.add_zero,show ¬ (rows k (seqNo k t.1 i)+63)/64 ≤ 0 by omega] at go
    by_cases c1 : (rows k (seqNo k t.1 i)+63)/64 < 2
    · rw [show pieceOf ((rows k (seqNo k t.1 i)+63)/64) 0 = .last by
        rw [show (rows k (seqNo k t.1 i)+63)/64 = 1 by omega]; rfl] at go
      exact Go.taken ht rfl rfl rfl (by rw [ind_one c1]; decide) (Go.sel (by keep) (Go.mono go (by omega)))
    refine Go.past ht rfl rfl rfl (ind_zero c1) ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (loader_two (n := rows k (seqNo k t.1 i)) (by omega) rfl rfl rfl rfl rfl) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    by_cases c2 : (rows k (seqNo k t.1 i)+63)/64 = 2
    · rw [show pieceOf ((rows k (seqNo k t.1 i)+63)/64) 0 = .single by rw [c2]; rfl] at go
      exact Go.taken ht rfl rfl rfl (by rw [ind_one c2]; decide) (Go.sel (by keep) (Go.mono go (by omega)))
    · rw [show pieceOf ((rows k (seqNo k t.1 i)+63)/64) 0 = .first by
        unfold pieceOf; rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]; rfl] at go
      refine Go.past ht rfl rfl rfl (ind_zero c2) (Go.alu ht rfl rfl rfl rfl rfl (a_mov _) (Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_))
      exact Go.sel (by keep) (Go.mono go (by omega))
  · refine Go.mono (n := n+(chunks k t.1 i-(j+1))*200+150+20) ?_ (by rw [show chunks k t.1 i - j = chunks k t.1 i - (j+1) + 1 by omega]; omega)
    have hr : start k (seqNo k t.1 i) + 64*(j+1) < 2^31 := by omega
    generalize n+(chunks k t.1 i-(j+1))*200 = n at *
    unfold site state at *
    simp only [hj,↓reduceIte] at cont ⊢
    generalize hv : (rows k (seqNo k t.1 i)+63)/64 = v at *
    rw [show prior k t.1 i + (j+1) = prior k t.1 i + j + 1 from rfl] at cont
    generalize hz : prior k t.1 i + j = z at *
    by_cases c1 : v ≤ j
    · rw [show pieceOf v j = .pad from ite_eq_left c1,ite_eq_left c1]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)] at cont
      refine Go.mono (n := n+20+150) (pad h hr (fun m => ?_) m) (by omega)
      refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl
        (loader_exit (by omega) rfl rfl rfl rfl rfl rfl) ?_)
      exact Go.taken ht rfl rfl rfl (by decide) (Go.sel (by keep) (Go.mono (cont _) (by omega)))
    by_cases c2 : j+1 = v
    · rw [show pieceOf v j = .last by simp [pieceOf,c1,c2],ite_eq_right c1]
      refine Go.mono (n := n+20+150) (last h hr (by omega) (fun m => ?_) m) (by omega)
      have e : AluOp.apply (.setp .ge 32 true) [j+1,2*((rows k (seqNo k t.1 i)+127)/128)] = ind (¬ (j+1 < chunks k t.1 i)) := by
        rw [a_ges,signed_nat (by omega),signed_nat (by omega)]; unfold ind; split <;> split <;> omega
      rw [e]
      have cont := cont m
      split at cont
      · rename_i more
        rw [show pieceOf v (j+1) = .pad from ite_eq_left (by omega),ite_eq_left (by omega)] at cont
        refine Go.past ht rfl rfl rfl (ind_zero (not_not.mpr more)) ?_
        iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (loader_pad (n := rows k (seqNo k t.1 i)) (by omega) rfl rfl rfl rfl rfl rfl) ?_
        exact Go.past ht rfl rfl rfl rfl (Go.sel (by keep) (Go.mono cont (by omega)))
      · exact Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel (by keep) (Go.mono cont (by omega)))
    rw [ite_eq_left (by omega : j+1 < chunks k t.1 i),ite_eq_left (by omega : j+1 < chunks k t.1 i),
      ite_eq_right (by omega : ¬ v ≤ j+1)] at cont
    rw [ite_eq_right c1]
    by_cases c3 : j+2 = v ∧ v%2 = 0
    · rw [show pieceOf v j = .single by simp [pieceOf,c1,c2,c3]]
      rw [show pieceOf v (j+1) = .last by simp [pieceOf,show ¬ v ≤ j+1 by omega,show j+1+1 = v by omega]] at cont
      exact Go.mono (n := n+150) (single h hr cont m) (by omega)
    by_cases c4 : j%2 = 0
    · rw [show pieceOf v j = .first by simp [pieceOf,c1,c2,c3,c4]]
      rw [show pieceOf v (j+1) = .second by
        simp [pieceOf,show ¬ v ≤ j+1 by omega,show ¬ j+1+1 = v by omega,show ¬ (j+1+2 = v ∧ v%2 = 0) by omega,show (j+1)%2 = 1 by omega]] at cont
      exact Go.mono (n := n+150) (first h hr cont m) (by omega)
    · rw [show pieceOf v j = .second by simp [pieceOf,c1,c2,c3,c4]]
      refine Go.mono (n := n+20+150) (second h hr (by omega) (fun m => ?_) m) (by omega)
      have a2 : AluOp.apply (.add 32) [j-1,2] = j+1 := by rw [a_add]; omega
      refine Go.alu ht rfl rfl rfl rfl rfl a2 (Go.alu ht rfl rfl rfl rfl rfl a2 (Go.alu ht rfl rfl rfl rfl rfl rfl ?_))
      refine Go.alu ht rfl rfl rfl rfl rfl (loader_limit (v := (rows k (seqNo k t.1 i)+63)/64) (by omega) (by omega) rfl rfl) ?_
      refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j+2 < v ∧ ¬ (j+3 = v ∧ v%2 = 0))) ?_ ?_
      · rw [a_ne,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]; unfold ind; split <;> split <;> omega
      have cont := cont m
      by_cases c5 : j+2 = v
      · rw [show pieceOf v (j+1) = .last by simp [pieceOf,show ¬ v ≤ j+1 by omega,show j+1+1 = v by omega]] at cont
        refine Go.past ht rfl rfl rfl (ind_zero (by omega)) (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
        refine Go.alu ht rfl rfl rfl rfl rfl (w := 1) ?_ (Go.taken ht rfl rfl rfl (by decide) (Go.sel (by keep) (Go.mono cont (by omega))))
        change AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [(rows k (seqNo k t.1 i)+63)/64,1],0] = _
        rw [show AluOp.apply (.and 32) [(rows k (seqNo k t.1 i)+63)/64,1] = (rows k (seqNo k t.1 i)+63)/64%2 from a_low (k := 1) rfl (by decide),a_ne]
        exact ind_one (by omega)
      by_cases c6 : j+3 = v ∧ v%2 = 0
      · rw [show pieceOf v (j+1) = .single by
          simp [pieceOf,show ¬ v ≤ j+1 by omega,show ¬ j+1+1 = v by omega,show j+1+2 = v by omega,c6.2]] at cont
        refine Go.past ht rfl rfl rfl (ind_zero (by omega)) (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
        refine Go.alu ht rfl rfl rfl rfl rfl (w := 0) ?_ (Go.past ht rfl rfl rfl rfl (Go.sel (by keep) (Go.mono cont (by omega))))
        change AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [(rows k (seqNo k t.1 i)+63)/64,1],0] = _
        rw [show AluOp.apply (.and 32) [(rows k (seqNo k t.1 i)+63)/64,1] = (rows k (seqNo k t.1 i)+63)/64%2 from a_low (k := 1) rfl (by decide),a_ne]
        exact ind_zero (by omega)
      · rw [show pieceOf v (j+1) = .first by
          simp [pieceOf,show ¬ v ≤ j+1 by omega,show ¬ j+1+1 = v by omega,show ¬ (j+1+2 = v ∧ v%2 = 0) by omega,show (j+1)%2 = 0 by omega]] at cont
        exact Go.taken ht rfl rfl rfl (by rw [ind_one (by omega)]; decide) (Go.sel (by keep) (Go.mono cont (by omega)))
  · unfold site state
    simp only [lt_irrefl,↓reduceIte,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    exact cont m

end Lachesis.GatedDelta.Loader
