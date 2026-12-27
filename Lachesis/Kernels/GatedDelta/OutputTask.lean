import Kernels.GatedDelta.OutputLoop
import Kernels.GatedDelta.LoaderPublish
import Kernels.GatedDelta.LoaderLoop

/-! # One task of warp 11 -/

namespace Lachesis.GatedDelta.Output
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {q : Tree}

/-- The chunks of a task, up to four of them prepared first. -/
theorem chunked (h : Setup k d) {i : Nat} (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n 7495 m (rings 4 (prior k t.1 (i+1)) ++ during t i (prior k t.1 (i+1))) q) (m : Nat) :
    Walk (env k d t) (n+chunks k t.1 i*310+1100) 6551 m
      (rings 0 (prior k t.1 i) ++ finds t 0 (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) (headNo k t.1 i) 0 (prior k t.1 i) ++
        during t i (prior k t.1 i))
      ((List.range (min (chunks k t.1 i) 4)).foldr (fetches t i) <|
        (List.range (chunks k t.1 i)).foldr (fun j q => (if j+4 < chunks k t.1 i then fetches t i (j+4) else id) <|
          send t i (prior k t.1 i+j) (start k (seqNo k t.1 i)+64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) q) := by
  have ht := h.ofText t
  have hs := h.seq_lt t.1.isLt hi
  have pos := h.rows_pos hs
  have := h.rows_le hs
  have : start k (seqNo k t.1 i+1) ≤ T k := h.start_le hs
  have := h.rows_end hs
  have := h.total_le
  have hN : chunks k t.1 i = 2*((rows k (seqNo k t.1 i)+127)/128) := by unfold chunks; omega
  have go (m : Nat) := looped h (m := m) hi cont
  generalize (List.range (chunks k t.1 i)).foldr _ _ = q' at *
  have begin (m : Nat) : Walk (env k d t) (n+chunks k t.1 i*310+10) 7271 m (rings 4 (prior k t.1 i + min (chunks k t.1 i) 4) ++ during t i (prior k t.1 i)) q' := by
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := start k (seqNo k t.1 i)+64*0+ln t) (by simp only [lane,a_add]; have : ln t < 32 := Nat.mod_lt _ (by decide); omega) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := 32*(start k (seqNo k t.1 i)+64*0)) (by rw [a_shl (P := 32) rfl]; omega) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := 2*((rows k (seqNo k t.1 i)+127)/128)) (by rw [a_shl (P := 2) rfl]; omega) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := (2^32-2*((rows k (seqNo k t.1 i)+127)/128)+0)%2^32) (by simp only [AluOp.apply,ofInt]; omega) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := start k (seqNo k t.1 i)+64*0+256) (by rw [a_add]; omega) ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    exact Go.mono (n := n+chunks k t.1 i*310) (Go.sel (by keep) (go _)) (by omega)
  have fetch (c : Fin 5) (j : Nat) {q : Tree} {n : Nat} := fetched h (t := t) (n := n) (q := q) c (i := i) (j := j) (z := prior k t.1 i+j) (y := prior k t.1 i) hi
  refine Go.mono (n := n+chunks k t.1 i*310+10+260+260+2+260+260) ?_ (by omega)
  by_cases one : (rows k (seqNo k t.1 i)+127)/128 = 1
  · rw [show min (chunks k t.1 i) 4 = 2 by omega] at begin ⊢
    refine fetch 0 0 (by simp) (by simp) (by omega) (fun m => ?_) m
    refine fetch 1 1 (by simp) (by simp) (by omega) (fun m => ?_) m
    refine Go.alu ht rfl rfl rfl rfl rfl (w := 1) (by rw [one]; rfl) ?_
    exact Go.taken ht rfl rfl rfl (by decide) (Go.mono (n := n+chunks k t.1 i*310+10) (Go.sel (by keep) (begin _)) (by omega))
  · rw [show min (chunks k t.1 i) 4 = 4 by omega] at begin ⊢
    refine fetch 0 0 (by simp) (by simp) (by omega) (fun m => ?_) m
    refine fetch 1 1 (by simp) (by simp) (by omega) (fun m => ?_) m
    refine Go.alu ht rfl rfl rfl rfl rfl (w := 0) (by rw [a_eq]; exact ind_zero (by omega)) (Go.past ht rfl rfl rfl rfl ?_)
    refine Go.sel (by keep) (fetch 2 2 (by simp) (by simp) (by omega) (fun m => ?_) _)
    refine fetch 3 3 (by simp) (by simp) (by omega) (fun m => ?_) m
    exact Go.sel (by keep) (begin _)

/-- What the warp keeps between tasks, the output's ring at chunk `y`. -/
def between (t : Thread k) (y : Nat) : Regs :=
  [(7345,work k t.1 3),(7355,B k*32),(7354,y%2),(7356,y/2%2),
   (7310,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]),(7311,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (7312,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]),(7313,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1])] ++ held t

/-- The registers before task `i`. -/
def before (t : Thread k) (i : Nat) : Regs :=
  (7308,task k t.1 i) :: (if i < tasks k t.1 then [(7351,seqNo k t.1 i),(7353,headNo k t.1 i)] else []) ++
    rings 4 (prior k t.1 i) ++ between t (prior k t.1 i)

/-- One task, from its bounds to the test for another. -/
theorem rounded (h : Setup k d) {i m : Nat} (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 6480 else 7516) m (before t (i+1)) q) :
    Walk (env k d t) (n+(1+chunks k t.1 i)*Site.length) 6480 m (before t i) (round d t i q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have hs := h.seq_lt hc hi
  have pos := h.rows_pos hs
  have small : start k (seqNo k t.1 i) + rows k (seqNo k t.1 i) + 128 < 2^26 := by
    have : start k (seqNo k t.1 i+1) ≤ T k := h.start_le hs
    have := h.rows_end hs; have := h.total_le; omega
  have hh := head_lt k t.1 i
  rw [show before t i = (7308,task k t.1 i)::(7351,seqNo k t.1 i)::(7353,headNo k t.1 i)::(rings 4 (prior k t.1 i) ++ between t (prior k t.1 i)) by
    unfold before; rw [ite_eq_left hi]; rfl]
  refine Go.mono (n := n+30+chunks k t.1 i*310+1100+100) ?_ (by rw [show Site.length = 7598 from rfl]; omega)
  refine Go.mono (Walk.outBounds h (n := n+30+chunks k t.1 i*310+1100+80) hs rfl rfl rfl ?_) (by omega)
  unfold outBounds
  refine Go.alu ht rfl rfl rfl rfl rfl (w := 0)
    (by rw [a_lts,signed_nat (by omega),signed_nat (by decide),ind_eq]; omega) (Go.past ht rfl rfl rfl rfl ?_)
  refine Go.mono (Walk.renew h (n := n+30+chunks k t.1 i*310+1100+27+20+3) (r := 7377) (by decide +kernel) rfl rfl rfl rfl rfl fun m => ?_) (by omega)
  refine Walk.change h 3 rfl (by keep) (fun m => ?_) _
  obtain ⟨full,rest,_,count⟩ := ceil_count (n := rows k (seqNo k t.1 i)) (p := 6) (by omega) (.inl rfl) rfl rfl rfl rfl rfl rfl
    (b := 1) (by rw [a_gts,signed_nat (n := rows k _) (by omega),show toInt 32 4294967295 = -1 from rfl,ind_one (by omega)]) rfl rfl rfl
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl full (Walk.barWarp h rfl rfl (Walk.fence h rfl rfl (Walk.acquire h (j := 3) rfl rfl ?_ (by decide) ?_)))
  · have := (h.work_bounds hc (j := 3) (by decide)).2.1
    have := h.below .work
    exact congrArg some ((congrArg (ofInt 64) (Int.add_zero _)).trans (ofInt_nat (by omega)))
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rest (Go.alu ht rfl rfl rfl rfl rfl (a_sel_ind _ _) ?_)
  refine Go.alu ht rfl rfl rfl rfl rfl (w := (rows k (seqNo k t.1 i)+63)/64) ?_ ?_
  · rw [full,rest] at count; exact (congrArg (fun x => AluOp.apply (.add 32) [_,x]) (a_sel_ind _ _)).symm.trans count
  refine Go.alu ht rfl rfl rfl rfl rfl (w := (rows k (seqNo k t.1 i)+63)/64-1) (by rw [a_add]; omega) ?_
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (Loader.halves _ hh).1 (Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (Loader.halves _ hh).2 ?_))
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := start k (seqNo k t.1 i)+ln t) (by simp only [lane,a_add]; have : ln t < 32 := Nat.mod_lt _ (by decide); omega) ?_
  refine Go.mono (n := n+30+chunks k t.1 i*310+1100) (Go.sel ?_ (chunked h hi (fun m => ?_) _)) (by omega)
  · keep
  have cont := cont m
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_)
  refine Go.alu ht rfl rfl rfl rfl rfl (h.nextTask hc hi) (Go.alu ht rfl rfl rfl rfl rfl (h.hasNext hc hi) ?_)
  iterate 14 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  unfold before at cont
  split at cont
  · have hn := (h.task_iff hc).mpr ‹i+1 < _›
    refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ (Go.mono cont (by omega)))
    refine ⟨rfl,congrArg some (h.seqValue hc ‹_› (.inl rfl) (.inl rfl)),congrArg some ((congrArg (fun q => AluOp.apply (.sub 32)
      [task k t.1 (i+1),AluOp.apply (.mulLo 32) [q,(k.arg 25).field 0 4]]) (h.div32 hn (.inl rfl))).trans (h.mod32 hn)),?_⟩
    keep
  · exact Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel (by keep) (Go.mono cont (by omega)))

end Lachesis.GatedDelta.Output
