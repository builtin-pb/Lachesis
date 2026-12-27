import Kernels.GatedDelta.OutputFetch

/-! # The output's chunks of one task

Each round prepares the chunk four ahead, if the task has it, and sends
one chunk of the output. -/

namespace Lachesis.GatedDelta.Output
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {q : Tree}

/-- The output's stage and turn after one more chunk. -/
theorem turned (y : Nat) :
    let a := AluOp.apply (.add 32) [y%2,1]
    let p := AluOp.apply (.setp .eq 32 false) [a,2]
    AluOp.apply .selp [0,a,p] = (y+1)%2 ∧ AluOp.apply (.xor 32) [y/2%2,AluOp.apply .selp [1,0,p]] = (y+1)/2%2 := by
  have all : ∀ r < 4, let a := AluOp.apply (.add 32) [r%2,1]
      let p := AluOp.apply (.setp .eq 32 false) [a,2]
      AluOp.apply .selp [0,a,p] = (r+1)%2 ∧ AluOp.apply (.xor 32) [r/2%2,AluOp.apply .selp [1,0,p]] = (r+1)/2%2 := by decide +kernel
  have := all (y%4) (by omega)
  rwa [show y%4%2 = y%2 by omega,show y%4/2%2 = y/2%2 by omega,show (y%4+1)%2 = (y+1)%2 by omega,show (y%4+1)/2%2 = (y+1)/2%2 by omega] at this

theorem sent (h : Setup k d) {i j w y : Nat} (hi : i < tasks k t.1) (hj : j < chunks k t.1 i)
    (cont : ∀ m, Walk (env k d t) n (if j+1 < chunks k t.1 i then 7280 else 7495) m
      (rings 4 w ++ counts t (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) (j+1) (y+1) ++ during t i (y+1)) q) (m : Nat) :
    Walk (env k d t) (n+40) 7464 m
      (rings 4 w ++ counts t (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) j y ++ during t i y)
      (send t i y (start k (seqNo k t.1 i)+64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) := by
  have ht := h.ofText t
  have hs := h.seq_lt t.1.isLt hi
  have hh := head_lt k t.1 i
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have small : start k (seqNo k t.1 i) + rows k (seqNo k t.1 i) + 128 < 2^26 := by
    have : start k (seqNo k t.1 i+1) ≤ T k := h.start_le hs
    have := h.rows_end hs; have := h.total_le; omega
  have hN : chunks k t.1 i = 2*((rows k (seqNo k t.1 i)+127)/128) := by unfold chunks; omega
  have far : 128*((rows k (seqNo k t.1 i)+127)/128) ≤ rows k (seqNo k t.1 i)+127 := Nat.mul_div_le _ _
  generalize start k (seqNo k t.1 i) = a at *
  generalize (rows k (seqNo k t.1 i)+127)/128 = N at *
  have row : AluOp.apply (.add 32) [a+64*j+256,4294967040] = a+64*j := by rw [a_add]; omega
  have at_ (o : Nat) (ho : o < 2^20) : ofInt 32 ((AluOp.apply (.add 32) [1024,AluOp.apply (.shl 32) [y%2,14]] : Int)+(o : Nat)) = adr (o+16384*(y%2)) := by
    rw [a_shl (P := 16384) rfl,a_add,← Nat.cast_add,ofInt_nat (by omega)]; unfold adr; omega
  have co (u : Nat) (hu : u < 2) : [64*u,a+64*j,headNo k t.1 i%2,headNo k t.1 i/2].map (toInt 32) = coords 3 (headNo k t.1 i) (a+64*j) u := by
    simp only [List.map_cons,List.map_nil,signed_nat (n := 64*u) (by omega),signed_nat (n := a+64*j) (by omega),
      signed_nat (n := headNo k t.1 i%2) (by omega),signed_nat (n := headNo k t.1 i/2) (by omega)]; rfl
  refine Go.mono (n := n+1+30) ?_ (by omega)
  refine Go.alu ht rfl rfl rfl rfl rfl row ?_
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.wait h (w := Channel.output.word false y) (v := y/2%2) rfl rfl ?_ rfl rfl (Nat.mod_lt _ (by decide)) ?_ ?_
  · exact congrArg some ((congrArg (fun x => ofInt 32 ((AluOp.apply (.add 32) [x,528] : Nat)+0)) (Loader.slot (x := .output) y)).trans
      ((congrArg (fun x : Nat => ofInt 32 ((x : Int)+0)) (Loader.signal .output y)).trans (Loader.zeroDisp .output y)))
  · change _ = ((y/2+1)%2 == 0)
    rcases Nat.mod_two_eq_zero_or_one (y/2) with e | e <;> rw [e] <;> [rw [show (y/2+1)%2 = 1 by omega]; rw [show (y/2+1)%2 = 0 by omega]] <;> rfl
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (turned y).1 (Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (turned y).2 ?_))
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.policy h rfl rfl rfl ?_
  refine Walk.storeTile h rfl rfl rfl (congrArg some (at_ 189440 (by decide))) rfl (co 0 (by decide)) hh (by decide) (by unfold smBytes; omega) (by omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Walk.policy h rfl rfl rfl ?_)
  refine Walk.storeTile h rfl rfl rfl (congrArg some ((at_ 197632 (by decide)).trans (congrArg adr (by omega : _ = 189440+16384*(y%2)+8192)))) rfl
    (co 1 (by decide)) hh (by decide) (by unfold smBytes; omega) (by omega) ?_
  refine Walk.groupCommit h rfl rfl (waited h rfl rfl (Go.alu ht rfl rfl rfl rfl rfl rfl ?_))
  refine Walk.arrive h (w := Channel.output.word true y) (tx := 0) rfl rfl (.inl rfl) ?_ rfl rfl (Nat.mod_lt _ (by decide)) (plain (by decide) _ hl) fun _ => ?_
  · refine congrArg some ((congrArg (fun x : Nat => ofInt 32 ((x : Int)+(544 : Nat))) (Loader.slot (x := .output) y)).trans ?_)
    have := Loader.depth .output
    have := Nat.mod_lt y Channel.output.depth_pos
    rw [← Nat.cast_add,ofInt_nat (by unfold adr; omega)]
    simp only [Channel.word,MbWord.off,adr,Channel.base,Channel.depth,↓reduceIte]; omega
  have count : AluOp.apply (.add 32) [(2^32-2*N+j)%2^32,1] = (2^32-2*N+(j+1))%2^32 := by rw [a_add]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl (w := j+1) (by rw [a_add]; omega) (Go.alu ht rfl rfl rfl rfl rfl count ?_)
  refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j+1 < chunks k t.1 i)) ?_ ?_
  · rw [a_ne]; unfold ind; split <;> split <;> omega
  refine Go.alu ht rfl rfl rfl rfl rfl (w := a+64*(j+1)+256) (by rw [a_add]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := 32*(a+64*(j+1))) (by rw [a_add]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := a+64*(j+1)+ln t) (by rw [a_add]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  have cont := cont m
  split at cont
  · exact Go.taken ht rfl rfl rfl (by rw [ind_one ‹_›]; decide) (Go.mono (n := n) (Go.sel (by keep) cont) (by omega))
  · exact Go.past ht rfl rfl rfl (ind_zero ‹_›) (Go.mono (n := n) (Go.sel (by keep) cont) (by omega))

/-- The loop over a task's chunks, four of them prepared before it. -/
theorem looped (h : Setup k d) {i m : Nat} (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n 7495 m (rings 4 (prior k t.1 (i+1)) ++ during t i (prior k t.1 (i+1))) q) :
    Walk (env k d t) (n+chunks k t.1 i*310) 7280 m
      (rings 4 (prior k t.1 i + min (chunks k t.1 i) 4) ++
        counts t (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) 0 (prior k t.1 i) ++ during t i (prior k t.1 i))
      ((List.range (chunks k t.1 i)).foldr (fun j q =>
        (if j+4 < chunks k t.1 i then fetches t i (j+4) else id) <|
          send t i (prior k t.1 i+j) (start k (seqNo k t.1 i)+64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) q) := by
  have ht := h.ofText t
  have hs := h.seq_lt t.1.isLt hi
  have pos := h.rows_pos hs
  have := h.rows_le hs
  have := h.total_le
  have hN : chunks k t.1 i = 2*((rows k (seqNo k t.1 i)+127)/128) := by unfold chunks; omega
  have go := Walk.loop (e := env k d t) (N := chunks k t.1 i) (F := fun j => n+(chunks k t.1 i-j)*310) (head := 7280) (stop := 7495)
    (R := fun j => rings 4 (prior k t.1 i + min (chunks k t.1 i) (j+4)) ++
      counts t (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) j (prior k t.1 i+j) ++ during t i (prior k t.1 i+j))
    (body := fun j q => (if j+4 < chunks k t.1 i then fetches t i (j+4) else id) <|
          send t i (prior k t.1 i+j) (start k (seqNo k t.1 i)+64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) (q := q)
    (fun j hj q cont m => ?_) (by omega) (fun m => ?_) m
  · rwa [Nat.sub_zero,Nat.zero_add] at go
  · refine Go.mono (n := n+(chunks k t.1 i-(j+1))*310+40+260+2+1) ?_ (by rw [show chunks k t.1 i - j = chunks k t.1 i - (j+1) + 1 by omega]; omega)
    generalize n+(chunks k t.1 i-(j+1))*310 = n at *
    refine Go.alu ht rfl rfl rfl rfl rfl (w := j+4) (by rw [a_add]; omega) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (¬ (j+4 < chunks k t.1 i))) ?_ ?_
    · rw [show ∀ x y, AluOp.apply (.setp .le 32 true) [x,y] = ind (toInt 32 x ≤ toInt 32 y) by intro x y; simp [AluOp.apply,Cmp.on,Cmp.test,ind],signed_nat (by omega),signed_nat (by omega)]; unfold ind; split <;> split <;> omega
    by_cases more : j+4 < chunks k t.1 i
    · rw [ite_eq_left more]
      rw [show min (chunks k t.1 i) (j+4) = j+4 by omega]
      rw [show min (chunks k t.1 i) (j+1+4) = j+4+1 by omega] at cont
      refine Go.past ht rfl rfl rfl (ind_zero (not_not.mpr more)) (Go.sel ?_ (fetched h 4 (n := n+40) (j := j+4) (z := prior k t.1 i+(j+4)) (y := prior k t.1 i+j) hi (by simp) (by simp) (by omega) (fun m => ?_) _))
      · keep
      · exact sent h hi hj cont m
    · rw [ite_eq_right more]
      rw [show min (chunks k t.1 i) (j+1+4) = min (chunks k t.1 i) (j+4) by omega] at cont
      exact Go.taken ht rfl rfl rfl (by rw [ind_one more]; decide) (Go.sel (by keep) (Go.mono (sent h hi hj cont _) (by omega)))
  · rw [Nat.sub_self,Nat.zero_mul,show min (chunks k t.1 i) (chunks k t.1 i+4) = chunks k t.1 i by omega]
    exact Go.sel (by keep) (cont m)

end Lachesis.GatedDelta.Output
