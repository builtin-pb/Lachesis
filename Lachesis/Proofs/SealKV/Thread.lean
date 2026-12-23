import Proofs.SealKV.Loops

/-! Each lane reaches an early exit or the bounded merge of its selected row. -/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}

private theorem exact_reg {ρ : Valuation} {s : State} {b : Bank} {id : Nat} {term : Term}
    (h : Holds ρ b s) (hr : b[id]? = some (some term)) : s.regs id = some (term.eval ρ) := by
  obtain ⟨n,hn,hv⟩ := h hr
  rwa [fits_term.mp hv]

private theorem divide_effect {t : Thread ℓ} {s : State} {dst a b x y : Nat}
    (hline : (env ℓ d t).code[s.pc]? = some (none,.alu (.div 32 true) dst [.reg a,.reg b]))
    (hf : s.fault = false)
    (ha : s.regs a = some x) (hy : s.regs b = some y)
    (hx : x < 2^31) (hy' : y < 2^31) (hyn : 0 < y) :
    (∃ r z, Valid (env ℓ d t) s r z) ∧
      ∀ r z, Valid (env ℓ d t) s r z → r = ⟨[],[]⟩ ∧ z = (s.set dst (x/y)).adv := by
  have hargs : ([Src.reg a,Src.reg b] : List (Src Nat)).mapM (s.val (env ℓ d t)) = some [x,y] := by
    simp [TState.val,ha,hy]
  have hgive (v : Nat) : (AluOp.div 32 true).gives [x,y] v = true ↔ v = x/y := by
    have hy'' : y % 4294967296 ≠ 0 := by omega
    simp [AluOp.gives,AluOp.unspec,hy'',sdiv32_eq hx hy']
  have hcan : Can (env ℓ d t) s (.alu (.div 32 true) dst [.reg a,.reg b]) := by
    refine ⟨x/y,⟨[],[]⟩,(s.set dst (x/y)).adv,?_⟩
    simp [Instr.step,AluOp.arity,hargs,guard,hgive]
  refine ⟨Can.valid hline rfl hf hcan,?_⟩
  intro r z hv
  obtain ⟨v,hstep⟩ := took hline rfl hf hv
  change Nat at v
  simp [Instr.step,AluOp.arity,hargs,guard,hgive,Option.bind_eq_bind,Option.bind_eq_some_iff] at hstep
  obtain ⟨rfl,rfl,rfl⟩ := hstep
  exact ⟨rfl,rfl⟩

private theorem divide {t : Thread ℓ} {s : State} {dst a b x y n : Nat}
    (hline : (env ℓ d t).code[s.pc]? = some (none,.alu (.div 32 true) dst [.reg a,.reg b]))
    (hf : s.fault = false)
    (ha : s.regs a = some x) (hy : s.regs b = some y)
    (hx : x < 2^31) (hy' : y < 2^31) (hyn : 0 < y)
    (post : Walk ℓ d t n (s.set dst (x/y)).adv) :
    Walk ℓ d t (1+n) s := by
  obtain ⟨hcan,hstep⟩ := divide_effect hline hf ha hy hx hy' hyn
  rw [Nat.add_comm 1 n]
  apply BoundedFrom.step hcan
  intro r z hv _
  obtain ⟨rfl,rfl⟩ := hstep r z hv
  exact ⟨footprint_empty,post⟩

private theorem param_accesses (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) :
    ∀ a ∈ params, a.Ok (env ℓ d t) (vals t) (Reads ℓ d) (Footprint ℓ d t) := by
  intro a hm
  simp only [params,List.mem_map] at hm
  obtain ⟨⟨⟨p,k,al⟩,i⟩,hi,rfl⟩ := hm
  have hd' := List.mem_zipIdx_iff_getElem?.mp hi
  have hi' : i < 10 := by simpa [layout] using (List.getElem?_eq_some_iff.mp hd').1
  have hpos : 0 < k := by
    interval_cases i <;> simp [layout] at hd' <;> omega
  have hal : al % k = 0 := by
    interval_cases i <;> simp [layout] at hd' <;> obtain ⟨rfl,rfl,rfl⟩ := hd' <;> decide
  exact param_ok hd hc hd' hpos hal (value_arg t 0 false 0 i hi')

private theorem slot_access (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ)
    (hs : seqLens ℓ ≠ 0) (hm : slotMap ℓ ≠ 0) :
    (Access.input slotLoad [some cacheT]).Ok (env ℓ d t) (vals t) (Reads ℓ d) (Footprint ℓ d t) := by
  have hb := batch_lt hc hr
  have he := slotLoad_eq hc t hr hs hm
  obtain ⟨hal,hwrite⟩ := (hc.lengths hs _ hb).1 hm
  have hap := (hc.outputApart.2.2.2 hs).2 hm
  refine input_ok hd hc (by decide) (by simpa only [he,List.length_cons,List.length_nil,Nat.mul_one] using (KLaunch.Written.buffer hwrite.written)) ?_ ?_
    (by rw [he]; exact subApart hap (by omega) (by change _ + 4 ≤ _; omega)) ?_
  · intro i hi
    have hz : i = 0 := by simpa using hi
    subst i
    simpa only [he,Nat.mul_zero,Nat.add_zero] using hwrite.written
  · rw [he]; change _ % 4 = 0; omega
  · intro i hi term hterm
    have hz : i = 0 := by simpa using hi
    subst i
    simp only [List.getElem_cons_zero,Option.some.injEq] at hterm
    subst term
    rw [he]
    simpa [cacheT,Term.eval,vals,cacheSlot,hm] using And.intro hwrite.holds hwrite.width

private theorem length_access (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ)
    (hs : seqLens ℓ ≠ 0) :
    (Access.input (lengthLoad (decide (slotMap ℓ ≠ 0))) [some lengthT]).Ok
      (env ℓ d t) (vals t) (Reads ℓ d) (Footprint ℓ d t) := by
  have hb := batch_lt hc hr
  have he : (lengthLoad (decide (slotMap ℓ ≠ 0))).eval (vals t) =
      seqLens ℓ + 4 * cacheSlot ℓ (batch ℓ (row t)) := lengthLoad_eq hc t hr hs
  obtain ⟨_,hslot,_,hal,hwrite⟩ := hc.lengths hs _ hb
  have hap := (hc.outputApart.2.2.2 hs).1
  refine input_ok hd hc (by decide) (by simpa only [he,List.length_cons,List.length_nil,Nat.mul_one] using (KLaunch.Written.buffer hwrite.written)) ?_ ?_
    (by rw [he]; exact subApart hap (by omega) (by change _ + 4 ≤ _; omega)) ?_
  · intro i hi
    have hz : i = 0 := by simpa using hi
    subst i
    simpa only [he,Nat.mul_zero,Nat.add_zero] using hwrite.written
  · rw [he]; change _ % 4 = 0; omega
  · intro i hi term ht
    have hz : i = 0 := by simpa using hi
    subst i
    simp only [List.getElem_cons_zero,Option.some.injEq] at ht
    subst term
    rw [he]
    simpa [lengthT,Term.eval,vals,lengthWord,hs] using And.intro hwrite.holds hwrite.width

private theorem table_access (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ)
    (hl : liveBatch ℓ (batch ℓ (row t))) :
    (Access.input tableLoad [some warpT,some countT,some parityT,none]).Ok
      (env ℓ d t) (vals t) (Reads ℓ d) (Footprint ℓ d t) := by
  have he := tableLoad_eq hc t hr
  have hb := headRow_bound hc hr
  have hw := hc.tableWritten _ (batch_lt hc hr) hl _ (kvHead_lt hc (row t))
  rw [← headRow_eq hc] at hw
  have hap := hc.outputApart.2.2.1
  refine input_ok hd hc (by decide) ?_ ?_ ?_
    (by rw [he]; exact subApart hap (by unfold tableEntry; omega) (by change _ + 16 ≤ _; unfold tableEntry; omega)) ?_
  · rw [he]
    exact KLaunch.Buffer.sub hc.tableBuffer (by unfold tableEntry; omega) (by change _ + 16 ≤ _; unfold tableEntry; omega)
  · intro i hi
    rw [he]
    exact (hw i hi).written
  · rw [he]; have := hc.tableAlignment; change _ % 16 = 0; unfold tableEntry; omega
  · intro i hi term ht
    have hi' : i < 4 := hi
    have hv := hw i hi'
    have hh := And.intro hv.holds hv.width
    rw [he]
    interval_cases i <;>
      simp [List.getElem_cons_succ,warpT,countT,parityT] at ht <;>
      subst term <;>
      simpa [Term.eval,vals,warpFor,countFor,firstWarp,pieceCount,firstParity] using hh

private theorem length_checked (hd : Decoded d) (live split : Bool) :
    lengthCheck d (source ℓ) live split = true := by
  cases hs : source ℓ
  · exact hd.length 0 live split
  · exact hd.length 1 live split
  · exact hd.length 2 live split

private theorem length_accesses (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ)
    (live : Bool) (hl : live = true ↔ liveBatch ℓ (batch ℓ (row t))) :
    ∀ a ∈ lengthAccesses (source ℓ) live,
      a.Ok (env ℓ d t) (vals t) (Reads ℓ d) (Footprint ℓ d t) := by
  intro a hm
  simp only [lengthAccesses,List.mem_append] at hm
  rcases hm with hm | hm
  · by_cases hseq : seqLens ℓ = 0
    · simp [source,hseq] at hm
    by_cases hmap : slotMap ℓ = 0
    · simp [source,hseq,hmap] at hm
      subst a
      simpa [hmap] using length_access hd hc t hr hseq
    · simp [source,hseq,hmap] at hm
      rcases hm with rfl | rfl
      · exact slot_access hd hc t hr hseq hmap
      · simpa [hmap] using length_access hd hc t hr hseq
  · cases he : live
    · simp [he] at hm
    · have hl' := hl.mp he
      simp [he] at hm
      subst a
      exact table_access hd hc t hr hl'

private theorem runLengths (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hr : row t < rows ℓ) (hp : s.pc = 23) (hf : s.fault = false)
    (hb : Holds (vals t) (bank lengthRegs) s) : Walk ℓ d t (40*sh.warps+64) s := by
  classical
  let live := decide (liveBatch ℓ (batch ℓ (row t)))
  let split := decide (1 < toInt 32 (countFor t))
  have hc' := length_checked (ℓ := ℓ) hd live split
  rw [show 40*sh.warps+64 = 21+(40*sh.warps+43) by omega]
  apply segment hd hc.cluster hc' hp hf hb (lengthTests_correct hd hc t live split (by simp [live]) (by simp [split]))
  · exact length_accesses hd hc t hr live (by simp [live])
  · intro z b cut hz hbank
    by_cases hs : splitRow ℓ (row t)
    · have hcut : arrives 44 setupRegs [] z.pc b := by
        simpa [live,split,hs.2.1,hs.2.2,countFor] using cut
      obtain ⟨hp',hb'⟩ := arrival_same (j' := 0) hcut hbank
      exact runMerge hd hc hs hp' hz hb'
    · have hbranch : (live && split) = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        obtain ⟨hl,hn⟩ := Bool.and_eq_true_iff.mp hh
        exact hs ⟨hr,of_decide_eq_true hl,of_decide_eq_true hn⟩
      have hcut : z.pc = 232 := by simpa only [hbranch,Bool.false_eq_true,ite_false,beq_iff_eq] using cut
      exact (exit_at hd hcut hz).mono (by omega)

private theorem runHead (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hr : row t < rows ℓ) (hp : s.pc = 22) (hf : s.fault = false)
    (hb : Holds (vals t) (bank divHeadRegs) s) : Walk ℓ d t (40*sh.warps+65) s := by
  have hline : (env ℓ d t).code[s.pc]? = some (none,.alu (.div 32 true) 24 [.reg 23,.reg 9]) := by
    rw [hp]; exact hd.divHead
  have ha := exact_reg hb (id := 23) (term := remT) (by rw [getElem?_bank]; decide +kernel)
  have hg := exact_reg hb (id := 9) (term := arg 6) (by rw [getElem?_bank]; decide +kernel)
  have hrem := (Nat.mod_le (row t) (heads ℓ * group ℓ)).trans_lt (hr.trans (rows_lt hc))
  have hgrp := (group_le hc).trans_lt (rows_lt hc)
  rw [show 40*sh.warps+65 = 1+(40*sh.warps+64) by omega]
  apply divide hline hf ha hg hrem hgrp (group_pos hc)
  change Walk ℓ d t (40*sh.warps+64) (s.set 24 (kvHead ℓ (row t))).adv
  apply runLengths (s := (s.set 24 (kvHead ℓ (row t))).adv) hd hc hr (by simp [TState.adv,TState.set,hp]) hf
  exact (hb.set (fits_term.mpr rfl : Fits (vals t) (some headT) (kvHead ℓ (row t))) 24).adv

private theorem runBatch (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hr : row t < rows ℓ) (hp : s.pc = 19) (hf : s.fault = false)
    (hb : Holds (vals t) (bank divBatchRegs) s) : Walk ℓ d t (40*sh.warps+68) s := by
  have hline : (env ℓ d t).code[s.pc]? = some (none,.alu (.div 32 true) 21 [.reg 17,.reg 20]) := by
    rw [hp]; exact hd.divBatch
  have ha := exact_reg hb (id := 17) (term := rowT) (by rw [getElem?_bank]; decide +kernel)
  have hg := exact_reg hb (id := 20) (term := scaledHeads) (by rw [getElem?_bank]; decide +kernel)
  rw [groups_eval hc] at hg
  rw [show 40*sh.warps+68 = 1+(2+(40*sh.warps+65)) by omega]
  apply divide hline hf ha hg (hr.trans (rows_lt hc)) ((groups_le hc).trans_lt (rows_lt hc))
    (Nat.mul_pos (heads_pos hc) (group_pos hc))
  change Walk ℓ d t (2+(40*sh.warps+65)) (s.set 21 (batch ℓ (row t))).adv
  have hb' : Holds (vals t) (bank remStartRegs) (s.set 21 (batch ℓ (row t))).adv :=
    (hb.set (fits_term.mpr rfl : Fits (vals t) (some batchT) (batch ℓ (row t))) 21).adv
  apply segment hd hc.cluster (s := (s.set 21 (batch ℓ (row t))).adv) (t := t) (n := 40*sh.warps+65)
    hd.remainder (by simp [TState.adv,TState.set,hp]) hf hb' (rem_correct hc t) noAccess
  intro z b hz hzok hbank
  obtain ⟨hpc',hbank'⟩ := arrival_same (j' := 0) hz hbank
  exact runHead hd hc hr hpc' hzok hbank'

/-- Each in-grid lane has a uniform bound, the specified footprint, and
a valid next step on any admitted prefix that has not exited. -/
theorem thread (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) :
    Walk ℓ d t (40*sh.warps+88) (env ℓ d t).start := by
  let outside := decide (rows ℓ ≤ row t)
  rw [show 40*sh.warps+88 = 20+(40*sh.warps+68) by omega]
  apply segment hd hc.cluster (hd.row outside) rfl rfl (val_start hd hc t) (row_correct hc t) (param_accesses hd hc t)
  intro z b cut hf hbank
  by_cases hrow : row t < rows ℓ
  · have hcut : arrives 19 divBatchRegs [] z.pc b := by simpa [outside,show ¬rows ℓ ≤ row t by omega] using cut
    obtain ⟨hp,hb⟩ := arrival_same (j' := 0) hcut hbank
    exact runBatch hd hc hrow hp hf hb
  · have hcut : z.pc = 232 := by simpa [outside,show rows ℓ ≤ row t by omega] using cut
    exact (exit_at hd hcut hf).mono (by omega)

private theorem divide_trace {t : Thread ℓ} {rs : List (StepOut Loc)} (x : Tape (env ℓ d t) rs)
    {i dst a b m n : Nat}
    (hline : (env ℓ d t).code[(x.st i).pc]? = some (none,.alu (.div 32 true) dst [.reg a,.reg b]))
    (hi : x.Live i) (hexit : Exited (env ℓ d t) (x.st rs.length))
    (ha : (x.st i).regs a = some m) (hb : (x.st i).regs b = some n)
    (hm : m < 2^31) (hn : n < 2^31) (hpos : 0 < n) :
    x.Live (i+1) ∧ x.st (i+1) = ((x.st i).set dst (m/n)).adv := by
  have hh := hi.1.lt_of_ne (fun h => by rw [h,hexit] at hline; contradiction)
  have he := (divide_effect hline hi.2 ha hb hm hn hpos).2 _ _ (x.step (List.getElem?_eq_getElem hh))
  exact ⟨⟨hh,he.2.symm ▸ hi.2⟩,he.2⟩

/-- A complete run for a live split row reaches the common loop setup.
It has read the same launch and table values used in the safety proof. -/
theorem split_entry (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {rs : List (StepOut Loc)}
    (x : Tape (env ℓ d t) rs) (hs : splitRow ℓ (row t))
    (hread : ∀ r ∈ rs, Reads ℓ d r) (hexit : Exited (env ℓ d t) (x.st rs.length)) :
    ∃ j, x.Live j ∧ (x.st j).pc = 44 ∧ Holds (vals t) (bank setupRegs) (x.st j) := by
  have hrow : decide (rows ℓ ≤ row t) = false := decide_eq_false (Nat.not_le_of_lt hs.1)
  have ht := row_correct hc t
  rw [hrow] at ht
  have hpc : (x.st 0).pc = 0 := by rw [x.start]; rfl
  have hinit : (x.st 0).fault = false := by rw [x.start]; rfl
  obtain ⟨ps,b,_,hi,hcut,hb,_⟩ := segment_trace hd hc.cluster x (i := 0) (hd.row false) hpc hinit
    (by rw [x.start]; exact val_start hd hc t) ht (param_accesses hd hc t) hread (Nat.zero_le _) hexit
  obtain ⟨hpc',hb'⟩ := arrival_same (j' := 0) hcut hb
  have hline : (env ℓ d t).code[(x.st (0+ps.length)).pc]? =
      some (none,.alu (.div 32 true) 21 [.reg 17,.reg 20]) := by rw [hpc']; exact hd.divBatch
  have ha := exact_reg hb' (id := 17) (term := rowT) (by rw [getElem?_bank]; decide +kernel)
  have hg := exact_reg hb' (id := 20) (term := scaledHeads) (by rw [getElem?_bank]; decide +kernel)
  rw [groups_eval hc] at hg
  obtain ⟨hi',hstate⟩ := divide_trace x hline hi hexit ha hg (hs.1.trans (rows_lt hc))
    ((groups_le hc).trans_lt (rows_lt hc)) (Nat.mul_pos (heads_pos hc) (group_pos hc))
  have hc1 : (x.st (0+ps.length+1)).pc = 20 := by
    rw [hstate]
    change (x.st (0+ps.length)).pc+1 = 20
    rw [hpc']
  have hb1 : Holds (vals t) (bank remStartRegs) (x.st (0+ps.length+1)) := by
    rw [hstate]
    exact (hb'.set (fits_term.mpr rfl : Fits (vals t) (some batchT) (batch ℓ (row t))) 21).adv
  obtain ⟨ps',b',_,hi₂,hc₂,hb₂,_⟩ := segment_trace hd hc.cluster x (i := 0+ps.length+1) hd.remainder
    hc1 hi'.2 hb1 (rem_correct hc t) noAccess hread hi'.1 hexit
  obtain ⟨hpc₂,hbank₂⟩ := arrival_same (j' := 0) hc₂ hb₂
  have hline₂ : (env ℓ d t).code[(x.st (0+ps.length+1+ps'.length)).pc]? =
      some (none,.alu (.div 32 true) 24 [.reg 23,.reg 9]) := by rw [hpc₂]; exact hd.divHead
  have ha₂ := exact_reg hbank₂ (id := 23) (term := remT) (by rw [getElem?_bank]; decide +kernel)
  have hg₂ := exact_reg hbank₂ (id := 9) (term := arg 6) (by rw [getElem?_bank]; decide +kernel)
  have hrem := (Nat.mod_le (row t) (heads ℓ * group ℓ)).trans_lt (hs.1.trans (rows_lt hc))
  obtain ⟨hi₃,hstate₂⟩ := divide_trace x hline₂ hi₂ hexit ha₂ hg₂ hrem
    ((group_le hc).trans_lt (rows_lt hc)) (group_pos hc)
  have hc₃ : (x.st (0+ps.length+1+ps'.length+1)).pc = 23 := by
    rw [hstate₂]
    change (x.st (0+ps.length+1+ps'.length)).pc+1 = 23
    rw [hpc₂]
  have hb₃ : Holds (vals t) (bank lengthRegs) (x.st (0+ps.length+1+ps'.length+1)) := by
    rw [hstate₂]
    exact (hbank₂.set (fits_term.mpr rfl : Fits (vals t) (some headT) (kvHead ℓ (row t))) 24).adv
  have hlen := length_checked (ℓ := ℓ) hd true true
  unfold lengthCheck at hlen
  have hlaccess := length_accesses hd hc t hs.1 true (by simp [hs.2.1])
  have hsplit : 1 < toInt 32 (countFor t) := hs.2.2
  obtain ⟨ps₃,b₃,_,hi₄,hc₄,hb₄,_⟩ := segment_trace hd hc.cluster x (i := 0+ps.length+1+ps'.length+1)
    hlen hc₃ hi₃.2 hb₃ (lengthTests_correct hd hc t true true (by simp [hs.2.1]) (by simp [hsplit]))
    hlaccess hread hi₃.1 hexit
  obtain ⟨hpc₄,hbank₄⟩ := arrival_same (j' := 0) hc₄ hb₄
  exact ⟨_,hi₄,hpc₄,hbank₄⟩

end Lachesis.SealKV
