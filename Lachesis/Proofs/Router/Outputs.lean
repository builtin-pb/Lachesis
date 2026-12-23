import Proofs.Router.Finish
import Proofs.Router.Bias

/-!
# Optional output stores, PCs 631–687

The packed and weight arrays include the appended shared experts, and
the replay array has just the eight selected experts. The index and
address calculations need only be exact for active stores. Each null
test and each lane predicate is derived from the launch.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {pc k off n i flag id weight : Nat} {b : Regs} {x : Tensor}

/-- Register values needed at the start of the output epilogue. -/
def outputRegs (y : Challenge ℓ d) (flag id weight : Nat) : Regs :=
  [(5,262144),(8,y.t.2.val%32),(19,y.t.1.val),(20,256),(76,flag),(251,8),
   (398,id),(476,if 8 ≤ y.t.2.val%32 then 1 else 0),(497,weight)]

/-- Output columns written by a lane. Shared experts follow the eight
routed experts, with expert ID starting at 256 and BF16 weight one.
The replay array is a separate array of eight indices per token. -/
structure OutputsWritten (y : Challenge ℓ d) (id weight : Nat) : Prop where
  packed : y.t.2.val < 8 → ptr ℓ .packed ≠ 0 →
    OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+y.t.2.val)) weight ∧
    OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+y.t.2.val)+2) id
  weights : y.t.2.val < 8 → ptr ℓ .weights ≠ 0 →
    OutputStore y .weights 2 (2*(y.t.1.val*(8+fused ℓ)+y.t.2.val)) weight
  replay : y.t.2.val < 8 → ptr ℓ .replay ≠ 0 →
    OutputStore y .replay 2 (2*(8*y.t.1.val+y.t.2.val)) id
  appendedPair : y.t.2.val < fused ℓ → ptr ℓ .packed ≠ 0 →
    OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+(8+y.t.2.val))) 16256 ∧
    OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+(8+y.t.2.val))+2) (256+y.t.2.val)
  appendedWeight : y.t.2.val < fused ℓ → ptr ℓ .weights ≠ 0 →
    OutputStore y .weights 2 (2*(y.t.1.val*(8+fused ℓ)+(8+y.t.2.val))) 16256

private theorem in_row (hc : Launch ℓ d) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    {n w : Nat} (hn : n < w) : t.1.val*w+n < ℓ.grid.1*w := by
  have hi := Nat.mul_le_mul_right w (hc.nctas ▸ t.1.isLt : t.1.val < ℓ.grid.1)
  rw [Nat.succ_mul] at hi
  omega

private theorem column_bound (hc : Launch ℓ d) {s n : Nat} (h : Column t s n) :
    t.1.val*(8+fused ℓ)+n < ℓ.grid.1*(8+fused ℓ) :=
  in_row hc t (by cases h <;> omega)

/-- The row indices computed by PCs 632 and 633, before testing the
predicates. Only selected lanes have to fit the output index width. -/
private def row (y : Challenge ℓ d) (s : Nat) : Nat :=
  let r := AluOp.apply (.madLo 32) [8+fused ℓ,y.t.1.val,y.t.2.val%32]
  if s = 0 then r else AluOp.apply (.add 32) [r,8]

private theorem row_eq {s n : Nat} (hw : y.t.2.val / 32 = 0)
    (hp : ptr ℓ .packed ≠ 0 ∨ ptr ℓ .weights ≠ 0) (h : Column y.t s n) :
    row y s = y.t.1.val*(8+fused ℓ)+n := by
  have hi := (column_bound y.hc h).trans_le (y.hc.rows hp)
  have he : y.t.2.val % 32 = y.t.2.val := by omega
  cases h <;> simp only [row,AluOp.apply,he,Nat.mul_comm (8+fused ℓ),↓reduceIte,
    Nat.one_ne_zero] <;> omega

private theorem Output.half (hc : Launch ℓ d) (h : Output t x off 2 k) (hp : ptr ℓ x ≠ 0) :
    off % 2 = 0 ∧ off+2 ≤ bytes ℓ x ∧ (width ℓ x = 2 ∨ width ℓ x = 4) ∧
      elements ℓ x ≤ 2^32 := by
  cases h with
  | packed col _ hh =>
    have hi := column_bound hc col
    exact ⟨by omega,by simp only [bytes,width,elements]; omega,.inr rfl,hc.rows (.inl hp)⟩
  | weight col =>
    have hi := column_bound hc col
    exact ⟨by omega,by simp only [bytes,width,elements]; omega,.inl rfl,hc.rows (.inr hp)⟩
  | replay h =>
    have hi := in_row hc t h
    rw [Nat.mul_comm t.1.val] at hi
    exact ⟨by omega,by simp only [bytes,width,elements]; omega,.inl rfl,hc.replay hp⟩

private theorem half_address (hc : Launch ℓ d) {r : Nat}
    (h : Output t x (width ℓ x*i + 2*r) 2 k) (hp : ptr ℓ x ≠ 0) :
    ofInt 64 (↑(AluOp.apply (.add 64)
      [ptr ℓ x, AluOp.apply (.mulWide 32 false) [i,width ℓ x]]) + ↑(2*r : Nat)) =
      ptr ℓ x + (width ℓ x*i + 2*r) := by
  obtain ⟨-,hbound,hw,hi⟩ := h.half hc hp
  have ha := hc.end_address hp
  unfold bytes at hbound ha
  have imax : i < 2^32 := by rcases hw with hw|hw <;> rw [hw] at hbound <;> omega
  have prod : AluOp.apply (.mulWide 32 false) [i,width ℓ x] = width ℓ x*i := by
    simp only [AluOp.apply,product,Bool.false_eq_true,↓reduceIte,Nat.mod_eq_of_lt imax,
      Nat.mod_eq_of_lt (show width ℓ x < 2^32 by omega),ofInt_natCast,Nat.mul_comm i]
    rcases hw with hw|hw <;> rw [hw] <;> omega
  rw [prod,AluOp.apply,← Int.natCast_add,ofInt_natCast]
  omega

private theorem output_half {v : Nat} {a z : Src Reg}
    (h : Point y pc 36 k 91 b) (hp : ptr ℓ x ≠ 0)
    (index sub : Nat)
    (ho : Output y.t x (width ℓ x * index + 2*sub) 2 k)
    (hc : instruction pc = (none,.st .weak (.sp .global) 2 a [z]))
    (ha : operand y b a = some (ofInt 64 (↑(AluOp.apply (.add 64)
      [ptr ℓ x, AluOp.apply (.mulWide 32 false) [index,width ℓ x]]) + ↑(2*sub : Nat))))
    (hv : operand y b z = some v) (hle : pc < 692) :
    OutputStore y x 2 (width ℓ x*index + 2*sub) v ∧ Point y (pc+1) 36 (k+1) 91 b := by
  rw [half_address y.hc ho hp] at ha
  obtain ⟨hal,hlen,hw,_⟩ := ho.half y.hc hp
  obtain ⟨fp,hf,hb⟩ := global_bytes y.decoded y.hc y.t x hp (by decide : 0 < 2)
    (by omega) hal hlen
  obtain ⟨hs,h⟩ := h.storeWith hc ha hv hle (by omega) hf (.output ho hb)
  exact ⟨⟨fp,global_order y.decoded y.hc y.t hf hb,hs⟩,h⟩

private theorem optional {q u x v n : Nat} {c : Regs} {a : Tensor} {P : Prop}
    (h : Point y pc 36 k 91 b)
    (hc : instruction pc = (some (x,true),.bra q)) (hv : b.lookup x = some v)
    (hp : pc < q) (hq : q < 692) (hk : 14 ≤ k) (hu : k ≤ u)
    (guard : v = 0 ↔ y.t.2.val < n ∧ ptr ℓ a ≠ 0)
    (keep : c.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True)
    (write : y.t.2.val < n → ptr ℓ a ≠ 0 → Point y (pc+1) 36 k 91 b → P ∧ Point y q 36 u 91 c) :
    (y.t.2.val < n → ptr ℓ a ≠ 0 → P) ∧ Point y q 36 u 91 c := by
  by_cases hz : v = 0
  · obtain ⟨hl,hn⟩ := guard.mp hz
    obtain ⟨hw,h⟩ := write hl hn (h.branch hc hv (by omega) (by omega) (ite_eq_left hz) (by omega))
    exact ⟨fun _ _ => hw,h⟩
  have h := h.branch (q := q) (ε := 91) hc hv (by omega) (by omega) (ite_eq_right hz) (by omega)
  exact ⟨fun hl hn => (hz (guard.mpr ⟨hl,hn⟩)).elim,
    (h.keep keep).skip hu (by intro j hj _; unfold Needed; omega)⟩

private theorem outside {n : Nat} (h : n < 2^31) (t : Nat) :
    AluOp.apply (.setp .ge 32 true) [t%32,n] = (if n ≤ t%32 then 1 else 0) := by
  rw [setp_s32 (by omega) h]
  simp only [Cmp.test,decide_eq_true_eq,Int.ofNat_le]

private theorem active {n q : Nat} (ℓ : KLaunch) (x : Tensor) (hw : q/32 = 0) :
    AluOp.apply (.or 1)
      [if n ≤ q%32 then 1 else 0, AluOp.apply (.setp .eq 64 false) [ptr ℓ x,0]] = 0 ↔
    q < n ∧ ptr ℓ x ≠ 0 := by
  rw [ptr_null]
  split_ifs <;> constructor <;> intro h <;> first | contradiction | rfl | omega

private def packedRegs (y : Challenge ℓ d) (flag id weight : Nat) : Regs :=
  (501,ptr ℓ .packed)::(500,row y 1)::(499,row y 0)::outputRegs y flag id weight

private theorem routed_pair (h : Point y 631 36 14 91 (outputRegs y flag id weight))
    (hw : y.t.2.val / 32 = 0) :
    (y.t.2.val < 8 → ptr ℓ .packed ≠ 0 →
      OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+y.t.2.val)) weight ∧
      OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+y.t.2.val)+2) id) ∧
    Point y 643 36 16 91 (packedRegs y flag id weight) := by
  have h := h.arg rfl rfl (by decide) (by decide) 136 rfl (by decide) rfl rfl (by decide)
  have h := h.pin y.hc.total
  router_alu h 2
  have h := h.arg rfl rfl (by decide) (by decide) 168 rfl (by decide) rfl rfl (by decide)
  router_alu h 2
  refine optional h rfl rfl (by decide) (by decide) (by decide) (by decide)
    (active (n := 8) ℓ .packed hw) ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  intro hl hp h
  have col : Column y.t 0 y.t.2.val := .routed hl
  have ho (r : Nat) (hr : r < 2) :
      Output y.t .packed (width ℓ .packed * row y 0 + 2*r) 2 (14+r) := by
    rw [row_eq hw (.inl hp) col]
    exact .packed col r hr
  router_alu h 3
  obtain ⟨hwgt,h⟩ := output_half h hp (row y 0) 0 (ho 0 (by decide)) rfl rfl rfl (by decide)
  obtain ⟨hid,h⟩ := output_half h hp (row y 0) 1 (ho 1 (by decide)) rfl rfl rfl (by decide)
  rw [row_eq hw (.inl hp) col] at hwgt hid
  exact ⟨⟨hwgt,hid⟩,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem active_appended {x : Tensor} (hw : y.t.2.val / 32 = 0) :
    AluOp.apply (.or 1)
      [AluOp.apply (.setp .ge 32 true) [y.t.2.val%32,fused ℓ],
       AluOp.apply (.setp .eq 64 false) [ptr ℓ x,0]] = 0 ↔
    y.t.2.val < fused ℓ ∧ ptr ℓ x ≠ 0 := by
  have hf := y.hc.limit
  rw [outside (by omega)]
  exact active ℓ x hw

private theorem convert_one {z : Nat} {a : Src Reg}
    (h : Point y pc 36 k 91 b)
    (hc : instruction pc =
      (none,.alu (.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false) z [a]))
    (ha : operand y b a = some 1065353216) (hp : pc < 692) :
    Point y (pc+1) 36 k 91 ((z,16256)::b) := by
  obtain ⟨v,hg,h⟩ := h.alu hc (ns := [1065353216]) (by simp [ha]) rfl
    (bf16_gives _ _) hp (by omega)
  have he : v = 16256 := by
    change (v == 16256) = true at hg
    exact eq_of_beq hg
  exact h.pin he

private def weightRegs (y : Challenge ℓ d) (flag id weight : Nat) : Regs :=
  [(5,262144),(8,y.t.2.val%32),(19,y.t.1.val),(76,flag),(251,8),(398,id),(497,weight),
   (499,row y 0),(500,row y 1),(508,fused ℓ)]

private theorem appended_pair (h : Point y 643 36 16 91 (packedRegs y flag id weight))
    (hw : y.t.2.val / 32 = 0) :
    (y.t.2.val < fused ℓ → ptr ℓ .packed ≠ 0 →
      OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+(8+y.t.2.val))) 16256 ∧
      OutputStore y .packed 2 (4*(y.t.1.val*(8+fused ℓ)+(8+y.t.2.val))+2) (256+y.t.2.val)) ∧
    Point y 656 36 18 91 (weightRegs y flag id weight) := by
  router_alu h 1
  have h := h.arg rfl rfl (by decide) (by decide) 124 rfl (by decide) rfl rfl (by decide)
  router_alu h 2
  refine optional h rfl rfl (by decide) (by decide) (by decide) (by decide)
    (active_appended (x := .packed) hw) ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  intro hl hp h
  have col : Column y.t 1 (8+y.t.2.val) := .appended hl
  have ho (r : Nat) (hr : r < 2) :
      Output y.t .packed (width ℓ .packed * row y 1 + 2*r) 2 (16+r) := by
    rw [row_eq hw (.inl hp) col]
    exact .packed col r hr
  router_alu h 1
  have h := convert_one h rfl rfl (by decide)
  router_alu h 4
  obtain ⟨hwgt,h⟩ := output_half h hp (row y 1) 0 (ho 0 (by decide)) rfl rfl rfl (by decide)
  obtain ⟨hid,h⟩ := output_half (v := AluOp.apply (.add 32) [256,y.t.2.val%32]) h hp
    (row y 1) 1 (ho 1 (by decide)) rfl rfl rfl (by decide)
  rw [row_eq hw (.inl hp) col] at hwgt hid
  rw [show AluOp.apply (.add 32) [256,y.t.2.val%32] = 256+y.t.2.val by rw [AluOp.apply]; omega] at hid
  exact ⟨⟨hwgt,hid⟩,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem active_weight (hw : y.t.2.val / 32 = 0) :
    AluOp.apply (.or 1)
      [AluOp.apply (.or 1) [AluOp.apply (.setp .ge 32 true) [y.t.2.val%32,8],
        AluOp.apply (.setp .eq 64 false) [ptr ℓ .weights,0]],
        AluOp.apply (.setp .ne 64 false) [(ℓ.arg 0).field 80 8,0]] = 0 ↔
    y.t.2.val < 8 ∧ ptr ℓ .weights ≠ 0 := by
  rw [y.hc.ids,outside (by decide),ptr_null]
  split_ifs <;> constructor <;> intro h <;> first | contradiction | rfl | omega

private def remainingRegs (y : Challenge ℓ d) (flag id : Nat) : Regs :=
  [(5,262144),(8,y.t.2.val%32),(19,y.t.1.val),(76,flag),(251,8),(398,id)]

private theorem routed_weight (h : Point y 656 36 18 91 (weightRegs y flag id weight))
    (hw : y.t.2.val / 32 = 0) :
    (y.t.2.val < 8 → ptr ℓ .weights ≠ 0 →
      OutputStore y .weights 2 (2*(y.t.1.val*(8+fused ℓ)+y.t.2.val)) weight) ∧
    Point y 668 36 19 91 ((518,ptr ℓ .weights)::(508,fused ℓ)::(500,row y 1)::
      remainingRegs y flag id) := by
  router_alu h 1
  have h := h.arg rfl rfl (by decide) (by decide) 72 rfl (by decide) rfl rfl (by decide)
  router_alu h 2
  have h := h.arg rfl rfl (by decide) (by decide) 80 rfl (by decide) rfl rfl (by decide)
  router_alu h 2
  refine optional h rfl rfl (by decide) (by decide) (by decide) (by decide)
    (active_weight hw) ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  intro hl hp h
  have col : Column y.t 0 y.t.2.val := .routed hl
  have ho : Output y.t .weights (width ℓ .weights * row y 0 + 2*0) 2 18 := by
    rw [row_eq hw (.inr hp) col]
    exact .weight col
  router_alu h 3
  obtain ⟨hwgt,h⟩ := output_half h hp (row y 0) 0 ho rfl rfl rfl (by decide)
  rw [row_eq hw (.inr hp) col] at hwgt
  exact ⟨hwgt,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem appended_weight
    (h : Point y 668 36 19 91 ((518,ptr ℓ .weights)::(508,fused ℓ)::(500,row y 1)::
      remainingRegs y flag id)) (hw : y.t.2.val / 32 = 0) :
    (y.t.2.val < fused ℓ → ptr ℓ .weights ≠ 0 →
      OutputStore y .weights 2 (2*(y.t.1.val*(8+fused ℓ)+(8+y.t.2.val))) 16256) ∧
    Point y 678 36 20 91 (remainingRegs y flag id) := by
  router_alu h 3
  refine optional h rfl rfl (by decide) (by decide) (by decide) (by decide)
    (active_appended (x := .weights) hw) ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  intro hl hp h
  have col : Column y.t 1 (8+y.t.2.val) := .appended hl
  have ho : Output y.t .weights (width ℓ .weights * row y 1 + 2*0) 2 19 := by
    rw [row_eq hw (.inr hp) col]
    exact .weight col
  router_alu h 1
  have h := convert_one h rfl rfl (by decide)
  router_alu h 3
  obtain ⟨hwgt,h⟩ := output_half h hp (row y 1) 0 ho rfl rfl rfl (by decide)
  rw [row_eq hw (.inr hp) col] at hwgt
  exact ⟨hwgt,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem active_replay (hw : y.t.2.val / 32 = 0) :
    AluOp.apply (.or 1) [AluOp.apply (.setp .eq 64 false) [ptr ℓ .replay,0],
      AluOp.apply (.setp .ge 32 true) [y.t.2.val%32,8]] = 0 ↔
    y.t.2.val < 8 ∧ ptr ℓ .replay ≠ 0 := by
  rw [outside (by decide),ptr_null]
  split_ifs <;> constructor <;> intro h <;> first | contradiction | rfl | omega

private theorem replay_index (h : Point y 678 36 20 91 (remainingRegs y flag id))
    (hw : y.t.2.val / 32 = 0) :
    (y.t.2.val < 8 → ptr ℓ .replay ≠ 0 → OutputStore y .replay 2 (2*(8*y.t.1.val+y.t.2.val)) id) ∧
    Point y 688 36 21 91 [(76,flag)] := by
  router_alu h 2
  have h := h.arg rfl rfl (by decide) (by decide) 144 rfl (by decide) rfl rfl (by decide)
  router_alu h 2
  refine optional h rfl rfl (by decide) (by decide) (by decide) (by decide)
    (active_replay hw) ?_ ?_
  · exact ⟨rfl,trivial⟩
  intro hl hp h
  let index := AluOp.apply (.madLo 32) [8,y.t.1.val,y.t.2.val%32]
  have hi := (in_row y.hc y.t hl).trans_le (y.hc.replay hp)
  rw [Nat.mul_comm y.t.1.val] at hi
  have he : index = 8*y.t.1.val + y.t.2.val := by unfold index; rw [AluOp.apply]; omega
  have ho : Output y.t .replay (width ℓ .replay * index + 2*0) 2 20 := by
    rw [he]
    exact .replay hl
  router_alu h 3
  obtain ⟨hidx,h⟩ := output_half h hp index 0 ho rfl rfl rfl (by decide)
  rw [he] at hidx
  exact ⟨hidx,h.keep ⟨rfl,trivial⟩⟩

/-- Once warp zero has completed its reductions, every combination of
optional output pointers leads to the common exit. -/
theorem outputs_written (h : Point y 631 36 14 91 (outputRegs y flag id weight))
    (hw : y.t.2.val / 32 = 0) : y.Finished ∧ OutputsWritten y id weight := by
  obtain ⟨hp,h⟩ := routed_pair h hw
  obtain ⟨hap,h⟩ := appended_pair h hw
  obtain ⟨hwgt,h⟩ := routed_weight h hw
  obtain ⟨haw,h⟩ := appended_weight h hw
  obtain ⟨hr,h⟩ := replay_index h hw
  exact ⟨finish h (by simp [rounds,hw]) (by decide),hp,hwgt,hr,hap,haw⟩

#print axioms outputs_written

end Lachesis.Router
