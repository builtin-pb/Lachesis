import Proofs.Snapshot.Fp8Gemm.Result.Count
import Proofs.Snapshot.Fp8Gemm.Defined.Tiles
import Proofs.Snapshot.Fp8Gemm.Cells.Gates
import Proofs.Snapshot.Fp8Gemm.Inputs.Contents

/-! # Which half tiles the loader copies

In iteration `κ` of a visit to half tile `(m,n)`, the loader of a CTA copies what its peer multiplies: 64 rows of `A` for
each half it sends, in the peer's row tile of the cluster's two, and the peer's 64 columns of `B`, all from `K`'s place
`128·κ`. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Relay Defined.Tile
open Lachesis.Gemm.Output (spot)

/-! ## The words -/

theorem and_high {x : Nat} (h : x < 2^32) : x &&& 4294967040 = x/256*256 := by
  have hi : (x &&& 4294967040)/2^8 = x/2^8 := by
    rw [Nat.and_div_two_pow,show 4294967040/2^8 = 2^24-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have lo : (x &&& 4294967040)%2^8 = 0 := by rw [Nat.and_mod_two_pow]; simp
  omega

theorem or_high {x y n : Nat} (h : x < 2^n) : x ||| 2^n*y = x + 2^n*y := by
  rw [Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt h]; omega

theorem shl_word {x n : Nat} (hn : n ≤ 32) (h : x*2^n < 2^32) : (AluOp.shl 32).apply [x,n] = 2^n*x := by
  change (x <<< Nat.min (n%2^32) 32) % 2^32 = _
  rw [show Nat.min (n%2^32) 32 = n by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left hn,Nat.shiftLeft_eq,Nat.mod_eq_of_lt h,
    Nat.mul_comm]

theorem row_offset : ∀ r < 4, (AluOp.or 32).apply [(AluOp.shr 32 false).apply [(AluOp.and 32).apply
      [(AluOp.and 32).apply [(AluOp.shl 32).apply [r,12],(AluOp.neg 32).apply [r%2]],8192],7],
      (AluOp.xor 32).apply [(AluOp.shl 32).apply [r%2,7],128]] = 128*(1-r%2)+64*(r%2*(r/2)) := by decide

theorem column_offset : ∀ r < 4, (AluOp.xor 32).apply [(AluOp.shl 32).apply [r%2,6],64] = 64*(1-r%2) := by decide

/-- The first of the rows: the cluster's block of 256, the peer's row tile in it, and a follower's half of that. -/
theorem row_start {r m : Nat} (hr : r < 4) (hm : m < 2^24) :
    (AluOp.or 32).apply [128*(1-r%2)+64*(r%2*(r/2)),(AluOp.and 32).apply [(AluOp.shl 32).apply [(AluOp.add 32).apply
      [m,(AluOp.shr 32 false).apply [m,31]],7],4294967040]] = 128*(2*(m/2)+(1-r%2))+64*(r%2*(r/2)) := by
  have low : 128*(1-r%2)+64*(r%2*(r/2)) < 256 := by interval_cases r <;> decide
  have zero : (AluOp.shr 32 false).apply [m,31] = 0 := by
    simp only [AluOp.apply]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by simp; omega)
  have add : (AluOp.add 32).apply [m,0] = m := by simp only [AluOp.apply]; omega
  rw [zero,add,shl_word (by decide) (by omega)]
  have : (AluOp.and 32).apply [2^7*m,4294967040] = 2^8*(m/2) := by
    change (2^7*m &&& 4294967040)%2^32 = _
    rw [and_high (by omega)]; omega
  rw [this]
  change (_ ||| _)%2^32 = _
  rw [or_high (by omega)]
  omega

theorem column_start {r n : Nat} (hn : n < 2^24) :
    (AluOp.or 32).apply [(AluOp.shl 32).apply [n,7],64*(1-r%2)] = 128*n+64*(1-r%2) := by
  rw [shl_word (by decide) (by omega)]
  change (_ ||| _)%2^32 = _
  rw [Nat.or_comm,or_high (by omega)]
  omega

/-- Where a copy's 64 lines start: in `A` the half it carries of the peer's row tile, in `B` the peer's half of the block. -/
def lineOf (r : Nat) (z : Nat × Nat) : Traffic.Input → Nat
  | .A i => 128*(2*(z.1/2)+(1-r%2)) + 64*i.val
  | .B => 128*z.2 + 64*(1-r%2)

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
trace_registers rows from text in program.body at 373 => 410 with [194,203] => [337]
trace_registers columns from text in program.body at 373 => 410 with [194,203] => [339]
trace_registers corner' from text in program.body at 425 => 433 with [193,234,337,339] => [364,366]
theorem setup_once : Interval.check ⟨0,409,[]⟩ program.body ∧ Interval.check ⟨374,409,[]⟩ program.body ∧
    Interval.check ⟨410,643,[337]⟩ program.body ∧ Interval.check ⟨410,643,[339]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem corner_once : (Region.span 426 542 [425] []).check Cells.anywhere program.body = true ∧
    intact 433 543 [364,366] program.body := ⟨by by_reduction,by by_reduction⟩
/-- The register of the lines a copy starts at. -/
def lineReg (p : Load.Part) (r : Nat) : Traffic.Input → Nat
  | .A i => if i.val*(1-r%2) = 0 then 364 else match p with | .first => 368 | .rest => 408
  | .B => 366
def tileOf : Flow.Line → Option (List (Src Nat)) | (_,.cpBulk _ _ _ _ (.tile [cs]) _ _ _) => some cs | _ => none
theorem tiles_at (p : Load.Part) (r : Nat) (e : Traffic.Input) :
    program.body[p.copy r e]?.bind tileOf = some [.reg (Load.column p),.reg (lineReg p r e),.reg 235] := by
  unfold Load.Part.copy lineReg
  rcases Nat.mod_two_eq_zero_or_one r with o|o <;> rw [o] <;> clear o <;>
    rcases e with i|_ <;> (try fin_cases i) <;> cases p <;> by_reduction
/-- The leader's second half of `A` starts 64 lines after its first. -/
theorem second_lines : (program.body[435]? = some (none,.alu (.add 32) 368 [.reg 364,.imm 64]) ∧
      (Region.span 436 489 [435] [368]).check Cells.anywhere program.body = true) ∧
    program.body[493]? = some (none,.alu (.add 32) 408 [.reg 364,.imm 64]) ∧
      (Region.span 494 542 [493] [408]).check Cells.anywhere program.body = true :=
  ⟨⟨by by_reduction,by by_reduction⟩,by by_reduction,by by_reduction⟩
/-- A follower's half of the rows, by its pair, in bytes of a stage. -/
theorem half_lines : program.body[262]? = some (none,.alu (.and 32) 203 [.reg 202,.imm 8192]) ∧ Interval.check ⟨263,373,[203]⟩ program.body ∧
    program.body[261]? = some (none,.alu (.and 32) 202 [.reg 201,.reg 195]) ∧ Interval.check ⟨262,262,[202]⟩ program.body ∧
    program.body[260]? = some (none,.alu (.shl 32) 201 [.reg 23,.imm 12]) ∧ Interval.check ⟨261,261,[201]⟩ program.body ∧
    program.body[254]? = some (none,.alu (.neg 32) 195 [.reg 194]) ∧ Interval.check ⟨255,261,[195]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {win : Nat → Nat → Fin 32} {i k n κ : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

/-- A CTA's place in its cluster, by its rank. -/
theorem spot_rank (h : Host ℓ program a b c) (u : Nat) : spot ℓ u = (ℓ.clusters.rank u%2,ℓ.clusters.rank u/2) := by
  have low := h.rank_lt u
  simp only [Clusters.rank,linearIndex,Clusters.place,h.cluster] at low ⊢
  simp only [spot]
  exact Prod.ext (by simp only; omega) (by
    simp only; change (Front.pos ℓ.grid u).2.1%2 = ((Front.pos ℓ.grid u).1%2 + 2*((Front.pos ℓ.grid u).2.1%2 + 2*((Front.pos ℓ.grid u).2.2%1)))/2
    omega)

theorem rank_at (live : k ≤ L) (lo : 12 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 643) : ((X).st k).regs 23 = some R := by
  refine (X).calculate (xs := [R]) (v.start t) rfl live Scheduler.rank_saved Scheduler.save_rank (by omega) (by omega) fun m lt pm => ?_
  have := Interval.initial (X) Scheduler.rank_live (v.start t) rfl (lt.le.trans live) pm.le
  change ((X).st m).regs 1 = some R at this
  simp [TState.val,this]

/-- The loader's fixed offsets. -/
theorem offsets (live : k ≤ L) (lo : 409 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 643) :
    ((X).st k).regs 337 = some (128*(1-R%2)+64*(R%2*(R/2))) ∧ ((X).st k).regs 339 = some (64*(1-R%2)) := by
  have low := h.rank_lt t.1
  obtain ⟨l₁,c₁,l₂,c₂,l₃,c₃,l₄,c₄⟩ := half_lines
  have seed : ∀ z < k, ((X).st z).pc = 409 → ∃ j ≤ z, ((X).st j).pc = 373 ∧
      Has ((X).st j) [(194,some (R%2)),(203,some ((AluOp.and 32).apply
        [(AluOp.and 32).apply [(AluOp.shl 32).apply [R,12],(AluOp.neg 32).apply [R%2]],8192]))] := by
    intro z lt pc
    obtain ⟨j,before,at_,_⟩ := Interval.source (X) setup_once.2.1 (by rw [v.start]; rfl) (lt.le.trans live) (by omega) pc.le
    have le : j ≤ L := by omega
    refine ⟨j,before.le,at_,Traffic.follower h (X) (v.start t) le (by omega) (by omega),?_,trivial⟩
    refine (X).calculate (v.start t) rfl le c₁ l₁ (by omega) (by omega) fun x lx px => ?_
    have one := (X).calculate (xs := [(AluOp.shl 32).apply [R,12],(AluOp.neg 32).apply [R%2]]) (v.start t) rfl (j := x) (by omega) c₂ l₂ (by omega) (by omega)
      fun y ly py => by
        have a := (X).calculate (xs := [R,12]) (v.start t) rfl (j := y) (by omega) c₃ l₃ (by omega) (by omega) fun z' lz pz => by
          simp [TState.val,rank_at (v := v) (t := t) (k := z') (by omega) (by omega) (by omega)]
        have b := (X).calculate (xs := [R%2]) (v.start t) rfl (j := y) (by omega) c₄ l₄ (by omega) (by omega) fun z' lz pz => by
          simp [TState.val,Traffic.follower h (X) (v.start t) (j := z') (by omega) (by omega) (by omega)]
        simp [TState.val,a,b]
    simp [TState.val,one]
  constructor
  · refine Calculation.retained (v.start t) rfl setup_once.1 setup_once.2.2.1 rows_ok live lo hi seed ?_
    rw [rows_formula,row_offset _ low]
  refine Calculation.retained (v.start t) rfl setup_once.1 setup_once.2.2.2 columns_ok live lo hi seed ?_
  rw [columns_formula,column_offset _ low]

/-- **What each copy of the loader copies**: fill `i·count + κ`'s box starts at place `128·κ` of `K` and at the lines of
the visit's half tiles that the copy's piece holds. -/
theorem lines_copied (F : Cells.Full v win) (w : Load.Worker v win t) {e : Traffic.Input} {cs : List (Src Nat)}
    (sent : e.sent R)
    (at_ : w.At (fun p => p.copy R e) (i*Iterations.count ℓ+κ) k) (small : κ < Iterations.count ℓ) (lt : k < L)
    (site : Inputs.operands v t k cs) :
    v.Within t i k ∧ cs.map (fun c => toInt 32 (((X).st k).num ((ℓ.prog program).env t) c)) =
      [((128*κ : Nat) : Int),((lineOf R (mine ℓ t.1 (Defined.Tile.site v t i).1 (Defined.Tile.site v t i).2) e : Nat) : Int),0] := by
  obtain ⟨inside,p,pc,col⟩ := Load.place F.real w at_ small lt
  have role := w.role
  have low := h.rank_lt t.1
  have top := inside.lo.trans lt.le
  have range : 446 < ((X).st k).pc ∧ ((X).st k).pc < 542 := by rw [pc]; have := p.copy_within R e; cases p <;> simp only [Load.Part.armAt,Load.Part.openAt,Load.Part.closeAt] at this <;> omega
  have form : cs = [.reg (Load.column p),.reg (lineReg p R e),.reg 235] := by
    obtain ⟨_,_,_,_,_,line⟩ := site
    have := tiles_at p R e
    rw [← pc,line] at this
    exact Option.some.inj this
  obtain ⟨j,before,en,_,all,_⟩ := (Cells.follows (v := v) t).entered (by rw [v.start]; rfl) (F.real t) corner_once.1 lt
    (by simp only [Region.span]; simp; omega)
  have pj : ((X).st j).pc = 425 := by simpa [Region.span] using en
  have after : v.head t i ≤ j := by
    by_contra! early
    have := all _ early inside.lo
    rw [(v.header t role inside.bound top).1] at this
    revert this; decide
  have tile := holding (o := false) v F.total F.sch role inside.bound after (before.trans inside.hi) (by omega) (by rw [pj]; decide)
  have fixed := offsets (v := v) (t := t) (k := j) (by omega) (by omega) (by omega)
  have small' := Defined.Tile.small (o := false) v F.total F.sch role inside.bound top
  generalize mine ℓ t.1 (Defined.Tile.site v t i).1 (Defined.Tile.site v t i).2 = z at tile small' ⊢
  obtain ⟨m,n⟩ := z
  obtain ⟨l,path,out⟩ := Calculation.move (X) (v.start t) corner'_ok (i := j)
    (vs := [(193,some m),(234,some n),(337,some (128*(1-R%2)+64*(R%2*(R/2)))),(339,some (64*(1-R%2)))])
    (fun _ => ⟨pj,tile.2.1,tile.1,fixed.1,fixed.2,trivial⟩) (corner'_formula _ _ _ _)
  have le : l ≤ k := by
    by_contra! far
    have := (path.inside before.le far lt.le).2; omega
  obtain ⟨pl,rows,columns,_⟩ := out (le.trans lt.le)
  have hold (x : Nat) (from_ : l ≤ x) (to_ : x ≤ k) := (intact.carry (x := X) corner_once.2 (fun _ => pl.ge) (fun m' lo hi _ => by
    have := all m' (by have := path.le; have : j ≠ l := by rintro rfl; omega
                       omega) (by omega)
    simp only [Region.span,Bool.and_eq_true,decide_eq_true_eq] at this
    omega) from_ (to_.trans lt.le)).2
  have zero := Defined.Tile.flat (o := false) v F.total F.sch role inside.bound inside.lo inside.hi lt.le (show _ < 545 by omega)
  have first (x : Nat) (from_ : l ≤ x) (to_ : x ≤ k) := (hold x from_ to_ 364 (by simp)).trans
    (rows.trans (congrArg some (row_start (r := R) low small'.1)))
  have line : ((X).st k).regs (lineReg p R e) = some (lineOf R (m,n) e) := by
    cases e with
    | B => exact (hold k le le_rfl 366 (by simp)).trans (columns.trans (congrArg some (column_start small'.2)))
    | A half =>
      have two := half.isLt
      by_cases only : half.val*(1-R%2) = 0
      · have same : R%2*(R/2) = half.val := by
          rcases sent with z|z <;> rcases Nat.mod_two_eq_zero_or_one R with o|o <;> simp only [o] at only z ⊢ <;> omega
        rw [show lineReg p R (.A half) = 364 from ite_eq_left only]
        exact (first k le le_rfl).trans (congrArg some (by simp only [lineOf,same]))
      have one : R%2 = 0 ∧ half.val = 1 := by
        rcases Nat.mod_two_eq_zero_or_one R with o|o
        · rw [o] at only; exact ⟨o,by omega⟩
        exact (only (by rw [o,Nat.sub_self,Nat.mul_zero])).elim
      have pick : ((X).st k).pc = p.left+5 := by rw [pc]; simp only [Load.Part.copy,one.1,one.2]
      obtain ⟨at_',reg,last,add,region,band⟩ : ∃ at_' reg last, program.body[at_']? = some (none,.alu (.add 32) reg [.reg 364,.imm 64]) ∧
          (Region.span (at_'+1) last [at_'] [reg]).check Cells.anywhere program.body = true ∧
          433 < at_' ∧ at_' < ((X).st k).pc ∧ ((X).st k).pc ≤ last ∧ lineReg p R (.A half) = reg := by
        cases p with
        | first => exact ⟨435,368,489,second_lines.1.1,second_lines.1.2,by decide,by rw [pick]; decide,by rw [pick]; decide,ite_eq_right only⟩
        | rest => exact ⟨493,408,542,second_lines.2.1,second_lines.2.2,by decide,by rw [pick]; decide,by rw [pick]; decide,ite_eq_right only⟩
      obtain ⟨m',before',en',_,all',same⟩ := (Cells.follows (v := v) t).entered (by rw [v.start]; rfl) (F.real t) region lt
        (by simp only [Region.span]; simp; omega)
      have pm : ((X).st m').pc = at_' := by simpa [Region.span] using en'
      have past : l ≤ m' := by
        rcases Nat.lt_trichotomy m' j with early|rfl|later
        · have := all' j early before.le
          simp only [Region.span,Bool.and_eq_true,decide_eq_true_eq] at this
          omega
        · omega
        by_contra! short
        have := (path.inside later.le short (by omega)).2
        omega
      have post := ((X).step (List.getElem?_eq_getElem (show m' < L by omega))).alu (on := true)
        (vs := [128*(2*(m/2)+(1-R%2))+64*(R%2*(R/2)),64]) (by rw [pm]; exact add)
        ((F.real t).clean _ (by omega)) rfl (by simp [TState.val,first m' past before'.le])
      simp only [ite_true] at post
      rw [band.2.2.2,same reg (by simp [Region.span]),post]
      simp only [TState.adv,TState.set,ite_true,lineOf,one.1,one.2]
      have := small'.1
      change some ((_ + 64) % 2^32) = _
      congr 1
      omega
  refine ⟨inside,?_⟩
  have big := (bounds h).2.2.2
  have lines : lineOf R (m,n) e < 2^31 := by unfold lineOf; rcases e with i|_ <;> simp only <;> omega
  have signed {x : Nat} (hx : x < 2^31) : toInt 32 x = (x : Int) := by unfold toInt; split <;> omega
  subst form
  simp only [List.map_cons,List.map_nil,TState.num,TState.val,col,line,zero,Option.getD_some]
  rw [signed (by omega),signed lines,signed (by decide)]
  rfl

end Lachesis.Gemm.Result
