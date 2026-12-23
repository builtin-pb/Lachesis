import Proofs.Snapshot.Fp8Gemm.Result.Reads
import Proofs.Snapshot.Fp8Gemm.Result.Steps
import Proofs.Snapshot.Fp8Gemm.Cells.Settled

/-! # What each CTA's part of a multiply reads and writes, access by access

The unit of a CTA reads its 128 rows of `A`, the 64 columns of `B` in each CTA of the pair and, when it adds, the whole
accumulator, and then writes the whole accumulator. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Prologue

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} {t : Thread ℓ} {i j k q z m : Nat}

/-- One read of a unit. -/
abbrev feeds (fp : List Loc) (o : AsyncOperand) (x : Val) : Access Loc Nat .unit := ⟨fp,.read .weak (.feed o) x⟩

theorem four {α : Type} {l : List α} (len : l.length = 4) : ∃ x y z w, l = [x,y,z,w] := by
  match l,len with
  | [x,y,z,w],_ => exact ⟨x,y,z,w,rfl⟩

include h in
/-- A paired multiply's unit, by its accesses. -/
theorem parted {ss : List (Side Loc)} {us : List (Access Loc Nat .unit)} {wa wb : Nat} {acc : Bool} (hm : m < 4)
    (hs : (Prog.env (ℓ.prog program) t).sides = some ss)
    (act : MatrixUnit (Prog.env (ℓ.prog program) t) (Defined.Mma.product (128*m) wa wb acc) ss z us) :
    ∃ c₀ c₁ A B₀ B₁ xa x₀ x₁, ∃ n : Nat, ss = [c₀,c₁] ∧ (∃ d, ss[z]? = some d ∧ MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 d wa false 128 A) ∧
      MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 c₀ wb false 64 B₀ ∧ MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 c₁ wb false 64 B₁ ∧
      ∃ acs, (acc = false ∧ acs = [] ∨ acc = true ∧ ∃ x, acs = [feeds (Cells.slot (Cells.half ℓ t.1 z) m) .acc x]) ∧
        us = feeds A .src xa :: feeds B₀ .src x₀ :: feeds B₁ .src x₁ :: (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 z) m,.write .weak n⟩]) := by
  obtain ⟨d,rd,ds,vs,n,at_,reads,cells,len,rfl⟩ := act.data
  obtain ⟨two,_,map⟩ := Cells.sided h hs at_
  rw [two,Cells.carried hm map] at cells
  cases cells
  have some_ : (Cells.slot (Cells.half ℓ t.1 z) m).isEmpty = false := by
    have := rectangle_nonempty (c := Cells.half ℓ t.1 z) (a := 128*m) (m := 128) (n := 128) (by decide) (by decide)
    rw [Bool.eq_false_iff]; simpa [Cells.slot] using this
  obtain ⟨c₀,c₁,rfl⟩ := List.length_eq_two.mp two
  obtain ⟨d',A,Bs,acs,fs,hd,rfl,hA,hB,hC,none',_⟩ := matrixReads reads
  cases Option.some.inj (hd.symm.trans at_)
  obtain rfl := none' rfl
  obtain ⟨A,op⟩ := A
  obtain ⟨no,_⟩|⟨_,rfl,rowsA⟩ := hA
  · cases no
  cases hB with | cons rows₀ tl => cases tl with | cons rows₁ tl => cases tl with | nil =>
  rename_i B₀ B₁
  replace rowsA : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 d wa false 128 A := by simpa [Defined.Mma.product] using rowsA
  replace rows₀ : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 c₀ wb false 64 B₀ := by simpa [Defined.Mma.product] using rows₀
  replace rows₁ : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 c₁ wb false 64 B₁ := by simpa [Defined.Mma.product] using rows₁
  rw [some_]
  have carry := Cells.carried (a' := wa) (b' := wb) (acc := acc) (q := z) hm map
  rcases hC with ⟨off,rfl⟩|⟨on,ds,eq,rfl⟩
  · obtain ⟨xa,x₀,x₁,rfl⟩ : ∃ x y z, vs = [x,y,z] := List.length_eq_three.mp len
    exact ⟨c₀,c₁,A,B₀,B₁,xa,x₀,x₁,n,rfl,⟨d,at_,rowsA⟩,rows₀,rows₁,[],.inl ⟨off,rfl⟩,rfl⟩
  cases Option.some.inj (eq.symm.trans carry)
  rw [some_] at len ⊢
  obtain ⟨xa,x₀,x₁,x,rfl⟩ := four (l := vs) (by simpa using len)
  exact ⟨c₀,c₁,A,B₀,B₁,xa,x₀,x₁,n,rfl,⟨d,at_,rowsA⟩,rows₀,rows₁,_,.inr ⟨on,x,rfl⟩,rfl⟩

theorem factor (j : Fin 4) : ((Mma.product j).pc,(Mma.product j).ra,(Mma.product j).rb,(Mma.product j).desc,(Mma.product j).mask,(Mma.product j).cond) ∈
    Defined.Mma.factors := by fin_cases j <;> simp [Mma.product,Defined.Mma.factors]

/-- The slice of a visit's `q`-th multiply. -/
abbrev slice (q : Nat) : Fin 4 := ⟨q%4,Nat.mod_lt _ (by decide)⟩

/-- The stage it reads. -/
abbrev stageOf (ℓ : KLaunch) (i q : Nat) : Fin 8 := ⟨(i*Iterations.count ℓ+q/4)%8,Nat.mod_lt _ (by decide)⟩

/-- **The `q`-th multiply of a visit, in the pair's `z`-th CTA**: which descriptors its operands go by, and that it adds
unless it is the first. -/
theorem Step.unit (F : Cells.Full v win) {w : Mma.Worker v win t} (s : Step w i q k) (hz : z < 2) :
    ∃ out us g, (runs t)[k]? = some out ∧ out.unit[z]? = some us ∧ Cells.Issue v t k z (.mma (128*(i%4)) (256,128)) g ∧
      ∃ c₀ c₁ A B₀ B₁ xa x₀ x₁, ∃ n : Nat, (Prog.env (ℓ.prog program) t).sides = some [c₀,c₁] ∧
      (∃ d, [c₀,c₁][z]? = some d ∧ MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 d (Inputs.Matrix.word (stageOf ℓ i q) (slice q) .A) false 128 A) ∧
      MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 c₀ (Inputs.Matrix.word (stageOf ℓ i q) (slice q) .B) false 64 B₀ ∧
      MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 c₁ (Inputs.Matrix.word (stageOf ℓ i q) (slice q) .B) false 64 B₁ ∧
      ∃ acs, (q = 0 ∧ acs = [] ∨ q ≠ 0 ∧ ∃ x, acs = [feeds (Cells.slot (Cells.half ℓ t.1 z) (i%4)) .acc x]) ∧
        us = feeds A .src xa :: feeds B₀ .src x₀ :: feeds B₁ .src x₁ :: (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 z) (i%4),.write .weak n⟩]) := by
  have row := List.getElem?_eq_getElem s.live
  obtain ⟨x,y,f,ss,⟨flag,op⟩,sides,own,two,units⟩ := Cells.multiplies v F.zero w.role (F.present t) w.lead s.within row
    (fun j lt => F.ready t (lt.trans s.live)) (F.real t row) (factor (slice q)) s.at_.pc
  have hu := List.getElem?_eq_getElem (show z < ((runs t)[k]'s.live).unit.length by omega)
  obtain ⟨u',v',i',hL,hR,_,eq⟩ := Warp.mapM_three s.at_.words.2
  cases eq
  have ⟨atA,atB⟩ := Cells.descriptors op
  cases atA.symm.trans hL
  cases atB.symm.trans hR
  cases flag.symm.trans (s.flag F.real)
  obtain ⟨c₀,c₁,A,B₀,B₁,xa,x₀,x₁,n,rfl,rowA,row₀,row₁,acs,adds,list⟩ := parted (h := h) (Nat.mod_lt _ (by decide)) sides (units z _ hu).2
  have at' : (((runs t)[k]'s.live).unit[z]?).bind (·[0]?) = some (feeds A .src xa) := by rw [hu,Option.bind_some,list]; rfl
  obtain ⟨e,pos⟩ := F.total (.unit t k z 0) (by simp only [Prog.evAt,row,Option.bind_some,at',Option.map_some]; rfl)
  obtain ⟨g,_,ev,iss,_⟩ := Prog.unit_ev v.index.atName pos row at'
  refine ⟨_,_,g,row,hu,⟨iss,v.index.own iss row (by
    rw [own]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,hu,Option.map_some])⟩,c₀,c₁,A,B₀,B₁,xa,x₀,x₁,n,sides,rowA,row₀,row₁,acs,?_,list⟩
  rcases adds with ⟨no,rfl⟩|⟨yes,ex⟩
  · left; refine ⟨?_,rfl⟩; by_contra ne; rw [ite_eq_right ne] at no; cases no
  right; refine ⟨?_,ex⟩; rintro rfl; cases yes

/-- An event's read is the record's. -/
theorem read_back {f : E → Name (Thread ℓ) Loc} {n : Nat → Name (Thread ℓ) Loc} {y : Access Loc E .unit} {fp : List Loc} {r : AsyncOperand} {x : Val}
    (eq : (⟨y.fp,y.op.mapR f⟩ : Access Loc _ .unit) = ⟨fp,(feeds fp r x).op.mapR n⟩) : y = ⟨fp,.read .weak (.feed r) x⟩ := by
  obtain ⟨fp',op⟩ := y
  obtain ⟨rfl,eq⟩ := Access.mk.inj eq
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

/-- An access of a unit is an event of its issue. -/
theorem in_unit (F : Cells.Full v win) {out : StepOut Loc} {us : List (Access Loc Nat .unit)} {o : AsyncOp} {g : E} {p : Nat} {b : Access Loc Nat .unit}
    (row : (runs t)[k]? = some out) (hu : out.unit[z]? = some us) (issue : Cells.Issue v t k z o g) (at_ : us[p]? = some b) :
    ∃ e y, v.name e = .unit t k z p ∧ G.ev e = .unit g y ∧ (⟨y.fp,y.op.mapR v.name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t k z)⟩ := by
  have at' : (out.unit[z]?).bind (·[p]?) = some b := by rw [hu]; exact at_
  obtain ⟨e,pos⟩ := F.total (.unit t k z p) (by simp only [Prog.evAt,row,Option.bind_some,at',Option.map_some]; rfl)
  obtain ⟨g',y,ev,iss,eq⟩ := Prog.unit_ev v.index.atName pos row at'
  obtain rfl := v.index.inj (iss.trans issue.1.symm)
  exact ⟨e,y,pos,ev,eq⟩

/-- And every event of the issue is an access of the unit. -/
theorem of_unit {out : StepOut Loc} {us : List (Access Loc Nat .unit)} {o : AsyncOp} {e g : E}
    (row : (runs t)[k]? = some out) (hu : out.unit[z]? = some us) (issue : Cells.Issue v t k z o g) (at_ : G.issueOf e = some g) :
    ∃ p b y, v.name e = .unit t k z p ∧ us[p]? = some b ∧ G.ev e = .unit g y ∧
      (⟨y.fp,y.op.mapR v.name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t k z)⟩ := by
  cases ev : G.ev e with
  | unit g' y =>
    simp only [Exec.issueOf,ev,Option.some.injEq] at at_
    subst g'
    obtain ⟨t',k',z',p,out',b,pos,row',hit,iss,eq⟩ := Prog.unit_name v.index.atName ev
    obtain ⟨rfl,rfl,_,rfl⟩ := Name.own.inj (iss.symm.trans issue.1)
    cases row.symm.trans row'
    rw [hu] at hit
    exact ⟨p,b,y,pos,hit,rfl,eq⟩
  | _ => simp [Exec.issueOf,ev] at at_

end Lachesis.Gemm.Result
