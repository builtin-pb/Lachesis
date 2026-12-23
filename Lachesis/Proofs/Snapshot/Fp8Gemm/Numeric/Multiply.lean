import Proofs.Snapshot.Fp8Gemm.Result.Chain
import Proofs.Snapshot.Fp8Gemm.Numeric.Sum
import Proofs.Kit.Value.Multiply

/-! # What number a multiply writes

An element of a multiply's result is the tensor cores' dot product of the 32 bytes read of its row of `A`, the 32 read of
its column of `B`, and the element of the accumulator it adds to. The unit's reads are told apart by their lengths and,
for the two halves of `B`, by the CTA they are performed in. -/
namespace Lachesis.Gemm.Numeric
open Front Project Flow Reader Iterations Prologue Result
open Lachesis.Numerics (operand_length)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} {t : Thread ℓ} {i k q z m : Nat}

/-- A path that is `link`'s, whatever way its number of terms is written. -/
theorem of_path {k : Nat} (hk : k = 32) {o : Option (List Nat → List Nat → (a b : {xs : List Nat // xs.length = k}) → Nat → Option Nat)}
    (path : HEq o (some (Numerics.dot ⟨.tc,Float.e4m3,Float.e4m3,Float.f32,32,Env.b300,none,false⟩ Numerics.blackwell))) :
    ∃ f, o = some f ∧ ∀ (A B : Nat → Nat) (x : Nat), f [] [] ⟨(List.range k).map A,operand_length⟩ ⟨(List.range k).map B,operand_length⟩ x =
      link ⟨(List.range 32).map A,operand_length⟩ ⟨(List.range 32).map B,operand_length⟩ x := by
  subst hk; cases path; exact ⟨_,rfl,fun _ _ _ => rfl⟩

theorem terms : MmaKind.f8f6f4.k = 32 ∧ MmaKind.f8f6f4.bits = 8 := by decide

/-- The multiply's arithmetic is the tensor cores' dot product on E4M3. -/
theorem arith_link (d a b : Nat) (acc : Bool) : ∃ f, (Defined.Mma.product d a b acc).arith Env.b300 = some f ∧ ∀ (A B : Nat → Nat) (x : Nat),
    f [] [] ⟨(List.range (Defined.Mma.product d a b acc).kind.k).map A,operand_length⟩ ⟨(List.range (Defined.Mma.product d a b acc).kind.k).map B,operand_length⟩ x =
      link ⟨(List.range 32).map A,operand_length⟩ ⟨(List.range 32).map B,operand_length⟩ x := by
  refine of_path (k := MmaKind.f8f6f4.k) terms.1 ?_
  dsimp [Mma.arith,Defined.Mma.product]
  rw [terms.1]
  rfl

/-- No lane of the result is masked. -/
theorem unmasked {r c : Nat} (hr : r < 128) (hc : c < 128) {d a b : Nat} {acc : Bool} :
    ((Defined.Mma.product (128*d) a b acc).cells 2 z)[128*r+c]? = some (r,c) := by
  rw [Cells.listed,range_flatMap_at (by intro; simp) hr hc]
  simp [hc]

/-- **An element that a multiply writes.** -/
theorem multiplied (F : Cells.Full v win) {w g : E} {dst : Nat} {shape : Nat × Nat} (wr : G.Writes w)
    (iss : G.Issued w g (.mma dst shape)) {r c : Nat} (hr : r < 128) (hc : c < 128) {A B : Nat → Nat} {x z : Nat}
    (rowA : ∃ y, G.SameUnit y w ∧ G.operand? y = some .src ∧ (G.fp y).length = 128*32 ∧ ∀ κ < 32, (G.rv y).part 8 (32*r+κ) = some (A κ))
    (colB : ∃ y, G.SameUnit y w ∧ G.operand? y = some .src ∧ (G.fp y).length = 64*32 ∧ G.ctaOf y % 2 = c/64 ∧
      ∀ κ < 32, (G.rv y).part 8 (32*(c%64)+κ) = some (B κ))
    (acc : (∀ y, G.SameUnit y w → G.operand? y ≠ some .acc) ∧ x = 0 ∨
      ∃ y, G.SameUnit y w ∧ G.operand? y = some .acc ∧ (G.rv y).part 32 (128*r+c) = some x)
    (sum : link ⟨(List.range 32).map A,operand_length⟩ ⟨(List.range 32).map B,operand_length⟩ x = some z) :
    (G.wv w).part 32 (128*r+c) = some z := by
  obtain ⟨t,k,q,W,i,s,step,two,lead,iw,issue⟩ := issued_step F iss
  have hr' := h.rank_lt t.1
  have even := lead.lead
  have go {z} (hz : z < 2) : route true (ℓ.clusters.rank t.1) z = ℓ.clusters.rank t.1+z := by simp only [route,ite_true]; omega
  -- the record: what it issues, its sides, its operands
  have row := List.getElem?_eq_getElem step.live
  obtain ⟨xa,xb,f,ss,⟨flag,op⟩,sides,_,_,units⟩ := Cells.multiplies v F.zero W.role (F.present t) W.lead step.within row
    (fun j lt => F.ready t (lt.trans step.live)) (F.real t row) (factor (slice s)) step.at_.pc
  obtain ⟨cs,run⟩ := Flow.took (i := (Mma.product (slice s)).instr) (g := none) (by rw [step.at_.pc]; exact (Mma.lines (slice s)).1) rfl (F.real t row).fault (F.real t row)
  obtain ⟨out,us,g',row₂,hu,issue₂,c₀,c₁,A',B₀,B₁,x₁,x₂,x₃,n,sides₂,⟨d,hd,rA⟩,r₀,r₁,acs,adds,list⟩ := step.unit F two
  cases row.symm.trans row₂
  cases sides.symm.trans sides₂
  obtain rfl := v.index.inj (issue₂.1.trans issue.1.symm)
  subst list
  -- each event of the unit is one of its accesses
  have events {y : E} (u : G.SameUnit y w) : ∃ p b y', (feeds A' .src x₁ :: feeds B₀ .src x₂ :: feeds B₁ .src x₃ ::
      (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 q) (i%4),.write .weak n⟩]))[p]? = some b ∧ v.name y = .unit t k q p ∧ G.ev y = .unit g' y' ∧
      (⟨y'.fp,y'.op.mapR v.name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t k q)⟩ := by
    obtain ⟨g₂,iy,iw₂⟩ := u
    obtain rfl := Option.some.inj (iw.symm.trans iw₂)
    obtain ⟨p,b,y',pos,hit,ev,eq⟩ := of_unit row₂ hu issue₂ iy
    exact ⟨p,b,y',hit,pos,ev,eq⟩
  have kind {y : E} {y' : Access Loc E .unit} {b : Access Loc Nat .unit} {o : AsyncOperand} (ev : G.ev y = .unit g' y')
      (eq : (⟨y'.fp,y'.op.mapR v.name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t k q)⟩) (is : G.operand? y = some o) : b.op.operand? = some o := by
    rw [← mapR_operand _ (Name.unit (L := Loc) t k q),← (Access.mk.inj eq).2,mapR_operand]
    simpa [Exec.operand?,Exec.acc?,ev] using is
  -- the unit's reads of the operands
  have homes {side : Side Loc} {d : Inputs.Matrix.Operand} {p : Nat} {fp : List Loc} {x : Val} {y : E} {z' : Nat} (hz : z' < 2) (hs : [c₀,c₁][z']? = some side)
      (rows : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 side (Inputs.Matrix.word (stageOf ℓ i s) (slice s) d) false (Inputs.Matrix.rows d) fp)
      (pos : v.name y = .unit t k q p) (ev : G.ev y = .unit g' ⟨fp,.read .weak (.feed .src) x⟩) :
      fp.length = Inputs.Matrix.rows d*32 ∧ G.ctaOf y % 2 = z' := by
    have small : route true (ℓ.clusters.rank t.1) z' < 4 := by rw [go hz]; omega
    obtain ⟨len,all,_⟩ := operand_bytes F step step.at_.words.1 pos issue₂ ev (x := ⟨route true (ℓ.clusters.rank t.1) z',small⟩)
      (by change route true _ z'/2 = _; rw [go hz]; omega) (side_maps (h := h) sides₂ hz hs) rows
    refine ⟨len,?_⟩
    rw [read_cta ev issue₂.2 (by rintro rfl; cases d <;> cases len) all]
    change ℓ.clusters.cta t.1 (route true (ℓ.clusters.rank t.1) z')%2 = z'
    rw [parity h,(h.member t.1.isLt small).2.1,go hz]
    omega
  have left : ∀ κ < 32, x₁.part 8 (32*r+κ) = some (A κ) := by
    obtain ⟨y,u,src,len,all⟩ := rowA
    obtain ⟨p,b,y',hit,pos,ev,eq⟩ := events u
    have o := kind ev eq src
    have half {fp : List Loc} {side : Side Loc} {x : Val} {z' : Nat} (hz : z' < 2) (hs : [c₀,c₁][z']? = some side)
        (rows : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 side (Inputs.Matrix.word (stageOf ℓ i s) (slice s) .B) false (Inputs.Matrix.rows .B) fp)
        (ev : G.ev y = .unit g' ⟨fp,.read .weak (.feed .src) x⟩) : False := by
      have := (homes hz hs rows pos ev).1
      rw [Exec.fp,ev] at len
      change fp.length = _ at len
      rw [len] at this
      exact absurd this (by decide)
    rcases p with _|_|_|p
    · cases hit
      rw [read_back eq] at ev
      have rv : G.rv y = x₁ := by simp [Exec.rv,Exec.acc?,ev,Op.rv?]
      rwa [rv] at all
    · cases hit
      rw [read_back eq] at ev
      exact (half (z' := 0) (by decide) rfl r₀ ev).elim
    · cases hit
      rw [read_back eq] at ev
      exact (half (z' := 1) (by decide) rfl r₁ ev).elim
    rcases adds with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rcases p with _|_|p <;> simp at hit <;> subst hit <;> cases o
  have right : ∃ fp y, (feeds A' .src x₁ :: feeds B₀ .src x₂ :: feeds B₁ .src x₃ ::
      (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 q) (i%4),.write .weak n⟩]))[1+c/64]? = some (feeds fp .src y) ∧
      ∀ κ < 32, y.part 8 (32*(c%64)+κ) = some (B κ) := by
    obtain ⟨y,u,src,len,cta,all⟩ := colB
    obtain ⟨p,b,y',hit,pos,ev,eq⟩ := events u
    have o := kind ev eq src
    have value {fp : List Loc} {x : Val} (ev : G.ev y = .unit g' ⟨fp,.read .weak (.feed .src) x⟩) : G.rv y = x := by simp [Exec.rv,Exec.acc?,ev,Op.rv?]
    rcases p with _|_|_|p
    · cases hit
      rw [read_back eq] at ev
      have := (homes (d := .A) two hd rA pos ev).1
      rw [Exec.fp,ev] at len
      change A'.length = _ at len
      rw [len] at this
      exact absurd this (by decide)
    · cases hit
      rw [read_back eq] at ev
      have := (homes (d := .B) (z' := 0) (by decide) rfl r₀ pos ev).2
      rw [cta] at this
      rw [value ev] at all
      exact ⟨_,_,by rw [this]; rfl,all⟩
    · cases hit
      rw [read_back eq] at ev
      have := (homes (d := .B) (z' := 1) (by decide) rfl r₁ pos ev).2
      rw [cta] at this
      rw [value ev] at all
      exact ⟨_,_,by rw [this]; rfl,all⟩
    rcases adds with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rcases p with _|_|p <;> simp at hit <;> subst hit <;> cases o
  -- the accumulator, and whether it is read
  have on := Option.some.inj (flag.symm.trans (step.flag F.real))
  have third : if s = 0 then x = 0 else ∃ (C : Val), acs = [feeds (Cells.slot (Cells.half ℓ t.1 q) (i%4)) .acc C] ∧ C.part 32 (128*r+c) = some x := by
    rcases adds with ⟨zero,rfl⟩|⟨some_,C,rfl⟩
    · rw [ite_eq_left zero]
      rcases acc with ⟨_,x0⟩|⟨y,u,is,_⟩
      · exact x0
      obtain ⟨p,b,y',hit,_,ev,eq⟩ := events u
      have o := kind ev eq is
      rcases p with _|_|_|_|p <;> simp at hit <;> subst hit <;> cases o
    rw [ite_eq_right some_]
    refine ⟨C,rfl,?_⟩
    rcases acc with ⟨none,_⟩|⟨y,u,is,part⟩
    · obtain ⟨y,_,ev⟩ := read_event F (p := 3) row₂ hu issue₂ rfl
      exact (none y ⟨g',by rw [Exec.issueOf,ev],iw⟩ (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?])).elim
    obtain ⟨p,b,y',hit,_,ev,eq⟩ := events u
    have o := kind ev eq is
    rcases p with _|_|_|_|_|p <;> simp at hit <;> subst hit <;> try cases o
    rw [read_back eq] at ev
    have rv : G.rv y = C := by simp [Exec.rv,Exec.acc?,ev,Op.rv?]
    rwa [rv] at part
  -- the write
  obtain ⟨n',value⟩ : ∃ p, (feeds A' .src x₁ :: feeds B₀ .src x₂ :: feeds B₁ .src x₃ ::
      (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 q) (i%4),.write .weak n⟩]))[p]? = some (⟨Cells.slot (Cells.half ℓ t.1 q) (i%4),.write .weak n⟩ : Access Loc Nat .unit) ∧ G.wv w = .num n := by
    obtain ⟨p,b,⟨fp,op'⟩,hit,_,ev,eq⟩ := events ⟨g',iw,iw⟩
    have wr' : op'.writes = true := by simpa [Exec.Writes,Exec.acc?,ev] using wr
    obtain ⟨_,eq⟩ := Access.mk.inj eq
    have wb : b.op.writes = true := by rw [← mapR_writes _ (Name.unit (L := Loc) t k q),← eq,mapR_writes]; exact wr'
    have last : b = ⟨Cells.slot (Cells.half ℓ t.1 q) (i%4),.write .weak n⟩ := by
      rcases adds with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rcases p with _|_|_|_|_|p <;> simp at hit <;> subst hit <;> first | rfl | cases wb
    subst last
    refine ⟨p,hit,?_⟩
    cases op' <;> simp [Op.mapR] at eq
    obtain ⟨_,rfl⟩ := eq
    simp [Exec.wv,Exec.acc?,ev]
  obtain ⟨last,value⟩ := value
  obtain ⟨fp,y,at_,right⟩ := right
  obtain ⟨θ,path,same⟩ := arith_link (128*(i%4)) xa xb (f != 0)
  rw [value]
  have width : (Defined.Mma.product (128*(i%4)) xa xb (f != 0)).n/[c₀,c₁].length = 64 := by simp [Defined.Mma.product]
  have per {V : Val} {l : Nat} {C : Nat → Nat} (all : ∀ κ < 32, V.part 8 (32*l+κ) = some (C κ)) :
      ∀ κ < MmaKind.f8f6f4.k, V.part MmaKind.f8f6f4.bits (MmaKind.f8f6f4.k*l+κ) = some (C κ) := by rw [terms.1,terms.2]; exact all
  have unit_ (p : Nat) : (((runs t)[k]'step.live).unit[q]?).bind (·[p]?) = (feeds A' .src x₁ :: feeds B₀ .src x₂ :: feeds B₁ .src x₃ ::
      (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 q) (i%4),.write .weak n⟩]))[p]? := by rw [hu]; rfl
  refine Mma.cell_side (x := Defined.Mma.product (128*(i%4)) xa xb (f != 0)) (a := A) (b := B) (c := x) (row := r) (col := c) sides₂ two op run
    (by change _ = some θ; rw [show (Prog.env (ℓ.prog program) t).arch = Env.b300 from h.arch]; exact path)
    (unmasked hr hc) rfl ((unit_ 0).trans rfl) (by rw [width]; exact (unit_ _).trans at_) ((unit_ _).trans last) (per left) (by rw [width]; exact per right) ?_ ((same _ _ _).trans sum)
  change if (f != 0) = true then _ else _
  rw [on]
  by_cases zero : s = 0
  · simpa [zero] using third
  rw [ite_eq_right zero] at third
  obtain ⟨C,rfl,part⟩ := third
  rw [ite_eq_right zero]
  exact ⟨C,_,.acc,(unit_ 3).trans rfl,part⟩

/-- A multiply writes cells of Tensor Memory only. -/
theorem multiplied_cells (F : Cells.Full v win) (w g : E) (dst : Nat) (shape : Nat × Nat) (wr : G.Writes w)
    (iss : G.Issued w g (.mma dst shape)) : ∀ l, G.In w l → ∃ u r c, l = .cell u r c := by
  intro l at_
  obtain ⟨_,_,_,_,_,_,step,two,_,iw,issue⟩ := issued_step F iss
  obtain ⟨_,_,ev⟩ := Result.written F step two issue iw wr
  rw [Exec.In,Exec.fp,ev] at at_
  obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp at_
  exact ⟨_,_,_,eq⟩

end Lachesis.Gemm.Numeric
