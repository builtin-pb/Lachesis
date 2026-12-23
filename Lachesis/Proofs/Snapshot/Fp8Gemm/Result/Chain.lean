import Proofs.Snapshot.Fp8Gemm.Result.Sums

/-! # The multiplies of a visit sum its block -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Prologue Defined.Tile
open Lachesis.Gemm.Output (spot)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} {t : Thread ℓ} {i j k k' q z m p : Nat} {e f g x y : E}

include h in
/-- Each side of a paired multiply names the shared memory of its CTA. -/
theorem side_maps {ss : List (Side Loc)} (hs : (Prog.env (ℓ.prog program) t).sides = some ss) {side : Side Loc} (hz : z < 2) (at_ : ss[z]? = some side) (n : Nat) :
    side.sh n = ((Prog.env (ℓ.prog program) t).mapa n (route true (ℓ.clusters.rank t.1) z)).map (.cluster,·) := by
  have size : PTX.vol ℓ.cluster ≤ 32 := by rw [h.cluster]; decide
  change (ℓ.env program t.1 t.2).sides = _ at hs
  simp only [Env.sides,Exist.Cluster.paired_env layout.paired,Lachesis.Project.windowRank h.admits.tiles size,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.some.injEq] at hs
  subst hs
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> cases at_ <;> rfl

theorem slot_length (u m : Nat) : (Cells.slot u m).length = 128*128 := by
  simp [Cells.slot,rectangle,List.length_flatMap]

theorem mapR_operand {R S : Type} {p : Perf} (op : Op R p) (f : R → S) : (op.mapR f).operand? = op.operand? := by
  cases op with
  | read _ u _ => cases u <;> rfl
  | _ => rfl

/-- A read of shared memory by a unit is performed in the CTA it reads. -/
theorem read_cta {fp : List Loc} {op : Op E .unit} {x : Ev Loc} {u : Nat} (ev : G.ev e = .unit g ⟨fp,op⟩) (own : G.ev g = .own t (t,k) 0 x)
    (some_ : fp ≠ []) (homes : ∀ l ∈ fp, G.space l = .shared ∧ G.home l = u) : G.ctaOf e = u := by
  obtain ⟨l,ls,rfl⟩ := List.exists_cons_of_ne_nil some_
  have one := homes l List.mem_cons_self
  simp [Exec.ctaOf,Exec.thOf,ev,own,one.1,one.2]

/-- The event of an operand's read. -/
theorem read_event (F : Cells.Full v win) {out : StepOut Loc} {us : List (Access Loc Nat .unit)} {o : AsyncOp} {fp : List Loc} {r : AsyncOperand} {x : Val}
    (row : (runs t)[k]? = some out) (hu : out.unit[z]? = some us) (issue : Cells.Issue v t k z o g) (at_ : us[p]? = some (feeds fp r x)) :
    ∃ e, v.name e = .unit t k z p ∧ G.ev e = .unit g ⟨fp,.read .weak (.feed r) x⟩ := by
  obtain ⟨e,y,pos,ev,eq⟩ := in_unit F row hu issue at_
  exact ⟨e,pos,read_back eq ▸ ev⟩

/-- **The `q + 1`-th multiply of a visit leaves in each CTA of its pair the running sum over `q + 1` groups** of the half
tile that CTA works on. -/
theorem chain (F : Cells.Full v win) {u : Fin ℓ.nctas} {w : Mma.Worker v win t} (lead : Cells.Leads ℓ u t) (yes : won win t = true) (hz : z < 2)
    (here : Cells.half ℓ t.1 z = u) (s : Step w i q k) (issue : Cells.Issue v t k z (.mma (128*(i%4)) (256,128)) g)
    (ie : G.issueOf e = some g) (we : G.Writes e) :
    Summed ℓ program G (mine ℓ u (site v t i).1 (site v t i).2).1 (mine ℓ u (site v t i).1 (site v t i).2).2 (q+1) e := by
  induction q using Nat.strong_induction_on generalizing k g e with
  | _ q ih =>
  have hr := h.rank_lt t.1
  have even := lead.lead
  obtain ⟨name,n,ev⟩ := written F s hz issue ie we
  obtain ⟨out,us,g',row,hu,issue',c₀,c₁,A,B₀,B₁,xa,x₀,x₁,n',sides,⟨d,hd,rowA⟩,row₀,row₁,acs,adds,rfl⟩ := s.unit F hz
  obtain rfl := v.index.inj (issue'.1.trans issue.1.symm)
  have fpe : G.fp e = Cells.slot u (i%4) := by rw [Exec.fp,ev,here]
  have go {z} (hz : z < 2) : route true (ℓ.clusters.rank t.1) z = ℓ.clusters.rank t.1+z := by simp only [route,ite_true]; omega
  have uz : ℓ.clusters.cta t.1 (route true (ℓ.clusters.rank t.1) z) = u := by rw [← half_rank h t even hz,here]
  have unit_ {y : E} {op : Access Loc E .unit} (ev : G.ev y = .unit g' op) : G.SameUnit y e := ⟨g',by rw [Exec.issueOf,ev],ie⟩
  have src {y : E} {fp : List Loc} {r : AsyncOperand} {x : Val} (ev : G.ev y = .unit g' ⟨fp,.read .weak (.feed r) x⟩) : G.operand? y = some r := by
    simp [Exec.operand?,Exec.acc?,ev,Op.operand?]
  rw [Summed]
  refine ⟨we,by rw [fpe,slot_length],⟨g',_,_,⟨ie,by rw [Exec.asyncOp,issue.2]⟩,?_⟩,?_,fun (x : Nat) (hx : x < 2) => ?_,?_⟩
  · obtain ⟨C,works,corner⟩ := (Full.out F).worksAt w.role s.within s.live.le
    rw [cluster_block corner u]
    exact given F w.role ⟨s.within,s.live,s.at_.pc⟩ works issue.2
  · -- the rows of `A`
    obtain ⟨y,pos,evy⟩ := read_event F (p := 0) row hu issue' rfl
    obtain ⟨len,_,all⟩ := operand_bytes F s yes pos issue' evy (d := .A) (x := ⟨route true (ℓ.clusters.rank t.1) z,by rw [go hz]; omega⟩)
      (by change route true _ z/2 = _; rw [go hz]; omega) (side_maps (h := h) sides hz hd) rowA
    refine ⟨y,unit_ evy,src evy,by rw [Exec.fp,evy]; exact len,fun r hr κ hκ => ?_⟩
    have := all r hr κ hκ
    simp only [uz] at this
    exact this
  · -- the columns of `B` in the pair's `x`-th CTA
    have at_ : ∃ B x₂ side, [c₀,c₁][x]? = some side ∧ MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 side (Inputs.Matrix.word (stageOf ℓ i q) (slice q) .B) false 64 B ∧
        (feeds A .src xa :: feeds B₀ .src x₀ :: feeds B₁ .src x₁ :: (acs ++ [⟨Cells.slot (Cells.half ℓ t.1 z) (i%4),.write .weak n'⟩]))[x+1]? = some (feeds B .src x₂) := by
      rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
      · exact ⟨_,_,_,rfl,row₀,rfl⟩
      exact ⟨_,_,_,rfl,row₁,rfl⟩
    obtain ⟨B,x₂,side,hs,rows,at_⟩ := at_
    obtain ⟨y,pos,evy⟩ := read_event F row hu issue' at_
    have small : route true (ℓ.clusters.rank t.1) x < 4 := by rw [go hx]; omega
    obtain ⟨len,homes,all⟩ := operand_bytes F s yes pos issue' evy (d := .B) (x := ⟨route true (ℓ.clusters.rank t.1) x,small⟩)
      (by change route true _ x/2 = _; rw [go hx]; omega) (side_maps (h := h) sides hx hs) rows
    have rank := (h.member t.1.isLt small).2.1
    have odd : route true (ℓ.clusters.rank t.1) x%2 = x := by rw [go hx]; omega
    refine ⟨y,unit_ evy,src evy,by rw [Exec.fp,evy]; exact len,?_,fun r hr κ hκ => ?_⟩
    · rw [read_cta evy issue'.2 (by rintro rfl; cases len) homes]
      change ℓ.clusters.cta t.1 (route true (ℓ.clusters.rank t.1) x)%2 = x
      rw [parity h,rank,odd]
    have := all r hr κ hκ
    simp only [lineEntry,odd] at this
    rwa [mine_col h (u' := u) (by
      rw [rank,← uz,(h.member t.1.isLt (by rw [go hz]; omega)).2.1,go hx,go hz]; omega)] at this
  by_cases q0 : q = 0
  · rw [ite_eq_left q0]
    rintro y ⟨g₂,iy,ie'⟩ bad
    obtain rfl := Option.some.inj (ie.symm.trans ie')
    obtain ⟨p,b,⟨fp,op⟩,_,hit,evy,eq⟩ := of_unit row hu issue' iy
    obtain rfl := (adds.resolve_right fun a => a.1 q0).2
    have kind : b.op.operand? = some .acc := by
      rw [← mapR_operand _ (Name.unit (L := Loc) t k z),← (Access.mk.inj eq).2,mapR_operand]
      simpa [Exec.operand?,Exec.acc?,evy] using bad
    rcases p with _|_|_|_|p <;> simp at hit <;> subst hit <;> cases kind
  rw [ite_eq_right q0]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q0
  obtain ⟨_,x₃,rfl⟩ := adds.resolve_left fun a => q0 a.1
  obtain ⟨y,_,evy⟩ := read_event F (p := 3) row hu issue' rfl
  obtain ⟨k₀,s₀⟩ := s.before yes
  obtain ⟨out₀,us₀,g₀,row₀',hu₀,issue₀,_,_,_,_,_,_,_,_,n₁,_,_,_,_,acs₀,_,list₀⟩ := s₀.unit F hz
  have top : us₀[acs₀.length+3]? = some ⟨Cells.slot (Cells.half ℓ t.1 z) (i%4),.write .weak n₁⟩ := by
    rw [list₀]; simp only [List.getElem?_cons_succ]; simp
  obtain ⟨e₀,⟨fp₀,op₀⟩,_,ev₀,eq₀⟩ := in_unit F row₀' hu₀ issue₀ top
  have i₀ : G.issueOf e₀ = some g₀ := by rw [Exec.issueOf,ev₀]
  have w₀ : G.Writes e₀ := by
    have : op₀.writes = true := by rw [← mapR_writes _ v.name,(Access.mk.inj eq₀).2]; rfl
    simpa [Exec.Writes,Exec.acc?,ev₀] using this
  obtain ⟨_,n₀,ev₀'⟩ := written F s₀ hz issue₀ i₀ w₀
  rw [here] at evy ev₀'
  have fp₀ : G.fp e₀ = Cells.slot u (i%4) := by rw [Exec.fp,ev₀']
  have fpy : G.fp y = Cells.slot u (i%4) := by rw [Exec.fp,evy]
  exact ⟨y,e₀,unit_ evy,src evy,ih q (Nat.lt_succ_self q) s₀ issue₀ i₀ w₀,fpy.trans fpe.symm,fp₀.trans fpe.symm,
    fun l hl => acc_source F lead yes hz here s₀ s issue₀ ev₀' issue' evy (by rwa [Exec.In,fpy] at hl)⟩

end Lachesis.Gemm.Result
