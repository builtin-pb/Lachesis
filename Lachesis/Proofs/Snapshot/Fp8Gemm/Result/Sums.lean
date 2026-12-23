import Proofs.Snapshot.Fp8Gemm.Result.Operand
import Proofs.Snapshot.Fp8Gemm.Result.Element
import Proofs.Snapshot.Fp8Gemm.Cells.Last

/-! # The running sums

The multiplies of a visit form a chain: each reads its accumulator as the one before it left it, so by induction the
`q`-th leaves the sum over `q` groups of 32 terms, and the visit's last over all `K`. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Prologue Defined.Tile
open Lachesis.Gemm.Output (spot)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} {t : Thread ℓ} {i j k k' q z m p : Nat} {e f g x y : E}

/-! ## The pair's CTAs -/

/-- The `z`-th CTA of a leader's pair, by its rank. -/
theorem half_rank (h : Host ℓ program a b c) (t : Thread ℓ) (lead : ℓ.clusters.rank t.1%2 = 0) (hz : z < 2) :
    Cells.half ℓ t.1 z = ℓ.clusters.cta t.1 (route true (ℓ.clusters.rank t.1) z) := by
  have hr := h.rank_lt t.1
  have go : route true (ℓ.clusters.rank t.1) z = ℓ.clusters.rank t.1+z := by simp only [route,ite_true]; omega
  rw [go]
  unfold Cells.half
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
  · rw [ite_eq_left lead]
    exact (Clusters.cta_rank h.admits.tiles t.1.isLt t.1.isLt rfl).symm
  rw [ite_eq_right (by omega)]
  unfold Grant.mate
  congr 1
  interval_cases ℓ.clusters.rank t.1 <;> simp_all

theorem half_inj (h : Host ℓ program a b c) (t : Thread ℓ) (lead : ℓ.clusters.rank t.1%2 = 0) {z z' : Nat} (hz : z < 2) (hz' : z' < 2)
    (eq : Cells.half ℓ t.1 z = Cells.half ℓ t.1 z') : z = z' := by
  have hr := h.rank_lt t.1
  rw [half_rank h t lead hz,half_rank h t lead hz'] at eq
  have ranks := congrArg ℓ.clusters.rank eq
  have go {z} (hz : z < 2) : route true (ℓ.clusters.rank t.1) z = ℓ.clusters.rank t.1+z := by simp only [route,ite_true]; omega
  rw [go hz,go hz',(h.member t.1.isLt (by omega)).2.1,(h.member t.1.isLt (by omega)).2.1] at ranks
  omega

/-- A CTA's number and its rank are even together. -/
theorem parity (h : Host ℓ program a b c) (u : Nat) : u%2 = ℓ.clusters.rank u%2 := by
  have s := congrArg Prod.fst (spot_rank h u)
  have even : ℓ.grid.1%2 = 0 := by rw [h.grid]; unfold hostGrid; split <;> simp only <;> omega
  change u%ℓ.grid.1%2 = _ at s
  rwa [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even)] at s

/-- The two halves of a pair work on the same columns, and a CTA's rows are its own rank's. -/
theorem mine_col (h : Host ℓ program a b c) {u u' : Nat} (same : ℓ.clusters.rank u/2 = ℓ.clusters.rank u'/2) (n o : Nat) :
    (mine ℓ u n o).2 = (mine ℓ u' n o).2 := by
  unfold mine Output.tile
  rw [spot_rank h u,spot_rank h u']
  split <;> simp only [same]

/-! ## One write a unit -/

theorem mapR_writes {R S : Type} {p : Perf} (op : Op R p) (f : R → S) : (op.mapR f).writes = op.writes := by cases op <;> rfl

/-- The write of a unit is its last access, of the whole accumulator. -/
theorem written (F : Cells.Full v win) {w : Mma.Worker v win t} (s : Step w i q k) (hz : z < 2)
    (issue : Cells.Issue v t k z (.mma (128*(i%4)) (256,128)) g) (at_ : G.issueOf e = some g) (wr : G.Writes e) :
    v.name e = .unit t k z (if q = 0 then 3 else 4) ∧ ∃ n : Nat, G.ev e = .unit g ⟨Cells.slot (Cells.half ℓ t.1 z) (i%4),.write .weak n⟩ := by
  obtain ⟨out,us,g',row,hu,issue',_,_,_,_,_,_,_,_,n,_,_,_,_,acs,adds,rfl⟩ := s.unit F hz
  obtain ⟨p,b,⟨fp,op⟩,pos,hit,ev,eq⟩ := of_unit row hu issue at_
  have wr' : op.writes = true := by simpa [Exec.Writes,Exec.acc?,ev] using wr
  obtain ⟨rfl,eq⟩ := Access.mk.inj eq
  have wb : b.op.writes = true := by rw [← mapR_writes _ (Name.unit (L := Loc) t k z),← eq,mapR_writes]; exact wr'
  have last : p = (if q = 0 then 3 else 4) ∧ b = ⟨Cells.slot (Cells.half ℓ t.1 z) (i%4),.write .weak n⟩ := by
    rcases adds with ⟨q0,rfl⟩|⟨q0,xx,rfl⟩
    · rw [ite_eq_left q0]
      rcases p with _|_|_|_|p <;> simp at hit <;> subst hit <;> first | exact ⟨rfl,rfl⟩ | cases wb
    rw [ite_eq_right q0]
    rcases p with _|_|_|_|_|p <;> simp at hit <;> subst hit <;> first | exact ⟨rfl,rfl⟩ | cases wb
  obtain ⟨rfl,rfl⟩ := last
  refine ⟨pos,n,?_⟩
  rw [ev]
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rfl

/-- **A multiply that adds reads its accumulator from the one before it.** -/
theorem acc_source (F : Cells.Full v win) {u : Fin ℓ.nctas} {w : Mma.Worker v win t} (lead : Cells.Leads ℓ u t) (yes : won win t = true) (hz : z < 2)
    (here : Cells.half ℓ t.1 z = u) (s : Step w i q k) (s' : Step w i (q+1) k') {n : Nat} {b : Val} {f' : E}
    (issue : Cells.Issue v t k z (.mma (128*(i%4)) (256,128)) f) (evx : G.ev x = .unit f ⟨Cells.slot u (i%4),.write .weak n⟩)
    (issue' : Cells.Issue v t k' z (.mma (128*(i%4)) (256,128)) f') (evy : G.ev y = .unit f' ⟨Cells.slot u (i%4),.read .weak (.feed .acc) b⟩)
    {l : Loc} (hl : l ∈ Cells.slot u (i%4)) : G.rf x l y := by
  obtain ⟨row,col,rfl⟩ : ∃ row col, l = .cell u row col := by
    simp only [Cells.slot,rectangle,List.mem_flatMap,List.mem_map] at hl
    obtain ⟨_,_,_,_,rfl⟩ := hl; exact ⟨_,_,rfl⟩
  obtain ⟨_,low,turn⟩ := Cells.in_slot.mp hl
  have event {q k} (s : Step w i q k) : Cells.Event v t (line (slice q)) i k := ⟨s.within,s.live,s.at_.pc⟩
  have site (q) : line (slice q) ∈ Defined.Mma.factors.map (·.1) := List.mem_map.mpr ⟨_,factor (slice q),rfl⟩
  have lt := s.order s' (Nat.lt_succ_self q)
  have accx : Cells.Acc v win u row col ((2*i+1 : Nat) : WithTop Nat) x := .mul lead yes (event s) (site q) hz here turn.symm issue evx rfl (.inl ⟨n,rfl⟩)
  have accy : Cells.Acc v win u row col ((2*i+1 : Nat) : WithTop Nat) y := .mul lead yes (event s') (site (q+1)) hz here turn.symm issue' evy rfl
    (.inr ⟨⟨b,rfl⟩,fun f hf pc => by
      have flag := s'.flag F.real
      rw [ite_eq_right (Nat.succ_ne_zero q)] at flag
      have : f.2.2.2.2.2 = (Mma.product (slice (q+1))).cond := by
        generalize slice (q+1) = j at pc
        simp only [Defined.Mma.factors,List.mem_cons,List.not_mem_nil,or_false] at hf
        fin_cases j <;> rcases hf with rfl|rfl|rfl|rfl <;> first | rfl | (revert pc; decide)
      rw [this,flag]; decide⟩)
  have inX : G.In x (.cell u row col) := by rw [Exec.In,Exec.fp,evx]; exact hl
  have inY : G.In y (.cell u row col) := by rw [Exec.In,Exec.fp,evy]; exact hl
  have ix : G.issueOf x = some f := by rw [Exec.issueOf,evx]
  have iy : G.issueOf y = some f' := by rw [Exec.issueOf,evy]
  have ox : G.operand? x = none := by simp [Exec.operand?,Exec.acc?,evx,Op.operand?]
  have oy : G.operand? y = some .acc := by simp [Exec.operand?,Exec.acc?,evy,Op.operand?]
  have wx : G.Writes x := by simp [Exec.Writes,Exec.acc?,evx,Op.writes]
  have rd : G.Reads y := by rw [Exec.Reads,Exec.acc?,evy]; rfl
  have nw : ¬G.Writes y := by simp [Exec.Writes,Exec.acc?,evy,Op.writes]
  have nc : ¬G.IsNc y := by simp [Exec.IsNc,evy]
  have ne_of {w' : E} (wr : G.Writes w') : w' ≠ y := by rintro rfl; exact nw wr
  have T := Cells.turns F (u := u) (row := row) (col := col)
  obtain ⟨_,ix',_,px⟩ := T.inside ⟨accx,inX⟩
  have go : G.Cause x y := (Cells.piped issue issue' ix iy lt (.inl ⟨ox,.inr oy⟩)).on_cell inX inY (Cells.spaced v) (ne_of wx) px (by rw [oy]; nofun)
  obtain ⟨w',rf⟩ := v.admitted.wf.rf_total y _ rd inY
  obtain ⟨ww,_,inW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have late (before : G.Cause w' x) (ne : w' ≠ x) : False :=
    v.admitted.no_read_overwritten rf nc wx inX ne.symm (ne_of wx) go (v.admitted.co_of_cause ww wx ⟨_,inW,inX⟩ ne before)
  by_cases init : G.IsInit w'
  · exact (v.admitted.no_read_init rf nc init wx inX ix' (ne_of wx) go).elim
  obtain ⟨n',aw,_⟩ := T.cover inW (.inr ww) init
  have after (lt : ((2*i+1 : Nat) : WithTop Nat) < n') : False :=
    v.admitted.not_cause_rf rf nc (T.before lt ⟨accy,inY⟩ ⟨aw,inW⟩ (.inr ww) (ne_of ww).symm)
  have early (lt : n' < ((2*i+1 : Nat) : WithTop Nat)) (ne : w' ≠ x) : False := late (T.before lt ⟨aw,inW⟩ ⟨accx,inX⟩ (.inl ww) ne) ne
  cases aw with
  | grant pair even zero live line name evw =>
    exact (early (by exact_mod_cast Nat.succ_pos _) (by rintro rfl; simp [Exec.issueOf,evw] at ix)).elim
  | load _ _ _ _ _ _ _ evw => simp [Exec.Writes,Exec.acc?,evw,Op.writes] at ww
  | free cta' zero live line name evw => exact (after (WithTop.coe_lt_top _)).elim
  | @mul t' p' i' k₂ z' _ f₂ y' lead' yes' at' site' two here' turn' issueW evw fp kind =>
    have iw : G.issueOf w' = some f₂ := by rw [Exec.issueOf,evw]
    obtain rfl := Cells.leads_same h lead lead' yes yes'
    have write := (Cells.operand evw (kind.imp_right And.left)).resolve_right fun o => o.2 ww
    rcases Nat.lt_trichotomy i' i with lt'|rfl|gt
    · refine (early (Cells.lift_lt.mpr (by omega)) ?_).elim
      rintro rfl
      obtain rfl := Option.some.inj (iw.symm.trans ix)
      obtain rfl := (Name.own.inj (issueW.1.symm.trans issue.1)).2.1
      exact lt'.ne (at'.visit.unique v s.within)
    · obtain ⟨j₂,rfl⟩ : ∃ j₂, p' = line j₂ := by
        simp only [Defined.Mma.factors,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site'
        rcases site' with rfl|rfl|rfl|rfl
        exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩]
      obtain ⟨q₂,_,s₂⟩ := stepped w at'.visit at'.live at'.line
      obtain rfl := half_inj h t lead.lead hz two (here.trans here'.symm)
      have p' := (T.inside ⟨.mul lead' yes' at' site' two here' turn' issueW evw fp kind,inW⟩).2.2.2
      have sameX (e : q₂ = q) : w' = x := by
        subst e
        obtain rfl := s₂.unique s
        obtain rfl := v.index.inj (issueW.1.trans issue.1.symm)
        exact v.index.inj ((written F s₂ hz issueW iw ww).1.trans (written F s₂ hz issue ix wx).1.symm)
      rcases Nat.lt_trichotomy q₂ q with lt₂|rfl|gt₂
      · exact (late ((Cells.piped issueW issue iw ix (s₂.order s lt₂) (.inl ⟨write.1,.inl ox⟩)).on_cell inW inX (Cells.spaced v)
          (by rintro rfl
              obtain rfl := Option.some.inj (iw.symm.trans ix)
              have := (Name.own.inj (issueW.1.symm.trans issue.1)).2.1
              exact (s₂.order s lt₂).ne this) p' px)
          (by rintro rfl
              obtain rfl := Option.some.inj (iw.symm.trans ix)
              have := (Name.own.inj (issueW.1.symm.trans issue.1)).2.1
              exact (s₂.order s lt₂).ne this)).elim
      · exact sameX rfl ▸ rf
      rcases Nat.eq_or_lt_of_le (show q+1 ≤ q₂ from gt₂) with rfl|gt₂
      · obtain rfl := s₂.unique s'
        obtain rfl := v.index.inj (issueW.1.trans issue'.1.symm)
        obtain ⟨n₂,ev₂⟩ := (written F s₂ hz issueW iw ww).2
        exact (v.admitted.noThinAir y (.tail (.single (.inr (.inl ⟨⟨_,iy,iw⟩,nw,ww⟩)))
          (.inr (.inr ⟨_,rf⟩)))).elim
      exact (v.admitted.not_cause_rf rf nc ((Cells.piped issue' issueW iy iw (s'.order s₂ gt₂) (.inr ⟨oy,write.1⟩)).on_cell inY inW (Cells.spaced v)
        (ne_of ww).symm (by rw [oy]; nofun) p')).elim
    exact (after (Cells.lift_lt.mpr (by omega))).elim

end Lachesis.Gemm.Result
