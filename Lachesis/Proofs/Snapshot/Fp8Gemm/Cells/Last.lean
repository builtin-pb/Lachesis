import Proofs.Snapshot.Fp8Gemm.Cells.Fill

/-! # A load reads what the visit's last multiply wrote

Every other write of the cell comes before that multiply's or after the load. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Grant Named

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem last_path : under chosen 985 1013 = true := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {u : Fin ℓ.nctas} {row col : Nat} {t : Thread ℓ} {i j k p : Nat} {x y e f g : E}
include F

/-- The last multiply of a visit: the elected lane is at none after it before the commit. -/
structure Final (v : View h runs G) (win : Nat → Nat → Fin 32) (u : Fin ℓ.nctas) (m : Thread ℓ) (i j : Nat) : Prop where
  lead : Leads ℓ u m
  won : Prologue.won win m = true
  here : Event v m 985 i j
  after : ∀ {p k}, Event v m p i k → p ∈ Defined.Mma.factors.map (·.1) → k ≤ j

theorem final (lead : Leads ℓ u t) (yes : won win t = true) (com : Event v t 1013 i k) : ∃ j < k, Final v win u t i j := by
  obtain ⟨j,before,en,_,all,_⟩ := (elects (F.present t) F.real F.elec yes).entered (by rw [v.start]; rfl) (F.real t) last_path com.live
    (by simp only [Region.span,com.line]; decide)
  have pc : ((v.run t).st j).pc = 985 := by simpa [Region.span] using en
  have role := multiplier lead.warp
  have low : v.head t i ≤ j := by
    by_contra! early
    have := all _ early com.visit.lo
    rw [(v.header t role com.visit.bound (com.visit.lo.trans com.live.le)).1] at this
    revert this; decide
  refine ⟨j,before,lead,yes,⟨⟨com.visit.bound,low,before.trans com.visit.hi⟩,before.trans com.live,pc⟩,fun {p k'} ev site => ?_⟩
  by_contra! late
  have := all k' late (ev.ahead com role (small_mul site) tails.1).le
  rw [ev.line] at this
  simp only [Defined.Mma.factors,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site
  simp [Region.span] at this
  omega

/-- **A load of visit `i` reads its cell from the visit's last multiply.** -/
theorem load_source {l : Loc} {z : Val} (cta : t.1 = u) (four : 4 ≤ t.2.val/32) (at_ : Event v t p i k) (site : p ∈ Defined.Output.strips.map (·.1))
    (low : row < 128) (turn : i % 4 = col / 128) (issue : Issue v t k 0 .tcLd g) (ev : G.ev e = .unit g ⟨[.cell u row col],.read .weak (.feed .tmem) z⟩) :
    ∃ m j w q f, ∃ n : Nat, Final v win u m i j ∧ G.rf w (.cell u row col) e ∧ G.Writes w ∧ half ℓ m.1 q = u ∧ q < 2 ∧
      Issue v m j q (.mma (128*(i%4)) (256,128)) f ∧ G.issueOf w = some f ∧ G.fp w = slot u (i%4) ∧ G.wv w = .num n := by
  have acc : Acc v win u row col ((2*i+2 : Nat) : WithTop Nat) e := .load cta four at_ site low turn issue ev
  have inE : G.In e (.cell u row col) := by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton.2 rfl
  have rd : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have nc : ¬G.IsNc e := by simp [Exec.IsNc,ev]
  have ne_of {w : E} (wr : G.Writes w) : w ≠ e := by rintro rfl; simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  obtain ⟨_,fence,_⟩ := start_load F four at_ site issue rfl ev (by rw [Exec.obj,Exec.acc?,ev]; rfl)
  obtain ⟨m,_,_,_,lead,yes,com,_⟩ := received F four fence
  rw [cta] at lead
  obtain ⟨j,_,fin⟩ := final F lead yes com
  obtain ⟨x,g',acc',inX,wx,real,q',_,_,issue',ix,ox⟩ := writes F (row := row) (col := col) lead yes fin.here (by decide) turn low
  have T := turns F (u := u) (row := row) (col := col)
  have go : G.Cause x e := T.before (lift_lt.mpr (by omega)) ⟨acc',inX⟩ ⟨acc,inE⟩ (.inl wx) (ne_of wx)
  obtain ⟨_,ix',_,px⟩ := T.inside ⟨acc',inX⟩
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total e _ rd inE
  obtain ⟨ww,_,inW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have late {w' : E} (same : w' = w) (before : G.Cause w' x) (ne : w' ≠ x) : False := by
    subst same
    exact v.admitted.no_read_overwritten rf nc wx inX ne.symm (ne_of wx) go (v.admitted.co_of_cause ww wx ⟨_,inW,inX⟩ ne before)
  by_cases init : G.IsInit w
  · exact (v.admitted.no_read_init rf nc init wx inX ix' (ne_of wx) go).elim
  obtain ⟨n,aw,_⟩ := T.cover inW (.inr ww) init
  have nw : G.IsMemOp w := .inr ww
  have after {n' : WithTop Nat} (aw' : Acc v win u row col n' w) (lt : ((2*i+2 : Nat) : WithTop Nat) < n') : False :=
    v.admitted.not_cause_rf rf nc (T.before lt ⟨acc,inE⟩ ⟨aw',inW⟩ (.inr ww) (ne_of ww).symm)
  -- a write that issued nothing, or in another record, is not the last multiply's
  cases aw with
  | grant pair even zero live line name evw =>
    have ne : w ≠ x := by rintro rfl; simp [Exec.issueOf,evw] at ix
    exact (late rfl (T.before (by exact_mod_cast Nat.succ_pos _) ⟨.grant pair even zero live line name evw,inW⟩ ⟨acc',inX⟩ (.inl ww) ne) ne).elim
  | load _ _ _ _ _ _ _ evw => simp [Exec.Writes,Exec.acc?,evw,Op.writes] at ww
  | free cta' zero live line name evw => exact (after (.free cta' zero live line name evw) (WithTop.coe_lt_top _)).elim
  | @mul t' p' i' k' q'' _ f y lead' yes' at' site' two here turn' issueW evw fp kind =>
    have iw : G.issueOf w = some f := by rw [Exec.issueOf,evw]
    obtain rfl := leads_same h lead lead' yes yes'
    have apart (ne : k' ≠ j) : w ≠ x := by
      rintro rfl
      obtain rfl := Option.some.inj (iw.symm.trans ix)
      exact ne (Name.own.inj (issueW.1.symm.trans issue'.1)).2.1
    rcases Nat.lt_trichotomy i' i with lt|rfl|gt
    · have ne := apart (by rintro rfl; exact lt.ne (at'.visit.unique v fin.here.visit))
      exact (late rfl (T.before (lift_lt.mpr (by omega)) ⟨.mul lead' yes' at' site' two here turn' issueW evw fp kind,inW⟩ ⟨acc',inX⟩ (.inl ww) ne) ne).elim
    · have write := (operand evw (kind.imp_right And.left)).resolve_right fun o => o.2 ww
      have value : ∃ n : Nat, G.wv w = .num n := by
        rcases kind with ⟨n,op⟩|⟨⟨_,op⟩,_⟩
        · exact ⟨n,by simp [Exec.wv,Exec.acc?,evw,op]⟩
        simp [Exec.Writes,Exec.acc?,evw,op,Op.writes] at ww
      obtain ⟨n,value⟩ := value
      rcases (fin.after at' site').eq_or_lt with rfl|lt
      · exact ⟨_,_,w,q'',f,n,fin,rf,ww,here,two,issueW,iw,by rw [Exec.fp,evw]; exact fp,value⟩
      have ne := apart lt.ne
      have before := (piped issueW issue' iw ix lt (.inl ⟨write.1,.inl ox⟩)).on_cell inW inX (spaced v) ne
        (by rw [write.1]; nofun) px
      exact (late rfl before ne).elim
    exact (after (.mul lead' yes' at' site' two here turn' issueW evw fp kind) (lift_lt.mpr (by omega))).elim

end Lachesis.Gemm.Cells
