import Proofs.Snapshot.Fp8Gemm.Sound
import Proofs.Snapshot.Fp8Gemm.Valid.Values

/-! # What a cell of Tensor Memory holds

A cell holds no allocation's state before its grant and after its free, and data or leftover contents between them. Every
multiply, load and free of a cell follows its grant, and precedes its free. -/
namespace Lachesis.Gemm.Valid
open Front Project Flow Warp Grant Cells

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {u : Fin ℓ.nctas} {row col : Nat} {x : Thread ℓ} {k : Nat} {w e f g : E}

include F

/-- A lane of the MMA warp past the allocation has had its pair's grant. -/
theorem grant_for (warp : x.2.val/32 = 0) (live : k < (runs x).length) (lo : 814 < ((v.run x).st k).pc) (hi : ((v.run x).st k).pc ≤ 1081) :
    ∃ (t : Thread ℓ) (j : Nat) (g : E) (y : Val), (x.1 = t.1 ∨ x.1.val = mate ℓ t.1) ∧ ℓ.clusters.rank t.1 % 2 = 0 ∧ t.2.val = 0 ∧
      j < (runs t).length ∧ ((v.run t).st j).pc = 813 ∧ v.name g = .own t j 4 0 ∧
      G.ev g = .own t (t,j) 4 (.acc ⟨cells t.1 ++ cells (mate ℓ t.1),.rmw .weak (.alloc 0 16) none y⟩) := by
  obtain ⟨n,lt,site,_,_⟩ := Interval.source (v.run x) after_sync (by rw [v.start]; rfl) live.le lo hi
  have row := List.getElem?_eq_getElem (lt.trans live)
  have good := F.real x row
  have line : program.body[((v.run x).st n).pc]? = some (none,.barWarp (.imm Lachesis.full)) := by rw [site]; exact Iterations.Mma.syncWarp
  obtain ⟨mt,eq,_⟩ := Rejoin.record (Flow.took line rfl good.fault good) (.inr ((F.real x).clean _ (by omega)))
  obtain ⟨z,pos,_⟩ := emitted F.total row (st := 1) (n := 0) (by rw [eq]; rfl)
  let s : Thread ℓ := (x.1,⟨0,by rw [Scheduler.threads h]; decide⟩)
  obtain ⟨n',_,_,pc',live',_⟩ := Rejoin.seen v.run v.index v.issued v.met v.admitted
    (by rw [Scheduler.threads h]) (t := x) (s := s) rfl (by rw [warp]; simp [s]) line pos
  obtain ⟨t,j,zero,even,pair,pc,go,lj,_⟩ := granter v (Full.whole F) (Full.opened F) (t' := s) rfl live' (by omega) (by omega)
  have row := List.getElem?_eq_getElem lj
  have good := F.real t row
  rcases clean v (Full.whole F) row (run_grant v row pc good) pc with ⟨_,bad⟩|⟨mt,mid,w,given,eq,_⟩
  · rw [bad] at go; change ((v.run t).st j).pc = 814 at go; omega
  rw [zero,ite_eq_left (by rfl)] at given
  cases given with
  | @even _ _ y _ _ more tail =>
    obtain ⟨g,name,ev⟩ := emitted F.total row (st := 4) (n := 0) (by rw [eq]; rfl)
    exact ⟨t,j,g,_,pair,even,zero,lj,pc,name,ev⟩
  | odd odd => omega

omit F in
/-- The footprint of a thread's access. -/
theorem reach {t : Thread ℓ} {r : Thread ℓ × Nat} {q : Nat} {cs : List Loc} {op : Op Empty .thread} {l : Loc} (ev : G.ev g = .own t r q (.acc ⟨cs,op⟩)) :
    G.In g l ↔ l ∈ cs := by rw [Exec.In,Exec.fp,ev]; rfl

omit F in
theorem in_cells {u' : Nat} : Loc.cell u row col ∈ cells u' ↔ u.val = u' ∧ row < 128 ∧ col < 512 := by
  unfold cells
  rw [mem_rectangle]
  constructor
  · rintro ⟨_,hr,_,hc,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := Loc.cell.inj eq
    exact ⟨rfl,hr,by omega⟩
  rintro ⟨rfl,hr,hc⟩
  exact ⟨row,hr,col,hc,by rw [Nat.zero_add]⟩

attribute [local irreducible] Grant.cells

/-- Every use of a cell follows a grant of it. -/
theorem granted_before {m : WithTop Nat} (acc : Acc v win u row col m e) (pos : 0 < m) (at_ : G.In e (.cell u row col)) :
    ∃ g, Acc v win u row col 0 g ∧ G.In g (.cell u row col) := by
  have make {x : Thread ℓ} {k : Nat} (warp : x.2.val/32 = 0) (live : k < (runs x).length) (lo : 814 < ((v.run x).st k).pc)
      (hi : ((v.run x).st k).pc ≤ 1081) (pair : Paired ℓ u x.1) (even : ℓ.clusters.rank x.1 % 2 = 0 ∨ x.1 = u) (small : row < 128 ∧ col < 512) :
      ∃ g, Acc v win u row col 0 g ∧ G.In g (.cell u row col) := by
    obtain ⟨t,j,g,y,near,lead,zero,lj,pc,name,ev⟩ := grant_for F warp live lo hi
    have pair' : Paired ℓ u t.1 := by
      rcases even with even|rfl
      · have := leads_cta h (u := x.1) (.inl rfl) even (taker h near) lead
        rwa [← this]
      exact taker h near
    refine ⟨g,.grant pair' lead zero lj pc name ev,?_⟩
    refine (reach ev).mpr (List.mem_append.mpr (pair'.symm h |>.imp (fun e => ?_) fun e => ?_))
    · exact in_cells.mpr ⟨congrArg Fin.val e,small⟩
    exact in_cells.mpr ⟨e,small⟩
  cases acc with
  | grant => exact absurd pos (lt_irrefl _)
  | mul lead won at' site two here turn issue ev fp kind =>
    have range := (by decide : ∀ p ∈ Defined.Mma.factors.map (·.1), 814 < p ∧ p ≤ 1081) _ site
    rw [Exec.In,Exec.fp,ev] at at_
    change _ ∈ _ at at_
    simp only [fp] at at_
    obtain ⟨_,hr,hc⟩ := in_slot.mp at_
    exact make lead.warp at'.live (by rw [at'.line]; exact range.1) (by rw [at'.line]; exact range.2) lead.pair (.inl lead.lead) ⟨hr,by omega⟩
  | load cta four at' site low turn issue ev =>
    obtain ⟨f,fence,_⟩ := start_load F four at' site issue rfl ev (by rw [Exec.obj,Exec.acc?,ev]; rfl)
    obtain ⟨m,j,_,_,lead,yes,com,_⟩ := received F four fence
    rw [cta] at lead
    exact make lead.warp com.live (by rw [com.line]; decide) (by rw [com.line]; decide) lead.pair (.inl lead.lead) ⟨low,by omega⟩
  | free cta zero live line name ev =>
    exact make (by omega) live (by omega) (by omega) (.inl cta) (.inr cta) (in_cells.mp ((reach ev).mp at_)).2

omit F in
theorem start_cell (v : View h runs G) (init : G.IsInit w) (at_ : G.In w (.cell u row col)) : G.wv w = .unheld := by
  obtain ⟨l,z,hw⟩ := init
  obtain rfl : l = .cell u row col := by simpa [Exec.In,Exec.fp,hw,eq_comm] using at_
  obtain ⟨y,hy⟩ := v.index.part.initial (.cell u row col)
  obtain rfl := v.index.part.events.init_unique hw hy
  rw [Exec.wv,hw]
  exact (Event.init.inj (hw.symm.trans hy)).2

theorem one_grant (x : Acc v win u row col 0 g) (y : Acc v win u row col 0 e) : g = e := by
  generalize eq : (0 : WithTop Nat) = n at x y
  cases x with
  | @grant t k _ _ pair lead zero live line name =>
    cases y with
    | @grant t' k' _ _ pair' lead' zero' live' line' name' =>
      obtain rfl : t = t' := Prod.ext (leads_cta h pair lead pair' lead') (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run t).once (F.real t) single (onward 813 (by decide)) live live' line line'
      exact v.index.inj (name.trans name'.symm)
  | mul => exact absurd eq.symm (by simp)
  | load => exact absurd eq.symm (by simp)
  | free => exact absurd eq.symm (by simp)

/-- The grant's own update. -/
def Grants (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (g : E) : Prop :=
  ∃ t r q cs y, G.ev g = .own t r q (.acc ⟨cs,.rmw .weak (.alloc 0 16) none y⟩)

omit F in
theorem grants (acc : Acc v win u row col 0 g) : Grants G g ∧ ∀ l, G.In g l → ∃ u' row' col', l = .cell u' row' col' := by
  generalize eq : (0 : WithTop Nat) = n at acc
  cases acc with
  | grant _ _ _ _ _ _ ev =>
    refine ⟨⟨_,_,_,_,_,ev⟩,fun l m => ?_⟩
    rcases List.mem_append.mp ((reach ev).mp m) with m|m <;>
      (obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp (show l ∈ rectangle _ 0 128 512 by simpa only [cells] using m); exact ⟨_,_,_,eq⟩)
  | _ => exact absurd eq.symm (by simp)

omit F in
theorem Grants.facts (a : Grants G g) : G.Reads g ∧ G.Writes g ∧ ¬G.IsInit g ∧ ¬G.IsNc g ∧ G.wv g = (Upd.eval (.alloc 0 16) (G.rv g)).getD (G.rv g) := by
  obtain ⟨_,_,_,_,_,ev⟩ := a
  refine ⟨by rw [Exec.Reads,Exec.acc?,ev]; rfl,by rw [Exec.Writes,Exec.acc?,ev]; rfl,by simp [Exec.IsInit,ev],by simp [Exec.IsNc,ev],?_⟩
  simp [Exec.wv,Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]

omit F in
theorem Grants.first (a : Grants G g) {n : WithTop Nat} (acc : Acc v win u row col n g) : n = 0 := by
  obtain ⟨_,_,_,_,_,ev⟩ := a
  cases acc with
  | grant => rfl
  | mul _ _ _ _ _ _ _ _ ev' => cases ev.symm.trans ev'
  | load _ _ _ _ _ _ _ ev' => cases ev.symm.trans ev'
  | free _ _ _ _ _ ev' =>
    injection ev.symm.trans ev' with _ _ _ z; injection z with z; injection z with _ z; injection z with _ _ z; cases z

theorem Grants.zero (a : Grants G g) (at_ : G.In g (.cell u row col)) : Acc v win u row col 0 g := by
  obtain ⟨u',eq,n,acc⟩ := Cells.cover F at_ (.inl a.facts.1) a.facts.2.2.1
  obtain rfl := Fin.ext eq
  exact a.first acc ▸ acc

/-- A grant reads a cell's launch. -/
theorem grant_source (a : Grants G g) (rf : G.rf w (.cell u row col) g) : G.wv w = .unheld := by
  have T := turns F (u := u) (row := row) (col := col)
  obtain ⟨rd,wr,_,nc,_⟩ := a.facts
  obtain ⟨ww,_,aw,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have acc := a.zero F at_
  have co := v.admitted.rmwAfterSource _ _ _ rf wr
  refine start_cell v ?_ aw
  by_contra ni
  obtain ⟨n,b⟩ := T.cover aw (.inr ww) ni
  rcases eq_or_ne n 0 with rfl|ne
  · obtain rfl := one_grant F b.1 acc
    exact v.admitted.wf.co_irrefl _ co
  exact v.admitted.not_cause_rf rf nc (T.before (n := 0) (pos_iff_ne_zero.mpr ne) ⟨acc,at_⟩ b (.inl wr)
    (by rintro rfl; exact v.admitted.wf.co_irrefl _ co))

/-- A grant finds its cells unheld and leaves leftover contents. -/
theorem grant_value (acc : Acc v win u row col 0 g) (at_ : G.In g (.cell u row col)) : G.rv g = .unheld ∧ G.wv g = .leftover := by
  obtain ⟨a,only⟩ := grants acc
  have rd := a.facts.1
  have read : G.rv g = .unheld := by
    obtain ⟨w,rf⟩ := v.admitted.wf.rf_total g _ rd at_
    have obj := (v.admitted.wf.rv_wf g rd).obj_of rf (by rw [grant_source F a rf]; rfl)
    obtain ⟨w',l',rf',same⟩ := (v.admitted.wf.rv_wf g rd).object_source obj
    have at' := (v.admitted.wf.rf_wf _ _ _ rf').2.2.2
    obtain ⟨u',row',col',rfl⟩ := only _ at'
    obtain ⟨u'',rfl,_⟩ := Cells.cover F at' (.inl rd) a.facts.2.2.1
    rw [← same,grant_source F a rf']
  rw [a.facts.2.2.2.2,read]
  exact ⟨rfl,rfl⟩

theorem one_free (x : Acc v win u row col ⊤ g) (y : Acc v win u row col ⊤ e) : g = e := by
  generalize eq : (⊤ : WithTop Nat) = n at x y
  cases x with
  | free cta zero live line name =>
    cases y with
    | free cta' zero' live' line' name' =>
      obtain rfl := Prod.ext (cta.trans cta'.symm) (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run _).once (F.real _) ending (onward 1080 (by decide)) live live' line line'
      exact v.index.inj (name.trans name'.symm)
  | _ => exact absurd eq WithTop.top_ne_coe

/-- A state of a cell is its launch's or its free's. -/
theorem owner {n : WithTop Nat} (acc : Acc v win u row col n w) (at_ : G.In w (.cell u row col)) (wr : G.Writes w) (obj : (G.wv w).obj = true) : n = ⊤ := by
  by_cases z : n = 0
  · subst z; rw [(grant_value F acc at_).2] at obj; cases obj
  cases acc with
  | grant => exact absurd rfl z
  | mul _ _ _ _ _ _ _ _ ev _ kind =>
    rcases kind with ⟨_,k⟩|⟨⟨_,k⟩,_⟩
    · simp [Exec.wv,Exec.acc?,ev,k,Val.obj] at obj
    simp [Exec.Writes,Exec.acc?,ev,k,Op.writes] at wr
  | load _ _ _ _ _ _ _ ev => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  | free => rfl

/-- What a use of a cell after its grant reads is no object's state. -/
theorem source_value {m : WithTop Nat} (acc : Acc v win u row col m e) (pos : 0 < m) (rf : G.rf w (.cell u row col) e) : (G.wv w).obj = false := by
  have T := turns F (u := u) (row := row) (col := col)
  obtain ⟨ww,rd,aw,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have nc := (T.inside ⟨acc,at_⟩).2.2.1
  by_contra obj
  simp only [Bool.not_eq_false] at obj
  by_cases init : G.IsInit w
  · obtain ⟨g,ag,ig⟩ := granted_before F acc pos at_
    have wg := (grants ag).1.facts
    have ne : g ≠ e := by
      rintro rfl
      exact pos.ne' ((grants ag).1.first acc)
    exact v.admitted.no_read_init rf nc init wg.2.1 ig wg.2.2.1 ne (T.before pos ⟨ag,ig⟩ ⟨acc,at_⟩ (.inl wg.2.1) ne)
  obtain ⟨n,b⟩ := T.cover aw (.inr ww) init
  obtain rfl := owner F b.1 aw ww obj
  rcases eq_or_ne m ⊤ with rfl|ne
  · obtain rfl := one_free F b.1 acc
    exact v.admitted.wf.co_irrefl _ (v.admitted.rmwAfterSource _ _ _ rf ww)
  have : e ≠ w := by
    rintro rfl
    exact v.admitted.wf.co_irrefl _ (v.admitted.rmwAfterSource _ _ _ rf ww)
  exact v.admitted.not_cause_rf rf nc (T.before (lt_top_iff_ne_top.mpr ne) ⟨acc,at_⟩ b (.inr ww) this)

/-- **Nothing overwrites a cell's state unread.** -/
theorem cell_kept (co : G.co w e) (next : ∀ x, G.co w x → ¬G.co x e) (aw : G.In w (.cell u row col)) (at_ : G.In e (.cell u row col))
    (obj : (G.wv w).obj = true) : G.Reads e := by
  have T := turns F (u := u) (row := row) (col := col)
  obtain ⟨ww,we,_⟩ := v.admitted.wf.co_wf _ _ co
  have ne : w ≠ e := by rintro rfl; exact v.admitted.wf.co_irrefl _ co
  have ni : ¬G.IsInit e := fun i => v.admitted.co_cycle co (v.admitted.wf.co_init _ _ i ww ⟨_,at_,aw⟩ ne.symm)
  obtain ⟨m,b⟩ := T.cover at_ (.inr we) ni
  by_cases init : G.IsInit w
  · by_cases z : m = 0
    · subst z; exact (grants b.1).1.facts.1
    have pos := pos_iff_ne_zero.mpr z
    obtain ⟨g,ag,ig⟩ := granted_before F b.1 pos at_
    have wg := (grants ag).1.facts
    by_cases same : g = e
    · subst same; exact wg.1
    have c := T.before pos ⟨ag,ig⟩ b (.inl wg.2.1) same
    refine (next g (v.admitted.wf.co_init _ _ init wg.2.1 ⟨_,aw,ig⟩ (by rintro rfl; exact wg.2.2.1 init)) ?_).elim
    refine (v.admitted.wf.co_total _ _ wg.2.1 we ⟨_,ig,at_⟩ same).resolve_right fun back => ?_
    exact v.admitted.cohCause _ _ (T.inside b).2.2.1 wg.2.2.2.1 (.inr (.inl back)) c
  obtain ⟨n,a⟩ := T.cover aw (.inr ww) init
  obtain rfl := owner F a.1 aw ww obj
  rcases eq_or_ne m ⊤ with rfl|nt
  · exact (ne (one_free F a.1 b.1)).elim
  exact (v.admitted.cohCause _ _ (T.inside a).2.2.1 (T.inside b).2.2.1 (.inr (.inl co))
    (T.before (lt_top_iff_ne_top.mpr nt) b a (.inl we) ne.symm)).elim

end Lachesis.Gemm.Valid
