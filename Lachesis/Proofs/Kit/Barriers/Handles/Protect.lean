import Proofs.Kit.Barriers.Handles.Bounds

/-!
# Safety of a Tensor Memory cell

The grant reads the unheld state and leaves leftover contents.
A transfer that reads a cell must follow a data write to it. The
free only needs the cell to be held, so a CTA that skips every
tile can return the entire grant unused.
-/

namespace Lachesis.Flow.Barriers.GrantSlot

open Front Prog Warp Exec.Protocol
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {c row col : Nat} {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e w i : E} {y : Val}
  (A : a.Evidence v b tape) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
  (size : a.columns = 512)
  (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
  (windows : d.body.all fun l => Cells.byteWindows l.2)
  (M : a.Transfers tape G)

private theorem issued_ne_init (iss : G.issueOf e = some i) : ¬G.IsInit e := by
  rintro ⟨_,_,ev⟩
  simp [Exec.issueOf,ev] at iss

/-- A boundary, an allocator access, reads no map. -/
private theorem Boundary.not_map {p k j op} (h : a.Boundary tape G c p k j op e y) :
    ∀ b ok, G.operand? e ≠ some (.map b ok) := by
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  simp [Exec.operand?,Exec.acc?,ev,Op.mapR,Op.operand?]

include A he ha size supports windows M

private theorem Evidence.enter (iss : G.issueOf e = some i) (hit : G.In e (.cell c row col)) :
    ∃ w y, a.Boundary tape G c a.grant 3 0 (.alloc 0 16) w y ∧
      G.In w (.cell c row col) ∧ w ≠ e ∧ G.Cause w e := by
  obtain ⟨_,hr,hc,body,-,-,nm⟩ := Cells.unit A.unpaired supports windows tape he iss hit
  obtain ⟨u,j,home,lead,pc,lt,live,path⟩ := M.start iss hit
  have visit : a.Visit tape c a.grant :=
    ⟨u,j,_,home,lead,pc,List.getElem?_eq_getElem lt,.inl live⟩
  obtain ⟨w,y,h⟩ := A.opened he ha size visit
  have edge : G.BasePath w i := by
    obtain ⟨t,n,home',lead',pc',ev,_⟩ := h
    have eq : t = u := Prod.ext (Fin.ext (home'.trans home.symm)) (Fin.ext (lead'.trans lead.symm))
    subst t
    have cut : Single (tape u) a.grant := A.cuts (t := u) (by omega) (by simp [sites])
    have same := cut.once pc' pc (he.upTo.own_lt ev) lt
    rw [same] at ev
    exact path ev
  have mem : G.In w (.cell c row col) := by simp [Exec.In,h.fp,cell_rectangle,hr,hc]
  have base : G.BaseCause w e := ⟨w,i,.refl,.single ⟨body,iss⟩,.single edge⟩
  exact ⟨w,y,h,mem,h.own iss,base.on_cell mem hit (by rw [he.space]; rfl) (h.own iss) h.not_map nm⟩

variable {id : BarId} (fresh : FreshBarrier d.body a.barrier a.grant id) (delivery : Delivers ℓ G)
include fresh delivery

theorem Evidence.first
    (h : a.Boundary tape G c a.grant 3 0 (.alloc 0 16) e y)
    (ni : ¬G.IsInit w) (hit : G.In w (.cell c row col)) (ne : e ≠ w) : G.Cause e w := by
  rcases A.cell he ha size fresh delivery supports windows ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
  · exact (ne (A.same_boundary he h g (by simp [sites]))).elim
  · exact (A.boundaries he ha h f).2
  obtain ⟨_,_,g,_,_,order⟩ := A.enter he ha size supports windows M iss hit
  rw [A.same_boundary he h g (by simp [sites])]
  exact order

theorem Evidence.last
    (h : a.Boundary tape G c a.free 2 1 (.dealloc 0 16) e y)
    (mem : G.In e (.cell c row col))
    (ni : ¬G.IsInit w) (hit : G.In w (.cell c row col)) (ne : w ≠ e) : G.Cause w e := by
  rcases A.cell he ha size fresh delivery supports windows ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
  · exact (A.boundaries he ha g h).2
  · exact (ne (A.same_boundary he f h (by simp [sites]))).elim
  obtain ⟨u,j,home,lead,pc,ev,_⟩ := h
  obtain ⟨s,done,path⟩ := M.finish iss hit (u := u) (j := j) home lead pc ev
  have base : G.BaseCause w e := ⟨s,e,.single (.inl done),.refl,.single path⟩
  exact base.on_cell hit mem (by rw [he.space]; rfl) ne
    (Cells.unit A.unpaired supports windows tape he iss hit).2.2.2.2.2.2
    (by simp [Exec.operand?,Exec.acc?,ev,Op.mapR,Op.operand?])

/-! ## Reads at the two boundaries -/

private theorem Evidence.grant_value
    (h : a.Boundary tape G c a.grant 3 0 (.alloc 0 16) e y) : y = .unheld := by
  obtain ⟨wr,rd,_⟩ := h.modifies rfl
  have read : G.rv e = .unheld := by
    refine ha.read_initial rd h.ni (Exec.not_nc_writes wr)
      ⟨.cell c 0 0,by simp [Exec.In,h.fp,cell_rectangle]⟩ rfl ?_ ?_
    · rintro _ l ⟨_,_,init⟩ hit here
      rw [Exec.In,h.fp,mem_rectangle] at here
      obtain ⟨_,_,_,_,rfl⟩ := here
      simp only [Exec.In,Exec.fp,init,List.mem_singleton] at hit
      subst_vars
      rw [Exec.wv,init,he.initial_value init]
      rfl
    intro _ l _ ni hit here ne
    rw [Exec.In,h.fp,mem_rectangle] at here
    obtain ⟨_,_,_,_,rfl⟩ := here
    exact A.first he ha size supports windows M fresh delivery h ni hit ne.symm
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  simpa [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?] using read

private theorem Evidence.free_value
    (h : a.Boundary tape G c a.free 2 1 (.dealloc 0 16) e y) : ∃ n, y = .num n := by
  have lt : a.grant < a.free := by have := A.lines.order; omega
  obtain ⟨x,_,g⟩ := A.opened he ha size (A.prior (h.visit he) (by simp [sites]) lt)
  obtain ⟨wr,rd,_⟩ := h.modifies rfl
  have read : ∃ n, G.rv e = .num n := by
    apply (ha.wf.rv_wf e rd).number
    intro w l rf
    obtain ⟨write,_,hit,here⟩ := ha.wf.rf_wf w l e rf
    have mem : G.In x l := by rw [Exec.In,g.fp,←h.fp]; exact here
    rw [Exec.In,h.fp,mem_rectangle] at here
    obtain ⟨_,_,_,_,rfl⟩ := here
    by_cases ni : G.IsInit w
    · obtain ⟨ne,before⟩ := A.boundaries he ha g h
      exact (ha.no_read_init rf (Exec.not_nc_writes wr) ni (g.modifies rfl).1 mem g.ni ne before).elim
    rcases A.cell he ha size fresh delivery supports windows ni hit with ⟨_,g'⟩|⟨_,f⟩|⟨_,iss⟩
    · obtain rfl := A.grant_value he ha size supports windows M fresh delivery g'
      obtain ⟨_,_,_,_,_,ev,_⟩ := g'
      simp [Exec.wv,Exec.acc?,ev,Op.mapR,Upd.eval,Val.obj]
    · cases A.same_boundary he f h (by simp [sites])
      exact (ha.rf_self rf h.ni).elim
    obtain ⟨n,num⟩ := (Cells.unit A.unpaired supports windows tape he iss hit).2.2.2.2.2.1 write
    rw [num]
    rfl
  obtain ⟨_,_,_,_,_,ev,_⟩ := h
  simpa [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?] using read

/-! ## Protection also covers an incomplete CTA -/

set_option maxHeartbeats 1400000 in
theorem Evidence.cells (c row col : Nat) : G.Protected (.cell c row col) ((ℓ.prog d).Complete runs) := by
  have classify {e : E} (ni : ¬G.IsInit e) (hit : G.In e (.cell c row col)) :=
    A.cell he ha size fresh delivery supports windows ni hit
  have issued {e i : E} (iss : G.issueOf e = some i) (hit : G.In e (.cell c row col)) :=
    Cells.unit A.unpaired supports windows tape he iss hit
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro e w ne write _ ni ni' hit hit' diff
    right
    rcases classify ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
    · exact .inl (A.first he ha size supports windows M fresh delivery g ni' hit' ne)
    · exact .inr (A.last he ha size supports windows M fresh delivery f hit ni' hit' ne.symm)
    rcases classify ni' hit' with ⟨_,g⟩|⟨_,f⟩|⟨_,iss'⟩
    · exact .inr (A.first he ha size supports windows M fresh delivery g ni hit ne.symm)
    · exact .inl (A.last he ha size supports windows M fresh delivery f hit' ni hit ne)
    exact M.order iss iss' hit hit' write ne diff
  · intro e w read ni plain hit write hit'
    rcases classify ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
    · exact (Bool.false_ne_true (plain.symm.trans (g.modifies rfl).2.2)).elim
    · exact (Bool.false_ne_true (plain.symm.trans (f.modifies rfl).2.2)).elim
    obtain ⟨x,_,iss',wr,mem,ne,before⟩ := M.cover iss hit read
    by_cases init : G.IsInit w
    · have distinct : w ≠ x := by rintro rfl; exact issued_ne_init iss' init
      exact .inr (.inr ⟨x,wr,mem,ha.wf.co_init _ _ init wr ⟨_,hit',mem⟩ distinct,ne,before⟩)
    rcases classify init hit' with ⟨_,g⟩|⟨_,f⟩|⟨_,unit⟩
    · have first := A.first he ha size supports windows M fresh delivery g (issued_ne_init iss') mem
        (g.own iss')
      exact .inr (.inr ⟨x,wr,mem,ha.co_of_cause write wr ⟨_,hit',mem⟩ (g.own iss') first,ne,before⟩)
    · exact .inr (.inl (A.last he ha size supports windows M fresh delivery f hit' ni hit
        (f.own iss).symm))
    exact .inl ((issued unit hit').2.2.2.2.2.1 write)
  · intro fed e ni _ hit
    rcases classify ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
    · obtain rfl := A.grant_value he ha size supports windows M fresh delivery g
      obtain ⟨_,_,_,_,_,ev,_⟩ := g
      simp [Exec.acc?,ev,Op.mapR,Op.defined,Upd.eval]
    · obtain ⟨_,rfl⟩ := A.free_value he ha size supports windows M fresh delivery f
      obtain ⟨_,_,_,_,_,ev,_⟩ := f
      simp [Exec.acc?,ev,Op.mapR,Op.defined,Upd.eval]
    obtain ⟨plain,_,defined⟩ := (issued iss hit).2.2.2.2.1
    have coherent : ¬G.IsNc e := by
      rintro ⟨_,_,_,_,_,ev⟩
      simp [Exec.issueOf,ev] at iss
    exact fun op hop => defined op hop (fun read => fed.value ha read plain coherent)
  · intro e w co adjacent obj only ni hit hit'
    obtain ⟨write,_,_⟩ := ha.wf.co_wf _ _ co
    rcases classify ni hit' with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
    · exact only.2 (g.modifies rfl).2.1
    · exact only.2 (f.modifies rfl).2.1
    by_cases init : G.IsInit e
    · obtain ⟨x,_,g,mem,ne,before⟩ := A.enter he ha size supports windows M iss hit'
      have wr := (g.modifies rfl).1
      have distinct : e ≠ x := by rintro rfl; exact g.ni init
      exact adjacent x (ha.wf.co_init _ _ init wr ⟨_,hit,mem⟩ distinct)
        (ha.co_of_cause wr only.1 ⟨_,mem,hit'⟩ ne before)
    rcases classify init hit with ⟨_,g⟩|⟨_,f⟩|⟨_,unit⟩
    · obtain rfl := A.grant_value he ha size supports windows M fresh delivery g
      obtain ⟨_,_,_,_,_,ev,_⟩ := g
      simp [Exec.wv,Exec.acc?,ev,Op.mapR,Upd.eval,Val.obj] at obj
    · have ne := (f.own iss).symm
      have earlier := A.last he ha size supports windows M fresh delivery f hit ni hit' ne
      exact ha.co_cycle co (ha.co_of_cause only.1 write ⟨_,hit',hit⟩ ne earlier)
    obtain ⟨_,num⟩ := (issued unit hit).2.2.2.2.2.1 write
    rw [num] at obj
    cases obj
  · intros; rw [he.space]; exact fun h => nomatch h
  · intro _ e remote
    have ni := remote.not_init
    obtain ⟨_,hit,_,outside⟩ := remote
    exfalso
    apply outside
    have home : G.home = Loc.home := by
      obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := he
      exact h
    rw [home]
    rcases classify ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
    · exact g.origin he
    · exact f.origin he
    exact (issued iss hit).1
  intro _ _ e write ni hit _
  rcases classify ni hit with ⟨_,g⟩|⟨_,f⟩|⟨_,iss⟩
  · obtain rfl := A.grant_value he ha size supports windows M fresh delivery g
    obtain ⟨_,_,_,_,_,ev,_⟩ := g
    simp [Exec.wv,Exec.acc?,ev,Op.mapR,Upd.eval,Val.owed]
  · obtain ⟨_,rfl⟩ := A.free_value he ha size supports windows M fresh delivery f
    obtain ⟨_,_,_,_,_,ev,_⟩ := f
    simp [Exec.wv,Exec.acc?,ev,Op.mapR,Upd.eval,Val.owed]
  obtain ⟨_,num⟩ := (issued iss hit).2.2.2.2.2.1 write
  rw [num]
  rfl

end Lachesis.Flow.Barriers.GrantSlot
