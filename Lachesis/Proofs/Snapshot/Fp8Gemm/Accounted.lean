import Proofs.Snapshot.Fp8Gemm.Shared.Replies

/-! # What an accounted mbarrier word can never do wrong

Take any word whose writes after the prologue are all payments of a ledger (`Account`). Nothing else than the prologue's
initialization, those payments and queries of the word touches its bytes. The initialization precedes the rest, and the
rest are steps of one object, so the word is free of races and no data read sees it. When the ledger matches, each
update after the first phase follows a query of its phase, and no update or query is undefined. This serves every ledger
of the kernel alike. -/
namespace Lachesis.Gemm
open Front Project Flow Traffic Prologue Output

variable {ℓ : KLaunch} {a b c : Nat} {E W R : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {home j : Nat} {x y e : E}

/-- An access of a control word that does not write is a query of an aligned word. -/
theorem control_query (w : Whole v) (mem : G.IsMemOp e) (pure : ¬G.Writes e) (at_ : G.In e (octet home j)) (hi : j < 352) :
    ∃ off s c z, off%8 = 0 ∧ off ≤ 336 ∧ off ≤ j ∧ j < off+8 ∧ G.fp e = bytes home off 8 ∧
      (G.acc? e = some ⟨.thread,.read s (.test (.parity c)) z⟩ ∨ G.acc? e = some ⟨.thread,.read s (.wait (.parity c)) z⟩) := by
  obtain ⟨rd,th,_⟩ := (Shared.kinds w mem at_ (by omega)).resolve_left pure
  obtain ⟨t,i,r,pos,row,hit⟩ := Inspects.record v.index.atName rd th at_ pure
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨rfl,look⟩ := examines h (v.run t) (v.start t) hit row
  obtain ⟨g,op,site,_,run⟩ := hit.touch.issued ((v.run t).step row)
  have own := List.all_eq_true.mp checks _ (List.mem_of_getElem? (show program.body[((v.run t).st i).pc]? = some (g,op) from site))
  change (avoidsShared op || Inspects.other op || ownAccess op) = true at own
  rw [hit.touch.shared run,hit.own run,Bool.false_or,Bool.false_or] at own
  unfold ownAccess at own
  split at own <;> try contradiction
  · obtain ⟨read,p,pointer,m,hm,d,hd,loc⟩ := hit.load run
    rename_i sp size ds addr
    obtain rfl : sp = .shared := by
      by_contra ne
      exact Warp.not_shared ne loc
    obtain ⟨ns,vals,ok⟩ := Traffic.placed h (v.run t) (v.start t) live.le site (by simp [inspect])
    simp only [inspect] at vals
    obtain ⟨_,hw,rfl⟩ := Warp.mapM_one vals
    cases hw.symm.trans pointer
    obtain ⟨off,eq,lt,valid⟩ := addresses (p := ((v.run t).st i).pc) (r := ℓ.clusters.rank t.1) (v := p) ok hm hd
    rw [eq] at loc
    have same := (Loc.byte.inj (Option.some.inj ((h.located layout (t := t.2) .here lt (by decide) (Nat.mod_one _)).symm.trans
      loc))).2.2
    rcases valid with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> omega
  · obtain ⟨ns,vals,ok⟩ := Traffic.placed h (v.run t) (v.start t) live.le site (by simp [inspect])
    simp only [inspect] at vals
    obtain ⟨p,hp,rfl⟩ := Warp.mapM_one vals
    obtain ⟨off,rfl,small,aligned⟩ := query (p := ((v.run t).st i).pc) (r := ℓ.clusters.rank t.1) (v := p) ok
    have bar := h.barrier (u := t.1) (t := t.2) layout .here (off := off) (by omega) aligned
    obtain ⟨_,lo,hi'⟩ := within (hit.wait run hp bar)
    obtain ⟨⟨y,z⟩,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at step
    obtain ⟨_,at_',_,bar',_,_,_,_,_,_,n,_,rfl,_⟩ := step
    cases at_'.symm.trans hp
    cases bar'.symm.trans bar
    obtain ⟨t',rec,k,x,he⟩ := th
    obtain ⟨i',m,r',st,rfl,eq,row',hs,hm⟩ := located_own v.index.atName he
    rw [eq] at pos
    cases pos
    cases row.symm.trans row'
    refine ⟨off,?_⟩
    match k with
    | 0 | 1 =>
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at hs
      subst hs
      match m with
      | 0 =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hm
        subst hm
        obtain ⟨s,c,z,q⟩ : ∃ s c z, G.acc? e = some ⟨.thread,.read s (.test (.parity c)) z⟩ ∨
            G.acc? e = some ⟨.thread,.read s (.wait (.parity c)) z⟩ := by
          simp only [Exec.acc?,he]
          first | exact ⟨_,_,_,.inl rfl⟩ | exact ⟨_,_,_,.inr rfl⟩
        exact ⟨s,c,z,aligned,small,lo,hi',by rw [Exec.fp,he]; rfl,q⟩
      | m+1 => simp at hm
    | k+2 => simp at hs
  obtain ⟨_,_,_,_⟩ := pointer_bounds h (v.run t) (v.start t) live.le hit.touch site run
  omega

namespace Account
variable {L : Protocol.Trace W R E} (A : Account v L) {w : W} {l : Loc}

/-- The prologue's event at a word. -/
theorem fresh_event (wr : G.Writes e) (first : early v e) (mem : l ∈ A.location w) (at_ : G.In e l) :
    ∃ t i, v.name e = .own t i 0 0 ∧ t.1 = A.owner w ∧ i < (runs t).length ∧ ((v.run t).st i).pc = startPC (A.offset w) ∧
      G.ev e = .own t (t,i) 0 (.acc ⟨A.location w,.fresh (amount (ℓ.clusters.rank (A.owner w)) (A.offset w))⟩) := by
  obtain ⟨_,t,i,pos,here,lt,pc⟩ := origin v _ (A.aligned w) wr mem at_ first
  have row := (A.aligned w).produces v lt pc
  exact ⟨t,i,pos,here,lt,pc,by rw [location,← here]; exact v.index.own pos row rfl⟩

/-- A word is initialized once. -/
theorem fresh_unique (wx : G.Writes x) (wy : G.Writes y) (fx : early v x) (fy : early v y) (mem : l ∈ A.location w)
    (hx : G.In x l) (hy : G.In y l) : x = y := by
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨_,_,_,only,_⟩ := assigned v _ (A.aligned w) elections
  obtain ⟨t,i,px,ux,lx,cx,_⟩ := A.fresh_event wx fx mem hx
  obtain ⟨s,k,py,uy,ly,cy,_⟩ := A.fresh_event wy fy mem hy
  obtain ⟨rfl,rfl⟩ := only t i ux lx cx
  obtain ⟨rfl,rfl⟩ := only s k uy ly cy
  exact v.index.inj (px.trans py.symm)

/-- Whatever touches a word's byte is its initialization or a step of the object over the whole word. -/
theorem touches (whole : Whole v) (mem : l ∈ A.location w) (op : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e l) :
    (G.Writes e ∧ early v e) ∨ G.obj e ∧ G.fp e = A.location w ∧ (L.Edit w e ∨ ¬G.Writes e ∧ ∃ s c z,
      G.acc? e = some ⟨.thread,.read s (.test (.parity c)) z⟩ ∨ G.acc? e = some ⟨.thread,.read s (.wait (.parity c)) z⟩) := by
  by_cases wr : G.Writes e
  · rcases A.cover wr real mem at_ with first|edit
    · exact .inl ⟨wr,first⟩
    obtain ⟨obj,fp⟩ := A.on_word (.inl edit)
    exact .inr ⟨obj,fp,.inl edit⟩
  obtain ⟨j,lt,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp lt
  have al := A.aligned w
  unfold Aligned at al
  obtain ⟨off,s,c,z,al',_,lo,hi,fp,q⟩ := control_query whole op wr at_ (by omega)
  obtain rfl : off = A.offset w := by omega
  refine .inr ⟨?_,fp,.inr ⟨wr,s,c,z,q⟩⟩
  rcases q with q|q <;> rw [Exec.obj,q] <;> rfl

/-- The initialization precedes every step. -/
theorem published (mem : l ∈ A.location w) (wx : G.Writes x) (fx : early v x) (rx : ¬G.IsInit x) (hx : G.In x l) (obj : G.obj e)
    (fp : G.fp e = A.location w) : G.Cause x e := by
  obtain ⟨z,O,_,at_⟩ := A.object_at (w := w) ⟨e,obj,fp⟩
  obtain ⟨_,_,_,_,_,_,ev⟩ := A.fresh_event wx fx mem hx
  obtain rfl : x = z := by
    rcases O.cover x wx ⟨l,hx,by rw [Exec.In,at_]; exact mem⟩ with ⟨init,_⟩|eq|edit
    · exact (rx init).elim
    · exact eq
    have := (A.on_word (.inl edit)).1
    simp [Exec.obj,Exec.acc?,ev,Op.obj,Op.mapR] at this
  exact (O.published e obj fun l => by rw [Exec.In,Exec.In,fp,at_]).resolve_left rx

/-- **No race and no data read at an accounted word.** -/
theorem settled (whole : Whole v) (mem : l ∈ A.location w) : Settled G l := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,atom,xy,yx,_⟩
    rcases A.touches whole mem (.inr wx) nx ax with ⟨_,fx⟩|⟨ox,px,_⟩ <;>
      rcases A.touches whole mem my ny ay with ⟨wy,fy⟩|⟨oy,py,_⟩
    · obtain rfl := A.fresh_unique wx wy fx fy mem ax ay
      obtain ⟨_,_,_,_,_,_,ev⟩ := A.fresh_event wx fx mem ax
      exact atom (.inl ⟨.inl ⟨_,_,_,_,_,_,_,ev,ev⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,rfl⟩⟩)
    · exact xy (A.published mem wx fx nx ax oy py)
    · exact yx (A.published mem wy fy ny ay ox px)
    exact atom (.inr ⟨ox,oy,fun l => by rw [Exec.In,Exec.In,px,py]⟩)
  intro x y rf data _
  obtain ⟨_,ry,_,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
  rcases A.touches whole mem (.inl ry) (Shared.not_init ry) ay with ⟨wy,fy⟩|⟨oy,_⟩
  · obtain ⟨_,_,_,_,_,_,ev⟩ := A.fresh_event wy fy mem ay
    simp [Exec.Reads,Exec.acc?,ev,Op.reads,Op.mapR] at ry
  rw [oy] at data; cases data

/-- **Each update after a word's first phase follows a query that answered true on its phase.** -/
theorem window (M : L.Matched G) (whole : Whole v) (mem : l ∈ A.location w) (mb : G.mbUpdate e) (at_ : G.In e l)
    (high : 1 ≤ (G.rv e).phase) : Protocol.Trace.Window G e := by
  obtain ⟨u,upd,obj⟩ : ∃ u, G.upd? e = some u ∧ u.obj := by
    rcases mb with ⟨_,_,eq⟩|eq <;> exact ⟨_,eq,rfl⟩
  obtain ⟨rd,wr,_,_⟩ := Protocol.update_facts upd obj
  rcases A.touches whole mem (.inr wr) (Shared.not_init rd) at_ with ⟨_,first⟩|⟨_,_,⟨n,i,post⟩|⟨no,_⟩⟩
  · obtain ⟨_,_,_,_,_,_,ev⟩ := A.fresh_event wr first mem at_
    simp [Exec.Reads,Exec.acc?,ev,Op.reads,Op.mapR] at rd
  · cases n with
    | zero =>
      obtain ⟨_,_,_,rv,_⟩ := M.atPost post
      rw [rv,Protocol.Batch.state_phase] at high
      omega
    | succ n => exact M.reopened post mb
  exact (no wr).elim

/-- **Every access of a matched word is defined**, updates and queries. -/
theorem defined (M : L.Matched G) (whole : Whole v) (mem : l ∈ A.location w) (op : G.IsMemOp e) (real : ¬G.IsInit e)
    (at_ : G.In e l) : ∀ x ∈ G.acc? e, x.2.defined = true := by
  intro x hx
  rcases A.touches whole mem op real at_ with ⟨wr,first⟩|⟨obj,fp,⟨n,i,post⟩|⟨no,s,c,z,q⟩⟩
  · obtain ⟨_,_,_,_,_,_,ev⟩ := A.fresh_event wr first mem at_
    rw [Exec.acc?,ev] at hx
    cases Option.some.inj hx; rfl
  · obtain ⟨_,_,_,rv,ok⟩ := M.atPost post
    have upd := (A.pay post).1
    unfold Exec.upd? at upd
    split at upd <;> try contradiction
    rename_i eq
    cases Option.some.inj upd
    cases hx.symm.trans eq
    rw [Exec.rv,eq] at ok
    exact ok
  obtain ⟨o,O,start,at_z⟩ := A.object_at (w := w) ⟨e,obj,fp⟩
  have act {y : E} (edit : L.Edit w y) : G.Reads y ∧ G.Writes y ∧ G.obj y := by
    obtain ⟨n,i,post⟩ := edit
    have := Protocol.update_facts (A.pay post).1 (Protocol.Batch.update_object _ _ _ _)
    exact ⟨this.1,this.2.1,this.2.2.1⟩
  have bytes : G.SameFp e o := fun l => by rw [Exec.In,Exec.In,fp,at_z]
  have rd : G.Reads e := op.resolve_right no
  obtain ⟨y,l',rf,src⟩ := O.source v.admitted obj rd bytes
  have state : ∃ m, G.wv y = .mbar m := by
    rcases src with rfl|edit
    · exact ⟨_,start.trans (by rw [A.count]; rfl)⟩
    obtain ⟨n,paid,pre⟩ := M.history edit
    exact ⟨_,pre.value.trans (by rw [A.count]; rfl)⟩
  obtain ⟨m,state⟩ := state
  have rv := (O.value v.admitted act obj bytes rf (by rw [state]; rfl)).trans state
  rcases q with q|q <;>
  · cases hx.symm.trans q
    rw [Exec.rv,q] at rv
    obtain rfl : z = .mbar m := rv
    rfl

/-- **Nothing overwrites a matched word's object**: a write that follows its state in coherence is an update of it. -/
theorem kept (whole : Whole v) (mem : l ∈ A.location w) (co : G.co x y) (at_ : G.In y l) (obj : (G.wv x).obj) : G.Reads y := by
  obtain ⟨wx,wy,p,px,py⟩ := v.admitted.wf.co_wf _ _ co
  have twist (back : G.co y x) : False :=
    v.admitted.wf.co_irrefl _ (v.admitted.wf.co_trans _ _ _ back co ⟨p,py,py⟩)
  have ne : y ≠ x := by rintro rfl; exact v.admitted.wf.co_irrefl _ co
  by_cases ny : G.IsInit y
  · exact (twist (v.admitted.wf.co_init _ _ ny wx ⟨p,py,px⟩ ne)).elim
  rcases A.touches whole mem (.inr wy) ny at_ with ⟨_,fy⟩|⟨_,_,edit|⟨no,_⟩⟩
  · obtain ⟨_,_,_,_,_,_,ev⟩ := A.fresh_event wy fy mem at_
    have here : p ∈ A.location w := by rw [Exec.In,Exec.fp,ev] at py; exact py
    by_cases nx : G.IsInit x
    · obtain ⟨q,z,ex⟩ := nx
      have value : z = (ℓ.prog program).init q := by
        have name := v.index.atName x
        rw [ex] at name
        cases eq : v.name x <;>
          simp [eq,Prog.evAt,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at name
        exact name.2 ▸ name.1 ▸ rfl
      obtain rfl : p = q := by simpa [Exec.In,Exec.fp,ex] using px
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
      rw [Exec.wv,ex,value] at obj
      exact (Bool.false_ne_true obj).elim
    rcases A.touches whole here (.inr wx) nx px with ⟨_,fx⟩|⟨ox,px',edit|⟨no,_⟩⟩
    · exact (ne (A.fresh_unique wy wx fy fx mem at_ (by
        obtain ⟨_,_,_,_,_,_,ex⟩ := A.fresh_event wx fx here px
        rw [Exec.In,Exec.fp,ex]; exact mem))).elim
    · have cause := A.published mem wy fy ny at_ ox px'
      exact (v.admitted.cohCause _ _ (Protocol.coherent_write wx) (Protocol.coherent_write wy) (.inr (.inl co)) cause).elim
    exact (no wx).elim
  · obtain ⟨n,i,post⟩ := edit
    exact (Protocol.update_facts (A.pay post).1 (Protocol.Batch.update_object _ _ _ _)).1
  exact (no wy).elim

end Account
end Lachesis.Gemm
