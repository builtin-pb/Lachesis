import Proofs.Snapshot.Fp4Gemm.LedgerWindows
import Proofs.Snapshot.Fp4Gemm.Valid

/-! # The mbarriers' accesses are valid

An access of an mbarrier's byte initializes the mbarrier or is a step of a word of the ledger (`gauge_step`). The initialization is one
(`Begins.one`) and comes before every step (`begun_before`), and what each step reads is the state the ledger's count gives. So a query is
defined, an update as well, and no word is initialized over a state. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow Protocol

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

/-- What a thread waits for is a word of the ledger: its CTA has one at each place, but for the first CTA's `FULL` and `ACC_EMPTY`. -/
theorem Mine.word (h : Host ℓ) {fp : List Loc} (mine : Mine t fp) : ∃ w : Word, w.Real ℓ ∧ fp = w.fp := by
  obtain ⟨o,rfl,fits,first⟩ := mine
  have own := own_eq t
  have cta : t.1.val < 2 * crowd ℓ := by have := t.1.isLt; have := h.ctas; omega
  have near := h.pair_lt t
  suffices ∃ w : Word, w.Real ℓ ∧ w.home = t.1.val ∧ w.off = o by obtain ⟨w,real,home,off⟩ := this; exact ⟨w,real,by rw [Word.fp,home,off]⟩
  rcases (by omega : o < 40 ∨ 40 ≤ o ∧ o < 80 ∨ o = 80 ∨ o = 88 ∨ o = 96) with a | a | rfl | rfl | rfl
  · exact ⟨.full (pair t) (o/8),⟨near,by omega⟩,by change 2 * pair t = _; have := first (.inl a); omega,by change 8 * (o/8) = o; omega⟩
  · exact ⟨.empty t.1.val ((o-40)/8),⟨cta,by omega⟩,rfl,by change 40 + 8 * ((o-40)/8) = o; omega⟩
  · exact ⟨.accFull t.1.val,cta,rfl,rfl⟩
  · exact ⟨.accEmpty (pair t),near,by change 2 * pair t = _; have := first (.inr rfl); omega,rfl⟩
  · exact ⟨.paired t.1.val,cta,rfl,rfl⟩

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {e w : E}

theorem Work.gauge {R : Type} {p u o : Nat} {a : Access Loc R .unit} (h : Work p a) (m : octet u o ∈ a.fp) (g : Valid.gauge o) :
    ∃ s n y x, a.op = .rmw s (.mb n y) none x := by
  cases h with
  | moved h => rcases h.2 with s | c
               · exact (s.1 _ m g).elim
               · obtain ⟨_,_,_,e⟩ := c.1 _ m; cases e
  | pay _ _ o => exact ⟨_,_,_,_,o⟩

section
variable (total : Total (ℓ.prog program) runs v.name)
include total

omit total in
/-- What a query reads is an mbarrier's state. -/
theorem query_reads (T : Tale v (fun t => (runs t).length) wins) {W : Word} (real : W.Real ℓ) (obj : G.obj e) (rd : G.Reads e) (fp : G.fp e = W.fp) :
    ∃ s, G.rv e = .mbar s := by
  obtain ⟨z,O,start,at_z⟩ := seeds T real ⟨e,obj,fp⟩
  have act {y : E} (edit : (ledger T).Edit W y) : G.Reads y ∧ G.Writes y ∧ G.obj y := by
    obtain ⟨n,i,post⟩ := edit
    have := update_facts (paid T post).1 rfl
    exact ⟨this.1,this.2.1,this.2.2.1⟩
  have bytes : G.SameFp e z := fun l => by rw [Exec.In,Exec.In,fp,at_z]
  obtain ⟨y,l,rf,src⟩ := O.source v.admitted obj rd bytes
  have state : ∃ s, G.wv y = .mbar s := by
    rcases src with rfl | edit
    · exact ⟨_,start.trans rfl⟩
    · obtain ⟨n,paid,pre⟩ := (matched T).history edit
      exact ⟨_,pre.value.trans rfl⟩
  obtain ⟨s,state⟩ := state
  exact ⟨s,(O.value v.admitted act obj bytes rf (by rw [state]; rfl)).trans state⟩

/-- An update is defined on what it reads. -/
theorem update_defined (T : Tale v (fun t => (runs t).length) wins) {p : Perf} {s : Strength (Rd × Wr)} {n : Nat} {y : Int} {b : Option (Use p)} {x : Val}
    (act : G.acc? e = some ⟨p,.rmw s (.mb n y) b x⟩) : (Upd.eval (.mb n y) x).isSome := by
  have upd : G.upd? e = some (.mb n y) := by rw [Exec.upd?,act]
  obtain ⟨W,k,i,post⟩ := update_paid T total (.inl ⟨n,y,upd⟩)
  obtain ⟨_,_,_,_,ok⟩ := (matched T).atPost post
  have : G.rv e = x := by rw [Exec.rv,act]; rfl
  change ((W.told i).eval (G.rv e)).isSome = true at ok
  rw [Option.some.inj ((paid T post).1.symm.trans upd),this] at ok
  exact ok

omit total in
/-- **What an access of an mbarrier's byte is**: the mbarrier's initialization, by a thread, or a step of a word of the ledger. -/
theorem _root_.Lachesis.Fp4.gauge_step (W : Whole T) {u o : Nat} (low : o < 104) (mem : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e (octet u o)) :
    (G.obj e = false ∧ ¬G.Reads e ∧ (∃ t r k z, G.ev e = .own t r k z) ∧ Begins v (fun t => (runs t).length) wins u o e) ∨ G.obj e = true ∧ ∃ w : Word, w.Real ℓ ∧ G.fp e = w.fp := by
  obtain ⟨_,act⟩ := Exec.access_of mem real
  have pays (wr : G.Writes e) (obj : G.obj e = true) : G.obj e = true ∧ ∃ w : Word, w.Real ℓ ∧ G.fp e = w.fp := by
    rcases mbar_write T wr real at_ low with ⟨no,_⟩ | ⟨_,w,_,_,post⟩
    · rw [obj] at no; cases no
    · exact ⟨obj,w,post.2.1,(paid T post).2⟩
  cases seen T W.total act with
  | @own t p m k j r a D name ev A =>
    obtain ⟨_,fp,wr,rd,ob,_⟩ := Exec.own_facts ev
    obtain ⟨_,word,⟨_,op⟩ | ⟨⟨_,_,_,op⟩,mine⟩ | ⟨_,_,_,_,_,op⟩⟩ := (A.at_ (l := octet u o) (by rwa [Exec.In,fp] at at_)).resolve_right fun d => d.1 low
    · rw [op] at wr rd ob
      refine .inl ⟨ob.trans rfl,fun h => Bool.noConfusion (rd.mp h),⟨_,_,_,_,ev⟩,?_⟩
      exact (mbar_write T (wr.mpr rfl) real at_ low).elim (·.2) fun h => by rw [ob] at h; cases h.1
    · obtain ⟨w,real',fpW⟩ := mine.word T.host
      exact .inr ⟨by rw [ob]; rcases op with op | op <;> rw [op] <;> rfl,w,real',fp.trans fpW⟩
    · exact .inr (pays (wr.mpr (by rw [op]; rfl)) (by rw [ob,op]; rfl))
  | @unit p g a ev W =>
    rw [Exec.In,Exec.fp,ev] at at_
    obtain ⟨_,_,_,_,op⟩ := W.gauge at_ low
    exact .inr (pays (by rw [Exec.Writes,Exec.acc?,ev]; simp [op,Op.writes]) (by rw [Exec.obj,Exec.acc?,ev]; simp [op,Op.obj,Upd.obj]))

omit total in
/-- **An mbarrier's initialization comes before every step of it.** -/
theorem _root_.Lachesis.Fp4.begun_before (T : Tale v (fun t => (runs t).length) wins) {l : Loc} (real : ¬G.IsInit w) (wr : G.Writes w) (no : G.obj w = false) (at_ : G.In w l)
    (obj : G.obj e = true) (at' : G.In e l) {W : Word} (real' : W.Real ℓ) (fp : G.fp e = W.fp) : G.Cause w e := by
  obtain ⟨z,O,_,at_z⟩ := seeds T real' ⟨e,obj,fp⟩
  rcases O.cover w wr ⟨l,at_,by rw [Exec.In,at_z,← fp]; exact at'⟩ with ⟨init,_⟩ | rfl | ⟨n,s,post⟩
  · exact (real init).elim
  · exact (O.published e obj fun l => by rw [Exec.In,Exec.In,fp,at_z]).resolve_left real
  · have := (update_facts (paid T post).1 rfl).2.2.1; rw [no] at this; cases this

/-- **The mbarriers' accesses are defined, and none is initialized over a state.** -/
theorem gauged (T : Tale v (fun t => (runs t).length) wins) : Gauged G where
  defined := by
    intro e x act word
    obtain ⟨u,o,al,bound,fp⟩ := id word
    have at_ : octet u o ∈ G.fp e := by rw [fp]; exact octet_mem.mpr ⟨rfl,by omega,by omega⟩
    have low : Valid.gauge o := by unfold Valid.gauge; omega
    cases seen T total act with
    | @own t p m k j r a D name ev A =>
      obtain ⟨act',fp',_,rd,ob,real⟩ := Exec.own_facts ev
      cases act'.symm.trans act
      obtain ⟨_,_,op⟩ := (A.at_ (l := octet u o) (by rw [← fp']; exact at_)).resolve_right fun d => d.1 low
      obtain ⟨_,_⟩ := a
      rcases op with ⟨_,rfl⟩ | ⟨⟨s,q,y,op⟩,mine⟩ | ⟨_,_,_,_,_,rfl⟩
      · rfl
      · have reads : G.Reads e := rd.mpr (by rcases op with rfl | rfl <;> rfl)
        obtain ⟨W,real',fpW⟩ := mine.word T.host
        obtain ⟨z,hz⟩ := query_reads T real' (ob.trans (by rcases op with rfl | rfl <;> rfl)) reads (fp'.trans fpW)
        rcases op with rfl | rfl <;> (rw [(Exec.read_own ev).2] at hz; subst hz; rfl)
      · exact update_defined total T act
    | @unit p g a ev W =>
      rw [Exec.fp,ev] at at_
      obtain ⟨_,_,_,_,o⟩ := W.gauge at_ low
      obtain ⟨_,_⟩ := a
      cases o
      rw [Exec.acc?,ev] at act; cases act
      exact update_defined total T (by rw [Exec.acc?,ev])
  kept := by
    intro w e co word obj
    obtain ⟨ww,we,l,aw,at_⟩ := v.admitted.wf.co_wf _ _ co
    have ne : w ≠ e := by rintro rfl; exact v.admitted.wf.co_irrefl _ co
    have ni : ¬G.IsInit e := fun i => v.admitted.co_cycle co (v.admitted.wf.co_init _ _ i ww ⟨_,at_,aw⟩ ne.symm)
    obtain ⟨u,o,rfl,low⟩ := word.octet at_
    have W : Whole T := ⟨total,matched T⟩
    rcases gauge_step W low (.inr we) ni at_ with ⟨no,_,_,begun⟩ | ⟨ob,_⟩
    swap; · exact Exec.obj_reads ob
    have iw : ¬G.IsInit w := fun init => by rw [(init_value v init aw).2] at obj; cases obj
    rcases gauge_step W low (.inr ww) iw aw with ⟨_,_,_,begun'⟩ | ⟨ob,_,real,fp⟩
    · exact (ne (begun'.one T begun)).elim
    · exact (v.admitted.cohCause _ _ (Exec.not_nc_writes ww) (Exec.not_nc_writes we) (.inr (.inl co)) (begun_before T ni we no at_ ob aw real fp)).elim

/-- **No access is invalid**, once every use of a cell lies between its grant and its free. -/
theorem valid (T : Tale v (fun t => (runs t).length) wins) (tenure : Tenure G) : ¬G.Invalid := valid_of total tenure T (gauged total T)
end

end Lachesis.Fp4.Valid
