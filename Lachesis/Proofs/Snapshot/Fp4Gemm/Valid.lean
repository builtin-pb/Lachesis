import Proofs.Snapshot.Fp4Gemm.ValidValues

/-! # No access is invalid

Each access is defined on what it read, by the kind of value of its locations (`defined`); no write overwrites an object's state
unread (`kept`); and none is of `.local` memory (`nonlocal`). -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {e f g w : E} {u a b : Nat} {l : Loc}

/-- The mbarriers' part: a query or an update of one is defined, and only what reads its state overwrites it. -/
structure Gauged (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  defined : ∀ {e x}, G.acc? e = some x → Word8 (G.fp e) → x.2.defined = true
  kept : ∀ {w e}, G.co w e → Word8 (G.fp e) → (G.wv w).obj = true → G.Reads e

theorem moved_defined {x : Σ p, Op E p} (act : G.acc? e = some x) (m : moves x.2 = true) (data : G.Reads e → (G.rv e).obj = false) : x.2.defined = true := by
  obtain ⟨p,op⟩ := x
  have one {y : Val} (h : op.rv? = some y) : y.obj = false := by
    have := data (by rw [Exec.Reads,act]; change op.rv?.isSome = true; rw [h]; rfl)
    rwa [Exec.rv,act,show ((some (⟨p,op⟩ : Σ p, Op E p)).bind fun a => a.2.rv?) = some y from h] at this
  cases op with
  | read _ q y => cases q with
    | ret => have := one rfl; simp [Op.defined,this]
    | feed o => cases o <;> first | (cases m; done) | (have := one rfl; simp [Op.defined,this])
    | _ => cases m
  | write => rfl
  | copy => rfl
  | _ => cases m

section
variable (total : Total (ℓ.prog program) runs v.name) (tn : Tenure G)
include total

omit total in
theorem wait_defined (v : View ℓ runs G) {t : Thread ℓ} {q : Thread ℓ × Nat} {k : Nat} {s : Strength Rd} {c : Cond} {y : Val}
    (ev : G.ev e = .own t q k (.acc ⟨[l],.read s (.wait c) y⟩)) (held : ∀ w, G.Writes w → G.In w l → (c.eval (G.wv w)).isSome ∧ (G.wv w).obj = true) :
    (c.eval y).isSome := by
  obtain ⟨rd,rv⟩ := Exec.read_own ev
  obtain ⟨w,rf,ww,aw,same⟩ := v.admitted.word rd (l := l) (Exec.own_facts ev).2.1
  obtain ⟨ok,obj⟩ := held w ww aw
  rw [← rv,same obj]; exact ok

/-- An allocator's word holds an allocator's state. -/
theorem alloc_value (T : Tale v (fun t => (runs t).length) wins) (wr : G.Writes w) (at_ : G.In w (.alloc u)) : ∃ x, G.wv w = .tmem x := by
  by_cases init : G.IsInit w
  · exact ⟨_,(init_value v init at_).2⟩
  obtain ⟨x,act⟩ := Exec.access_of (.inr wr) init
  rcases (stepped total T act at_).2 with ⟨n,s⟩ | ⟨_,_,_,_,hw | hw⟩
  · exact ⟨_,(s.states total).2⟩
  · simp [Exec.Writes,Exec.acc?,hw,Op.writes,Op.mapR] at wr
  · simp [Exec.Writes,Exec.acc?,hw,Op.writes,Op.mapR] at wr

theorem alloc_defined (T : Tale v (fun t => (runs t).length) wins) {x : Σ p, Op E p} (act : G.acc? e = some x) (at_ : G.In e (.alloc u)) : x.2.defined = true := by
  rcases (stepped total T act at_).2 with ⟨n,s⟩ | ⟨t',q,k',y,ev | ev⟩
  · obtain ⟨_,_,_,_,_,y,_,_,_,_,_,_,ev⟩ := id s.made
    have read := (s.states total).1
    rw [(Exec.update_own ev).2.2.2.2.1] at read; subst read
    cases (Exec.own_facts ev).1.symm.trans act
    change ((update n).eval _).isSome = true
    rw [advances n s.small]; rfl
  all_goals
    cases (Exec.own_facts ev).1.symm.trans act
    refine wait_defined v ev fun w wr at_ => ?_
    obtain ⟨_,hx⟩ := alloc_value total T wr at_
    rw [hx]; exact ⟨rfl,rfl⟩

include tn

/-- **Every access is defined.** -/
theorem defined (T : Tale v (fun t => (runs t).length) wins) (gd : Gauged G) {x : Σ p, Op E p} (act : G.acc? e = some x) : x.2.defined = true := by
  have here := holds total tn T e
  have sources : ∀ w l, G.rf w l e → Holds G w l := fun w l rf => (holds total tn T w).1
    (v.admitted.wf.rf_wf _ _ _ rf).1 l (v.admitted.wf.rf_wf _ _ _ rf).2.2.1
  cases seen T total act with
  | @own t p m k j r a D name ev A =>
    obtain ⟨fp,op⟩ := a
    obtain rfl := Option.some.inj ((Exec.own_facts ev).1.symm.trans act)
    have fp_ : G.fp e = fp := (Exec.own_facts ev).2.1
    cases A with
    | moved h =>
      have m : moves (op.mapR Empty.elim : Op E .thread) = true := by rw [moves_mapR]; exact h.1
      exact moved_defined act m (here.2 _ act m)
    | fresh w | query w | pay _ _ w => exact gd.defined act (by rw [fp_]; exact w)
    | count one at_' o =>
      obtain rfl : fp = _ := one
      rcases o with ⟨_,_,o⟩ | ⟨_,_,_,o⟩ <;> cases o
      · exact (count_step v ev fun w rf => by have := sources w _ rf; rcases at_' with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact this).2
      · refine wait_defined v ev fun w wr at_ => ?_
        have held := (holds total tn T w).1 wr _ at_
        rcases at_' with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> obtain ⟨n,hn⟩ := held <;> rw [hn] <;> exact ⟨rfl,rfl⟩
    | bar one o =>
      obtain rfl : fp = _ := one
      rcases o with ⟨_,_,_,_,o⟩ | ⟨_,_,_,o⟩ <;> cases o
      · exact (bar_step v ev (sources · _)).2
      · refine wait_defined v ev fun w wr at_ => ?_
        obtain ⟨n,hn,_⟩ := (holds total tn T w).1 wr _ at_
        rw [hn]; exact ⟨rfl,rfl⟩
    | look _ o => cases o; rfl
    | pass _ _ _ _ _ o => cases o; rfl
    | take _ _ _ _ _ one | quit _ _ _ one | drop _ _ _ one | peek one =>
      exact alloc_defined total T act (by rw [Exec.In,fp_]; exact one ▸ List.mem_singleton.2 rfl)
    | grant _ _ _ _ fp' o =>
      cases o
      obtain ⟨l,hl⟩ : ∃ l, l ∈ fp := ⟨_,(fp' _).mpr ⟨t.1,0,0,rfl,rfl,by decide,by decide⟩⟩
      obtain ⟨_,_,_,rfl,_⟩ := (fp' _).mp hl
      have read := (grant_value total tn T ⟨_,_,_,_,_,ev⟩ (by rw [Exec.In,fp_]; exact hl)).1
      rw [(Exec.update_own ev).2.2.2.2.1] at read
      subst read; rfl
    | @free y _ _ _ fp' o =>
      cases o
      obtain ⟨rd,_,_,nc,rv,_⟩ := Exec.update_own ev
      have data : (G.rv e).obj = false := uses_data total tn T rd nc (fun l hl => by
        rw [Exec.In,fp_] at hl
        obtain ⟨_,_,rfl,_⟩ := (fp' _).mp hl; exact .inr ⟨_,_,_,rfl,.inr ⟨_,_,_,_,_,ev⟩⟩) sources
      rcases v.admitted.wf.rv_wf e rd with ⟨bad,_⟩ | ⟨⟨n,num,_⟩,_⟩
      · rw [data] at bad; cases bad
      · rw [rv] at num; subst num; rfl
  | @unit p g a ev W =>
    have act' := act
    rw [Exec.acc?,ev] at act'
    obtain rfl := Option.some.inj act'
    cases W with
    | moved h => exact moved_defined act h.1 (here.2 _ act h.1)
    | pay _ w => exact gd.defined act (by rw [Exec.fp,ev]; exact w)

/-- **Nothing overwrites an object's state unread.** -/
theorem kept (T : Tale v (fun t => (runs t).length) wins) (gd : Gauged G) (co : G.co w e) (next : ∀ x, G.co w x → ¬G.co x e) (obj : (G.wv w).obj = true) : G.Reads e := by
  obtain ⟨ww,we,l,aw,at_⟩ := v.admitted.wf.co_wf _ _ co
  have ne : w ≠ e := by rintro rfl; exact v.admitted.wf.co_irrefl _ co
  have ni : ¬G.IsInit e := fun i => v.admitted.co_cycle co (v.admitted.wf.co_init _ _ i ww ⟨_,at_,aw⟩ ne.symm)
  have held := (holds total tn T w).1 ww l aw
  obtain ⟨x,act⟩ := Exec.access_of (.inr we) ni
  have soft (s : Soft l) : False := by rw [held.soft s] at obj; cases obj
  cases seen T total act with
  | @own t p m k j r a D name ev A =>
    obtain ⟨_,fp,_,rd,_⟩ := Exec.own_facts ev
    have d := A.at_ (by rwa [Exec.In,fp] at at_)
    obtain ⟨_,op⟩ := a
    cases l with
    | byte _ q _ =>
      rcases q with _ | ⟨_,_ | _⟩
      · exact (soft trivial).elim
      · exact d.elim (fun d => gd.kept co (by rw [fp]; exact d.2.1) obj) fun d => (soft d.1).elim
      · exact d.elim
    | heap => exact (soft trivial).elim
    | meet | cround => obtain ⟨_,⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ := d <;> exact rd.mpr rfl
    | bar => obtain ⟨_,⟨_,_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ := d <;> exact rd.mpr rfl
    | cell => obtain ⟨_,⟨_,_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩,_⟩ := d <;> exact rd.mpr rfl
    | alloc => obtain ⟨_,⟨_,_,⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩⟩ | ⟨_,rfl | rfl⟩⟩ := d <;> exact rd.mpr rfl
    | hand => rw [show (G.wv w).obj = false from held] at obj; cases obj
    | wg => exact d.elim
  | @unit p g a ev W =>
    have in_ : l ∈ a.fp := by rwa [Exec.In,Exec.fp,ev] at at_
    cases W with
    | pay _ w => exact gd.kept co (by rw [Exec.fp,ev]; exact w) obj
    | moved h =>
      rcases h.2 with s | c
      · exact (soft (s.1 l in_)).elim
      obtain ⟨u,a,b,rfl⟩ := c.1 l in_
      rw [Exec.acc?,ev] at act; cases act
      have use : Uses G e (.cell u a b) := ⟨at_,_,by rw [Exec.acc?,ev],h.1⟩
      rcases stale total tn T (.inl use) at_ aw (held obj) ne with c | ⟨init,g,hg,inG,ge,c⟩
      · exact (v.admitted.cohCause _ _ (Exec.not_nc_writes ww) (Exec.not_nc_writes we) (.inr (.inl co)) c).elim
      · exact (next g (v.admitted.wf.co_init _ _ init hg.facts.2.1 ⟨_,aw,inG⟩ (by rintro rfl; exact hg.facts.2.2.1 init))
          (v.admitted.co_of_cause hg.facts.2.1 we ⟨_,inG,at_⟩ ge c)).elim

omit tn in
/-- **Nothing touches `.local` memory.** -/
theorem nonlocal (T : Tale v (fun t => (runs t).length) wins) {x : Σ p, Op E p} (act : G.acc? e = some x) (at_ : G.In e l) : G.space l ≠ .local := by
  intro loc
  rw [v.index.part.events.space] at loc
  obtain ⟨n,c,t',j,rfl⟩ : ∃ n c t j, l = .byte n (some (c,some t)) j := by
    change program.V.spaceOf l = _ at loc
    rcases l with ⟨_,_ | ⟨_,_ | _⟩,_⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [Vars.spaceOf] at loc <;> first
      | exact ⟨_,_,_,_,rfl⟩ | cases loc | (split at loc <;> cases loc)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,no⟩ := does_at T total (l := .byte n (some (c,some t')) j) trivial act at_
  exact no

/-- **No access is invalid.** -/
theorem valid_of (T : Tale v (fun t => (runs t).length) wins) (gd : Gauged G) : ¬G.Invalid := by
  rintro (⟨e,x,act,bad⟩ | ⟨w,e,co,next,obj,no⟩ | ⟨e,l,st,at_,loc⟩)
  · rw [defined total tn T gd act] at bad; cases bad
  · exact no (kept total tn T gd co next obj)
  · obtain ⟨x,act⟩ : ∃ x, G.acc? e = some x := by
      cases he : G.ev e with
      | init => simp [Exec.strong,Exec.scope?,Exec.acc?,he] at st
      | unit => simp [Exec.acc?,he]
      | own t r k x => cases x <;> simp [Exec.In,Exec.fp,Ev.fp,Exec.strong,Exec.scope?,Exec.acc?,he] at at_ st ⊢
    exact nonlocal total T act at_ loc
end

end Lachesis.Fp4.Valid
