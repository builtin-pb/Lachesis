import Proofs.Kit.Protocol.Induction
import Proofs.Kit.Copy

/-!
# What a parity wait must have observed

The contributing records need not yet have phase labels. Read a chain
back from the state that satisfied the wait. Only mbarrier states matter.
An invalid update can leave its input unchanged, and a write of raw bytes
cannot start such a chain. Atomicity and a unique initialization make the
phase monotone between acquiring waits. Count only selected contributors,
for instance the completions of transaction bytes.
-/

namespace Lachesis.Exec.Protocol

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- Count a subset of the updates of a CTA word. The invariant relates
the resulting state to the number of those updates observed so far. -/
structure Counter (G : Exec I E) (fp : List I.Loc) (j : I.Cta) (width : Nat)
    (count : E → Prop) (inv : MbState → Nat → Prop) : Prop where
  finite : Set.Finite {e | ¬G.IsInit e}
  unique : ∀ {z w}, G.IsMbarInit z → G.fp z = fp → G.IsMbarInit w → G.fp w = fp → z = w
  lower : ∀ {s n}, inv s n → width * s.phase ≤ n
  writes : ∀ {a l s}, G.Writes a → G.In a l → l ∈ fp → G.wv a = .mbar s →
    G.fp a = fp ∧ (G.IsMbarInit a ∧ s.phase = 0 ∧ inv s 0 ∨
      G.ctaOf a = j ∧ ∃ da dt p, Update G a (.mb da dt) ∧ G.rv a = .mbar p ∧ p.phase ≤ s.phase ∧
        ∀ n, inv p n → inv s n ∨ (count a ∧ inv s (n+1)))

namespace Counter

variable {fp : List I.Loc} {j : I.Cta} {width : Nat} {count : E → Prop} {inv : MbState → Nat → Prop}
  {r a q : E} {s : MbState} {b : Bool}

private theorem source (h : G.Admitted) (rd : G.Reads r)
    (val : G.rv r = .mbar s) : ∃ a l, G.rf a l r ∧ G.wv a = .mbar s := by
  rw [← val]
  exact (h.wf.rv_wf r rd).object_source (by rw [val]; rfl)

private theorem ordinary {x} (o : G.obj x) : G.proxy x = .generic := by
  cases e : G.ev x with
  | unit i a =>
    have obj : a.op.obj := by simpa [Exec.obj,Exec.acc?,e] using o
    have feeds : a.op.operand? = none := by
      revert obj; cases a.op with
      | read _ u _ => cases u <;> simp [Op.obj,Op.operand?]
      | _ => simp [Op.operand?]
    simp [Exec.proxy,e,obj,feeds]
  | _ => simp [Exec.proxy,e]

private theorem strong {x u} (upd : Update G x u) : G.strong x := by
  obtain ⟨p,sc,b,v,h,_⟩ := upd
  have acc := h
  cases e : G.ev x with
  | own t r k op =>
    cases op <;> simp [Exec.strong,Exec.scope?,e,acc,Op.scope?]
    simp [Exec.acc?,e] at h
  | _ => simp [Exec.strong,Exec.scope?,e,acc,Op.scope?]

private structure Trace (G : Exec I E) (fp : List I.Loc) (j : I.Cta) (count : E → Prop)
    (inv : MbState → Nat → Prop) (r a z : E) (s : MbState) (S : Finset E) : Prop where
  init : G.IsMbarInit z
  seed : G.fp z = fp
  last : G.fp a = fp
  value : G.wv a = .mbar s
  rf : ∃ l, G.rf a l r
  link : z = a ∨ G.co z a
  mono : ∀ x p, G.wv x = .mbar p → G.Writes x → G.obj x → G.fp x = fp →
    G.co z x → (x = a ∨ G.co x a) → p.phase ≤ s.phase ∧ G.Before x r ∧
      (G.strong x → G.ctaOf x = j → G.Obs x r)
  total : inv s S.card
  seen : ∀ x ∈ S, count x ∧ G.fp x = fp ∧ G.ctaOf x = j ∧ G.strong x ∧ G.obj x ∧
    G.Writes x ∧ G.rel x ∧ G.co z x ∧ (x = a ∨ G.co x a) ∧ ∃ p, G.wv x = .mbar p


variable (C : Counter G fp j width count inv) (h : G.Admitted)
include C h

private theorem trace (rd : G.Reads r) (ni : ¬G.IsInit r) (val : G.rv r = .mbar s)
    (loc : G.fp r = fp) (cta : G.ctaOf r = j) (st : G.strong r) (ordinaryR : G.proxy r = .generic)
    (wait : G.obj r ∨ G.blocks r) : ∃ a z S, Trace G fp j count inv r a z s S := by
  classical
  revert rd ni val loc cta st ordinaryR wait
  induction r using before_induction h C.finite generalizing s with
  | step r ih =>
  intro rd ni val loc cta st ordinaryR wait
  obtain ⟨a,l,rf,wv⟩ := source h rd val
  obtain ⟨wr,_,al,rl⟩ := h.wf.rf_wf _ _ _ rf
  have mem : l ∈ fp := loc ▸ rl
  obtain ⟨af,hz | step⟩ := C.writes wr al mem wv
  · obtain ⟨seed,_,start⟩ := hz
    refine ⟨a,a,∅,seed,af,af,wv,⟨l,rf⟩,.inl rfl,?_,by simpa using start,by simp⟩
    rintro x p _ _ _ _ ax (rfl|xa)
    · exact (h.wf.co_irrefl _ ax).elim
    exact (h.co_cycle ax xa).elim
  obtain ⟨atA,da,dt,p,update,rv,inc,advance⟩ := step
  have u := update.modifies (by rfl)
  have earlier : G.Before a r := .single (.inr (.inr ⟨l,rf⟩))
  have gen := ordinary u.obj
  have sa := strong update
  have ms := MorallyStrong.of_strong sa st (atA.trans cta.symm) (gen.trans ordinaryR.symm) (af.trans loc.symm)
  obtain ⟨b,z,S,t⟩ := ih a earlier u.ni u.reads u.ni rv af atA sa gen (.inl u.obj)
  obtain ⟨k,prev⟩ := t.rf
  obtain ⟨ba,adj⟩ := h.rmw_source prev wr
  have za : G.co z a := by
    rcases t.link with eq|zb
    · exact eq.symm ▸ ba
    exact h.wf.co_trans _ _ _ zb ba ⟨l,by rw [In,t.seed]; exact mem,al⟩
  have hop : G.Hop a r := ⟨⟨l,rf⟩,ms⟩
  have mono : ∀ x y, G.wv x = .mbar y → G.Writes x → G.obj x → G.fp x = fp →
      G.co z x → (x = a ∨ G.co x a) → y.phase ≤ s.phase ∧ G.Before x r ∧
        (G.strong x → G.ctaOf x = j → G.Obs x r) := by
    rintro x y write wx ox xf zx (rfl|xa)
    · cases wv.symm.trans write
      exact ⟨le_rfl,earlier,fun _ _ => .inl (.single hop)⟩
    suffices prior : x = b ∨ G.co x b by
      obtain ⟨p,back,seen⟩ := t.mono x y write wx ox xf zx prior
      exact ⟨p.trans inc,back.trans earlier,fun xs xc => (seen xs xc).hop hop
        (.of_strong xs st (xc.trans cta.symm) ((ordinary ox).trans ordinaryR.symm) (xf.trans loc.symm))⟩
    by_cases eq : x = b
    · exact .inl eq
    have xk : G.In x k := by rw [In,xf,← af]; exact (h.wf.rf_wf _ _ _ prev).2.2.2
    have same : G.SameFp x a := fun _ => by rw [In,In,xf,af]
    apply Or.inr
    apply (h.wf.co_total x b wx (h.wf.rf_wf _ _ _ prev).1
      ⟨k,xk,(h.wf.rf_wf _ _ _ prev).2.2.1⟩ eq).resolve_right
    exact fun bx => adj x (.inr ⟨ox,u.obj,same⟩) ⟨bx,xa⟩
  have old (x) (hx : x ∈ S) : count x ∧ G.fp x = fp ∧ G.ctaOf x = j ∧ G.strong x ∧ G.obj x ∧
      G.Writes x ∧ G.rel x ∧ G.co z x ∧ (x = a ∨ G.co x a) ∧ ∃ y, G.wv x = .mbar y := by
    obtain ⟨paid,xf,xc,xs,xo,xw,xr,zx,xb,obs⟩ := t.seen x hx
    refine ⟨paid,xf,xc,xs,xo,xw,xr,zx,.inr ?_,obs⟩
    rcases xb with rfl|xb
    · exact ba
    exact h.wf.co_trans _ _ _ xb ba ⟨l,by rw [In,xf]; exact mem,al⟩
  rcases advance _ t.total with keep | ⟨pay,more⟩
  · exact ⟨a,z,S,t.init,t.seed,af,wv,⟨_,rf⟩,.inr za,mono,keep,old⟩
  have fresh : a ∉ S := by
    intro ha
    obtain ⟨_,_,_,_,_,_,_,_,ab,_⟩ := t.seen a ha
    rcases ab with rfl|ab
    · exact h.wf.co_irrefl _ ba
    exact h.co_cycle ab ba
  refine ⟨a,z,insert a S,t.init,t.seed,af,wv,⟨_,rf⟩,.inr za,mono,by simpa [fresh] using more,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|was
  · exact ⟨pay,af,atA,sa,u.obj,wr,u.rel,za,.inl rfl,_,wv⟩
  exact old x was


omit C h in
private theorem wait_site (w : Acquire G q (.parity b)) : G.strong q ∧ G.proxy q = .generic := by
  obtain ⟨t,r,k,l,sc,v,hq⟩ := w
  simp [Exec.strong,Exec.scope?,Exec.acc?,Op.scope?,Exec.proxy,hq]

private theorem monotone {w z z' : E} {S T} {p : MbState} {b' : Bool}
    (early : Trace G fp j count inv r w z' p S) (late : Trace G fp j count inv q a z s T)
    (wr : Acquire G r (.parity b')) (wq : Acquire G q (.parity b))
    (fr : G.fp r = fp) (fq : G.fp q = fp) (cr : G.ctaOf r = j) (path : G.BasePath r q) :
    p.phase ≤ s.phase := by
  classical
  obtain rfl := C.unique early.init early.seed late.init late.seed
  obtain ⟨l,rf⟩ := early.rf
  obtain ⟨hw,hr,hl,hrl⟩ := h.wf.rf_wf _ _ _ rf
  have mem : l ∈ fp := fr ▸ hrl
  obtain ⟨_,⟨_,zero,_⟩|⟨cw,d,t,x,up,_⟩⟩ := C.writes hw hl mem early.value
  · exact zero ▸ Nat.zero_le _
  have u := up.modifies (by rfl)
  have nz := early.link.resolve_left (by
    rintro eq
    have init := early.init
    rw [eq] at init
    obtain ⟨_,_,_,_,_,atW⟩ := init
    have read := u.reads
    simp [Exec.Reads,Exec.acc?,atW,Op.reads] at read)
  have ms := MorallyStrong.of_strong (strong up) (wait_site wr).1 (cw.trans cr.symm)
    ((ordinary u.obj).trans (wait_site wr).2.symm) (early.last.trans fr.symm)
  have ret := wr.returns h
  have sync := Sync.of_obs (.inl (.single ⟨⟨l,rf⟩,ms⟩)) u.rel ret.head ret.acq ms
    (by rintro rfl; exact ret.readOnly hw)
  have chain := (sync.base (LemSync.not_restrictedFence_of_writes hw) (LemSync.not_restrictedFence_of_reads hr)).trans
    path
  refine (late.mono _ _ early.value hw u.obj early.last nz ?_).1
  by_cases eq : w = a
  · exact .inl eq
  obtain ⟨y,hy⟩ := late.rf
  have wy : G.In w y := by
    rw [In,early.last,←fq]
    exact (h.wf.rf_wf _ _ _ hy).2.2.2
  exact .inr (h.co_of_cause_rf hy (wq.returns h).nc hw wy eq (h.base_ne chain)
    (h.base_cause chain (ordinary u.obj) (wait_site wq).2))

/-- The wait at ordinal m has acquired at least m phases of contributions.
Its predecessor need only be present when m exceeds one. -/
theorem acquired {wait : Nat → E → Prop}
    (positions : ∀ {m q}, wait m q → G.fp q = fp ∧ G.ctaOf q = j ∧ Acquire G q (.parity (m % 2 == 0)))
    (previous : ∀ {m q}, wait (m+2) q → ∃ r, wait (m+1) r ∧ G.BasePath r q)
    {m} (ret : wait m q) :
    ∃ S : Finset E, width * m ≤ S.card ∧
      ∀ a ∈ S, count a ∧ ∀ r, wait m r → G.Before a r ∧ G.Sync a r := by
  classical
  have get {k e} (hw : wait k e) :
      ∃ a z p S, Trace G fp j count inv e a z p S ∧ G.rv e = .mbar p := by
    obtain ⟨loc,cta,w⟩ := positions hw
    have r := w.returns h
    have ans := r.answers
    cases val : G.rv e <;> rw [val] at ans <;> try contradiction
    obtain ⟨a,z,S,t⟩ := C.trace h r.reads r.ni val loc cta (wait_site w).1 (wait_site w).2 (.inr r.blocks)
    exact ⟨a,z,_,S,t,rfl⟩
  have floor {i y} (wp : wait i y) (s : MbState) (val : G.rv y = .mbar s) : i ≤ s.phase := by
    induction i using Nat.strong_induction_on generalizing y s with
    | _ i ih =>
    obtain ⟨fy,_,wy⟩ := positions wp
    have lo : i ≤ s.phase + 1 := by
      match i with
      | 0 | 1 => omega
      | k+2 =>
        obtain ⟨r,prior,base⟩ := previous wp
        obtain ⟨fr,cr,wr⟩ := positions prior
        obtain ⟨_,_,p,_,tr,rv⟩ := get prior
        obtain ⟨_,_,_,_,ty,eq⟩ := get wp
        cases val.symm.trans eq
        exact Nat.succ_le_succ ((ih (k+1) (by omega) prior _ rv).trans (C.monotone h tr ty wr wy fr fy cr base))
    have ans := (wy.returns h).answers
    rw [val] at ans
    simp only [Cond.eval,Option.some.injEq] at ans
    rcases Nat.mod_two_eq_zero_or_one i with parity|parity <;> simp [parity] at ans <;> omega
  -- Choose the shortest observed history. Its contributors are common
  -- to every other wait, including waits unordered with this one.
  let A := C.finite.toFinset.filter (fun x => G.fp x = fp)
  let D := fun w => ∃ r z p S, wait m r ∧ Trace G fp j count inv r w z p S ∧ G.rv r = .mbar p
  have mem {r w z p S} (t : Trace G fp j count inv r w z p S) : w ∈ A := by
    refine Finset.mem_filter.mpr ⟨C.finite.mem_toFinset.mpr ?_,t.last⟩
    obtain ⟨l,rf⟩ := t.rf
    obtain ⟨hw,_,hl,_⟩ := h.wf.rf_wf _ _ _ rf
    obtain ⟨_,⟨init,_⟩|⟨_,d,b,x,up,_⟩⟩ := C.writes hw hl (t.last ▸ hl) t.value
    · obtain ⟨_,_,_,_,_,e⟩ := init
      exact not_init_own e
    exact (up.modifies rfl).ni
  have existsD : (A.filter D).Nonempty := by
    obtain ⟨w,z,p,S,t,rv⟩ := get ret
    exact ⟨w,Finset.mem_filter.mpr ⟨mem t,q,z,p,S,ret,t,rv⟩⟩
  obtain ⟨a,ha,least⟩ := Finset.exists_min_image (A.filter D) (G.rank A) existsD
  obtain ⟨_,r,z,p,S,hr,t,rv⟩ := Finset.mem_filter.mp ha
  refine ⟨S,(Nat.mul_le_mul_left _ (floor hr p rv)).trans (C.lower t.total),?_⟩
  intro x hx
  obtain ⟨paid,fx,cx,st,obj,wr,rel,zx,xa,y,write⟩ := t.seen x hx
  refine ⟨paid,?_⟩
  intro q' hq
  obtain ⟨a',z',p',T,t',v'⟩ := get hq
  have eq := C.unique t.init t.seed t'.init t'.seed
  subst z'
  obtain ⟨l,rf⟩ := t.rf
  obtain ⟨l',rf'⟩ := t'.rf
  have byte : l ∈ fp := t.last ▸ (h.wf.rf_wf _ _ _ rf).2.2.1
  have inFp {x} (h : G.fp x = fp) : G.In x l := by rw [In,h]; exact byte
  have le : x = a' ∨ G.co x a' := by
    by_cases same : a = a'
    · exact same ▸ xa
    have aa' := (h.wf.co_total a a' (h.wf.rf_wf _ _ _ rf).1 (h.wf.rf_wf _ _ _ rf').1
      ⟨l,inFp t.last,inFp t'.last⟩ same).resolve_right (by
        intro back
        have small := least a' (Finset.mem_filter.mpr ⟨mem t',q',z,p',T,hq,t',v'⟩)
        apply (Nat.not_lt_of_ge small)
        apply Finset.card_lt_card
        refine ⟨fun b hb => ?_,fun sub => h.wf.co_irrefl _
          (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem t',back⟩))).2⟩
        obtain ⟨mb,past⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨mb,h.wf.co_trans _ _ _ past back
          ⟨l,inFp (Finset.mem_filter.mp mb).2,inFp t.last⟩⟩)
    rcases xa with rfl|xa
    · exact .inr aa'
    exact .inr (h.wf.co_trans _ _ _ xa aa' ⟨l,inFp fx,inFp t'.last⟩)
  obtain ⟨_,before,obs⟩ := t'.mono x y write wr obj fx zx le
  obtain ⟨fq,cta,w⟩ := positions hq
  have ok := w.returns h
  exact ⟨before,Sync.of_obs (obs st cx) rel ok.head ok.acq
    (.of_strong st (wait_site w).1 (cx.trans cta.symm)
      ((ordinary obj).trans (wait_site w).2.symm) (fx.trans fq.symm))
    (by rintro rfl; exact ok.readOnly wr)⟩

#print axioms acquired

end Counter

end Lachesis.Exec.Protocol
