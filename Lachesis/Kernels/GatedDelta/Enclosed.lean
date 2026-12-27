import Kernels.GatedDelta.Granted

/-! # Every use of Tensor Memory is between the taking and the giving back

The first lane takes Tensor Memory before the first barrier, and each use is behind that. A use by a warp of the inverse
or of the state is over at the warp's own last barrier. The products' uses are over at an arrival that such a warp hears before it. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol Paths Ledger
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {i i' n : Nat} {e e' : H.E} {l : Loc} {b b' : Beat} {c : Cue} {u : Use} {B : List Cue}

/-! ## The first lane's steps in order -/

/-- The first lane's steps at the two barriers. -/
theorem steps (k : KLaunch) (c : Nat) : ((ahead (dueOf k) c 4).filter fun b => b.tmem || decide (b = .bar .alloc) || decide (b = .bar .finish)) = [.take,.bar .alloc,.bar .finish,.give,.free] := by
  obtain ⟨-,⟨J,l,j1,⟨x,y,rfl⟩,j2⟩,-⟩ := due_forms k c
  have r : (rise 4).filter (fun b => b.tmem || decide (b = .bar .alloc) || decide (b = .bar .finish)) = [] := List.filter_eq_nil_iff.2 fun b m => by rw [rise_meet b m]; decide
  have j : J.filter (fun b => b.tmem || decide (b = .bar .alloc) || decide (b = .bar .finish)) = [] := List.filter_eq_nil_iff.2 fun b m => by
    have := j1 b m
    cases b <;> first | (simp [Beat.tmem]; done) | cases this | (rename_i z; cases z <;> first | (simp [Beat.tmem]; done) | cases this)
  rw [ahead_eq,List.filter_append,r,j2 4 (by decide) (by decide)]
  simp only [List.filter_cons,List.filter_append,j]
  rfl

/-- Before its first barrier the first lane has taken, and before it gives back it was at the last. -/
theorem Scene.Books.back (K : σ.Books) (w : wp t = 4) {x : Tree.Item} (hx : K.L.At t i x) (sp : K.L.Special t i x b') (two : b = .take ∧ b' = .bar .alloc ∨ b = .bar .finish ∧ b' = .free ∨ b = .take ∧ b' = .free) :
    ∃ j < i, ∃ y, K.L.At t j y ∧ K.L.Special t j y b := by
  have all := steps k t.1
  rw [← w] at all
  have hb : b ∈ ahead (dueOf k) t.1 (wp t) := List.mem_of_mem_filter (by rw [all]; rcases two with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> simp)
  obtain ⟨A,R,e2⟩ := List.append_of_mem hb
  have among := sp.among hx (f := fun b => b.tmem || decide (b = .bar .alloc) || decide (b = .bar .finish)) (by rcases two with ⟨-,rfl⟩ | ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> rfl)
  rw [all] at among
  have sub := K.L.suffix (t := t) (Nat.zero_le i) hx.le
  rw [K.L.first] at sub
  obtain ⟨j,lt,y,hy,good,e3,e4⟩ := K.L.passed (t := t) (b := b) (r := R) (i := i) (by rw [K.L.first]; exact ⟨A,e2.symm⟩) hx.le (Nat.le_of_lt_succ (Nat.lt_of_not_le fun le => by
    have m : b ∈ (K.L.due t i).beats.filter fun b => b.tmem || decide (b = .bar .alloc) || decide (b = .bar .finish) :=
      List.mem_filter.2 ⟨(List.suffix_of_suffix_length_le ⟨A,e2.symm⟩ sub le).subset (.head _),by rcases two with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> rfl⟩
    rw [sp.kinds (by rcases two with ⟨-,rfl⟩ | ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> rfl)] at m
    generalize (K.L.due t (i+1)).beats.filter _ = Z at among m
    simp only [List.suffix_cons_iff,List.suffix_nil] at among
    rcases two with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases among with e | e | e | e | e | e <;> cases e <;> simp at m))
  refine ⟨j,lt,y,hy,?_⟩
  rcases hy.special K.L (hy.one (by rw [e3,e4]) (by rcases two with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> rfl)) with ⟨b2,sp⟩ | ⟨bs',e5,-⟩
  · obtain rfl : b2 = b := by have := sp.now; rw [e3] at this; exact (List.cons.inj this).1.symm
    exact sp
  · rw [e3] at e5; have := (List.cons.inj e5).1; subst this; rcases two with ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ <;> cases h

theorem Scene.Books.Moves.allocator {K : σ.Books} (M : K.Moves b e t i) : H.X.allocator e = true := by
  obtain ⟨n,v,h⟩ := M.ev
  rcases M.which with rfl | rfl <;> simp [Exec.allocator,Exec.tcgen05,Exec.acc?,h]

theorem Scene.Books.Moves.lane_eq {K : σ.Books} (M : K.Moves b e t i) (M' : K.Moves b' e' t' i') (hc : t.1 = t'.1) : t = t' := by
  refine Prod.ext hc (Fin.ext ?_)
  have := M.lane; have := M.warp; have := M'.lane; have := M'.warp
  unfold wp ln at *; omega

/-- Each step is done once, the giving back after the taking. -/
theorem Scene.Books.Moves.order {K : σ.Books} (M : K.Moves b e t i) (M' : K.Moves b' e' t' i') (hc : t.1 = t'.1) :
    e = e' ∧ b = b' ∨ b = .take ∧ b' = .free ∧ H.X.BaseCause e e' ∨ b = .free ∧ b' = .take ∧ H.X.BaseCause e' e := by
  obtain rfl := M.lane_eq M' hc
  have tm {b : Beat} (h : b = .take ∨ b = .free) : b.tmem = true := by rcases h with rfl | rfl <;> rfl
  have go {i i' : Nat} {e e' : H.E} {b b' : Beat} (M : K.Moves b e t i) (M' : K.Moves b' e' t i') (lt : i < i') : b = .take ∧ b' = .free ∧ H.X.BaseCause e e' := by
    obtain ⟨x,hx,sp⟩ := M.acts
    obtain ⟨x',hx',sp'⟩ := M'.acts
    have := sp.later sp' hx' (tm M'.which) lt
    rw [(sp.step (due_pools k) hx (tm M.which)).2,(sp'.step (due_pools k) hx' (tm M'.which)).2] at this
    obtain ⟨_,_,h⟩ := M.ev
    obtain ⟨_,_,h'⟩ := M'.ev
    have c := BaseCause.of_po_acc (H.po h h' (.inl lt)) h h'
    rcases M.which with rfl | rfl <;> rcases M'.which with rfl | rfl
    · have := this.length_le; simp [Beat.after] at this
    · exact ⟨rfl,rfl,c⟩
    · have := this.length_le; simp [Beat.after] at this
    · have := this.length_le; simp [Beat.after] at this
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · exact .inr (.inl (go M M' lt))
  · obtain ⟨x,hx,sp⟩ := M.acts
    obtain ⟨x',hx',sp'⟩ := M'.acts
    obtain rfl : b = b' := (List.cons.inj (sp.now.symm.trans sp'.now)).1
    exact .inl ⟨Protocol.name_inj H (M.name.trans M'.name.symm),rfl⟩
  · have := go M' M lt; exact .inr (.inr ⟨this.2.1,this.1,this.2.2⟩)

/-! ## The way in -/

/-- A warp that uses Tensor Memory meets at the first barrier, and an after-fence is before each use. -/
theorem fore_ok : (roles.all fun r => (texts r).all fun B => B.all fun c => c.uses.all fun u => !u.zone.tensor ||
    r.early && u.how.isSome && B.any fun x => decide (x.sync = .fence .tcAfter) && Nat.blt x.pos c.pos) = true := by decide +kernel

theorem Role.seat {t : Thread k} (h : Setup k d) (r : (role (wp t)).early = true) : ∃ p, Bar.seat .alloc (wp t) = some p := by
  have := h.wp_lt t
  unfold role at r
  simp only [Bar.seat]
  split_ifs at r ⊢ <;> first | exact ⟨_,rfl⟩ | (exfalso; omega) | cases r

/-- From an ordinary access of the thread to a use behind it, over a fence. -/
theorem Scene.Uses.after (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (p : Piece t i n B) (hc : c ∈ B) (hz : u.zone.tensor = true) {a : H.E} {m q : Nat} {v : Access Loc Empty .thread}
    (ha : H.X.ev a = .own t (t,m) q (.acc v)) (plain : H.X.tcgen05 a = false) (at_ : ∀ s, (σ.lines t)[σ.spot t m]? = some s → ∀ x ∈ B, Before s (i,n,x)) (is : ∃ s, (σ.lines t)[σ.spot t m]? = some s) : H.X.BasePath a e := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fore_ok _ (mem_roles _)) _ p.mem) _ hc) _ U.use
  simp only [hz,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp ok.2
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at h
  obtain ⟨op,hop⟩ := Option.isSome_iff_exists.mp ok.1.2
  have hu := (p.plain hc U.use).1
  unfold fit at hu
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hu
  obtain ⟨r,j,y,τ,A,P,hh⟩ := U.usual hu.1.1.1 hu.1.1.2 (by intro a h; rw [h] at hu; exact absurd hu.1.2 (by simp))
  obtain ⟨z,b,he,hb⟩ := P.touch.unit (hh.trans hop) (fun h => hu.1.1.2 (by rw [hop,h]))
  obtain ⟨s,hs⟩ := is
  obtain ⟨rf,hrf⟩ : ∃ rf : Nat, (σ.lines t)[rf]? = some (i,n,x) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p.lines hx)
  have len : j ≤ (σ.tags t).length := (List.getElem?_eq_some_iff.mp A.tag).1.le
  obtain ⟨nf,xf,lf,Af⟩ := σ.reached hrf (fun l => by rw [Line.Loose,h.1] at l; cases l.1) len (A.spot ▸ index_lt hrf A.cue (.inr ⟨rfl,h.2⟩))
  have mf : m < nf := by
    by_contra ge
    have := (σ.placed t).mono (Nat.le_of_not_lt ge)
    have := index_lt hs hrf (at_ s hs x hx)
    rw [Af.spot] at *; omega
  have fit := Af.fits.sync.2
  rw [h.1] at fit
  obtain ⟨f,_,ef⟩ := Af.makes fit
  have edge : H.X.IssueEdge z e := ⟨P.obj,by simp [issueOf,he]⟩
  cases tc : H.X.tcgen05 z with
  | true => exact (Exec.path_after ef (H.po ha ef (.inl mf)) (H.po ef hb (.inl lf)) tc (not_allocator plain)).trans edge.base
  | false => exact ((CausalPo.ordinary (H.po ha hb (.inl (mf.trans lf))) plain tc).base).trans edge.base

/-- **Tensor Memory is taken before each use.** -/
theorem Scene.Uses.granted (K : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) (hz : u.zone.tensor = true) : ∃ g s j, K.Moves .take g s j ∧ s.1 = t.1 ∧ H.X.BaseCause g e := by
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fore_ok _ (mem_roles _)) _ p.mem) _ hc) _ U.use
  simp only [hz,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
  have early := ok.1.1
  obtain ⟨s,hs,ws,ls⟩ := H.setup.seated t.1 (w := 4) (l := 0) (by decide) (by decide)
  have rs : role (wp s) = .state := by rw [ws]; rfl
  have line {t : Thread k} (r : (role (wp t)).early = true) : ∃ q : Nat, (σ.lines t)[q]? = some (entered (role (wp t))) := by rw [hσ]; exact List.mem_iff_getElem?.mp (entered_mem r)
  have zero {t : Thread k} {q : Nat} (h : (σ.lines t)[q]? = some (entered (role (wp t)))) : rounds (σ.lines t) .alloc q = 0 :=
    rounds_first (σ.sorted t) h fun s' hs' e => by rw [hσ] at hs'; exact (bar_line hs').1 e
  obtain ⟨qs,hqs⟩ := line (t := s) (by rw [rs]; rfl)
  obtain ⟨q,hq⟩ := line early
  obtain ⟨r,a,x,τ,A,-,-⟩ := U.spot
  obtain ⟨m,y,lt,A'⟩ := σ.reached hq (fun l => by cases l.1) (List.getElem?_eq_some_iff.mp A.tag).1.le (A.spot ▸ index_lt hq A.cue ((p.inner hc).2.2 early))
  obtain ⟨_,hp⟩ := Role.seat (t := s) H.setup (by rw [rs]; rfl)
  obtain ⟨j,z,a₀,b₀,As,ea,eb,path⟩ := K.meet (z := .alloc) nofun hp hqs A' hs rfl rfl ((zero hqs).trans (zero hq).symm)
  obtain ⟨j',lt',x',hx',sp'⟩ := K.back (b := .take) ws (K.at_ As.tag).1 (K.special As rfl) (.inl ⟨rfl,rfl⟩)
  obtain ⟨g,M⟩ := K.moves hx' sp' (.inl rfl) ls
  obtain ⟨_,_,eg⟩ := M.ev
  refine ⟨g,s,j',M,hs,((BaseCause.of_allocator (H.po eg ea (.inl lt')) M.allocator).path path).path ?_⟩
  refine U.after hσ p hc hz eb (by simp [Exec.tcgen05,eb,passage]) ?_ ⟨_,A'.spot ▸ hq⟩
  intro s' hs' x hx
  rw [A'.spot,hq] at hs'
  cases hs'
  exact (p.inner hx).2.2 early

/-! ## The way out -/

/-- What is over at a later ordinary event of its thread: the transfer has been waited for, and then a before-fence. -/
theorem Scene.At.rests {r r₁ rw_ rf m q : Nat} {s sw sf : Line} {x : Tree.Item} {τ : Touch} {b : Bool} {a : H.E} {v : Access Loc Empty .thread}
    (A : σ.At t r i s x) (P : Plain H e t i x.recd τ) (how : τ.how = some (if b then .tcSt else .tcLd)) (hw : (σ.lines t)[rw_]? = some sw) (wait : sw.2.2.sync = .join (.tc b))
    (hf : (σ.lines t)[rf]? = some sf) (fence : sf.2.2.sync = .fence .tcBefore) (h₁ : r < rw_) (h₂ : rw_ < rf) (h₃ : rf < r₁) (sp : σ.spot t m = r₁) (len : m ≤ (σ.tags t).length)
    (ha : H.X.ev a = .own t (t,m) q (.acc v)) (plain : H.X.tcgen05 a = false) : H.X.BaseCause e a := by
  obtain ⟨z,bb,he,hb⟩ := P.touch.unit how (by cases b <;> decide)
  have iss : H.X.Issued e z (if b then .tcSt else .tcLd) := ⟨by simp [issueOf,he],by simp [asyncOp,hb]⟩
  obtain ⟨nf,xf,lf,Af⟩ := σ.reached hf (fun l => by rw [Line.Loose,fence] at l; cases l.1) len (sp ▸ h₃)
  obtain ⟨nw,xw,lw,Aw⟩ := σ.reached hw (fun l => by rw [Line.Loose,wait] at l; cases l.1) len (sp ▸ h₂.trans h₃)
  have ff := Af.fits.sync.2
  rw [fence] at ff
  obtain ⟨f,_,ef⟩ := Af.makes ff
  have fw := Aw.fits.sync.2
  rw [wait] at fw
  obtain ⟨g,_,eg⟩ := Aw.makes fw
  obtain ⟨c,hc,path⟩ := Issued.wait_before (w := b) iss P.obj eg ef (H.po hb eg (.inl (A.lt Aw h₁))) (H.po eg ef (.inl (Aw.lt Af h₂)))
  exact hc.reach.path (path.trans (path_plain (H.po ef ha (.inl lf)) (.inr ⟨_,_,_,ef⟩) plain))

/-- What another thread has heard of at its later ordinary event. -/
theorem Scene.At.told {r r₁ r₀ r₂ i₂ m m' q p j v₁ : Nat} {s s₁ s₀ s₂ : Line} {x x₂ : Tree.Item} {τ : Touch} {y : Channel} {bk : Bool} {se : Seat} {via : Option AsyncOp} {w : MbWord} {a : H.E} {v : Access Loc Empty .thread}
    (A : σ.At t r i s x) (P : Plain H e t i x.recd τ) (hc : t.1 = t'.1) (hs₁ : (σ.lines t)[r₁]? = some s₁) (sync : s₁.2.2.sync = .tell y bk j v₁ se via)
    (tick₁ : s₁.tick t = some (.arrive w m p)) (hs₀ : (σ.lines t')[r₀]? = some s₀) (tick₀ : s₀.tick t' = some (.wait w m')) (lt : m < m') (lt₀ : r₀ < r₂)
    (out : Exits (σ.lines t) r r₁ τ.how via) (A' : σ.At t' r₂ i₂ s₂ x₂) (ha : H.X.ev a = .own t' (t',i₂) q (.acc v)) (plain : H.X.tcgen05 a = false) : H.X.BaseCause e a := by
  have turn : ∀ c, t.1 = c → ∀ q, (σ.J c).happened (.wait w m') q → (σ.J t.1).happened (.wait w m') q := by rintro _ rfl q h; exact h
  obtain ⟨q,_,hq,path,-⟩ := A'.behind (r₁ := 0) hs₀ tick₀ lt₀ (z := a) ⟨⟨_,_,ha⟩,.inl rfl⟩ (fun h => by rw [plain] at h; cases h)
  obtain ⟨f,n,x₁,A₁,hn,mark,path'⟩ := σ.heard hc hs₁ tick₁ (turn _ hc _ hq) lt (Scene.seat hs₁ tick₁)
  exact (A.leaves P.touch P.obj A₁ sync mark hn out).1.path (path'.trans path)

/-- Where a use of the cue `c` in `B` has been waited for: the transfer's join and a before-fence, in `B` behind `c` or in `E`. -/
def landed (B E : List Cue) (c : Cue) (b : Bool) : Bool :=
  B.any (fun x => decide (x.sync = .join (.tc b)) && Nat.blt c.pos x.pos && (B.any (fun y => decide (y.sync = .fence .tcBefore) && Nat.blt x.pos y.pos) || E.any fun y => decide (y.sync = .fence .tcBefore))) ||
  E.any fun x => decide (x.sync = .join (.tc b)) && E.any fun y => decide (y.sync = .fence .tcBefore) && Nat.blt x.pos y.pos

/-- A use of a warp of the inverse or of the state is a load or a store, and is over in its piece or in the task's closing. -/
def landT (B E : List Cue) : Bool := B.all fun c => c.uses.all fun u => !u.zone.tensor || decide (u.how = some .tcLd) && landed B E c false || decide (u.how = some .tcSt) && landed B E c true
theorem land_ok : ((texts .inverse).all fun B => landT B []) = true ∧ landT State.closing [] = true ∧ ((texts .state).all fun B => landT B State.closing) = true := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- The products' uses are over at an arrival that the inverse's warps hear in the same chunk, or the state's in the next. -/
def heardT (B B' : List Cue) (d : Nat) : Bool := B.all fun c => c.uses.all fun u => !u.zone.tensor || u.how.any AsyncOp.committed && B.any fun x => Nat.blt c.pos x.pos && match x.sync with
  | .tell y false j v _ (some .commit) => (decide (y = .kk) && Nat.beq d 0 || decide (y = .state) && Nat.beq j 0 && Nat.beq v 1 && Nat.beq d 1) &&
      B'.any fun z => match z.sync with | .wait y' false j' v' => decide (y = y') && Nat.beq j j' && Nat.beq (v'+d) v | _ => false
  | _ => false
theorem heard_ok : ((texts .first).all fun B => heardT B (Inverse.block 0) 0) = true ∧ ((texts .second).all fun B => heardT B (State.block true) 1 && heardT B State.closing 1) = true := by constructor <;> decide +kernel

theorem landed.lines {E : List Cue} {N : Nat} {b : Bool} (p : Piece t i n B) (hσ : σ.lines = scriptOf) (hE : ∀ y ∈ E, (i,N,y) ∈ scriptOf t ∧ Scene.Before (i,N,y) (finished t) ∧ ∀ x ∈ B, Scene.Before (i,n,x) (i,N,y))
    (over : ∀ x ∈ B, Scene.Before (i,n,x) (finished t)) (hc : c ∈ B) (h : landed B E c b = true) :
    ∃ (rw_ rf : Nat) (sw sf : Line), (σ.lines t)[rw_]? = some sw ∧ sw.2.2.sync = .join (.tc b) ∧ (σ.lines t)[rf]? = some sf ∧ sf.2.2.sync = .fence .tcBefore ∧ Scene.Before (i,n,c) sw ∧ Scene.Before sw sf ∧ Scene.Before sf (finished t) := by
  have line {s : Line} (h : s ∈ scriptOf t) : ∃ q : Nat, (σ.lines t)[q]? = some s := by rw [hσ]; exact List.mem_iff_getElem?.mp h
  unfold landed at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h <;> obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.blt_eq,List.any_eq_true] at h
  · obtain ⟨⟨e,lt⟩,⟨y,hy,e',lt'⟩ | ⟨y,hy,e'⟩⟩ := h
    · obtain ⟨q,hq⟩ := line (p.lines hx); obtain ⟨q',hq'⟩ := line (p.lines hy)
      exact ⟨q,q',_,_,hq,e,hq',e',.inr ⟨rfl,lt⟩,.inr ⟨rfl,lt'⟩,over y hy⟩
    · obtain ⟨q,hq⟩ := line (p.lines hx); obtain ⟨m,o,all⟩ := hE y hy; obtain ⟨q',hq'⟩ := line m
      exact ⟨q,q',_,_,hq,e,hq',e',.inr ⟨rfl,lt⟩,all x hx,o⟩
  · obtain ⟨e,y,hy,e',lt⟩ := h
    obtain ⟨m,-,all⟩ := hE x hx; obtain ⟨q,hq⟩ := line m; obtain ⟨m',o,-⟩ := hE y hy; obtain ⟨q',hq'⟩ := line m'
    exact ⟨q,q',_,_,hq,e,hq',e',all c hc,.inr ⟨rfl,lt⟩,o⟩

/-- **A use is over before the last barrier**: at some thread's arrival there. -/
theorem Scene.Uses.over_ (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) (hz : u.zone.tensor = true) : ∃ v : Thread k, v.1 = t.1 ∧ (role (wp v) = .inverse ∨ role (wp v) = .state) ∧
    ∀ {r m x a} {w : Access Loc Empty .thread}, σ.At v r m (finished v) x → H.X.ev a = .own v (v,m) 2 (.acc w) → H.X.tcgen05 a = false → H.X.BaseCause e a := by
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  have hu := (p.plain hc U.use).1
  unfold fit at hu
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hu
  obtain ⟨r,j,y,τ,A,P,hh⟩ := U.usual hu.1.1.1 hu.1.1.2 (by intro a h; rw [h] at hu; exact absurd hu.1.2 (by simp))
  -- the warps that come to the last barrier
  have own (ro : role (wp t) = .inverse ∨ role (wp t) = .state) (hE : ∃ E N, landT B E = true ∧ ∀ y ∈ E, (i,N,y) ∈ scriptOf t ∧ Before (i,N,y) (finished t) ∧ ∀ x ∈ B, Before (i,n,x) (i,N,y)) :
      ∃ v : Thread k, v.1 = t.1 ∧ (role (wp v) = .inverse ∨ role (wp v) = .state) ∧
        ∀ {r m x a} {w : Access Loc Empty .thread}, σ.At v r m (finished v) x → H.X.ev a = .own v (v,m) 2 (.acc w) → H.X.tcgen05 a = false → H.X.BaseCause e a := by
    refine ⟨t,rfl,ro,fun {r' m x a w} A' ea plain => ?_⟩
    obtain ⟨E,N,ok,hE⟩ := hE
    have ok := List.all_eq_true.mp (List.all_eq_true.mp ok _ hc) _ U.use
    simp only [hz,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have go (b : Bool) (how : u.how = some (if b then .tcSt else .tcLd)) (h : landed B E c b = true) : H.X.BaseCause e a := by
      obtain ⟨rw_,rf,sw,sf,h1,h2,h3,h4,h5,h6,h7⟩ := landed.lines p hσ hE (fun x hx => p.over H.setup hx ro) hc h
      exact A.rests P (hh.trans how) h1 h2 h3 h4 (index_lt A.cue h1 h5) (index_lt h1 h3 h6) (index_lt h3 A'.cue h7) A'.spot (List.getElem?_eq_some_iff.mp A'.tag).1.le ea plain
    rcases ok with ⟨how,h⟩ | ⟨how,h⟩
    · exact go false how h
    · exact go true how h
  -- the products' warps
  have other {v : Thread k} {B' : List Cue} {d : Nat} (hv : v.1 = t.1) (ro : role (wp v) = .inverse ∨ role (wp v) = .state) (p' : Piece v i (n+d) B') (ok : heardT B B' d = true) :
      ∃ v : Thread k, v.1 = t.1 ∧ (role (wp v) = .inverse ∨ role (wp v) = .state) ∧
        ∀ {r m x a} {w : Access Loc Empty .thread}, σ.At v r m (finished v) x → H.X.ev a = .own v (v,m) 2 (.acc w) → H.X.tcgen05 a = false → H.X.BaseCause e a := by
    refine ⟨v,hv,ro,fun {r' m x a w} A' ea plain => ?_⟩
    have ok := List.all_eq_true.mp (List.all_eq_true.mp ok _ hc) _ U.use
    simp only [hz,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
    obtain ⟨how,ok⟩ := ok
    obtain ⟨op,hop,com⟩ : ∃ op, u.how = some op ∧ op.committed = true := by cases h : u.how <;> rw [h] at how <;> first | cases how | exact ⟨_,rfl,how⟩
    obtain ⟨x₁,hx₁,ok⟩ := List.any_eq_true.mp ok
    rw [Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨lt,ok⟩ := ok
    split at ok
    · rename_i y₁ j₁ v₁ se e₁
      rw [Bool.and_eq_true] at ok
      obtain ⟨turn,ok⟩ := ok
      obtain ⟨x₀,hx₀,ok⟩ := List.any_eq_true.mp ok
      split at ok
      · rename_i y₀ j₀ v₀ e₀
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.beq_eq] at ok turn
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
        obtain ⟨r₁,hr₁⟩ : ∃ q : Nat, (σ.lines t)[q]? = some (i,n,x₁) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p.lines hx₁)
        obtain ⟨r₀,hr₀⟩ : ∃ q : Nat, (σ.lines v)[q]? = some (i,n+d,x₀) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p'.lines hx₀)
        have word : (n+d+j₁) % y₁.depth = (n+j₁) % y₁.depth := by
          rcases turn with ⟨-,rfl⟩ | ⟨⟨⟨rfl,-⟩,-⟩,-⟩
          · rfl
          · show _ % 1 = _ % 1; omega
        have less : y₁.turn i (n+j₁) (v₀+d) < y₁.turn i (n+d+j₁) v₀ + 1 := by
          rcases turn with ⟨rfl,rfl⟩ | ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩
          · exact Nat.lt_succ_self _
          · show n+0+i+(v₀+1) < n+1+0+i+v₀+1; omega
        refine A.told P hv.symm hr₁ e₁ (w := y₁.word false (n+j₁)) (m := y₁.turn i (n+j₁) (v₀+d)) (p := se.of t) (by simp only [Line.tick,e₁,Sync.tick,Channel.give]) hr₀ (m' := y₁.turn i (n+d+j₁) v₀ + 1)
          (by simp only [Line.tick,e₀,Sync.tick,Channel.take,Channel.word,word]; rfl) less (index_lt hr₀ A'.cue (p'.over H.setup hx₀ ro)) ?_ A' ea plain
        rw [hh,hop]
        exact .product (index_lt A.cue hr₁ (.inr ⟨rfl,lt⟩)) com
      · cases ok
    · cases ok
  have early : (role (wp t)).early = true := by
    have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fore_ok _ (mem_roles _)) _ p.mem) _ hc) _ U.use
    simp only [hz,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
    exact ok.1.1
  have closing {n : Nat} (ro : role (wp t) = .state) (hi : i < tasks k t.1) (lt : n < prior k t.1 i + chunks k t.1 i) : ∀ y ∈ State.closing, (i,prior k t.1 i + chunks k t.1 i,y) ∈ scriptOf t ∧
      Before (i,prior k t.1 i + chunks k t.1 i,y) (finished t) ∧ ∀ x ∈ B, Before (i,n,x) (i,prior k t.1 i + chunks k t.1 i,y) := fun y hy =>
    ⟨(Piece.closing ro hi).lines hy,(Piece.closing ro hi).over H.setup hy (.inr ro),fun _ _ => .inl lt⟩
  have mem := p.mem
  cases p with
  | inverse ro hi ha' => rw [ro] at mem; exact own (.inl ro) ⟨[],0,List.all_eq_true.mp land_ok.1 _ mem,nofun⟩
  | opening ro hi => rw [ro] at mem; exact own (.inr ro) ⟨_,_,List.all_eq_true.mp land_ok.2.2 _ mem,closing ro hi (by have := H.setup.chunks_pos t.1.isLt hi; omega)⟩
  | state ro hi ha' => rw [ro] at mem; exact own (.inr ro) ⟨_,_,List.all_eq_true.mp land_ok.2.2 _ mem,closing ro hi (by omega)⟩
  | closing ro hi => exact own (.inr ro) ⟨[],0,land_ok.2.1,nofun⟩
  | first ro hi ha' =>
    rw [ro] at mem
    obtain ⟨v,hv,wv,lv⟩ := H.setup.seated t.1 (w := 0) (l := 0) (by decide) (by decide)
    have rv : role (wp v) = .inverse := by rw [wv]; rfl
    have q := Piece.inverse rv (by rw [hv]; exact hi) (by rw [hv]; exact ha')
    rw [hv,show v.2.val/64 = 0 by unfold wp at wv; omega] at q
    exact other (d := 0) hv (.inl rv) q (List.all_eq_true.mp heard_ok.1 _ mem)
  | @second a ro hi ha' =>
    rw [ro] at mem
    have ok := List.all_eq_true.mp heard_ok.2 _ mem
    rw [Bool.and_eq_true] at ok
    obtain ⟨v,hv,wv,lv⟩ := H.setup.seated t.1 (w := 4) (l := 0) (by decide) (by decide)
    have rv : role (wp v) = .state := by rw [wv]; rfl
    by_cases h : a + 1 < chunks k t.1 i
    · have q := Piece.state rv (by rw [hv]; exact hi) (by rw [hv]; exact h)
      rw [hv,lv] at q
      exact other (d := 1) hv (.inr rv) q ok.1
    · have q := Piece.closing rv (i := i) (by rw [hv]; exact hi)
      rw [hv,show prior k t.1 i + chunks k t.1 i = prior k t.1 i + a + 1 by omega] at q
      exact other (d := 1) hv (.inr rv) q ok.2
  | _ ro => rw [ro] at early; cases early

/-- **Tensor Memory is given back after each use.** -/
theorem Scene.Uses.returned (K : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) (hz : u.zone.tensor = true) {f : H.E} {s : Thread k} {j : Nat} (M : K.Moves .free f s j) (hs : s.1 = t.1) : H.X.BaseCause e f := by
  obtain ⟨v,hv,rv,over⟩ := U.over_ hσ ha hz
  obtain ⟨x,hx,sp⟩ := M.acts
  obtain ⟨j',lt,x',hx',sp'⟩ := K.back (b := .bar .finish) M.warp hx sp (.inr (.inl ⟨rfl,rfl⟩))
  obtain ⟨s',A',e',-⟩ := K.cue ((K.tags s ▸ (hx'.mark (fun _ _ _ _ _ hy => σ.here hy)).2.1 :)) sp' nofun
  have rs : role (wp s) = .state := by rw [M.warp]; rfl
  have fin {t : Thread k} {q : Nat} {s : Line} (h : (σ.lines t)[q]? = some s) (e : s.2.2.sync = .bar .finish) : s = finished t := (bar_line (by rw [hσ] at h; exact List.mem_of_getElem? h)).2 e
  have zero {t : Thread k} {q : Nat} (h : (σ.lines t)[q]? = some (finished t)) : rounds (σ.lines t) .finish q = 0 :=
    rounds_first (σ.sorted t) h fun s' hs' e => by rw [hσ] at hs'; exact (bar_line hs').2 e
  obtain rfl := fin A'.cue e'
  obtain ⟨q,hq⟩ : ∃ q : Nat, (σ.lines v)[q]? = some (finished v) := by rw [hσ]; exact List.mem_iff_getElem?.mp (finished_mem rv)
  obtain ⟨_,hp⟩ : ∃ p, Bar.seat .finish (wp v) = some p := by
    have : wp v < 8 := by unfold role at rv; split_ifs at rv <;> first | omega | simp at rv
    exact ⟨_,ite_eq_left this⟩
  obtain ⟨m,y,a,b,Av,ea,eb,path⟩ := K.meet (z := .finish) nofun hp hq A' (hv.trans hs.symm) rfl rfl ((zero hq).trans (zero A'.cue).symm)
  obtain ⟨_,_,ef⟩ := M.ev
  exact ((over Av ea (by simp [Exec.tcgen05,ea,Ledger.arrival])).path path).to_allocator (H.po eb ef (.inl lt)) (by simp [Exec.allocator,Exec.tcgen05,eb,passage]) M.allocator
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.granted
#print axioms Lachesis.GatedDelta.Scene.Uses.returned
