import Kernels.GatedDelta.Fill
import Kernels.GatedDelta.NumEvent

/-! # A read comes after a write

Every read of a buffer's byte has a write of that byte before it, in any run: who reads has waited for the word of who
fills the stage first, and that thread had written by then. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {B B' : List Cue}

/-! ## The evaluation -/

/-- A cue at which a use may read. -/
def reads (c : Cue) (u : Use) : Bool := !u.write || c.uses.any fun v => decide (v.operand = some .acc)

/-- The uses that fill a stage. -/
def fillings (z : Zone) : List (List Cue × Cue × Use) := (usesOf z.fillers.1 z).filter fun x => z.fillers.2.any (Nat.beq x.2.1.pos) && x.2.2.write

/-- Who reads as another role than fills has waited for the filling; who reads and fills stands behind his own line, or
for the inverses behind the bar. -/
def coverT (z : Zone) (r : Role) : Bool := (fillings z).all fun (B,c,u) => (usesOf r z).all fun (B',c',u') => !reads c' u' ||
  if r = z.fillers.1 then decide (z = .state) || !Nat.beq u.j u'.j && Nat.ble u.j 1 && Nat.ble u'.j 1 && (decide (r = .inverse) || decide (r = .first)) || Nat.beq u.j u'.j && Nat.blt (rank z r c.pos) (rank z r c'.pos) && Nat.blt c.pos c'.pos && (!decide (z = .inverse) || Nat.blt c.pos 1288 && Nat.blt 1288 c'.pos)
  else Nat.blt (rank z z.fillers.1 c.pos) (rank z r c'.pos) && Link.later (links z z.fillers.1 r) false (window B) (fore B' c') (0,c.pos) u 0 u'

set_option maxRecDepth 100000 in
theorem cover_ok : (([.key,.query,.value,.gate,.prod,.beta,.inverse,.weights,.output,.state,.mixed,.rounded,.kk,.solved,.rest,.decayed] : List Zone).all fun z => roles.all (coverT z)) = true := by decide +kernel

/-- The state's own reads are of what the thread itself has stored at the task's opening. -/
def openedT (first : Bool) (c' : Cue) (u' : Use) : Bool := !decide (u'.zone = .state) || !reads c' u' ||
  (State.opening first).any fun c => c.uses.any fun u => decide (u.zone = .state) && Nat.beq u.j u'.j && decide (u.part = u'.part) && u.write && !u.alloc

set_option maxRecDepth 100000 in
theorem opened_ok (b : Bool) : (State.closing.all fun c => c.uses.all (openedT b c)) = true ∧ (∀ a, ((State.block a).all fun c => Nat.blt 2421 c.pos && c.uses.all (openedT b c)) = true) ∧
    ((State.opening b).all fun c => c.uses.all fun u => !reads c u && (!u.write || Nat.ble c.pos 2421)) = true := by cases b <;> exact ⟨by decide +kernel,fun a => by cases a <;> decide +kernel,by decide +kernel⟩

/-- One line writes one stage of a buffer, and what is read of the products of keys has been written. -/
theorem stage_ok : (roles.all fun r => (texts r).all fun B => B.all fun c => c.uses.all fun u => (c.uses.all fun v => !decide (v.zone = u.zone) || !v.write || Nat.beq v.j u.j) && (!decide (u.zone = .kk) || Nat.ble u.room.1.2 16)) = true := by decide +kernel

theorem Link.early_trans {a b c : Nat × Nat} (h : early a b = true) (h' : early b c = true) : early a c = true := by
  simp only [early,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at *; omega

/-- A use is over at no earlier line than its own. -/
theorem Link.out_le {W : Window} {how via : Option AsyncOp} {lo hi : Nat × Nat} (h : out W how lo hi via = true) : early lo hi = true ∨ lo = hi := by
  have three {s s' : Sync} (h : (W.any fun p => early lo (place p) && decide (p.2.sync = s) && between W (place p) hi s') = true) : early lo hi = true := by
    obtain ⟨p,-,h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    obtain ⟨q,-,h'⟩ := List.any_eq_true.mp h.2
    simp only [Bool.and_eq_true] at h'
    exact early_trans h.1.1 (early_trans h'.1.1 h'.1.2)
  unfold out at h
  split at h
  · exact .inl h
  · exact .inr (of_decide_eq_true h)
  · exact .inl h
  · exact .inl (three h)
  · exact .inl (three h)
  · exact .inl (three h)
  · exact .inl (Bool.and_eq_true_iff.mp h).2
  · cases h

namespace Scene

/-- **What a thread has gone past it has written.** -/
theorem wrote (hσ : σ.lines = scriptOf) {r r₁ a : Nat} {s₁ : Line} {x₁ : Tree.Item} (A : σ.At t r₁ a s₁ x₁) (hs : (σ.lines t)[r]? = some (i,n,c)) (le : r ≤ r₁) (p : Piece t i n B) (hc : c ∈ B)
    (hu : u ∈ c.uses) (w : u.write = true) (h : u.Cells t n l) : ∃ e v, σ.Uses e l t i n c v ∧ v.alloc = false ∧ H.X.Writes e := by
  obtain ⟨a',x,A'⟩ : ∃ a x, σ.At t r a (i,n,c) x := by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · obtain ⟨m,x,-,A'⟩ := σ.reached hs (fun h => by have := h.2 u hu; simp [w] at this) (List.getElem?_eq_some_iff.mp A.tag).1.le (A.spot ▸ lt)
      exact ⟨m,x,A'⟩
    · obtain rfl := Option.some.inj (A.cue.symm.trans hs)
      exact ⟨a,x₁,A⟩
  obtain ⟨τ,m,tw,hl⟩ := A'.fits.uses.whole u hu w l h
  have ha := (p.plain hc hu).1
  unfold fit at ha
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at ha
  obtain ⟨r₂,o,-,el,ho,-⟩ := p.room hc hu ha.1.1.1 h
  have data : Data l := by
    subst el
    unfold Zone.loc
    split
    · exact trivial
    · next z => exact ⟨rfl,by have : 1024 ≤ u.zone.base := by revert z; cases u.zone <;> decide
                              unfold Zone.start; omega⟩
  have done {e : H.E} {τ' : Touch} (Q : Touches H e t a' x.recd τ') (fp : τ'.fp = τ.fp) (we : H.X.Writes e) : ∃ e v, σ.Uses e l t i n c v ∧ v.alloc = false ∧ H.X.Writes e := by
    have at_ : H.X.In e l := by show l ∈ H.X.fp e; rw [Q.bytes,fp]; exact hl
    obtain ⟨s,y,v,A₂,hv,name,ey⟩ := σ.names Q at_ data
    have := A₂.cue
    rw [A'.spot,hs] at this
    obtain rfl := Option.some.inj this
    have plain := (p.plain hc hv).1
    unfold fit at plain
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at plain
    exact ⟨e,v,⟨hv,⟨_,_,_,_,A₂,ey ▸ Q,name⟩,at_⟩,plain.1.1.1,we⟩
  have named : ∃ v ∈ c.uses, v.Names t n τ := (A'.fits.uses.named τ m).resolve_left fun no => no l hl (Sync.sees_data data)
  obtain ⟨v,hv,name⟩ := named
  rcases List.mem_append.mp m with m | m
  · obtain ⟨ev,hev,eq⟩ := List.mem_filterMap.mp m
    cases ev with
    | acc A =>
      cases eq
      obtain ⟨st,hst,hA⟩ := List.mem_flatten.mp hev
      obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hst
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hA
      obtain ⟨e,he,τ',Q,-,fp,-⟩ := σ.own_access A'.tag (p := q) (j := j) (A := A) (by rw [hq]; exact hj) (.inl tw)
      exact done Q fp (by
        have : (A.op.mapR (Empty.elim : Empty → H.E)).writes = A.op.writes := by cases A.op <;> rfl
        unfold Exec.Writes; simpa [Exec.acc?,he,this] using tw)
    | _ => cases eq
  · obtain ⟨⟨us,q⟩,hq,hτ⟩ := List.mem_flatMap.mp m
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hτ
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hA
    have hq : x.recd.unit[q]? = some us := by rw [List.mk_mem_zipIdx_iff_getElem?] at hq; exact hq
    have how := name.2.1
    have plain := (p.plain hc hv).1
    unfold fit at plain
    simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
    obtain ⟨op,hop⟩ : ∃ op, (x.recd.own[0]?).bind (·[q]?) = some (.issue op) := by
      dsimp only at how
      unfold Rec.starts at how
      split at how
      · next op h => exact ⟨op,h⟩
      · exact (plain.1.1.2 how.symm).elim
    obtain ⟨e,_,b,he,-,-,-,wr,τ',Q,-,fp,-⟩ := σ.unit_access A'.tag (u := q) (j := j) (A := A) (by rw [hq]; exact hj) hop A'.fits.uses.one (.inl tw)
    exact done Q fp (by unfold Exec.Writes; simpa [Exec.acc?,he,wr] using tw)

/-- **What a reader has heard**: who gave the word that it waited for has gone as far. -/
theorem Uses.heard {r₁ r₀ m m' q : Nat} {s₁ s₀ : Line} {w : MbWord} (U : σ.Uses e' l t' i' n' c' u') (f : fit u' = true) (hc : t.1 = t'.1) (h₁ : (σ.lines t)[r₁]? = some s₁) (e₁ : s₁.tick t = some (.arrive w m q))
    (h₀ : (σ.lines t')[r₀]? = some s₀) (e₀ : s₀.tick t' = some (.wait w m')) (lt : m < m') (before : Before s₀ (i',n',c')) : ∃ a x, σ.At t r₁ a s₁ x := by
  obtain ⟨r,a,x,τ,A,T,N⟩ := id U.spot
  unfold fit at f
  simp only [Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨z,p,y,ez⟩ : ∃ z p y, H.X.ev z = .own t' (t',a) p y := by
    cases how : τ.how with
    | none => obtain ⟨p,b,h⟩ := T.own how; exact ⟨_,_,_,h⟩
    | some op => obtain ⟨s,b,-,h⟩ := T.unit how (fun e => f.1.1.2 (by rw [← N.2.1,how,e])); exact ⟨_,_,_,h⟩
  obtain ⟨n₀,x₀,lt₀,A₀⟩ := σ.reached h₀ (fun l => by simp [Line.tick,l.1,Sync.tick] at e₀) (List.getElem?_eq_some_iff.mp A.tag).1.le (A.spot ▸ index_lt h₀ A.cue before)
  have mark := A₀.mark e₀
  obtain ⟨g,hg,-⟩ := mark.record.prior ez lt₀
  have hap : (σ.J t.1).happened (.wait w m') g := by rw [hc]; exact ⟨_,_,mark,hg⟩
  obtain ⟨_,b,x,B,-⟩ := σ.heard hc h₁ e₁ hap lt (seat h₁ e₁)
  exact ⟨b,x,B⟩

/-- What reads does not write. -/
theorem Uses.silent (U : σ.Uses e l t i n c u) (ha : u.alloc = false) (r : H.X.Reads e) : ¬H.X.Writes e := by
  obtain ⟨_,a,x,τ,A,T,N⟩ := id U.spot
  obtain ⟨op,hop,us⟩ := T.usual (by rw [N.1,ha]; rfl)
  intro w
  unfold Exec.Writes at w
  unfold Exec.Reads at r
  rw [Option.mem_def.mp hop] at w r
  have hop := Option.mem_def.mp hop
  obtain ⟨q,op⟩ := op
  cases he : H.X.ev e <;> simp [Exec.acc?,he] at hop <;> rw [he] at w <;> cases op <;> simp [Op.writes,Op.reads,Op.rv?,GatedDelta.usual] at w r us

/-- **What a reading event's line is.** -/
theorem Uses.reading (U : σ.Uses e l t i n c u) (p : Piece t i n B) (hc : c ∈ B) (ha : u.alloc = false) (r : H.X.Reads e) : reads c u = true := by
  obtain ⟨_,a,x,τ,A,T,N⟩ := id U.spot
  have nw : τ.write = false := by rw [Bool.eq_false_iff]; exact fun w => U.silent ha r (T.writes.mpr w)
  unfold reads
  rw [Bool.or_eq_true,Bool.not_eq_true']
  by_cases w : u.write = false
  · exact .inl w
  · obtain ⟨τ',m,w',hl⟩ := A.fits.uses.whole u U.use (by simpa using w) l U.cells
    obtain ⟨o,ho⟩ := U.holds p hc ha
    have data : Data l := by
      cases z : u.zone.tensor with
      | true => obtain ⟨r,-,rfl⟩ := ho.cell z; exact trivial
      | false =>
                 rw [ho.byte z]
                 have h := ho.has
                 have : 1024 ≤ u.zone.base := by revert z; cases u.zone <;> decide
                 unfold Zone.Has at h
                 exact ⟨rfl,by omega⟩
    haveI : Std.Symm Touch.Apart := ⟨fun _ _ h => h.symm⟩
    have ap := A.fits.uses.apart.forall T.mem m (fun h => by rw [h,w'] at nw; cases nw)
    have h1 : l ∈ τ.fp := by rw [← T.bytes]; exact U.at_
    right
    rcases ap l data h1 hl with ⟨-,h⟩ | h | h
    · rw [w'] at h; cases h
    · exact List.any_eq_true.mpr ⟨u,U.use,decide_eq_true (by rw [← N.2.2.1]; exact h)⟩
    · obtain ⟨v,hv,name⟩ := (A.fits.uses.named τ' m).resolve_left fun no => no l hl (Sync.sees_data data)
      exact List.any_eq_true.mpr ⟨v,hv,decide_eq_true (by rw [← name.2.2.1]; exact h)⟩

/-- **A read has a write before it.** -/
theorem Uses.cover (K : σ.Books) (hσ : σ.lines = scriptOf) (U' : σ.Uses e' l t' i' n' c' u') (ha' : u'.alloc = false) (rd : H.X.Reads e') :
    ∃ e t i n c u, σ.Uses e l t i n c u ∧ u.alloc = false ∧ H.X.Writes e ∧ clock (role (wp t)) n c.pos u < clock (role (wp t')) n' c'.pos u' ∧ H.X.Cause e e' := by
  obtain ⟨W',p',hc'⟩ := U'.piece hσ ha'
  have rs := U'.reading p' hc' ha' rd
  have at_ {t : Thread k} {i n : Nat} {B : List Cue} {c : Cue} (p : Piece t i n B) (h : c ∈ B) : ∃ r : Nat, (σ.lines t)[r]? = some (i,n,c) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p.lines h)
  obtain ⟨r',hr'⟩ := at_ p' hc'
  have fin {t : Thread k} {i n r r₁ a : Nat} {W : List Cue} {c : Cue} {u : Use} {s₁ : Line} {x₁ : Tree.Item} (A : σ.At t r₁ a s₁ x₁) (hs : (σ.lines t)[r]? = some (i,n,c)) (le : r ≤ r₁) (p : Piece t i n W) (hc : c ∈ W)
      (hu : u ∈ c.uses) (w : u.write = true) (h : u.Cells t n l) (ha : u.alloc = false) (lt : clock (role (wp t)) n c.pos u < clock (role (wp t')) n' c'.pos u') :
      ∃ e t i n c u, σ.Uses e l t i n c u ∧ u.alloc = false ∧ H.X.Writes e ∧ clock (role (wp t)) n c.pos u < clock (role (wp t')) n' c'.pos u' ∧ H.X.Cause e e' := by
    obtain ⟨e,v,U,hv,we⟩ := σ.wrote hσ A hs le p hc hu w h
    obtain ⟨_,ho⟩ := U.holds p hc hv
    obtain ⟨_,ho'⟩ := p.holds hc hu ha h
    have z := (ho.same ho').2.1
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stage_ok _ (mem_roles (role (wp t)))) W p.mem) c hc) u hu
    have j := List.all_eq_true.mp (Bool.and_eq_true_iff.mp this).1 v U.use
    simp only [z,U.writes we,decide_true,Bool.not_true,Bool.false_or,Nat.beq_eq] at j
    have lt : clock (role (wp t)) n c.pos v < clock (role (wp t')) n' c'.pos u' := by unfold clock at lt ⊢; rw [j,z]; exact lt
    refine ⟨e,t,i,n,c,v,U,hv,we,lt,?_⟩
    rcases U.order K hσ U' hv ha' (.inl we) (by rintro rfl; exact U'.silent ha' rd we) with h | h | h
    · exact h.2
    · omega
    · omega
  by_cases own : u'.zone = .state ∧ role (wp t') = .state
  · -- what the thread itself has stored at the task's opening
    obtain ⟨z,r⟩ := own
    obtain ⟨i',hi⟩ : ∃ j, j = i' := ⟨_,rfl⟩
    subst hi
    have ht := p'.within.1
    have pos := H.setup.chunks_pos t'.1.isLt ht
    have ok := opened_ok (State.seat t' == 0)
    have ⟨op,le⟩ : openedT (State.seat t' == 0) c' u' = true ∧ (GatedDelta.prior k t'.1 i' < n' ∨ GatedDelta.prior k t'.1 i' = n' ∧ 2421 < c'.pos) := by
      cases p' with
      | opening _ _ =>
        have := List.all_eq_true.mp (List.all_eq_true.mp ok.2.2 c' hc') u' U'.use
        rw [rs] at this; simp at this
      | closing _ _ => exact ⟨List.all_eq_true.mp (List.all_eq_true.mp ok.1 c' hc') u' U'.use,.inl (by omega)⟩
      | state _ _ _ =>
        have := List.all_eq_true.mp (ok.2.1 _) c' hc'
        rw [Bool.and_eq_true,Nat.blt_eq] at this
        exact ⟨List.all_eq_true.mp this.2 u' U'.use,by omega⟩
      | inverse q _ _ | first q _ _ | second q _ _ | loader q _ _ | early q _ _ | fetch q _ _ | send q _ _ => exact absurd (r.symm.trans q) (by decide)
    simp only [openedT,z,rs,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,Bool.not_eq_true'] at op
    obtain ⟨c,hc,u,hu,⟨⟨⟨uz,uj⟩,up⟩,w⟩,ha⟩ := op
    have q := Piece.opening r ht
    have low : c.pos ≤ 2421 := by
      have := List.all_eq_true.mp (List.all_eq_true.mp ok.2.2 c hc) u hu
      rw [w] at this; simpa using (Bool.and_eq_true_iff.mp this).2
    obtain ⟨r₀,hr₀⟩ := at_ q hc
    obtain ⟨_,_,_,_,A,-,-⟩ := id U'.spot
    have before : Before (i',GatedDelta.prior k t'.1 i',c) (i',n',c') := le.imp id fun h => ⟨h.1,by show c.pos < c'.pos; omega⟩
    refine fin A hr₀ (index_lt hr₀ A.cue before).le q hc hu w ?_ ha ?_
    · have cells := U'.cells
      unfold Use.Cells Zone.Has at cells ⊢
      rw [uz,uj,up]
      rw [z] at cells
      have f := (p'.plain hc' U'.use).1
      cases e : u'.part with
      | own _ => unfold fit at f; rw [e,z] at f; simp [Zone.tensor] at f
      | _ => rw [e] at cells; simpa only [show Zone.depth .state = 1 from rfl,Nat.mod_one] using cells
    · unfold clock
      rw [uz,z,r,uj]
      show 10000*_+c.pos < 10000*_+c'.pos
      omega
  have ns : role (wp t') = .state → u'.zone ≠ .state := fun a b => own ⟨b,a⟩
  obtain ⟨r,o,W,el,ho,hr⟩ := p'.room hc' U'.use ha' U'.cells
  have hN := p'.stage_lt hc' U'.use ns
  obtain ⟨t,i,n,B,c,u,ht,hrole,p,hc,hpos,hu,w,ha,hz,hn,cells⟩ := filled H.setup u'.zone t'.1 hN hr ho fun hk => by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stage_ok _ (mem_roles (role (wp t')))) W' p'.mem) c' hc') u' U'.use
    have := (Bool.and_eq_true_iff.mp this).2
    simp only [hk,decide_true,Bool.not_true,Bool.false_or,Nat.ble_eq] at this
    exact W.1.2.trans_le this
  rw [← el] at cells
  obtain ⟨r₀,hr₀⟩ := at_ p hc
  have m := mem_usesOf p.mem hc hu
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [hrole,hz] at m
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cover_ok u'.zone (by cases u'.zone <;> decide)) _ (mem_roles (role (wp t')))) (B,c,u)
    (List.mem_filter.mpr ⟨m,by rw [w,Bool.and_true]; exact List.any_eq_true.mpr ⟨_,hpos,Nat.beq_refl _⟩⟩)) (W',c',u') m'
  dsimp only at ok
  rw [rs,Bool.not_true,Bool.false_or] at ok
  split at ok
  · next same =>
    have hr : role (wp t) = role (wp t') := hrole.trans same.symm
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at ok
    rcases ok with (h | ⟨⟨⟨h,j⟩,j'⟩,h2⟩) | ⟨⟨⟨j,rk⟩,lt⟩,h2⟩
    · exact (ns (by rw [same,h]; rfl) h).elim
    · -- of a pair's two stages each is filled by its own lines
      exfalso
      have even {t : Thread k} {i n : Nat} {B : List Cue} (p : Piece t i n B) (h : role (wp t) = .inverse ∨ role (wp t) = .first) : n%2 = 0 := by
        have := prior_even k t.1 i
        cases p with
        | inverse _ _ _ | first _ _ _ => omega
        | opening r _ | closing r _ | state r _ _ | second r _ _ | loader r _ _ | early r _ _ | fetch r _ _ | send r _ _ => rw [r] at h; exact absurd h (by decide)
      have := even p (hr ▸ h2)
      have := even p' h2
      have : u.j ≠ u'.j := fun e => by rw [e] at h; simp at h
      omega
    · obtain rfl : n = n' := by omega
      have clk : clock (role (wp t)) n c.pos u < clock (role (wp t')) n c'.pos u' := by
        unfold clock; rw [hr,hz,j]; exact Nat.add_lt_add_left rk _
      by_cases inv : role (wp t) = .inverse ∧ u.zone = .inverse
      · have h2 := h2.resolve_left (by rw [← hz,inv.2]; simp)
        have q := p
        rw [(p.of_inverse inv.1).1] at q
        obtain ⟨q₀,ia,_,_,xa,_,_,_,A,-⟩ := U'.barred K hσ inv.1 (hr ▸ inv.1) ht (b := 1288) (by decide) q (.inr ⟨rfl,h2.2⟩)
        exact fin A hr₀ (index_lt hr₀ A.cue (.inr ⟨rfl,h2.1⟩)).le p hc hu w cells ha clk
      · obtain rfl := Piece.one H.setup p hc hu p' hc' U'.use hz hr ht (.inl w) (by rw [hz,hn]) inv cells U'.cells
        obtain ⟨_,_,_,_,A,-,-⟩ := id U'.spot
        exact fin A hr₀ (index_lt hr₀ A.cue (.inr ⟨rfl,lt⟩)).le p hc hu w cells ha clk
  · -- who fills has said so, and who reads has heard it
    simp only [Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨rk,ok⟩ := ok
    have clk : clock (role (wp t)) n c.pos u < clock (role (wp t')) n' c'.pos u' := by
      unfold clock; rw [hn,hz,hrole]; exact Nat.add_lt_add_left rk _
    obtain ⟨p₁,mem₁,p₀,mem₀,h⟩ := Link.meets.found ok
    obtain ⟨a₁,c₁⟩ := p₁
    obtain ⟨a₀,c₀⟩ := p₀
    obtain rfl := window_at mem₁
    obtain ⟨m₀,rfl,lt₀⟩ := fore_sub mem₀
    obtain ⟨i₁,r₁,h₁⟩ := Has.index (p.has (m := n) (a := 0) hσ) mem₁
    obtain ⟨i₀,q₀,h₀⟩ := Has.index (p'.has (m := n') (a := 0) hσ) m₀
    simp only [Bool.and_eq_true] at h
    obtain ⟨by_,h⟩ := h
    unfold Link.by_ at by_
    dsimp only at by_ h
    split at by_
    · next y b j₁ v₁ s via y' b' j₀ v₀ e₁ e₀ =>
      rw [e₁,e₀] at h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at by_ h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,o⟩,-⟩,-⟩ := by_
      obtain ⟨⟨ny,hj,-,o₁,o₀⟩,h⟩ := h
      have same : n+0+j₁ = n'+0+j₀ := by omega
      have le : r₀ ≤ r₁ := by
        rcases Link.out_le o with o | o
        · exact (early_lt (n := n) (a := 0) (a' := 0) hr₀ h₁ o).le
        · by_contra lt
          have := index h₁ hr₀ (Nat.lt_of_not_le lt)
          simp only [Link.place,Prod.mk.injEq] at o
          unfold Before at this
          dsimp only at this
          omega
      obtain ⟨a,x,A⟩ := U'.heard (p'.plain hc' U'.use).1 ht h₁ (by simp only [Line.tick,e₁,Sync.tick,Channel.give]; rfl) h₀ (m' := y.turn i₀ (n'+0+j₀) v₀ + if b then 0 else 1)
        (by simp only [Line.tick,e₀,Sync.tick,Channel.take,← same]) (by
          rw [← same]
          have ring : ∀ m, y.turn i₀ m v₀ = if y ∈ [.qs,.ks,.kk] then 2*(m/y.depth)+v₀ else m/y.depth := by intro m; cases y <;> first | rfl | exact (ny rfl).elim
          have ring' : ∀ m, y.turn i₁ m v₁ = if y ∈ [.qs,.ks,.kk] then 2*(m/y.depth)+v₁ else m/y.depth := by intro m; cases y <;> first | rfl | exact (ny rfl).elim
          rw [ring,ring']
          simp only [Bool.false_or] at h
          split at h
          · next q => rw [ite_eq_left q,ite_eq_left q]; have := of_decide_eq_true h; omega
          · next q => rw [ite_eq_right q,ite_eq_right q]; simp only [Bool.not_eq_true'] at h; rw [h]; simp) (.inr ⟨rfl,lt₀⟩)
      exact fin A hr₀ le p hc hu w cells ha clk
    · cases by_

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.cover
