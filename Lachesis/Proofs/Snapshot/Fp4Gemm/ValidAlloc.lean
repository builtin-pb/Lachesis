import Proofs.Snapshot.Fp4Gemm.ValidEvents
import Proofs.Snapshot.Fp4Gemm.StallAlloc
import Proofs.Snapshot.Fp8Gemm.Valid.Values

/-! # The history of a CTA's allocator

An allocator is taken once whole, by lane 0 of the pair's even CTA, then relinquished once and freed once by its own CTA's lane
0. The even CTA's lane does all it does later after the grant; the odd one's reads the byte that hands the base over, which only
the grant's own step sets. So the steps come in this order and each finds the state it needs (`Step.states`). -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {t t' : Thread ℓ} {win : Bool}

/-! ## Its places -/

/-- Where warp 0 allocates, relinquishes and frees. -/
def grantSpot : Spot := ⟨0,0,0,0,643⟩
def quitSpot (t : Thread ℓ) : Spot := ⟨2,turns ℓ (pair t),0,0,872⟩
def freeSpot (t : Thread ℓ) : Spot := ⟨2,turns ℓ (pair t),0,0,881⟩

/-- Warp 0 passes the three places with a call. -/
theorem allot_made (zero : t.2.val = 0) (win : Bool) : ∀ p ∈ [grantSpot,quitSpot t,freeSpot t], Made t win p := by
  have w : kind t = 0 := by unfold kind; simp [zero]
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> refine (made_iff (by simp only [grantSpot,quitSpot,freeSpot]; decide)).mpr ?_ <;>
    simp [grantSpot,quitSpot,freeSpot,heading,opening,closing,farewell,Role.inHead,Role.inTail,role,w]

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {e f g : E} {p q : Spot} {m m' : Nat} {r r' : StepOut Loc}

theorem _root_.Lachesis.Fp4.Did.at_line (D : Did T t p m r) : (p.pc = 643 → p = grantSpot) ∧ (p.pc = 872 → p = quitSpot t) ∧ (p.pc = 881 → p = freeSpot t) := by
  have made := D.made
  refine ⟨fun line => ?_,fun line => ?_,fun line => ?_⟩ <;> (locate made line with w; exact w.1)

/-! ## The records -/

/-- What lane 0 of an even CTA does at the allocation, first its own allocator, then its peer's and their cells. -/
theorem even_record (D : Did T t grantSpot m r) (total : Total (ℓ.prog program) runs v.name) (zero : t.2.val = 0) (even : rank t = 0) :
    ∃ x y z cs, r.own[2]? = some [.acc ⟨[.alloc t.1],.rmw .weak (.alloc 0 16) (some (.wait (.room 16))) x⟩] ∧
      r.own[3]? = some [.acc ⟨[.alloc (2 * pair t + 1)],.rmw .weak (.alloc 0 16) (some (.wait (.room 16))) y⟩] ∧
      r.own[4]? = some [.acc ⟨cs,.rmw .weak (.alloc 0 16) none z⟩] := by
  obtain ⟨_,b,x,y,z,_,_,cs,_,_,_,_,rfl⟩ := T.host.grant0 D.clean (by simp [zero]) even D.took
  have K := kinds_of total D
  have b0 : b = 0 := by
    have := (K.own (k := 2) (j := 0) (a := ⟨[.alloc t.1],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) x⟩) rfl).at_ (l := .alloc t.1) (.head _)
    simp [Does] at this; exact this.2.2.2.2
  subst b0
  exact ⟨x,y,z,cs,rfl,by rw [show 2 * pair t + 1 = other t by rw [other,even]]; rfl,rfl⟩

/-- Lane 0 of an odd CTA first waits for the hand-over byte to be set. -/
theorem odd_record (D : Did T t grantSpot m r) (zero : t.2.val = 0) (odd : rank t = 1) :
    ∃ b, r.own[2]? = some [.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩] := by
  obtain ⟨_,b,_,_,rfl⟩ := T.host.grant1 D.clean (by simp [zero]) odd D.took
  exact ⟨b,rfl⟩

theorem quit_record (D : Did T t (quitSpot t) m r) (zero : t.2.val = 0) : ∃ x, r.own[2]? = some [.acc ⟨[.alloc t.1],.rmw .weak .relinquish none x⟩] := by
  obtain ⟨_,x,_,_,rfl⟩ := T.host.quit D.clean D.took
  exact ⟨x,by simp [syncEvs,zero]⟩

/-! ## The hand-over -/

variable (total : Total (ℓ.prog program) runs v.name)
include total

omit total in
/-- An initial write of a location holds the launch's value. -/
theorem init_value (v : View ℓ runs G) {l : Loc} (init : G.IsInit e) (at_ : G.In e l) : G.fp e = [l] ∧ G.wv e = (ℓ.prog program).init l := by
  obtain ⟨l',z,he⟩ := init
  obtain rfl : l' = l := by simpa [Exec.In,Exec.fp,he,eq_comm] using at_
  exact ⟨by rw [Exec.fp,he],by rw [Exec.wv,he]; exact v.index.part.events.initial_value he⟩

/-- A write of a hand-over byte is an allocation's. -/
theorem handed_by {u : Nat} (T : Tale v (fun t => (runs t).length) wins) (wr : G.Writes e) (ni : ¬G.IsInit e) (at_ : G.In e (.hand u)) :
    ∃ t m r, Did T t grantSpot m r ∧ t.2.val = 0 ∧ u = 2 * pair t ∧
      G.ev e = .own t (t,m) (if rank t = 0 then 6 else 4) (.acc ⟨[.hand u],.write (.strong .relaxed .cluster) (if rank t = 0 then 1 else 0)⟩) := by
  obtain ⟨x,act⟩ := Exec.access_of (.inr wr) ni
  obtain ⟨t,p,m,k,j,r,⟨_,_⟩,D,_,ev,rfl,here,⟨_,_,_,_,rfl⟩ | ⟨line,zero,rfl,_,rfl⟩⟩ := does_at T total (l := .hand u) trivial act at_
  · cases (Exec.own_facts ev).2.2.1.mp wr
  · obtain rfl := D.at_line.1 line; exact ⟨t,m,r,D,zero,here,ev⟩

/-- **The grant behind a lane 0.** Whichever CTA of the pair it is in, all it does past its allocation follows the pair's one
grant, made by the even CTA's. -/
theorem granter (D : Did T t p m r) (zero : t.2.val = 0) (past : grantSpot < p) : ∃ s n q, Did T s grantSpot n q ∧ s.2.val = 0 ∧ rank s = 0 ∧ pair s = pair t ∧
    ∀ {g e : E} {k i : Nat} {fp : List Loc} {b : Option (Use .thread)} {y : Val} {x : Ev Loc},
      G.ev g = .own s (s,n) k (.acc ⟨fp,.rmw .weak (.alloc 0 16) b y⟩) → k < 6 → G.ev e = .own t (t,m) i x → G.AloneBefore g e := by
  obtain ⟨n,q,lt,D'⟩ := D.before (allot_made zero _ _ (.head _)) past
  rcases (show rank t = 0 ∨ rank t = 1 by have := rank_lt t; omega) with even | odd
  · refine ⟨t,n,q,D',zero,even,rfl,fun hg _ he => ?_⟩
    exact .inr (.inr ⟨by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,hg],v.index.part.events.order hg he (.inl lt)⟩)
  obtain ⟨b,rec⟩ := odd_record D' zero odd
  obtain ⟨c,_,hc⟩ := D'.own ⟨total,matched T⟩ (j := 0) (by rw [rec]; rfl)
  obtain ⟨reads,val⟩ := Exec.read_own hc
  have fp := (Exec.own_facts hc).2.1
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total c (.hand (2 * pair t)) reads (by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl)
  obtain ⟨wr,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  -- The byte is set, so a write of 0 is not its source.
  have seen' (fpW : G.fp w = [.hand (2 * pair t)]) (wv : G.wv w = .num 0) : False := by
    cases val.symm.trans (hand_value v rf fp fpW wv (by decide))
  have ni : ¬G.IsInit w := fun init => seen' (init_value v init atW).1 (init_value v init atW).2
  obtain ⟨s,n',q',S,zs,same,hw⟩ := handed_by total T wr ni atW
  have even : rank s = 0 := by
    by_contra no
    rw [ite_eq_right no,ite_eq_right no] at hw
    exact seen' (Exec.own_facts hw).2.1 (by simp [Exec.wv,Exec.acc?,hw,Op.mapR])
  rw [ite_eq_left even,ite_eq_left even] at hw
  have near : pair s = pair t := by omega
  refine ⟨s,n',q',S,zs,even,near,fun hg early he => ?_⟩
  refine .inr (.inl ⟨by simp [Exec.upd?,Exec.acc?,hg,Op.mapR],c,v.index.part.events.order hc he (.inl lt),w,⟨⟨_,rf⟩,?_⟩,
    _,_,_,_,_,_,hg,hw,early⟩)
  refine Exec.MorallyStrong.of_acc hw hc (.inr ⟨?_,?_⟩)
  all_goals simp [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,hw,hc,Op.scope?,Op.mapR,own_clu v T.host hw hc near]

/-! ## Its three steps -/

/-- The state before step `n`, and after the last; and the step. -/
def state : Nat → TmemState
  | 0 => .init
  | 1 => ⟨TmemState.init.sizes.set 0 16,16⟩
  | 2 => ⟨TmemState.init.sizes.set 0 16,0⟩
  | _ => ⟨TmemState.init.sizes,0⟩
def update : Nat → Upd | 0 => .alloc 0 16 | 1 => .relinquish | _ => .dealloc 0 16
def stepSpot (t : Thread ℓ) : Nat → Spot | 0 => grantSpot | 1 => quitSpot t | _ => freeSpot t

omit total in
theorem advances : ∀ n < 3, (update n).eval (.tmem (state n)) = some (.tmem (state (n+1))) := by decide
omit total in
theorem update_inj : ∀ n < 3, ∀ m < 3, update n = update m → n = m := by decide
omit total in
/-- An allocator is empty at launch and after its last step. -/
theorem released : (Val.tmem (state 3)).owed = false ∧ (Val.tmem (state 0)).owed = false := by decide

/-- Step `n` of the allocator of CTA `u`: the grant by the pair's even lane 0, the others by its own. -/
structure Step (T : Tale v (fun t => (runs t).length) wins) (u n : Nat) (e : E) : Prop where
  made : ∃ t m r k b x, Did T t (stepSpot t n) m r ∧ t.2.val = 0 ∧ pair t = u / 2 ∧ rank t = (if n = 0 then 0 else u % 2) ∧ k = (if n = 0 then 2 + u % 2 else 2) ∧
    v.name e = .own t m k 0 ∧ G.ev e = .own t (t,m) k (.acc ⟨[.alloc u],.rmw .weak (update n) b x⟩)
  small : n < 3

variable {u n : Nat}
omit total

theorem Step.facts (s : Step T u n e) : G.Reads e ∧ G.Writes e ∧ ¬G.IsInit e ∧ ¬G.IsNc e ∧ G.In e (.alloc u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩ := s.made
  have ⟨rd,wr,init,nc,_⟩ := Exec.update_own ev
  exact ⟨rd,wr,init,nc,by rw [Exec.In,(Exec.own_facts ev).2.1]; exact .head _⟩

theorem same_thread {s t : Thread ℓ} (p : pair s = pair t) (r : rank s = rank t) (z : s.2.val = 0) (z' : t.2.val = 0) : s = t :=
  Prod.ext (Fin.ext (by rw [← own_eq s,← own_eq t,p,r])) (Fin.ext (z.trans z'.symm))

theorem Step.unique (a : Step T u n e) (b : Step T u n f) : e = f := by
  obtain ⟨t,m,r,k,_,_,D,z,p,q,hk,name,_⟩ := a.made
  obtain ⟨t',m',r',k',_,_,D',z',p',q',hk',name',_⟩ := b.made
  obtain rfl := same_thread (p.trans p'.symm) (q.trans q'.symm) z z'
  obtain ⟨rfl,rfl⟩ := D.same D'
  exact v.index.inj (by rw [name,name',hk,hk'])

theorem Step.index (a : Step T u n e) (b : Step T u m e) : n = m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := a.made
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hf⟩ := b.made
  have eq := he.symm.trans hf
  refine update_inj n a.small m b.small ?_
  injection eq with _ _ _ z; injection z with z; injection z with _ z; injection z

/-- What is carried to a thread's event causes it. -/
theorem carried_cause {t t' : Thread ℓ} {q q' : Thread ℓ × Nat} {k k' : Nat} {x y : Ev Loc} (he : G.ev e = .own t q k x) (hf : G.ev f = .own t' q' k' y)
    (car : G.AloneBefore e f) (ne : e ≠ f) : G.Cause e f :=
  Exec.BaseCause.cause car.reach ne (Exec.proxy_own he) (Exec.proxy_own hf)

theorem spots_rise (t : Thread ℓ) {n m : Nat} (lt : n < m) (hm : m < 3) : stepSpot t n < stepSpot t m := by
  rcases (show n = 0 ∧ m = 1 ∨ n = 0 ∧ m = 2 ∨ n = 1 ∧ m = 2 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [Spot.lt_def] <;> simp [stepSpot,grantSpot,quitSpot,freeSpot]

include total

/-- **The steps are ordered.** -/
theorem Step.before (a : Step T u n e) (b : Step T u m f) (lt : n < m) : G.Cause e f := by
  have ne : e ≠ f := by rintro rfl; exact absurd (a.index b) (by omega)
  have hm := b.small
  obtain ⟨t,i,r,k,bl,x,D,z,p,q,hk,_,he⟩ := a.made
  obtain ⟨t',i',r',k',_,_,D',z',p',q',_,_,hf⟩ := b.made
  by_cases first : n = 0
  · subst first
    obtain ⟨s,j,w,S,zs,rs,ps,carry⟩ := granter total D' z' (by have := spots_rise t' (n := 0) lt hm; exact this)
    obtain rfl := same_thread (ps.trans (p'.trans p.symm)) (rs.trans q.symm) zs z
    obtain ⟨rfl,_⟩ := S.same D
    exact carried_cause he hf (carry he (by rw [hk]; simp only [ite_true]; omega) hf) ne
  · rw [ite_eq_right first] at q
    rw [ite_eq_right (by omega : m ≠ 0)] at q'
    obtain rfl := same_thread (p.trans p'.symm) (q.trans q'.symm) z z'
    have : n = 1 := by omega
    subst this
    exact carried_cause he hf (.inr (.inr ⟨by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,he,update],D.after D' (spots_rise t lt hm) he hf⟩)) ne

/-- **Each step has had the ones before it.** -/
theorem Step.prior (b : Step T u m f) (lt : n < m) : ∃ e, Step T u n e := by
  have hm := b.small
  obtain ⟨t,i,r,_,_,_,D,z,p,q,_,_,_⟩ := b.made
  rw [ite_eq_right (by omega : m ≠ 0)] at q
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · obtain ⟨s,j,w,S,zs,rs,ps,_⟩ := granter total D z (spots_rise t (n := 0) lt hm)
    have own := own_eq s
    obtain ⟨x,y,_,_,r2,r3,_⟩ := even_record S total zs rs
    rcases Nat.mod_two_eq_zero_or_one u with e0 | e1
    · obtain ⟨e,name,ev⟩ := S.own ⟨total,matched T⟩ (j := 0) (by rw [r2]; rfl)
      exact ⟨e,⟨s,j,w,2,_,x,S,zs,by omega,by simp [rs],by simp [e0],name,by rw [ev,show s.1.val = u by omega]; rfl⟩,by omega⟩
    · obtain ⟨e,name,ev⟩ := S.own ⟨total,matched T⟩ (j := 0) (by rw [r3]; rfl)
      exact ⟨e,⟨s,j,w,3,_,y,S,zs,by omega,by simp [rs],by simp [e1],name,by rw [ev,show 2 * pair s + 1 = u by omega]; rfl⟩,by omega⟩
  · obtain rfl : m = 2 := by omega
    obtain ⟨j,w,_,Q⟩ := D.before (allot_made z _ _ (.tail _ (.head _))) (spots_rise t (n := 1) lt hm)
    obtain ⟨x,rec⟩ := quit_record Q z
    obtain ⟨e,name,ev⟩ := Q.own ⟨total,matched T⟩ (j := 0) (by rw [rec]; rfl)
    have own := own_eq t
    exact ⟨e,⟨t,j,w,2,_,x,Q,z,p,by simpa using q,by simp,name,by rw [ev,show t.1.val = u by omega]; rfl⟩,by omega⟩

/-- **Every access of an allocator** is one of its three steps or a peer's wait. -/
theorem stepped (T : Tale v (fun t => (runs t).length) wins) {x : Σ p, Op E p} (act : G.acc? e = some x) (at_ : G.In e (.alloc u)) :
    G.fp e = [.alloc u] ∧ ((∃ n, Step T u n e) ∨ ∃ t q k y, G.ev e = .own t q k (.acc ⟨[.alloc u],.read .weak (.wait .relinquished) y⟩) ∨
      G.ev e = .own t q k (.acc ⟨[.alloc u],.read .weak (.wait (.freed 0 16)) y⟩)) := by
  obtain ⟨t,p,m,k,j,r,⟨_,_⟩,D,name,ev,rfl,what⟩ := does_at T total (l := .alloc u) trivial act at_
  refine ⟨(Exec.own_facts ev).2.1,?_⟩
  have own := own_eq t
  have rl := rank_lt t
  rcases what with ⟨zero,rfl,⟨line,even,hk,rfl,_,rfl⟩ | ⟨line,rfl,rfl,_,rfl⟩ | ⟨line,rfl,rfl,_,rfl⟩⟩ | ⟨_,rfl | rfl⟩
  · obtain rfl := D.at_line.1 line
    exact .inl ⟨0,⟨t,m,r,k,_,_,D,zero,by omega,by simp [even],by simp only [ite_true]; omega,name,ev⟩,by decide⟩
  · obtain rfl := D.at_line.2.1 line
    exact .inl ⟨1,⟨t,m,r,_,_,_,D,zero,by omega,by simp only [one_ne_zero,ite_false]; omega,by simp,name,ev⟩,by decide⟩
  · obtain rfl := D.at_line.2.2 line
    exact .inl ⟨2,⟨t,m,r,_,_,_,D,zero,by omega,by simp only [OfNat.ofNat_ne_zero,ite_false]; omega,by simp,name,ev⟩,by decide⟩
  · exact .inr ⟨_,_,_,_,.inl ev⟩
  · exact .inr ⟨_,_,_,_,.inr ev⟩

/-- **The state a step reads is the one the steps before it left.** -/
theorem Step.states : ∀ {n : Nat} {e : E}, Step T u n e → G.rv e = .tmem (state n) ∧ G.wv e = .tmem (state (n+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e s
  obtain ⟨rd,wr,init,nc,at_⟩ := s.facts
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩ := id s.made
  obtain ⟨w,rf,ww,atW,same⟩ := v.admitted.word rd (l := .alloc u) (by rw [Exec.fp,ev]; rfl)
  have value : G.wv w = .tmem (state n) := by
    by_cases iw : G.IsInit w
    · rcases Nat.eq_zero_or_pos n with rfl | pos
      · exact (init_value v iw atW).2
      obtain ⟨y,sy⟩ := s.prior total pos
      obtain ⟨_,wy,iy,_,atY⟩ := sy.facts
      exact (v.admitted.no_read_init rf nc iw wy atY iy (by rintro rfl; exact absurd (sy.index s) (by omega)) (sy.before total s pos)).elim
    obtain ⟨x,act⟩ := Exec.access_of (.inr ww) iw
    rcases (stepped total T act atW).2 with ⟨m,sw⟩ | ⟨_,_,_,_,hw | hw⟩
    swap; · simp [Exec.Writes,Exec.acc?,hw,Op.writes,Op.mapR] at ww
    swap; · simp [Exec.Writes,Exec.acc?,hw,Op.writes,Op.mapR] at ww
    rcases Nat.lt_trichotomy m n with lt | rfl | gt
    · by_cases next : m+1 = n
      · subst next; exact (ih m lt sw).2
      obtain ⟨y,sy⟩ := s.prior total (show m+1 < n by omega)
      obtain ⟨_,wy,iy,_,atY⟩ := sy.facts
      have ne₁ : y ≠ w := by rintro rfl; exact absurd (sy.index sw) (by omega)
      have ne₂ : y ≠ e := by rintro rfl; exact absurd (sy.index s) (by omega)
      exact (v.admitted.no_read_overwritten rf nc wy atY ne₁ ne₂ (sy.before total s (by omega))
        (v.admitted.co_of_cause ww wy ⟨_,atW,atY⟩ ne₁.symm (sw.before total sy (by omega)))).elim
    · obtain rfl := sw.unique s
      exact (v.admitted.rf_self rf iw).elim
    · exact (v.admitted.not_cause_rf rf nc (s.before total sw gt)).elim
  have read : G.rv e = .tmem (state n) := by rw [← value]; exact same (by rw [value]; rfl)
  obtain ⟨_,_,_,_,rv,wv⟩ := Exec.update_own ev
  rw [read] at rv; subst rv
  exact ⟨read,by rw [wv,advances n s.small]; rfl⟩

end Lachesis.Fp4.Valid
