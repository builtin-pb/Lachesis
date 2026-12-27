import Kernels.GatedDelta.Rounds
import Kernels.GatedDelta.Returns
import Kernels.GatedDelta.TruthCross

/-! # A warp's own barrier

What a lane does before the barrier comes before what another does behind it: the arrivals at one meeting are at one line of the script. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Paths Ledger Protocol
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}

namespace Scene.Books
variable {σ : Scene H} (B : σ.Books) {i r pc : Nat} {s : Line} {x : Tree.Item}

/-- A cue that a thread has gone past, with the record that did so. -/
theorem _root_.Lachesis.GatedDelta.Scene.passed (hs : (σ.lines t)[r]? = some s) (tight : ¬s.Loose) (hi : i ≤ (σ.tags t).length) (lt : r < σ.spot t i) :
    ∃ n x, n < i ∧ σ.At t r n s x ∧ r < σ.spot t (n+1) := by
  obtain ⟨n,x,_,tag,at_,fit,nx⟩ := (σ.placed t).full hs tight (lt.trans_le ((σ.placed t).mono hi))
  refine ⟨n,x,?_,⟨hs,tag,at_,fit⟩,nx⟩
  by_contra ge
  exact absurd ((σ.placed t).mono (Nat.le_of_not_lt ge)) (by omega)

include B in
/-- **Past the warp's barrier** every lane has arrived at that meeting, at the same line of its script, and its arrival came first. -/
theorem warp (A : σ.At t r i s x) (nx : r < σ.spot t (i+1)) (hs : s.2.2.sync = .warp pc) (hl : line pc = (none,.barWarp (.imm full))) (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ a b j va vb, (σ.lines u)[σ.spot u j]? = some (s.1,s.2.1,⟨pc,.warp pc,[]⟩) ∧
      H.X.ev a = .own u (u,j) 0 (.acc va) ∧ H.X.ev b = .own t (t,i) 1 (.acc vb) ∧ H.X.tcgen05 a = false ∧ H.X.tcgen05 b = false ∧ H.X.BasePath a b := by
  have fit := A.fits.sync.2
  rw [hs] at fit
  obtain ⟨q,next,h⟩ := fit
  obtain ⟨hx,good⟩ := B.at_ A.tag
  have act := (Tree.ask.inj h).1
  have D := hx.does
  rw [← act] at D
  obtain ⟨p,e,-⟩ := id D
  have rec_ : x.recd = _ := e
  have fine := good.1
  rw [rec_] at fine
  obtain ⟨sites,-,-,full_⟩ := Tree.meetRecord_ok fine
  have full_ := rec_.trans full_
  have hr := σ.item A.tag
  have mine : Warp.MeetR x.recd (.meet t.1 (wp t) full x.m) ⟨pc,0⟩ x.told.ins := ⟨0,0,by rw [full_]; rfl⟩
  have o1 := H.offer hr mine
  have hb : line (H.st t i).pc = (none,.barWarp (.imm full)) := by rw [← o1.2.1]; exact hl
  obtain ⟨j,s',hj,m1,past,⟨l,o,ins,hm⟩,same⟩ := H.crosses (u := u) hr hb good.1 (fun _ _ _ _ _ h => σ.here h) hc hw
  have o2 := H.offer hj hm
  obtain ⟨p1,p2,hm'⟩ := id hm
  have site : o.site = pc := by
    have : x.told.ins ⟨ln u,Nat.mod_lt _ (by decide)⟩ = some o := by
      refine (H.issued.2.1 t i 0 0 _ ⟨pc,0⟩ _ (by rw [ownAt,hr,full_]; rfl) _ _).mpr ⟨u,j,p1,p2,ins,?_,rfl⟩
      rw [ownAt,hj]
      have := (Loc.meet.inj o1.1).2.2.2
      rw [o2.1,m1,← this,congrArg Fin.val hc,hw] at hm'
      exact hm'
    have h := List.all_eq_true.mp sites ⟨ln u,Nat.mod_lt _ (by decide)⟩ (List.mem_finRange _)
    rw [this] at h
    simpa using h
  obtain ⟨a,b,va,vb,ha,hb,ta,tb,path⟩ := same (by rw [← o2.2.1,site,← o1.2.1])
  obtain ⟨j0,n0,y,hj0,hy,hya,-⟩ := B.L.own ha
  obtain rfl := (Prod.mk.inj hj0).2
  have tag := (hy.mark (fun _ _ _ _ _ h => σ.here h)).2.1
  rw [B.tags] at tag
  obtain rfl := Option.some.inj (hj.symm.trans hy.runs)
  have mem : Ev.meet l o ins ∈ y.recd.own.flatten := by
    obtain ⟨st,h1,h2⟩ := Option.bind_eq_some_iff.mp hm'
    exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? h1,List.mem_of_getElem? h2⟩
  obtain ⟨m3,m2,-⟩ := hy.meets mem
  have e1 := (Loc.meet.inj (m3.symm.trans o2.1)).2.2.2
  have e2 := (Loc.meet.inj o1.1).2.2.2
  have ym : y.m = x.m := e1.trans (m1.trans e2.symm)
  have mark := (B.said t).label A.tag (by rw [← act]; rfl) (A.spot ▸ nx) (A.spot ▸ A.cue) hs
  exact ⟨a,b,j,va,vb,(B.said u).cue tag m2 (by rw [hc,hw,ym]; exact mark),ha,hb,ta,tb,path⟩

end Scene.Books

/-! ## The values back to the loader -/

/-- What the values' reads need of the text: each stands before the warp's barrier. -/
theorem value_early : ((usesOf .state .value).all fun x => Nat.blt x.2.1.pos 3162 && decide (x.2.2.how = none) && Nat.beq x.2.2.j 0) = true := by decide +kernel
theorem value_fill : ((usesOf .loader .value).all fun x => (x.1.any fun c => decide (c.sync = .wait .value true 0 0) && Nat.blt c.pos x.2.1.pos) && decide (x.2.2.how = some .bulkMb) && Nat.beq x.2.2.j 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem line_warp : line 3299 = (none,.barWarp (.imm full)) := by decide +kernel

namespace Scene
variable {σ : Scene H} {t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {W W' : List Cue}

/-- **The values' readers and then the loader**, at a later chunk: the warp's first lane speaks for all, behind the warp's barrier. -/
theorem Uses.value_back (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n W) (hc : c ∈ W) (p' : Piece t' i' n' W') (hc' : c' ∈ W')
    (hz : u.zone = .value) (hz' : u'.zone = .value) (r : role (wp t) = .state) (r' : role (wp t') = .loader) (ht : t.1 = t'.1) (hn : n < n') (stage : n%3 = n'%3) : H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [hz,r] at m
  rw [hz',r'] at m'
  have ok := List.all_eq_true.mp value_early _ m
  have ok' := List.all_eq_true.mp value_fill _ m'
  simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq,Nat.beq_eq] at ok ok'
  obtain ⟨⟨early,how⟩,-⟩ := ok
  obtain ⟨⟨back,how'⟩,-⟩ := ok'
  obtain ⟨c₀,h₀,back⟩ := List.any_eq_true.mp back
  simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at back
  have ne : e ≠ e' := fun h => role_ne (by rw [r,r']; decide) h U U'
  have f := (p.plain hc U.use).1
  have f' := (p'.plain hc' U'.use).1
  have own' : Local H t' e' := ((U'.kind f').resolve_left fun h => by rw [hz'] at h; cases h.2).1
  unfold fit at f f'
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f f'
  obtain ⟨re,b,x,τ,A,P,hh⟩ := U.usual f.1.1.1 f.1.1.2 (by intro a h; rw [h] at f; exact absurd f.1.2 (by simp))
  obtain ⟨re',b',x',τ',A',P',hh'⟩ := U'.usual f'.1.1.1 f'.1.1.2 (by intro a h; rw [h] at f'; exact absurd f'.1.2 (by simp))
  rw [how] at hh; rw [how'] at hh'
  -- the warp's first lane
  have hw : 4 ≤ wp t ∧ wp t < 8 := by have := r; unfold role at this; split_ifs at this; omega
  obtain ⟨v,vc,vw,vl⟩ := H.setup.seated t.1 (w := wp t) (l := 0) (by omega) (by decide)
  have rv : role (wp v) = .state := vw ▸ r
  obtain ⟨iv,q⟩ := block_at rv (m := n) (by rw [vc]; exact p.lt_total hc U.use fun _ => by rw [hz]; decide)
  rw [vl] at q
  have at_ {c : Cue} (h : c ∈ State.block true) : ∃ r : Nat, (σ.lines v)[r]? = some (iv,n,c) := by rw [hσ]; exact List.mem_iff_getElem?.mp (q.lines h)
  obtain ⟨r₁,h₁⟩ := at_ (c := .g 3303 .value true 0 0 .warp) (by decide +kernel)
  obtain ⟨rf,hf⟩ := at_ (c := .proxy 3301) (by decide +kernel)
  obtain ⟨rb,hb⟩ := at_ (c := .warp 3299) (by decide +kernel)
  have lbf : rb < rf := index_lt hb hf (.inr ⟨rfl,by show (_ : Nat) < _; exact of_decide_eq_true rfl⟩)
  have lf1 : rf < r₁ := index_lt hf h₁ (.inr ⟨rfl,by show (_ : Nat) < _; exact of_decide_eq_true rfl⟩)
  -- the loader's wait, and the arrival before it
  obtain ⟨r₀,hr₀⟩ : ∃ r : Nat, (σ.lines t')[r]? = some (i',n',c₀) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p'.lines h₀)
  have tick₀ : Line.tick t' (i',n',c₀) = some (.wait (Channel.value.word true n') (n'/3)) := by simp only [Line.tick,back.1,Sync.tick]; rfl
  have tick₁ : Line.tick v (iv,n,.g 3303 .value true 0 0 .warp) = some (.arrive (Channel.value.word true n') (n/3) (wp v - 4)) := by
    simp only [Line.tick,Sync.tick,Cue.g]
    show some (MbOp.arrive ⟨_,_,(n+0)%3⟩ ((n+0)/3) _) = some (MbOp.arrive ⟨_,_,n'%3⟩ _ _)
    rw [Nat.add_zero,stage]; rfl
  obtain ⟨g,ga,hge,hgi⟩ := P'.touch.unit hh' (by decide)
  have headed : Head H e' t' b' g := ⟨⟨_,_,hgi⟩,.inr ⟨P'.obj,by simp [issueOf,hge]⟩⟩
  obtain ⟨z,_,hz1,path,-⟩ := A'.behind (r₁ := 0) hr₀ tick₀ (index_lt hr₀ A'.cue (.inr ⟨rfl,back.2⟩)) headed (fun h => by simp [Exec.tcgen05,hgi,AsyncOp.tcgen05] at h; cases h)
  have turn : ∀ {a b : Fin k.nctas}, a = b → ∀ {w m q}, (σ.J b).happened (.wait w m) q → (σ.J a).happened (.wait w m) q := by rintro _ _ rfl _ _ q h; exact h
  obtain ⟨a₁,n₁,x₁,A₁,hn₁,mark₁,path₁⟩ := σ.heard (vc.trans ht) h₁ tick₁ (turn (vc.trans ht) hz1) (by omega) (seat h₁ tick₁)
  obtain ⟨ha,ta⟩ : (∃ ac, H.X.ev a₁ = .own v (v,n₁) 0 (.acc ac)) ∧ H.X.tcgen05 a₁ = false := by
    rcases A₁.tells rfl mark₁ hn₁ with ⟨-,_,ha,_,_,rfl⟩ | ⟨_,_,_,_,no,-⟩
    · exact ⟨⟨_,ha⟩,plain_arrive ha⟩
    · cases no
  obtain ⟨_,ha⟩ := ha
  have len : n₁ ≤ (σ.tags v).length := (List.getElem?_eq_some_iff.mp A₁.tag).1.le
  obtain ⟨nf,xf,lf,Af⟩ := σ.reached hf (fun l => by cases l.1) len (A₁.spot ▸ lf1)
  obtain ⟨nb,xb,lb,Ab,nx⟩ := σ.passed hb (fun l => by cases l.1) len (A₁.spot ▸ lbf.trans lf1)
  obtain ⟨φ,_,hφ⟩ := Af.makes Af.fits.sync.2
  have tφ : H.X.tcgen05 φ = false := by simp [Exec.tcgen05,hφ]
  -- the warp's barrier, and what this lane had done before it
  obtain ⟨a,a',j,_,_,stand,ha',hb',ta',tb',path₂⟩ := B.warp Ab nx rfl line_warp (u := t) vc.symm vw.symm
  have less : re < σ.spot t j := index_lt A.cue stand (.inr ⟨rfl,Nat.lt_trans early (by show (_ : Nat) < _; exact of_decide_eq_true rfl)⟩)
  have first : b < j := by
    by_contra ge
    have := (σ.placed t).mono (Nat.le_of_not_lt ge)
    rw [A.spot] at this; omega
  obtain ⟨_,⟨fp,op⟩,he⟩ := P.touch.own hh
  have te : H.X.tcgen05 e = false := by
    obtain ⟨op',hop,hp⟩ := P.touch.usual P.usual
    simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq] at hop
    subst hop
    simp only [Exec.tcgen05,he]
    cases op <;> first | rfl | cases hp
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by obtain ⟨_,_,_,_,_,hcta,_⟩ := id H.graph; rw [hcta]; rfl
  obtain ⟨p2,c2⟩ := P'.slow (by rw [hh']; rfl) own' U'.at_
  have cf : H.X.ctaOf φ = t'.1 := by simp only [Exec.ctaOf,Exec.thOf,hφ]; exact (cta _).trans (congrArg Fin.val (vc.trans ht))
  exact .inl (ProxyPreserved.cross ne (show H.X.BasePath e φ from ((CausalPo.ordinary (H.po he ha' (.inl first)) te ta').base.trans path₂).trans (CausalPo.ordinary (H.po hb' hφ (.inl (Ab.lt Af lbf))) tb' tφ).base).reach
    (.inl (P.fast (by rw [hh]; rfl))) (.inr (ProxyFence.shared hφ p2 (c2.trans cf.symm) fun l hl => ⟨(own' l hl).1,(own' l hl).2.trans cf.symm⟩))
    ((CausalPo.ordinary (H.po hφ ha (.inl lf)) tφ ta).base.trans (path₁.trans path)))

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.warp
#print axioms Lachesis.GatedDelta.Scene.Uses.value_back
