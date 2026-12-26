import Kernels.GemmFp4.Posted

/-! # An allocation precedes every return and free on the same pair -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f q : E} {u : Nat} {t : Thread ℓ} {i : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad


omit a h hr ad in
theorem issued_index {k x} (ev : X.ev e = .own t (t,i) k x) : i < (runs t).length := by
  obtain ⟨m,_,_,eq,hit,_⟩ := hx.upTo.own_at ev
  cases eq
  exact (List.getElem?_eq_some_iff.mp hit).1

theorem issue_grant {c : Slot} (lead : t.2.val = 0) (even : rank t = 0)
    (slot : (tape t (wins ℓ t))[i]? = some c) (op : c.op.isSome) (spot : c.spot = grantAt)
    (lt : i < (runs t).length) :
    ∃ g b y, X.ev g = .own t (t,i) 2 (.acc ⟨[.alloc (2 * pair t) 2],
      .rmw .weak (.alloc b 16) (some (.wait (.room 16))) y⟩) := by
  have zero : kind t = 0 := by simp [kind,lead]
  obtain ⟨r,s,z,row,ok,took⟩ := (Window.full hx).passed h a hr ad lt le_rfl slot op
  rw [spot] at took
  obtain ⟨told,key,b,cs,late,_,_,_,eq⟩ := (take_record h zero took).2 (.inl ok)
  have at_ : ownAt runs t i 2 0 = some (.acc ⟨[.alloc (2 * pair t) 2],
      .rmw .weak (.alloc b 16) (some (.wait (.room 16))) (told.own 2)⟩) := by
    rw [ownAt,row,Option.bind_some,eq]
    simp only [ite_eq_left lead,even]
    rfl
  obtain ⟨g,ev⟩ := hx.own_event at_
  exact ⟨g,_,_,ev⟩

/-- This also applies to the cell grant, a later stage of the same instruction. -/
theorem leader_before {c : Slot} {x : Ev Loc} {k : Nat}
    (lead : t.2.val = 0) (zero : kind t = 0)
    (slot : (tape t (wins ℓ t))[i]? = some c) (late : grantAt < c.spot)
    (ev : X.ev e = .own t (t,i) k x) :
    ∃ (s : Thread ℓ) (m : Nat) (d : Slot), s.2.val = 0 ∧ pair s = pair t ∧ rank s = 0 ∧
      (tape s (wins ℓ s))[m]? = some d ∧ d.op.isSome ∧ d.spot = grantAt ∧ m < (runs s).length ∧
      ∀ {g k' fp b test y}, X.ev g = .own s (s,m) k' (.acc ⟨fp,.rmw .weak (.alloc b 16) test y⟩) →
        k' < 5 → X.AloneBefore g e := by
  obtain ⟨n,d,at_,op,site⟩ := at_tensor (p := grantAt) zero (.inl rfl)
  have lt := (sorted_index (tape_sorted _ _) at_ slot).1.mp (site.symm ▸ late)
  have past := lt.trans (issued_index hx ev)
  by_cases even : rank t = 0
  · refine ⟨t,n,d,lead,rfl,even,at_,op,site,past,?_⟩
    intro g j fp b test y hg _
    exact .inr (.inr (.inl ⟨by rw [allocator_acc hg,tcgen05,hg],hx.upTo.order hg ev (.inl lt)⟩))
  have odd : rank t = 1 := by have := rank_lt t; omega
  obtain ⟨r,z,z',row,ok,took⟩ := (Window.full hx).passed h a hr ad past le_rfl at_ op
  rw [site] at took
  obtain ⟨y,read⟩ := ((grant_steps h zero took (.inl ok)).1 lead).2.2 odd
  obtain ⟨q,got⟩ := hx.own_event (t := t) (i := n) (k := 2) (j := 0)
    (x := .acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩)
    (by rw [ownAt,row,Option.bind_some,read]; rfl)
  obtain ⟨s,m,d',w,_,sl,same,sr,slot',op',spot',set,rf⟩ := from_leader a h hr hx ad got
  have group : X.cluOf w = X.cluOf q := by
    obtain ⟨_,_,_,_,_,_,clu,_⟩ := hx.upTo
    rw [cluOf,cluOf,hx.upTo.own_cta set,hx.upTo.own_cta got,clu]
    exact h.clu_same same
  have strong : X.MorallyStrong w q := .of_acc set got (.inr
    ⟨by simp [ScopeIncludes,scope?,acc?,set,Op.scope?,group],by simp [ScopeIncludes,scope?,acc?,got,Op.scope?,group]⟩)
  refine ⟨s,m,d',sl,same,sr,slot',op',spot',issued_index hx set,?_⟩
  intro g j fp b test y hg early
  exact .inr (.inl ⟨by rw [upd?,acc?,hg]; rfl,q,hx.upTo.order got ev (.inl lt),
    w,⟨.of_lone rf (by simp [Exec.In,Exec.fp,got,Ev.fp]),strong⟩,_,_,_,_,_,_,hg,set,early⟩)

/-- A permit return or deallocation has a strictly earlier allocation in coherence order. -/
theorem pool_prior (hi : ¬X.IsInit e) (wr : X.Writes e) (mem : X.In e (.alloc u 2)) :
    (∃ b, X.upd? e = some (.alloc b 16)) ∨
    ∃ g b, ¬X.IsInit g ∧ X.Writes g ∧ X.In g (.alloc u 2) ∧ X.upd? g = some (.alloc b 16) ∧ X.co g e := by
  obtain ⟨t,m,c,lane,zero,rfl,slot,op,site⟩ := (Window.full hx).pool_writer h a hr ad hi wr mem
  rcases site with ⟨_,_,b,y,ev,_⟩|⟨pc,_,tail,y,ev⟩
  · exact .inl ⟨b,by rw [upd?,acc?,ev]; rfl⟩
  obtain ⟨s,n,d,lead,same,even,hit,ok,at_,lt,carry⟩ := leader_before a h hr hx ad lane zero slot
    (by rw [tail]; simp [Spot.lt_def,grantAt,farewell]) ev
  obtain ⟨g,b,x,grant⟩ := issue_grant a h hr hx ad lead even hit ok at_ lt
  rw [same] at grant
  have gw : X.Writes g := by rw [Writes,acc?,grant]; rfl
  have gm : X.In g (.alloc (2 * pair t) 2) := by simp [Exec.In,fp,grant,Ev.fp]
  have ne : g ≠ e := by rintro rfl; rw [grant] at ev; simp [leaveOp] at ev
  refine .inr ⟨g,b,by simp [IsInit,grant],gw,gm,by rw [upd?,acc?,grant]; rfl,?_⟩
  exact ad.co_of_cause gw wr ⟨_,gm,mem⟩ ne
    ((carry grant (by decide)).reach.cause ne (by simp [proxy,grant]) (by simp [proxy,ev]))

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.pool_prior
