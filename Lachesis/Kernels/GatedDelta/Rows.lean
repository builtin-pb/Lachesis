import Kernels.GatedDelta.Refill

/-! # The inverses' rows

Threads of warps 0 to 3 pass the rows of an inverse to each other: across a bar of the four warps, or across one warp's own
barrier. Between two of these a byte that is written is one thread's. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {W W' : List Cue}

namespace Inverse

def bars : List Nat := [1288,1414,1476,1518,1598,1611]
def joins : List Nat := [1445,1474,1514]

/-- Two uses of one byte at one chunk, the first before the second. -/
def turnT : Test := fun _ c u _ c' u' => !Nat.beq u.j u'.j || !Nat.blt c.pos c'.pos || bars.any (fun b => Nat.blt c.pos b && Nat.blt b c'.pos) ||
  Nat.beq (phase c.pos) (phase c'.pos) && (single c.pos && single c'.pos || !Nat.beq (phase c.pos) 4 && joins.any fun b => Nat.blt c.pos b && Nat.blt b c'.pos)

/-- What every use is, and at a later chunk. -/
def lateT : Test := fun _ c u _ c' u' => decide (u.how = none) && decide (u'.how = none) && Nat.ble u.j 1 && Nat.ble u'.j 1 && (u.part matches .own _) && (!Nat.beq c.pos c'.pos || single c.pos) &&
  (Nat.blt c.pos 1611 || Nat.blt 1288 c'.pos || single c.pos && single c'.pos && Nat.beq (phase c.pos) 6 && Nat.beq (phase c'.pos) 0)

set_option maxRecDepth 100000 in
theorem turn_ok : pairsOf .inverse .inverse .inverse turnT = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem late_ok : pairsOf .inverse .inverse .inverse lateT = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem join_lines : ∀ b ∈ joins, line b = (none,.barWarp (.imm full)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem bars_in {h : Nat} (hh : h < 2) : ∀ b ∈ bars, (⟨b,.bar .inverse,[]⟩ : Cue) ∈ block h := by
  have : h = 0 ∨ h = 1 := by omega
  rcases this with rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
theorem joins_in {h : Nat} (hh : h < 2) : ∀ b ∈ joins, (⟨b,.warp b,[]⟩ : Cue) ∈ block h := by
  have : h = 0 ∨ h = 1 := by omega
  rcases this with rfl | rfl <;> decide +kernel

/-- A cue but for its uses. -/
def bone (s : Line) : Nat × Nat × Nat × Sync := (s.1,s.2.1,s.2.2.pos,s.2.2.sync)

/-- All inverses' scripts have the same cues but for the uses. -/
theorem bones (ht : t.1 = t'.1) : (script t).map bone = (script t').map bone := by
  have b (i n h h' : Nat) : ((block h).map fun c => ((i,n,c) : Line)).map bone = ((block h').map fun c => ((i,n,c) : Line)).map bone := rfl
  unfold script
  rw [← ht]
  simp only [List.map_cons,List.map_append,List.map_flatMap,b _ _ (t.2/64) (t'.2/64)]

/-- A byte of one stage, by its place there: its thread at the lines of one, else its warp. -/
theorem place (lt : t.2.val < 128) (even : n%2 = 0) (hc : c ∈ block (t.2/64)) (hu : u ∈ c.uses) (z : u.zone = .inverse) {q : Nat} (hp : u.part = .own q) (h : u.Cells t n l) :
    ∃ o, l = sm t.1 (u.start n + o) ∧ (single c.pos = true → threadAt u.j c.pos (o/2) = t.2) ∧ (phase c.pos ≠ 4 → warpAt u.j c.pos (o/2) = t.2/32) := by
  obtain ⟨rfl,-,⟨-,m⟩ | no⟩ := owns (by omega) c hc u hu q hp
  · have ck := checked lt
    simp only [checks,Bool.and_eq_true] at ck
    have ck := List.all_eq_true.mp ck.1.1 _ m
    simp only [Bool.and_eq_true] at ck
    obtain ⟨⟨w,wo⟩,th⟩ := ck
    obtain ⟨r,hr,b,hb,rfl⟩ := (laid lt even c hc u hu hp).byte hp h
    have w := List.all_eq_true.mp w r hr
    simp only [Bool.and_eq_true,Nat.beq_eq] at w
    refine ⟨r.1+b,by rw [Nat.add_assoc],fun s => ?_,fun s => ?_⟩
    · unfold threadOk at th
      rw [s] at th
      have := List.all_eq_true.mp (List.all_eq_true.mp th r hr) (b/2) (List.mem_range.mpr (by omega))
      rw [show (r.1+b)/2 = r.1/2+b/2 by omega]; exact Nat.eq_of_beq_eq_true this
    · unfold warpOk at wo
      rw [show (phase c.pos == 4) = false by simpa using s] at wo
      have := List.all_eq_true.mp (List.all_eq_true.mp wo r hr) (b/2) (List.mem_range.mpr (by omega))
      rw [show (r.1+b)/2 = r.1/2+b/2 by omega]; exact Nat.eq_of_beq_eq_true this
  · rw [z] at no; cases no.1

theorem threadAt_phase {s s' pc pc' x : Nat} (h : phase pc = phase pc') (hs : s = s') : threadAt s pc x = threadAt s' pc' x := by subst hs; unfold threadAt warpAt; rw [h]
theorem warpAt_phase {s s' pc pc' x : Nat} (h : phase pc = phase pc') (hs : s = s') : warpAt s pc x = warpAt s' pc' x := by subst hs; unfold warpAt; rw [h]
end Inverse

namespace Scene.Uses

/-- **From one thread to another** through accesses in order, the first behind a use and the second before one, all ordinary. -/
theorem hop (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (f : fit u = true) (f' : fit u' = true) (how : u.how = none) (how' : u'.how = none) (ne : e ≠ e')
    {a b : H.E} {ia ib pa pb : Nat} {va vb : Access Loc Empty .thread} {sa sb : Line} (ha : H.X.ev a = .own t (t,ia) pa (.acc va)) (hb : H.X.ev b = .own t' (t',ib) pb (.acc vb))
    (ta : H.X.tcgen05 a = false) (tb : H.X.tcgen05 b = false) (path : H.X.BasePath a b)
    (la : (σ.lines t)[σ.spot t ia]? = some sa) (lt : Before (i,n,c) sa) (lb : (σ.lines t')[σ.spot t' ib]? = some sb) (lt' : Before sb (i',n',c')) : H.X.Cause e e' := by
  unfold fit at f f'
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f f'
  obtain ⟨r,j,x,τ,A,P,hh⟩ := U.usual f.1.1.1 f.1.1.2 (by intro a h; rw [h] at f; exact absurd f.1.2 (by simp))
  obtain ⟨r',j',x',τ',A',P',hh'⟩ := U'.usual f'.1.1.1 f'.1.1.2 (by intro a h; rw [h] at f'; exact absurd f'.1.2 (by simp))
  rw [how] at hh; rw [how'] at hh'
  have go {t : Thread k} {p q r r' : Nat} {s s' : Line} (hp : (σ.lines t)[r]? = some s) (hq : (σ.lines t)[r']? = some s') (sp : σ.spot t p = r) (sq : σ.spot t q = r') (lt : Before s s') : p < q := by
    by_contra ge
    have := (σ.placed t).mono (Nat.le_of_not_lt ge)
    have := index_lt hp hq lt
    omega
  have ord {t : Thread k} {e : H.E} {i : Nat} {r τ} (P : Plain H e t i r τ) (hh : τ.how = none) : H.X.tcgen05 e = false := by
    obtain ⟨_,⟨fp,op⟩,he⟩ := P.touch.own hh
    obtain ⟨op',hop,hp⟩ := P.touch.usual P.usual
    simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq] at hop
    subst hop
    simp only [Exec.tcgen05,he]
    cases op <;> first | rfl | cases hp
  obtain ⟨_,_,he⟩ := P.touch.own hh
  obtain ⟨_,_,he'⟩ := P'.touch.own hh'
  exact (show H.X.BasePath e e' from ((CausalPo.ordinary (H.po he ha (.inl (go A.cue la A.spot rfl lt))) (ord P hh) ta).base.trans path).trans
    (CausalPo.ordinary (H.po hb he' (.inl (go lb A'.cue rfl A'.spot lt'))) tb (ord P' hh')).base).reach.cause ne (P.fast (by rw [hh]; rfl)) (P'.fast (by rw [hh']; rfl))

/-- **Behind a bar** every thread of the four warps has arrived at its own cue of it. -/
theorem barred (B : σ.Books) (hσ : σ.lines = scriptOf) (U' : σ.Uses e' l t' i' n' c' u') (r : role (wp t) = .inverse) (r' : role (wp t') = .inverse) (ht : t.1 = t'.1) {ib nb b : Nat} (hb : b ∈ Inverse.bars)
    (p : Piece t ib nb (Inverse.block (t.2/64))) (lt' : Before (ib,nb,⟨b,.bar .inverse,[]⟩) (i',n',c')) :
    ∃ (q ia ig : Nat) (s₂ : Line) (xa y : Tree.Item) (a g : H.E), σ.At t q ia (ib,nb,⟨b,.bar .inverse,[]⟩) xa ∧ σ.At t' q ig s₂ y ∧ Before s₂ (i',n',c') ∧
      H.X.ev a = .own t (t,ia) 2 (Paths.Ledger.arrival .inverse t.1 xa) ∧ H.X.ev g = .own t' (t',ig) 3 (Paths.Ledger.passage .inverse t.1 y) ∧ H.X.BasePath a g := by
  have hw : ∀ {t : Thread k}, role (wp t) = .inverse → wp t < 4 := by intro t r; unfold role at r; split_ifs at r; assumption
  obtain ⟨q,hq⟩ : ∃ q : Nat, (σ.lines t)[q]? = some (ib,nb,⟨b,.bar .inverse,[]⟩) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p.lines (Inverse.bars_in (by have := hw r; unfold wp at this; omega) b hb))
  have eq : (σ.lines t).map Inverse.bone = (σ.lines t').map Inverse.bone := by rw [hσ]; unfold scriptOf; rw [r,r']; exact Inverse.bones ht
  have other := congrArg (·[q]?) eq
  simp only [List.getElem?_map,hq,Option.map_some] at other
  obtain ⟨⟨i₂,n₂,c₂⟩,hq',bone⟩ := Option.map_eq_some_iff.mp other.symm
  simp only [Inverse.bone,Prod.mk.injEq] at bone
  obtain ⟨rfl,rfl,pos,sync⟩ := bone
  have lt' : Before (i₂,n₂,c₂) (i',n',c') := by unfold Before at lt' ⊢; dsimp only at lt' ⊢; rw [pos]; exact lt'
  obtain ⟨re,j,x,τ,A,-,-⟩ := id U'.spot
  obtain ⟨m,y,-,A₂⟩ := σ.reached hq' (fun l => by have := l.1; dsimp only at this; rw [sync] at this; cases this) (List.getElem?_eq_some_iff.mp A.tag).1.le (A.spot ▸ index_lt hq' A.cue lt')
  have same : rounds (σ.lines t) .inverse q = rounds (σ.lines t') .inverse q := by
    have go (S : List Line) : rounds S .inverse q = ((S.map Inverse.bone).take q).countP fun s => decide (s.2.2.2 = .bar .inverse) := by rw [← List.map_take,List.countP_map]; rfl
    rw [go,go,eq]
  obtain ⟨ia,xa,a,g,Aa,ha,hg,path⟩ := B.meet (z := .inverse) (by decide) (p := wp t) (by simp [Bar.seat,hw r]) hq A₂ ht rfl sync same
  exact ⟨q,ia,m,_,xa,y,a,g,Aa,A₂,lt',ha,hg,path⟩

/-- **Across a bar.** -/
theorem over (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (f : fit u = true) (f' : fit u' = true) (how : u.how = none) (how' : u'.how = none) (ne : e ≠ e')
    (r : role (wp t) = .inverse) (r' : role (wp t') = .inverse) (ht : t.1 = t'.1) {ib nb b : Nat} (hb : b ∈ Inverse.bars) (p : Piece t ib nb (Inverse.block (t.2/64)))
    (lt : Before (i,n,c) (ib,nb,⟨b,.bar .inverse,[]⟩)) (lt' : Before (ib,nb,⟨b,.bar .inverse,[]⟩) (i',n',c')) : H.X.Cause e e' := by
  obtain ⟨q,ia,m,s₂,xa,y,a,g,Aa,A₂,lt',ha,hg,path⟩ := U'.barred B hσ r r' ht hb p lt'
  exact U.hop U' f f' how how' ne ha hg (by simp [Exec.tcgen05,ha,Paths.Ledger.arrival]) (by simp [Exec.tcgen05,hg,Paths.Ledger.passage]) path (by rw [Aa.spot]; exact Aa.cue) lt (by rw [A₂.spot]; exact A₂.cue) lt'

/-- **Across a warp's barrier.** -/
theorem over_warp (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (f : fit u = true) (f' : fit u' = true) (how : u.how = none) (how' : u'.how = none) (ne : e ≠ e')
    (ht : t.1 = t'.1) (hw : wp t = wp t') (hi : wp t' < 4) {ib nb b : Nat} (hb : b ∈ Inverse.joins) (p : Piece t' ib nb (Inverse.block (t'.2/64)))
    (lt : Before (i,n,c) (ib,nb,⟨b,.warp b,[]⟩)) (lt' : Before (ib,nb,⟨b,.warp b,[]⟩) (i',n',c')) : H.X.Cause e e' := by
  obtain ⟨q,hq⟩ : ∃ q : Nat, (σ.lines t')[q]? = some (ib,nb,⟨b,.warp b,[]⟩) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p.lines (Inverse.joins_in (by have := hi; unfold wp at this; omega) b hb))
  obtain ⟨re,j,x,τ,A,-,-⟩ := id U'.spot
  obtain ⟨m,y,-,A₂,nx⟩ := σ.passed hq (fun l => by cases l.1) (List.getElem?_eq_some_iff.mp A.tag).1.le (A.spot ▸ index_lt hq A.cue lt')
  obtain ⟨a,g,ia,_,_,stand,ha,hg,ta,tg,path⟩ := B.warp A₂ nx rfl (Inverse.join_lines b hb) (u := t) ht hw
  exact U.hop U' f f' how how' ne ha hg ta tg path stand lt (by rw [A₂.spot]; exact A₂.cue) lt'

/-- **Two threads' uses of an inverse's byte.** -/
theorem rows (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n W) (hc : c ∈ W) (p' : Piece t' i' n' W') (hc' : c' ∈ W')
    (r : role (wp t) = .inverse) (r' : role (wp t') = .inverse) (z : u.zone = .inverse) (z' : u'.zone = .inverse) (ht : t.1 = t'.1) (w : H.X.Writes e ∨ H.X.Writes e') (ne : e ≠ e') (other : t ≠ t')
    (st : (n+u.j)%3 = (n'+u'.j)%3) (le : n+u.j ≤ n'+u'.j) (lt : n+u.j = n'+u'.j → c.pos ≤ c'.pos) : (n+u.j = n'+u'.j → c.pos < c'.pos) ∧ H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [r,z] at m; rw [r',z'] at m'
  have wu : u.write = true ∨ u'.write = true := w.imp (U.writes ·) (U'.writes ·)
  have late := pairsOf.get Inverse.late_ok m m' wu
  have late' := pairsOf.get Inverse.late_ok m' m wu.symm
  have turn := pairsOf.get Inverse.turn_ok m m' wu
  simp only [Inverse.lateT,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at late late'
  obtain ⟨⟨⟨⟨⟨⟨how,how'⟩,j1⟩,j1'⟩,own⟩,same⟩,late⟩ := late
  replace own' := late'.1.1.2
  replace same' := late'.1.2
  obtain ⟨q,own⟩ : ∃ q, u.part = .own q := by split at own; exacts [⟨_,‹_›⟩,by cases own]
  obtain ⟨q',own'⟩ : ∃ q, u'.part = .own q := by split at own'; exacts [⟨_,‹_›⟩,by cases own']
  obtain ⟨eW,two,-⟩ := p.of_inverse r
  obtain ⟨eW',two',-⟩ := p'.of_inverse r'
  subst eW eW'
  have hw : ∀ {t : Thread k}, role (wp t) = .inverse → wp t < 4 := by intro t r; unfold role at r; split_ifs at r; assumption
  have f := (p.plain hc U.use).1
  have f' := (p'.plain hc' U'.use).1
  obtain ⟨o,ho,th,wa⟩ := Inverse.place (by have := hw r; unfold wp at this; omega) two hc U.use z own U.cells
  obtain ⟨o',ho',th',wa'⟩ := Inverse.place (by have := hw r'; unfold wp at this; omega) two' hc' U'.use z' own' U'.cells
  obtain rfl : o = o' := by
    have := (sm_inj (ho.symm.trans ho')).2
    have := Use.start_eq (n := n) (n' := n') (z.trans z'.symm) (by rw [z]; exact st)
    omega
  have no (h : (t.2 : Nat) = t'.2) : False := other (Prod.ext ht (Fin.ext h))
  -- threads that are named by the byte are one
  have one (s : Inverse.single c.pos = true) (s' : Inverse.single c'.pos = true) (h : Inverse.phase c.pos = Inverse.phase c'.pos) (j : u.j = u'.j) : False :=
    no ((th s).symm.trans ((Inverse.threadAt_phase h j).trans (th' s')))
  rcases Nat.lt_or_eq_of_le le with less | eq
  · refine ⟨fun h => by omega,?_⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at late
    have nn : n < n' := by omega
    rcases late with (h | h) | h
    · exact U.over B hσ U' f f' how how' ne r r' ht (b := 1611) (by decide) p (.inr ⟨rfl,h⟩) (.inl nn)
    · obtain ⟨i₂,q⟩ : ∃ i₂, Piece t i₂ n' (Inverse.block (t.2/64)) := by
        obtain ⟨i₂,q⟩ := pair_at (.inl r) (m := n') (by rw [ht]; exact (p'.of_inverse r').2.2)
        rw [ite_eq_left r,show 2*(n'/2) = n' by omega] at q
        exact ⟨i₂,q⟩
      exact U.over B hσ U' f f' how how' ne r r' ht (b := 1288) (by decide) q (.inl nn) (.inr ⟨rfl,h⟩)
    · refine (no ((th h.1.1.1).symm.trans (.trans ?_ (th' h.1.1.2)))).elim
      unfold Inverse.threadAt; rw [h.1.2,h.2]; rfl
  · replace lt := lt eq
    have jj : u.j = u'.j ∧ n = n' := by omega
    obtain ⟨j,rfl⟩ := jj
    have pos : c.pos < c'.pos := by
      refine Nat.lt_of_le_of_ne lt fun h => ?_
      rw [h] at same same'
      simp only [Nat.beq_refl,Bool.not_true,Bool.false_or] at same
      exact one (h ▸ same) same (by rw [h]) j
    refine ⟨fun _ => pos,?_⟩
    simp only [Inverse.turnT,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,Nat.blt_eq,Nat.beq_eq,Bool.not_eq_true',j,Nat.beq_refl,Bool.true_eq_false,Bool.false_eq_true,false_or] at turn
    rcases turn with (h | ⟨b,hb,h1,h2⟩) | ⟨h,⟨s,s'⟩ | ⟨four,b,hb,h1,h2⟩⟩
    · rw [Nat.blt_eq.mpr pos] at h; cases h
    · exact U.over B hσ U' f f' how how' ne r r' ht hb p (.inr ⟨rfl,h1⟩) (.inr ⟨rfl,h2⟩)
    · exact (one s s' h j).elim
    · have four : Inverse.phase c.pos ≠ 4 := fun e => by rw [e] at four; cases four
      exact U.over_warp B hσ U' f f' how how' ne ht ((wa four).symm.trans ((Inverse.warpAt_phase h j).trans (wa' (h ▸ four)))) (hw r') hb p' (.inr ⟨rfl,h1⟩) (.inr ⟨rfl,h2⟩)

end Scene.Uses
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.rows
