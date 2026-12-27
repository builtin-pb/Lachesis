import Kernels.GatedDelta.Order

/-! # Order between two buffers' uses, decided on the scripts

A window is a part of a thread's script, its chunks counted from one of
them. For a use of one thread and a use of another, `Link.by_` finds in
two windows the arrival and the wait that order them. `Link.later` and
`Link.near` say when the wait is for a later phase than the arrival's:
if the second use is of a later chunk of the ring, or if both windows
count from one chunk. -/

namespace Lachesis.GatedDelta
open Front Exec Protocol

open Scene (slow)

/-- Cues with the number of their chunk. -/
abbrev Window := List (Nat × Cue)

/-- The cues of one chunk that make an arrival, a wait, a fence or a barrier. -/
def window (B : List Cue) (a : Nat := 0) : Window := (B.filter fun c => !decide (c.sync = .none)).map fun c => (a,c)

namespace Link

def place (p : Nat × Cue) : Nat × Nat := (p.1,p.2.pos)
def early (a b : Nat × Nat) : Bool := Nat.blt a.1 b.1 || Nat.beq a.1 b.1 && Nat.blt a.2 b.2

/-- The window's cues before a place. -/
def upto (W : Window) (hi : Nat × Nat) : Window := W.filter fun p => early (place p) hi

/-- A cue of the window strictly between two places. -/
def between (W : Window) (lo hi : Nat × Nat) (s : Sync) : Bool := W.any fun p => early lo (place p) && early (place p) hi && decide (p.2.sync = s)

/-- The use at `lo` is over at the arrival at `hi`. -/
def out (W : Window) (how : Option AsyncOp) (lo hi : Nat × Nat) (via : Option AsyncOp) : Bool := match how, via with
  | none, none => early lo hi
  | some .bulkMb, some .bulkMb => decide (lo = hi)
  | some .cpAsync, some .cpArrive => early lo hi
  | some .bulkGroup, none => W.any fun p => early lo (place p) && decide (p.2.sync = .group) && between W (place p) hi (.join (.group true 0))
  | some .tcLd, none => W.any fun p => early lo (place p) && decide (p.2.sync = .join (.tc false)) && between W (place p) hi (.fence .tcBefore)
  | some .tcSt, none => W.any fun p => early lo (place p) && decide (p.2.sync = .join (.tc true)) && between W (place p) hi (.fence .tcBefore)
  | some op, some .commit => op.committed && early lo hi
  | _, _ => false

/-- A cue of the window behind a place. -/
def behind (W : Window) (lo : Nat × Nat) (s : Sync) : Bool := W.any fun p => early lo (place p) && decide (p.2.sync = s)

def cross (W W' : Window) (u u' : Use) (lo hi lo' : Nat × Nat) : Bool :=
  u.zone.tensor || slow u.how == slow u'.how || (u.how == none && slow u'.how && between W lo hi (.fence (.proxy (.sp .shared)))) ||
    (u'.how == none && behind W' lo' (.fence (.proxy (.sp .shared)))) || ((u.how == some .bulkMb || u.how == some .bulkGroup) && !slow u'.how)

/-- `p₁` hands the use `u` at `lo` to a use `u'` that stands behind the whole of `W'`, where `p₀` waits. -/
def by_ (W W' : Window) (lo : Nat × Nat) (u u' : Use) (p₁ p₀ : Nat × Cue) : Bool := match p₁.2.sync, p₀.2.sync with
  | .tell x b _ _ _ via, .wait x' b' _ _ => decide (x = x' ∧ b = b') && out W u.how lo (place p₁) via &&
      (u'.how.all fun op => !op.tcgen05 || behind W' (place p₀) (.fence .tcAfter)) && cross W W' u u' lo (place p₁) (place p₀)
  | _, _ => false

/-- An arrival and a wait of the windows at the lines `h` that satisfy `ok`. -/
def meets (h : List (Nat × Nat)) (W W' : Window) (ok : Nat × Cue → Nat × Cue → Bool) : Bool :=
  h.any fun q => W.any fun p₁ => Nat.beq p₁.2.pos q.1 && W'.any fun p₀ => Nat.beq p₀.2.pos q.2 && ok p₁ p₀

theorem meets.found {h : List (Nat × Nat)} {W W' : Window} {ok : Nat × Cue → Nat × Cue → Bool} (e : meets h W W' ok = true) : ∃ p₁ ∈ W, ∃ p₀ ∈ W', ok p₁ p₀ = true := by
  obtain ⟨_,_,e⟩ := List.any_eq_true.mp e
  obtain ⟨p₁,h₁,e⟩ := List.any_eq_true.mp e
  rw [Bool.and_eq_true] at e
  obtain ⟨p₀,h₀,e⟩ := List.any_eq_true.mp e.2
  rw [Bool.and_eq_true] at e
  exact ⟨p₁,h₁,p₀,h₀,e.2⟩

/-- The second use is of a later chunk of the ring than the first (`strict`), or of that chunk. -/
def later (h : List (Nat × Nat)) (strict : Bool) (W W' : Window) (lo : Nat × Nat) (u : Use) (a' : Nat) (u' : Use) : Bool :=
  meets h W W' fun p₁ p₀ => by_ W W' lo u u' p₁ p₀ && match p₁.2.sync, p₀.2.sync with
    | .tell x b j₁ v₁ _ _, .wait _ _ j₀ v₀ => decide (x ≠ .state ∧ p₁.1 + j₁ + (a' + u'.j) = p₀.1 + j₀ + (lo.1 + u.j) ∧ u.zone.depth % x.depth = 0 ∧ v₁ ≤ 1 ∧ v₀ ≤ 1) &&
        (strict || if x ∈ [.qs,.ks,.kk] then decide (v₁ < v₀ + if b then 0 else 1) else !b)
    | _, _ => false

/-- Both windows count from one chunk. -/
def near (h : List (Nat × Nat)) (W W' : Window) (lo : Nat × Nat) (u u' : Use) : Bool :=
  meets h W W' fun p₁ p₀ => by_ W W' lo u u' p₁ p₀ && match p₁.2.sync, p₀.2.sync with
    | .tell x b j₁ v₁ _ _, .wait _ _ j₀ v₀ => decide (x ≠ .state ∧ v₁ ≤ 1 ∧ v₀ ≤ 1) &&
        (decide (p₁.1 + j₁ < p₀.1 + j₀ ∧ (p₀.1 + j₀ - (p₁.1 + j₁)) % x.depth = 0) ||
          decide (p₁.1 + j₁ = p₀.1 + j₀) && if x ∈ [.qs,.ks,.kk] then decide (v₁ < v₀ + if b then 0 else 1) else !b)
    | _, _ => false

end Link

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t t' : Thread k}

/-- The thread's script has the window, from chunk `n` on. -/
def Scene.Has (σ : Scene H) (t : Thread k) (n : Nat) (W : Window) : Prop := ∀ p ∈ W, ∃ i, (i,n+p.1,p.2) ∈ σ.lines t

/-- The access `e` of location `l` is by the use `u` of the cue `c` at task `i`, chunk `n`. -/
structure Scene.Uses (σ : Scene H) (e : H.E) (l : Loc) (t : Thread k) (i n : Nat) (c : Cue) (u : Use) : Prop where
  use : u ∈ c.uses
  spot : ∃ r a x τ, σ.At t r a (i,n,c) x ∧ Touches H e t a x.recd τ ∧ u.Names t n τ
  at_ : H.X.In e l

namespace Scene
variable {σ : Scene H} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' c₁ c₀ : Cue} {u u' : Use} 

/-- The order of a script. -/
def Before (s s' : Line) : Prop := s.2.1 < s'.2.1 ∨ s.2.1 = s'.2.1 ∧ s.2.2.pos < s'.2.2.pos

theorem index {r r' : Nat} {s s' : Line} (hs : (σ.lines t)[r]? = some s) (hs' : (σ.lines t)[r']? = some s') (h : r < r') : Before s s' := by
  obtain ⟨hr,er⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hr',er'⟩ := List.getElem?_eq_some_iff.mp hs'
  have := List.pairwise_iff_getElem.mp (σ.sorted t) _ _ hr hr' h
  rwa [er,er'] at this

theorem index_lt {r r' : Nat} {s s' : Line} (hs : (σ.lines t)[r]? = some s) (hs' : (σ.lines t)[r']? = some s') (h : Before s s') : r < r' := by
  rcases lt_trichotomy r r' with lt | rfl | gt
  · exact lt
  · cases hs.symm.trans hs'; unfold Before at h; omega
  · have := index hs' hs gt
    unfold Before at h this; omega

theorem Has.index {n : Nat} {W : Window} {p : Nat × Cue} (h : σ.Has t n W) (hp : p ∈ W) : ∃ (i r : Nat), (σ.lines t)[r]? = some (i,n+p.1,p.2) := by
  obtain ⟨i,hi⟩ := h p hp
  obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp hi
  exact ⟨i,r,hr⟩

theorem early_lt {r r' i i' n a a' : Nat} (hs : (σ.lines t)[r]? = some (i,n+a,c)) (hs' : (σ.lines t)[r']? = some (i',n+a',c')) (h : Link.early (a,c.pos) (a',c'.pos) = true) : r < r' := by
  simp only [Link.early,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  refine index_lt hs hs' ?_
  unfold Before; dsimp only; omega

theorem Has.between {W : Window} (h : σ.Has t n W) {lo hi : Nat × Nat} {s : Sync} (hb : Link.between W lo hi s = true) :
    ∃ (i r a : Nat) (c : Cue), (σ.lines t)[r]? = some (i,n+a,c) ∧ c.sync = s ∧ Link.early lo (a,c.pos) = true ∧ Link.early (a,c.pos) hi = true := by
  obtain ⟨p,hp,h1⟩ := List.any_eq_true.mp hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  obtain ⟨i,r,hr⟩ := h.index hp
  exact ⟨i,r,_,_,hr,h1.2,h1.1.1,h1.1.2⟩

theorem out {W : Window} (h : σ.Has t n W) {r r₁ i i₁ a a₁ : Nat} {how via : Option AsyncOp} (hr : (σ.lines t)[r]? = some (i,n+a,c)) (hr₁ : (σ.lines t)[r₁]? = some (i₁,n+a₁,c₁))
    (ok : Link.out W how (a,c.pos) (a₁,c₁.pos) via = true) : Exits (σ.lines t) r r₁ how via := by
  unfold Link.out at ok
  have three {s s' : Sync} (ok : (W.any fun p => Link.early (a,c.pos) (Link.place p) && decide (p.2.sync = s) && Link.between W (Link.place p) (a₁,c₁.pos) s') = true) :
      ∃ (rg rw_ : Nat) (sg sw : Line), (σ.lines t)[rg]? = some sg ∧ sg.2.2.sync = s ∧ (σ.lines t)[rw_]? = some sw ∧ sw.2.2.sync = s' ∧ r < rg ∧ rg < rw_ ∧ rw_ < r₁ := by
    obtain ⟨g,hg,h1⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
    obtain ⟨_,rg,hrg⟩ := h.index hg
    obtain ⟨_,rw_,_,w,hw,sw,l1,l2⟩ := h.between h1.2
    exact ⟨rg,rw_,_,_,hrg,h1.1.2,hw,sw,early_lt hr hrg h1.1.1,early_lt hrg hw l1,early_lt hw hr₁ l2⟩
  split at ok
  · exact .own (early_lt hr hr₁ ok)
  · refine .copy ?_
    have e := of_decide_eq_true ok
    simp only [Prod.mk.injEq] at e
    rcases lt_trichotomy r r₁ with h | h | h
    · have := index hr hr₁ h
      unfold Before at this; dsimp only at this; omega
    · exact h
    · have := index hr₁ hr h
      unfold Before at this; dsimp only at this; omega
  · exact .feed (early_lt hr hr₁ ok)
  · obtain ⟨rg,rw_,sg,sw,h1,h2,h3,h4,l1,l2,l3⟩ := three ok
    exact .send h1 h2 h3 h4 l1 l2 l3
  · obtain ⟨rg,rw_,sg,sw,h1,h2,h3,h4,l1,l2,l3⟩ := three ok
    exact .lane (b := false) h1 h2 h3 h4 l1 l2 l3
  · obtain ⟨rg,rw_,sg,sw,h1,h2,h3,h4,l1,l2,l3⟩ := three ok
    exact .lane (b := true) h1 h2 h3 h4 l1 l2 l3
  · rw [Bool.and_eq_true] at ok
    exact .product (early_lt hr hr₁ ok.2) ok.1
  · cases ok

/-- A seat of an arrival is one of its word's. -/
theorem seat {r : Nat} {s : Line} {w : MbWord} {m p : Nat} (hs : (σ.lines t)[r]? = some s) (tick : s.tick t = some (.arrive w m p)) : p < w.mode.slots := by
  obtain ⟨_,_,pos,op⟩ := locateTick (mark := Line.tick t) (by rw [σ.ticks]) hs tick
  exact (pos.listed.update (Nat.mod_lt _ (by decide)) op).2.2

/-- An ordinary use, its part in the right kind of memory. -/
def fit (u : Use) : Bool := !u.alloc && decide (u.how ≠ some .elem) && !(u.operand matches some (.map _)) &&
  (u.zone.tensor == match u.part with | .all => u.zone.tensor | .half _ | .lanes _ | .own _ => false | .span .. | .rows .. | .region => true)

theorem space_sm (H : History k d) (c o : Nat) : H.X.space (sm c o) = .shared ∧ H.X.home (sm c o) = c := by
  obtain ⟨_,_,_,_,_,_,_,space,home,-⟩ := id H.graph
  exact ⟨by rw [space]; rfl,by rw [home]; rfl⟩

/-- The uses' bytes are the block's. -/
theorem Uses.kind (U : σ.Uses e l t i n c u) (f : fit u = true) : (H.X.space l = .tmem ∧ u.zone.tensor = true) ∨ (Local H t e ∧ u.zone.tensor = false) := by
  obtain ⟨r,a,x,τ,A,T,N⟩ := U.spot
  have cells := N.2.2.2.2
  have sp (c r o : Nat) : H.X.space (.cell c r o) = .tmem := by rw [H.graph.space]; rfl
  unfold fit at f
  rw [Bool.and_eq_true] at f
  have f := f.2
  have fp : ∀ l, H.X.In e l → l ∈ τ.fp := fun l h => by rw [← T.bytes]; exact h
  cases hz : u.zone.tensor with
  | true =>
    refine .inl ⟨?_,rfl⟩
    have := cells l (fp l U.at_)
    unfold Use.Cells at this
    rw [hz] at f this
    split at this <;> simp_all
    · obtain ⟨_,_,_,_,rfl⟩ := this; exact sp _ _ _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp this; exact sp _ _ _
    · obtain ⟨_,_,_,_,_,_,rfl⟩ := this; exact sp _ _ _
    · obtain ⟨_,_,_,_,rfl⟩ := this; exact sp _ _ _
  | false =>
    refine .inr ⟨fun l hl => ?_,rfl⟩
    have := cells l (fp l hl)
    unfold Use.Cells at this
    rw [hz] at f this
    have sh : ∃ o, l = sm t.1 o := by
      split at this <;> simp_all
      · obtain ⟨o,_,rfl⟩ := this; exact ⟨_,rfl⟩
      · obtain ⟨o,_,rfl⟩ := this; exact ⟨_,rfl⟩
      · obtain ⟨o,_,rfl⟩ := this; exact ⟨_,rfl⟩
      · obtain ⟨_,_,_,_,_,rfl⟩ := this; exact ⟨_,rfl⟩
    obtain ⟨o,rfl⟩ := sh
    exact space_sm H _ _

theorem Uses.usual (U : σ.Uses e l t i n c u) (ha : u.alloc = false) (hop : u.how ≠ some .elem) (hm : ∀ a, u.operand ≠ some (.map a)) :
    ∃ r a x τ, σ.At t r a (i,n,c) x ∧ Plain H e t a x.recd τ ∧ τ.how = u.how := by
  obtain ⟨r,a,x,τ,A,T,N⟩ := U.spot
  exact ⟨r,a,x,τ,A,⟨T,by rw [N.1,ha]; rfl,by rw [N.2.2.1]; exact hm,by rw [N.2.1]; exact hop⟩,N.2.1⟩

/-- **`by_` is right**, whatever says that the wait is for a later phase than the arrival's. -/
theorem Uses.by_ {a m m' : Nat} {W W' : Window} {p₁ p₀ : Nat × Cue} (U : σ.Uses e l t i (m+a) c u) (U' : σ.Uses e' l t' i' n' c' u') (hc : t.1 = t'.1) (hW : σ.Has t m W) (hW' : σ.Has t' m' W')
    (past : ∀ p ∈ W', Before (0,m'+p.1,p.2) (i',n',c'))
    (f : fit u = true) (f' : fit u' = true) (tens : u.zone.tensor = u'.zone.tensor) (ne : e ≠ e') (mem₁ : p₁ ∈ W) (mem₀ : p₀ ∈ W') (ok : Link.by_ W W' (a,c.pos) u u' p₁ p₀ = true)
    (turns : ∀ {i₁ i₀ x b j₁ v₁ s via j₀ v₀}, (i₁,m+p₁.1,p₁.2) ∈ σ.lines t → (i₀,m'+p₀.1,p₀.2) ∈ σ.lines t' → p₁.2.sync = .tell x b j₁ v₁ s via → p₀.2.sync = .wait x b j₀ v₀ →
      (m+p₁.1+j₁) % x.depth = (m'+p₀.1+j₀) % x.depth ∧ x.turn i₁ (m+p₁.1+j₁) v₁ < x.turn i₀ (m'+p₀.1+j₀) v₀ + if b then 0 else 1) : H.X.Cause e e' := by
  have kd := U.kind f
  have kd' := U'.kind f'
  unfold fit at f f'
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f f'
  obtain ⟨r,b,x,τ,A,P,hh⟩ := U.usual f.1.1.1 f.1.1.2 (by intro a h; rw [h] at f; exact absurd f.1.2 (by simp))
  obtain ⟨r',b',x',τ',A',P',hh'⟩ := U'.usual f'.1.1.1 f'.1.1.2 (by intro a h; rw [h] at f'; exact absurd f'.1.2 (by simp))
  obtain ⟨i₁,r₁,hr₁⟩ := hW.index mem₁
  obtain ⟨i₀,r₀,hr₀⟩ := hW'.index mem₀
  have before {p : Nat × Cue} {i r : Nat} (hp : p ∈ W') (hr : (σ.lines t')[r]? = some (i,m'+p.1,p.2)) : r < r' := index_lt hr A'.cue (past p hp)
  have after {s : Sync} (h : Link.behind W' (Link.place p₀) s = true) : ∃ (r₂ : Nat) (s₂ : Line), r₀ < r₂ ∧ r₂ < r' ∧ (σ.lines t')[r₂]? = some s₂ ∧ s₂.2.2.sync = s := by
    obtain ⟨p,hp,h1⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
    obtain ⟨_,r₂,hr₂⟩ := hW'.index hp
    exact ⟨r₂,_,early_lt hr₀ hr₂ h1.1,before hp hr₂,hr₂,h1.2⟩
  unfold Link.by_ at ok
  split at ok
  · rename_i y bk j₁ v₁ s via y' bk' j₀ v₀ e₁ e₀
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,o⟩,into⟩,cr⟩ := ok
    obtain ⟨stage,lt⟩ := turns (List.mem_of_getElem? hr₁) (List.mem_of_getElem? hr₀) e₁ e₀
    have tick₁ : Line.tick t (i₁,m+p₁.1,p₁.2) = some (.arrive (y.word bk (m+p₁.1+j₁)) (y.turn i₁ (m+p₁.1+j₁) v₁) (s.of t)) := by simp only [Line.tick,e₁,Sync.tick,Channel.give]
    have tick₀ : Line.tick t' (i₀,m'+p₀.1,p₀.2) = some (.wait (y.word bk (m+p₁.1+j₁)) (y.turn i₀ (m'+p₀.1+j₀) v₀ + if bk then 0 else 1)) := by
      simp only [Line.tick,e₀,Sync.tick,Channel.take,Channel.word,stage]
    refine A.hand P A' P' hc hr₁ e₁ tick₁ (seat hr₁ tick₁) hr₀ tick₀ lt (before mem₀ hr₀) (by rw [hh]; exact out hW A.cue hr₁ o) ?_ ne U.at_ U'.at_ ?_
    · intro op ho htc
      rw [hh'] at ho
      rw [ho] at into
      simp only [Option.all_some,htc,Bool.not_true,Bool.false_or] at into
      exact after into
    · rcases kd with ⟨h,-⟩ | ⟨h,z⟩
      · exact .inl h
      rcases kd' with ⟨h',-⟩ | ⟨h',z'⟩
      · exact .inl h'
      refine .inr ⟨h,h',?_⟩
      rw [hh,hh']
      unfold Link.cross at cr
      rw [z] at cr
      simp only [Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at cr
      rcases cr with ((h | ⟨⟨h1,h2⟩,h3⟩) | ⟨h1,h2⟩) | ⟨h1,h2⟩
      · exact .same h
      · obtain ⟨_,r₂,_,g,hg,sg,a1,a2⟩ := hW.between h3
        exact .before h1 hg sg (early_lt A.cue hg a1) (early_lt hg hr₁ a2) h2
      · obtain ⟨r₂,s₂,l1,l2,hg,sg⟩ := after h2
        exact .after h1 hg sg l1 l2
      · exact .done h1 h2
  · cases ok

private theorem turned {x : Channel} (hx : x ≠ .state) (i n u : Nat) : x.turn i n u = if x ∈ [.qs,.ks,.kk] then 2*(n/x.depth)+u else n/x.depth := by
  cases x <;> first | rfl | exact (hx rfl).elim

/-- The phases of an arrival and a wait, the wait `m` rounds of the ring on. -/
private theorem rounds {x : Channel} {b : Bool} {i₁ i₀ N N' v₁ v₀ m : Nat} (hx : x ≠ .state) (o₁ : v₁ ≤ 1) (o₀ : v₀ ≤ 1) (e : N' = N + x.depth*m)
    (h : 1 ≤ m ∨ (if x ∈ [.qs,.ks,.kk] then decide (v₁ < v₀ + if b then 0 else 1) else !b) = true) :
    N % x.depth = N' % x.depth ∧ x.turn i₁ N v₁ < x.turn i₀ N' v₀ + if b then 0 else 1 := by
  have pos := x.depth_pos
  subst e
  rw [Nat.add_mul_mod_self_left]
  refine ⟨rfl,?_⟩
  rw [turned hx,turned hx,Nat.add_mul_div_left _ _ pos]
  rcases h with h | h
  · split_ifs <;> omega
  · cases b <;> simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Bool.not_false,Bool.not_true] at h ⊢ <;> split_ifs at h ⊢ <;>
      first | omega | (have := of_decide_eq_true h; omega)

/-- **`later` is right.** -/
theorem Uses.later {hint : List (Nat × Nat)} {strict : Bool} {a a' m m' : Nat} {W W' : Window} (U : σ.Uses e l t i (m+a) c u) (U' : σ.Uses e' l t' i' (m'+a') c' u') (hc : t.1 = t'.1) (hW : σ.Has t m W) (hW' : σ.Has t' m' W')
    (past : ∀ p ∈ W', Before (0,m'+p.1,p.2) (i',m'+a',c')) (f : fit u = true) (f' : fit u' = true) (tens : u.zone.tensor = u'.zone.tensor) (ne : e ≠ e')
    (ok : Link.later hint strict W W' (a,c.pos) u a' u' = true)
    (stage : (m+a+u.j) % u.zone.depth = (m'+a'+u'.j) % u.zone.depth) (le : m+a+u.j ≤ m'+a'+u'.j) (hl : strict = true → m+a+u.j < m'+a'+u'.j) : H.X.Cause e e' := by
  obtain ⟨p₁,mem₁,p₀,mem₀,h⟩ := Link.meets.found ok
  rw [Bool.and_eq_true] at h
  refine U.by_ U' hc hW hW' past f f' tens ne mem₁ mem₀ h.1 fun {i₁ i₀ x b j₁ v₁ s via j₀ v₀} _ _ e₁ e₀ => ?_
  have h := h.2
  rw [e₁,e₀] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hj,hd,o₁,o₀⟩,h⟩ := h
  obtain ⟨q,hq⟩ : ∃ q, m'+a'+u'.j = m+a+u.j + u.zone.depth*q := by
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' le).mp stage
    exact ⟨q,by omega⟩
  obtain ⟨g,hg⟩ := Nat.dvd_of_mod_eq_zero hd
  rw [hg,Nat.mul_assoc] at hq
  refine rounds (m := g*q) hx o₁ o₀ (by omega) ?_
  cases strict with
  | true =>
    refine .inl ?_
    by_contra hm
    have : g*q = 0 := by omega
    rw [this] at hq
    have := hl rfl
    omega
  | false => exact .inr (by rwa [Bool.false_or] at h)

/-- **`near` is right.** -/
theorem Uses.near {hint : List (Nat × Nat)} {a m : Nat} {W W' : Window} (U : σ.Uses e l t i (m+a) c u) (U' : σ.Uses e' l t' i' n' c' u') (hc : t.1 = t'.1) (hW : σ.Has t m W) (hW' : σ.Has t' m W')
    (past : ∀ p ∈ W', Before (0,m+p.1,p.2) (i',n',c')) (f : fit u = true) (f' : fit u' = true) (tens : u.zone.tensor = u'.zone.tensor) (ne : e ≠ e')
    (ok : Link.near hint W W' (a,c.pos) u u' = true) : H.X.Cause e e' := by
  obtain ⟨p₁,mem₁,p₀,mem₀,h⟩ := Link.meets.found ok
  rw [Bool.and_eq_true] at h
  refine U.by_ U' hc hW hW' past f f' tens ne mem₁ mem₀ h.1 fun {i₁ i₀ x b j₁ v₁ s via j₀ v₀} _ _ e₁ e₀ => ?_
  have h := h.2
  rw [e₁,e₀] at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,o₁,o₀⟩,⟨lt,hd⟩ | ⟨eq,h⟩⟩ := h
  · obtain ⟨g,hg⟩ := Nat.dvd_of_mod_eq_zero hd
    refine rounds (m := g) hx o₁ o₀ (by omega) (.inl ?_)
    rcases Nat.eq_zero_or_pos g with rfl | h
    · omega
    · exact h
  · exact rounds (m := 0) hx o₁ o₀ (by omega) (.inr (by exact h))

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.later
#print axioms Lachesis.GatedDelta.Scene.Uses.near
