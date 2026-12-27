import Kernels.GatedDelta.NumLeft
import Kernels.GatedDelta.HostEvents
import Kernels.GatedDelta.HostFootprint

/-! # Warp 9 issues the copies of each chunk

The elected lane comes to each tile, and issues its two issues at the cues of the script. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec

/-! ## Contexts that every path passes -/

/-- A path through `A q` comes to `q`. -/
def Comes (A : Tree → Tree) : Prop := ∃ c, Thru A c

namespace Comes
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {A B : Tree → Tree}

theorem id : Comes fun q => q := ⟨_,Thru.id⟩
theorem comp : Comes A → Comes B → Comes fun q => A (B q) := fun ⟨_,h⟩ ⟨_,h'⟩ => ⟨_,h.comp h'⟩
theorem ask {a : Action} : Comes A → Comes fun q => .ask a fun _ _ => A q := fun ⟨_,h⟩ => ⟨_,Thru.ask rfl h⟩
theorem one {a : Action} : Comes fun q => .ask a fun _ _ => q := ask id
theorem elect (el : elected t) {pc : Nat} (h : Comes A) : Comes fun q => Tree.whenElected t pc (A q) (B q) := by
  have : (fun q => Tree.whenElected t pc (A q) (B q)) = fun q => Tree.elect t pc (A q) := by funext q; unfold Tree.whenElected; rw [ite_eq_left el]
  rw [this]; exact ask h
theorem foldr {α : Type} {f : α → Tree → Tree} {l : List α} (h : ∀ a ∈ l, Comes (f a)) : Comes fun q => l.foldr f q := by
  induction l with
  | nil => exact id
  | cons a l ih => exact comp (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

/-- A path through a loop comes to each of its rounds. -/
theorem round {f : Nat → Tree → Tree} {N a : Nat} (h : ∀ a < N, Comes (f a)) (ha : a < N) {q : Tree} {m n : Nat} {xs : List Tree.Item} (p : Tree.Trace m ((List.range N).foldr f q) xs n .done) :
    ∃ xs₁ xs₂ q' m', xs = xs₁ ++ xs₂ ∧ Tree.Trace m' (f a q') xs₂ n .done := by
  have h' : ∀ a, ∃ c, a < N → Thru (f a) c := fun a => by
    by_cases g : a < N
    · obtain ⟨c,h⟩ := h a g; exact ⟨c,fun _ => h⟩
    · exact ⟨0,fun h => absurd h g⟩
  choose c h' using h'
  obtain ⟨x,y,q',e,p⟩ := Thru.round h' ha p
  exact ⟨x,y,q',_,e,p⟩

theorem on (h : Comes A) {q : Tree} {m n : Nat} {xs : List Tree.Item} (p : Tree.Trace m (A q) xs n .done) : ∃ xs₁ xs₂ m', xs = xs₁ ++ xs₂ ∧ Tree.Trace m' q xs₂ n .done := by
  obtain ⟨c,h⟩ := h; obtain ⟨x,y,e,p⟩ := h.on p; exact ⟨x,y,_,e,p⟩

theorem seedPiece {j : Fin 4} {o : Nat} : Comes (Tree.seedPiece t j o) :=
  comp (A := Tree.parameter k (mapParam j) (o+16) 8 2) one (comp (A := Tree.parameter k (mapParam j) o 8 2) one one)

theorem seedMap (el : elected t) {j : Fin 4} : Comes (Tree.seedMap t j) :=
  elect el (comp seedPiece (comp seedPiece (comp seedPiece (comp seedPiece (B := Tree.barWarp t (Site.seedMap j+15)) one))))

theorem renew (el : elected t) {i pc last : Nat} {js : List (Fin 4)} : Comes (Tree.renew d t i js pc last) := by
  refine elect el (comp one (comp one ?_))
  refine comp one (comp (foldr fun j _ => ?_) (comp one one))
  exact elect el (foldr fun _ _ => one)

theorem fill (el : elected t) {p : Loader.Piece} {l : Loader.Port} {a f h j z : Nat} : Comes (Loader.fill t p l a f h j z) := by
  refine comp (A := Tree.wait t.1 (l.x.word true z) (z/l.x.depth)) one (comp (A := Loader.expect t p l z) (elect el one) (comp (A := Loader.acquire t l j) ?_ (comp (A := Loader.copy t p l a f h j z 0) (elect el one) (elect el one))))
  unfold Loader.acquire
  split
  · exact one
  · exact id

theorem chunk (el : elected t) {p : Loader.Piece} {a f h j z : Nat} : Comes (Loader.chunk t p a f h j z) :=
  comp (A := Loader.fill t p .key a f h j z) (fill el) (comp (A := Loader.fill t p .query a f h j z) (B := Loader.fill t p .value a f h j z) (fill el) (fill el))

theorem bounds {s : Nat} : Comes (Tree.bounds k s) := by
  change Comes fun q => Tree.bounds k s q
  unfold Tree.bounds
  exact ask one

end Comes

namespace Loader
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- What the lane issues for the half `u` of a tile. -/
def box (k : KLaunch) (c : Nat) (l : Port) (i a u : Nat) : Action :=
  Walk.loadBox k c l.map (rowEnd k c i) (headNo k c i) (start k (seqNo k c i) + 64*a) u (l.dest (prior k c i + a) u) (l.x.word false (prior k c i + a)) ((prior k c i + a)/l.x.depth)

theorem issues (el : elected t) {p : Piece} {l : Port} {a f h j z u : Nat} (hu : u < 2) {q : Tree} {m n : Nat} {xs : List Tree.Item} (tr : Tree.Trace m (fill t p l a f h j z q) xs n .done) :
    ∃ x ∈ xs, x.act = Walk.loadBox k t.1 l.map f h (a+64*j) u (l.dest z u) (l.x.word false z) (z/l.x.depth) ∧ x.act.effect x.m x.told x.pick x.recd ∧ x.Good := by
  have pre : Comes fun q => Tree.wait t.1 (l.x.word true z) (z/l.x.depth) <| expect t p l z <| acquire t l j q := by
    refine .comp .one (.comp (.elect el .one) ?_)
    unfold acquire; split
    · exact .one
    · exact .id
  have here {u : Nat} {q : Tree} {m : Nat} {xs : List Tree.Item} (tr : Tree.Trace m (copy t p l a f h j z u q) xs n .done) :
      ∃ x ∈ xs, x.act = Walk.loadBox k t.1 l.map f h (a+64*j) u (l.dest z u) (l.x.word false z) (z/l.x.depth) ∧ x.act.effect x.m x.told x.pick x.recd ∧ x.Good := by
    unfold copy Tree.whenElected at tr
    rw [ite_eq_left el] at tr
    obtain ⟨_,_,_,rfl,t1⟩ := (Comes.one : Comes (Tree.elect t ((sites p l).pc u))).on tr
    cases t1 with
    | cons h eff good rest => exact ⟨_,List.mem_append_right _ (.head _),h,h ▸ eff,good⟩
  obtain ⟨x,y,m',rfl,t1⟩ := pre.on tr
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
  · obtain ⟨x,hx,h⟩ := here t1; exact ⟨x,List.mem_append_right _ hx,h⟩
  · obtain ⟨x',y',m',rfl,t2⟩ := (Comes.elect el .one : Comes (copy t p l a f h j z 0)).on t1
    obtain ⟨x,hx,h⟩ := here t2; exact ⟨x,List.mem_append_right _ (List.mem_append_right _ hx),h⟩

theorem fills (el : elected t) {p : Piece} {l : Port} {a f h j z u : Nat} (hu : u < 2) {q : Tree} {m n : Nat} {xs : List Tree.Item} (tr : Tree.Trace m (chunk t p a f h j z q) xs n .done) :
    ∃ x ∈ xs, x.act = Walk.loadBox k t.1 l.map f h (a+64*j) u (l.dest z u) (l.x.word false z) (z/l.x.depth) ∧ x.act.effect x.m x.told x.pick x.recd ∧ x.Good := by
  unfold chunk at tr
  have more {xs ys : List Tree.Item} {P : Tree.Item → Prop} : (∃ x ∈ ys, P x) → ∃ x ∈ xs ++ ys, P x := fun ⟨x,h,p⟩ => ⟨x,List.mem_append_right _ h,p⟩
  cases l with
  | key => exact issues el hu tr
  | query => obtain ⟨_,_,_,rfl,t1⟩ := (Comes.fill el).on tr; exact more (issues el hu t1)
  | value =>
    obtain ⟨_,_,_,rfl,t1⟩ := (Comes.fill el).on tr
    obtain ⟨_,_,_,rfl,t2⟩ := (Comes.fill el).on t1
    exact more (more (issues el hu t2))

/-- Where a tile's cues start. -/
def Port.pos : Port → Nat | .key => 0 | .query => 10 | .value => 20

end Loader

namespace Scene
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {i a u : Nat}
open Loader

/-- **The elected lane issues each half of each tile** at its cue. -/
theorem Over.loads (over : σ.Over) (hσ : σ.lines = scriptOf) (hr : role (wp t) = .loader) (el : elected t) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) (l : Port) (hu : u < 2) :
    ∃ b x, (σ.tags t)[b]? = some (some x) ∧ x.act = box k t.1 l i a u ∧ x.act.effect x.m x.told x.pick x.recd ∧ x.Good ∧ σ.During t b (prior k t.1 i + a) (l.pos+2+u) (l.pos+2+u) := by
  obtain ⟨n,xs₁,xs₂,e,p⟩ := over.body t
  unfold bodyOf at p; rw [hr] at p; dsimp only at p; unfold Loader.tree at p
  have pre : Comes fun q => Tree.tiles k <| Tree.seedMap t 0 <| Tree.seedMap t 1 <| Tree.seedMap t 2 <| Tree.fence (.thread .acqRel .cta) <| Tree.tiles k <| Tree.tiles k q :=
    .comp .one (.comp (.seedMap el) (.comp (.seedMap el) (.comp (.seedMap el) (.comp .one (.comp .one .one)))))
  obtain ⟨y₁,y₂,_,rfl,p1⟩ := pre.on p
  obtain ⟨z₁,z₂,q',_,rfl,p2⟩ := Comes.round (fun i _ => .comp .bounds (.comp (.renew el) (.foldr fun j _ => .chunk el))) hi p1
  obtain ⟨w₁,w₂,_,rfl,p3⟩ := (Comes.comp .bounds (.renew el) : Comes fun q => Tree.bounds k (seqNo k t.1 i) (Tree.renew d t i [0,1,2] 5411 5476 q)).on p2
  obtain ⟨v₁,v₂,q,_,rfl,p4⟩ := Comes.round (fun j _ => .chunk el) ha p3
  obtain ⟨x,hx,act,eff,good⟩ := fills el (l := l) hu p4
  obtain ⟨g,-,hg,-⟩ := places (σ.tags t)
  obtain ⟨r,hr'⟩ := List.mem_iff_getElem?.mp (show x ∈ (σ.tags t).filterMap id by rw [e]; simp [hx])
  refine ⟨g r,x,hg hr',act,eff,good,?_⟩
  -- the cue of its signal
  have there : ((i,prior k t.1 i + a,⟨l.pos+2+u,.tell l.x false 0 0 (.fixed (u+1)) (some .bulkMb),[{ zone := Port.zone l, part := .half u, how := some .bulkMb, write := true }]⟩) : Line) ∈ σ.lines t := by
    rw [hσ]; refine Piece.lines (.loader hr hi ha) ?_
    rw [decide_eq_true el]
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> cases l <;> decide
  obtain ⟨g',hg'⟩ := List.mem_iff_getElem?.mp there
  have at_ := anchor (hg hr') (o := .arrive (l.x.word false (prior k t.1 i + a)) ((prior k t.1 i + a)/l.x.depth) (u+1)) (by rw [act]; rfl) hg' (by cases l <;> rfl)
  intro s hs _
  rw [at_] at hs
  cases hg'.symm.trans hs
  exact ⟨rfl,le_rfl,le_rfl⟩

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Over.loads
