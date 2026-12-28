import Kernels.FA4SplitContext.TileLaunch
import Kernels.FA4SplitContext.PreparePositions

/-! # Ordering the scheduler warp's visible actions

The inserted start wait is the only site out of numerical order. The
union of all possible positions is strictly ordered after placing it first.
The lanes may skip entries in this list. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)

def key (pc : Nat) := if pc = 5309 then 0 else pc+1

def Ordered (xs : List (Entry Location)) := xs.Pairwise (fun x y => key x.pc < key y.pc)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j b v n : Nat} {x y : Entry Location}
  {xs : List (Entry Location)} {z : State}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem major :
    [5309,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,24,26,29,30,
     160,161,176,177,180,370,381,382,401,402,404,408,412,416,420,424,
     499,505,507,509,510,547,550,559,560,579,586,589,592,595,598,601,607,
     727,728,731,733,735,736,739,742,5307].Pairwise (fun x y => key x < key y) := by
  decide +kernel

private theorem one {p : Prop} [Decidable p] {x : Entry Location} {xs ys : List Nat}
    (h : xs.Sublist ys) :
    (((if p then [x] else []).map Entry.pc) ++ xs).Sublist (x.pc::ys) := by
  split
  · exact .cons₂ _ h
  exact .cons _ h

private theorem opt {p : Prop} [Decidable p] {x : Entry Location} {xs ys : List Nat}
    (h : xs.Sublist ys) :
    (((if p then [] else [x]).map Entry.pc) ++ xs).Sublist (x.pc::ys) := by
  split
  · exact .cons _ h
  exact .cons₂ _ h

private theorem two {p : Prop} [Decidable p] {x y : Entry Location} {xs ys : List Nat}
    (h : xs.Sublist ys) :
    (((if p then [x,y] else []).map Entry.pc) ++ xs).Sublist (x.pc::y.pc::ys) := by
  split
  · exact .cons₂ _ (.cons₂ _ h)
  exact .cons _ (.cons _ h)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
theorem order (c : Call) (p f : Launched) (t : S.Thread) (b v : Nat) :
    Ordered (Tile.working c p f t b v) := by
  suffices h : ((Tile.working c p f t b v).map Entry.pc).Pairwise (fun x y => key x < key y)
      from by have pair := List.pairwise_map.mp h; exact pair
  refine major.sublist ?_
  simp only [Tile.working,Tile.opening,Tile.arguments,Tile.prologue,Tile.visits,Tile.initScan,
    Tile.loads,fetch,Tile.requestCount,Tile.rounds,Tile.choices,Tile.prior,Tile.responses,
    Tile.finishScan,Tile.send,Tile.back,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]
  repeat' first
    | exact List.Sublist.refl _
    | refine one ?_
    | refine opt ?_
    | refine two ?_
    | refine List.Sublist.cons₂ _ ?_

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
theorem idle_order (c : Call) (p : Launched) (t : S.Thread) :
    Ordered (Tile.resting c p t) := by
  suffices h : ((Tile.resting c p t).map Entry.pc).Pairwise (fun x y => key x < key y)
      from by have pair := List.pairwise_map.mp h; exact pair
  refine major.sublist ?_
  simp only [Tile.resting,Tile.opening,Tile.arguments,Tile.prologue,Tile.initScan,
    Tile.loads,fetch,Tile.requestCount,Tile.rounds,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]
  repeat' first
    | exact List.Sublist.refl _
    | refine one ?_
    | refine opt ?_
    | refine List.Sublist.cons₂ _ ?_
    | refine List.Sublist.cons _ ?_

variable {P : Segment (S.prog.env t) (S.prog.env t).start xs (H.runs t) z n}

theorem tags_lt (order : Ordered xs) (hx : xs[i]? = some x) (hy : xs[j]? = some y) :
    i < j ↔ key x.pc < key y.pc := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  constructor
  · intro h
    exact order.rel_get_of_lt (a:=⟨i,hi⟩) (b:=⟨j,hj⟩) h
  intro h
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact lt
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge (order.rel_get_of_lt (a:=⟨j,hj⟩) (b:=⟨i,hi⟩) gt).le).elim

theorem positions (h : Marks P i x) (g : Marks P j y)
    (order : Ordered xs) : i < j ↔ key x.pc < key y.pc := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  rw [← tags_lt order ha hb]
  have before (u : Nat) (hu : u < P.done.length) : P.along.pos u < P.pre.length := by
    obtain ⟨_,_,lt,_⟩ := action P (List.getElem?_eq_getElem hu)
    exact lt
  rcases h with ⟨lt,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨lt',rfl⟩|⟨rfl,rfl⟩
  · exact P.along.strict.lt_iff_lt
  · exact iff_of_true (before _ lt) lt
  · exact iff_of_false (before _ lt').not_gt lt'.not_gt
  · simp

theorem earlier (h : Marks P i x) (order : Ordered xs)
    (hy : y ∈ xs) (lt : key y.pc < key x.pc) :
    ∃ j < i, Marks P j y ∧ ∃ r m, (H.runs t)[j]? = some r ∧ y.shape m r ∧ y.reply r := by
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp hy
  have small : u < P.done.length := by
    obtain ⟨v,hv,pre⟩ := h
    have uv := (tags_lt order hu hv).mpr lt
    omega
  have done : P.done[u]? = some y := by
    rw [P.script_eq,List.getElem?_append_left small] at hu
    exact hu
  obtain ⟨r,hr,_,shape,ok⟩ := action P done
  have g : Marks P (P.along.pos u) y := ⟨u,hu,.inl ⟨small,rfl⟩⟩
  exact ⟨_,(positions g h order).mpr lt,g,r,_,hr,shape,ok⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.order
