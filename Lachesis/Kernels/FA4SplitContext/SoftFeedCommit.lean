import Kernels.FA4SplitContext.SoftFeedOrder

/-! # Naming the matrix warp's score commits

The score barrier has one seat. The index of the elected commit is
the count of earlier commits to the same word. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n : Nat}
  {e d q : H.E} {v : Val} {fp : List Location}

def commits (fp : List Location) (r : Record) : Bool :=
  match r.own, r.unit with
  | [[.issue .commit]], [[b]] => b.fp == fp
  | _,_ => false

def number (H : History c S p f a) (t : S.Thread) (fp : List Location) (i : Nat) :=
  ((H.runs t).take i).countP (commits fp)

def MatrixLane (x : Nat) (t : S.Thread) :=
  t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=12

structure UnitAt (H : History c S p f a) (t : S.Thread) (i : Nat)
    (fp : List Location) (v : Val) (q e : H.E) : Prop where
  issuer : H.X.ev q = .own t (t,i) 0 (.issue .commit)
  event : H.X.ev e = .unit q (.signal fp (.mb 1 0) v)
  source : (H.runs t)[i]? = some ⟨[[.issue .commit]],[[.signal fp (.mb 1 0) v]]⟩

def Commit (H : History c S p f a) (x u j : Nat) (e : H.E) :=
  ∃ t : S.Thread, ∃ i v q, MatrixLane x t ∧ lead f t=(S.prog.env t).lane ∧
    number H t (shared x (96+8*u) 8) i=j ∧ UnitAt H t i (shared x (96+8*u) 8) v q e

theorem UnitAt.locate (h : UnitAt H t i fp v q e)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    name e = .unit t i 0 0 := by
  obtain ⟨u,n,d,j,r,y,ev,hr,hy,iss,_⟩ := Prog.unit_name hn h.event
  obtain ⟨a,k,eq,key,raw⟩ := Prog.own_name hn h.issuer
  cases eq
  cases iss.symm.trans key
  cases Option.some.inj (hr.symm.trans h.source)
  cases d <;> cases j <;> simp at hy
  exact ev

theorem UnitAt.earlier (h : UnitAt H t i fp v q e) (lt : i<j) :
    number H t fp i < number H t fp j := by
  have mono : Monotone (number H t fp) := by
    refine monotone_nat_of_le_succ ?_
    intro k
    unfold number
    rw [List.take_add_one,List.countP_append]
    exact Nat.le_add_right _ _
  apply lt_of_lt_of_le _ (mono (show i+1 ≤ j from lt))
  simp [number,List.take_add_one,h.source,commits,Access.signal]

theorem Commit.unique (h : Commit H x u j e) (h' : Commit H x u j d) : e=d := by
  obtain ⟨t,i,v,q,⟨ht,hx,hw⟩,leadT,idx,a⟩ := h
  obtain ⟨s,k,w,b,⟨hs,hy,hk⟩,leadS,idx',a'⟩ := h'
  have same : lead f t = lead f s := by rw [lead,lead,hx,hy,hw,hk]
  have eq := congrArg Fin.val (leadT.symm.trans (same.trans leadS))
  rw [Tile.lane,Tile.lane] at eq
  obtain rfl := Combine.same_thread (t:=t) (u:=s) (ht.trans hs.symm) (hx.trans hy.symm) (by omega)
  rcases lt_trichotomy i k with lt|rfl|gt
  · exact ((a.earlier lt).ne (idx.trans idx'.symm)).elim
  · obtain ⟨_,inj,_,hn,_⟩ := H.graph
    exact inj ((a.locate hn).trans (a'.locate hn).symm)
  exact ((a'.earlier gt).ne (idx'.trans idx.symm)).elim

theorem Commit.same (h : Commit H x u i e) (h' : Commit H x u j e) : i=j := by
  obtain ⟨_,_,_,_,_,_,rfl,A⟩ := h
  obtain ⟨_,_,_,_,_,_,rfl,B⟩ := h'
  have same := A.event.symm.trans B.event
  cases same
  cases A.issuer.symm.trans B.issuer
  rfl

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.Commit.unique
