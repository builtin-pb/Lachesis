import Kernels.FA4SplitContext.CorrChainGuard
import Kernels.FA4SplitContext.SoftFeedPlan

/-! # From a score commit to a later use of its columns

The script is checked independently for each group and release word.
A matching commit closes the path until a matching wait followed by
an after-fence. The proof uses only the interval up to the actual
later access, including in a stopped run. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Prepare Tile
open Tile.Loader (NoCopy Quiet)
open Dispatch (Location Record)
open Feed (Port)
variable {x u i j o m : Nat} {hi : Bool} {y : Entry Location}
  {xs ys es : List (Entry Location)}

def port (hi : Bool) := if hi then Port.upper else Port.lower

def Sends (x u : Nat) (y : Entry Location) :=
  ∃ m v, y.shape m ⟨[[.issue .commit]],[[.signal (shared x (96+8*u) 8) (.mb 1 0) v]]⟩

def Uses (x u : Nat) (hi : Bool) (y : Entry Location) :=
  ∃ m r, y.shape m r ∧ (r.own[0]?=some [.issue (.mma (64*u) (128,64) false)] ∨
    (r.own[0]?=some [.issue (.mma (128+128*u) (128,128) false)] ∧
      ∃ d<4, (hi=true → 2≤d) ∧ ∃ v tail, r.unit= [⟨Matrix.cells x (32+64*u+8*d) 8,
        .read .weak (.feed .tmem) v⟩::tail])) ∧ r.unit≠[]

inductive Progress
  | shut
  | gotWait
  | cleared

open Progress
variable {a b c : Progress}

inductive Passage (x u : Nat) (hi : Bool) : Progress → List (Entry Location) → Progress → Prop
  | nil {a : Progress} : Passage x u hi a [] a
  | append {a : Progress} {xs : List (Entry Location)} {b : Progress} {ys : List (Entry Location)} {c : Progress} (left : Passage x u hi a xs b) (right : Passage x u hi b ys c) :
      Passage x u hi a (xs++ys) c
  | keep {a : Progress} {y : Entry Location} (no : ¬Sends x u y) (ok : Uses x u hi y → a=cleared) : Passage x u hi a [y] a
  | close {a : Progress} {y : Entry Location} (no : ¬Uses x u hi y) : Passage x u hi a [y] shut
  | wait {pc : Nat} {odd : Bool} : Passage x u hi shut [(observe pc ((port hi).fp x u) odd)] gotWait
  | fence {pc : Nat} : Passage x u hi gotWait [(fenceAt pc .tcAfter)] cleared

def Between (x u : Nat) (hi : Bool) (es : List (Entry Location)) (i j : Nat) (a : Progress) :=
  i<j → a=shut ∨
    ∃ k pc odd, i<k ∧ k<j ∧ es[k]?=some (observe pc ((port hi).fp x u) odd) ∧
      (a=gotWait ∨ ∃ l pc', k<l ∧ l<j ∧ es[l]?=some (fenceAt pc' .tcAfter))

private theorem single (at_ : es[o]?=some y)
    (post : ∃ p, es[i]?=some p ∧ Sends x u p)
    (use : ∃ p, es[j]?=some p ∧ Uses x u hi p)
    (before : Between x u hi es i o a)
    (stop : Uses x u hi y → a=cleared)
    (after : i<o → Between x u hi es i (o+1) b)
    (now : Sends x u y → b=shut) :
    Between x u hi es i (o+[y].length) b ∧
      (o≤j → j<o+[y].length → Between x u hi es i j cleared) := by
  constructor
  · intro io
    change i<o+1 at io
    rcases (show i≤o by omega).eq_or_lt with rfl|lt
    · obtain ⟨_,get,h⟩ := post
      cases Option.some.inj (get.symm.trans at_)
      exact .inl (now h)
    exact after lt io
  intro lo lt
  change j<o+1 at lt
  obtain rfl : j=o := by omega
  obtain ⟨_,get,h⟩ := use
  cases Option.some.inj (get.symm.trans at_)
  rwa [stop h] at before

private theorem extend (path : Passage x u hi a xs b)
    (post : ∃ p, es[i]?=some p ∧ Sends x u p)
    (use : ∃ p, es[j]?=some p ∧ Uses x u hi p)
    (at_ : ∀ {k y}, xs[k]?=some y → es[o+k]?=some y)
    (before : Between x u hi es i o a) :
    Between x u hi es i (o+xs.length) b ∧
      (o≤j → j<o+xs.length → Between x u hi es i j cleared) := by
  induction path generalizing o with
  | nil => exact ⟨before,fun lo lt => (lt.not_ge lo).elim⟩
  | @append a xs b ys c _ _ ih jh =>
    obtain ⟨mid,one⟩ := ih (fun get =>
      at_ ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1).trans get)) before
    obtain ⟨last,two⟩ := jh (o:=o+xs.length) (by
      intro k y get
      rw [Nat.add_assoc]
      apply at_
      rwa [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]) mid
    rw [List.length_append,← Nat.add_assoc]
    exact ⟨last,fun lo lt => (lt_or_ge j (o+xs.length)).elim (one lo) (fun ge => two ge lt)⟩
  | keep no ok =>
    refine single (at_ (k:=0) rfl) post use before ok ?_ (fun h => (no h).elim)
    intro lt _
    rcases before lt with h|⟨k,pc,odd,ik,ko,get,h|⟨l,p,kl,lo,f⟩⟩
    · exact .inl h
    · exact .inr ⟨k,pc,odd,ik,by omega,get,.inl h⟩
    exact .inr ⟨k,pc,odd,ik,by omega,get,.inr ⟨l,p,kl,by omega,f⟩⟩
  | close no =>
    exact single (at_ (k:=0) rfl) post use before (fun h => (no h).elim)
      (fun _ _ => .inl rfl) (fun _ => rfl)
  | wait =>
    have site := at_ (k:=0) rfl
    refine single site post use before ?_ ?_ ?_
    · rintro ⟨_,_,⟨_,_,rfl⟩,_,nz⟩; exact (nz rfl).elim
    · exact fun lt _ => .inr ⟨o,_,_,lt,Nat.lt_succ_self _,site,.inl rfl⟩
    rintro ⟨_,_,_,_,bad⟩; cases bad
  | fence =>
    have site := at_ (k:=0) rfl
    refine single site post use before ?_ ?_ ?_
    · rintro ⟨_,_,rfl,_,nz⟩; exact (nz rfl).elim
    · intro lt _
      obtain ⟨k,p,odd,ik,ko,get,_⟩ := (before lt).resolve_left (by nofun)
      exact .inr ⟨k,p,odd,ik,ko.trans (Nat.lt_succ_self _),get,.inr ⟨o,_,ko,Nat.lt_succ_self _,site⟩⟩
    rintro ⟨_,_,bad⟩; cases bad

theorem Passage.between (path : Passage x u hi cleared es a) {p}
    (sent : es[i]?=some p) (post : Sends x u p)
    (at_ : es[j]?=some y) (use : Uses x u hi y) (lt : i<j) :
    ∃ k l pc odd pc', i<k ∧ k<l ∧ l<j ∧
      es[k]?=some (observe pc ((port hi).fp x u) odd) ∧ es[l]?=some (fenceAt pc' .tcAfter) := by
  have ok := (extend path ⟨p,sent,post⟩ ⟨y,at_,use⟩
    (o:=0) (fun h => by rwa [Nat.zero_add]) (by intro h; omega)).2 (Nat.zero_le j)
    (by rw [Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp at_).1)
  obtain ⟨k,pc,odd,ik,_,get,tail⟩ := (ok lt).resolve_left (by nofun)
  obtain ⟨l,pc',kl,lj,f⟩ := tail.resolve_left (by nofun)
  exact ⟨k,l,pc,odd,pc',ik,kl,lj,get,f⟩

end Lachesis.FA4SplitContext.Soft.Order.Route
