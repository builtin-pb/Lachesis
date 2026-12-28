import Kernels.FA4SplitContext.MatrixProgressPost

/-! # Counting the score posts on a truncated path -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}
open Soft.Feed (commits)
namespace Posts

theorem recorded (R : Reader H B t) (hh : h<2)
    (pt : Combine.Point R.path i j)
    (hr : (H.runs t)[i]?=some r) (hit : commits (shared t.2.1.val (96+8*h) 8) r=true) :
    ∃ k < Soft.size B, j=base c p t B.b+Index.post h k := by
  have ne : r.unit≠[] := by
    intro bad
    simp [commits,bad] at hit
  obtain ⟨a,y,q,get,shape⟩ := Combine.at_point R.path pt.upper hr (by rintro rfl;exact ne rfl)
  have eq : a=j := by
    rcases lt_trichotomy a j with lt|eq|gt
    · exact (lt_irrefl _ ((q.order pt).mpr lt)).elim
    · exact eq
    exact (lt_irrefl _ ((pt.order q).mpr gt)).elim
  subst a
  obtain ⟨d,rfl,at_⟩ := R.in_visit get shape ne
  obtain ⟨k,hk,rfl⟩ := origin hh at_ ⟨_,r,shape,hit⟩
  exact ⟨k,by have := R.length;omega,rfl⟩

private theorem blank {fp : List Location} (le : i ≤ j)
    (no : ∀ l, i≤ l → l < j → ∀ r, (H.runs t)[l]?=some r → commits fp r ≠ true) :
    Soft.Feed.number H t fp j=Soft.Feed.number H t fp i := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ j ih =>
    rcases le.eq_or_lt with rfl|lt
    · rfl
    refine Eq.trans ?_ (ih (by omega) (fun l low high => no l low (by omega)))
    cases hr : (H.runs t)[j]? with
    | none => simp [Soft.Feed.number,List.take_add_one,hr]
    | some r =>
      have absent := no j (by omega) (by omega) r hr
      simp [Soft.Feed.number,List.take_add_one,hr,List.countP_append,List.countP_cons,absent]

theorem ordinal (R : Reader H B t) (hh : h<2) (hj : j<Soft.size B)
    (pt : Combine.Point R.path i (base c p t B.b+Index.post h j)) :
    Soft.Feed.number H t (shared t.2.1.val (96+8*h) 8) i=j := by
  induction j generalizing i with
  | zero =>
    refine Eq.trans (blank (Nat.zero_le _) ?_) rfl
    intro l lo hi r hr mark
    obtain ⟨d,_,q,_⟩ := Combine.at_point R.path (hi.le.trans pt.upper) hr
      (by rintro rfl; cases mark)
    obtain ⟨k,hk,rfl⟩ := recorded R hh q hr mark
    have := (q.order pt).mp hi
    have := (Index.post_mono hh).monotone (Nat.zero_le k)
    omega
  | succ j ih =>
    obtain ⟨pc,get⟩ := Index.post_at (S.prog.env t) t.2.1.val (n:=Soft.size B-1) hh
      (j:=j) (by omega)
    have small := Nat.add_lt_add_left (Index.post_mono hh (Nat.lt_succ_self j)) (base c p t B.b)
    obtain ⟨before,_,hr,⟨v,rfl⟩,_⟩ := pt.prior small (R.get get)
    have q : Combine.Point R.path (R.pos (Index.post h j)) (base c p t B.b+Index.post h j) :=
      .inl ⟨small.trans_le (pt.through le_rfl).1,rfl⟩
    have old := ih (by omega) q
    refine Eq.trans (blank before ?_) ?_
    · intro l lo hi r raw mark
      obtain ⟨d,_,s,_⟩ := Combine.at_point R.path (hi.le.trans pt.upper) raw
        (by rintro rfl; cases mark)
      obtain ⟨k,hk,rfl⟩ := recorded R hh s raw mark
      have st := (s.order pt).mp hi
      have en := (q.order s).mp (show R.pos (Index.post h j)< l from lo)
      have upper := (Index.post_mono hh).lt_iff_lt.mp (Nat.lt_of_add_lt_add_left st)
      have lower := (Index.post_mono hh).lt_iff_lt.mp (Nat.lt_of_add_lt_add_left en)
      omega
    change (Soft.Feed.number H t _ (R.pos (Index.post h j)+1))=_
    change (H.runs t)[R.pos (Index.post h j)]?=some _ at hr
    refine Eq.trans ?_ (congrArg Nat.succ old)
    simp [Soft.Feed.number,List.take_add_one,hr,List.countP_append,commits,Access.signal]

end Posts
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Posts.ordinal
