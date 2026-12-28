import Kernels.FA4SplitContext.MatrixExact
import Kernels.FA4SplitContext.PreparePositions

/-! # W12 through its first access to the tensor handle

The common table is needed only through the agreement on the barrier
identifier. No information about that handle is needed here. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location} {e : H.E}

private theorem prefix_path (H : History c S p f a)
    (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12) :
    ∃ xs z n, beforeRead c t <+: xs ∧ Nonempty (Combine.Path H t xs z n) := by
  have start : beforeRead c t <+: opening c p t := by
    refine ⟨read 1364 (shared t.2.1.val 312 4) 0 ::
      exchange (S.prog.env t) 1369 (fun _ => loQ 1 0) ::
        scan (S.prog.env t) (words c p.ℓ) (params t) c,?_⟩
    simp only [beforeRead,boot,opening,acquire,List.cons_append,List.append_assoc,List.nil_append]
  obtain ⟨z,⟨_,h⟩|⟨b,⟨_,_,_,h⟩,_⟩⟩ := path H ht warp
  · refine ⟨_,_,_,?_,h⟩
    exact start.trans (List.prefix_append ..)
  refine ⟨_,_,_,?_,h⟩
  unfold working
  simp only [List.append_assoc]
  exact start.trans (List.prefix_append ..)

private theorem tables (H : History c S p f a)
    (warp : t.2.2.val/32 = 12) :
    W15.Paths H t.2.1.val (t.2.2.val/32) (agenda grantOffers (fun _ => True)) 8 := by
  rw [warp]
  intro u hu _ wu
  obtain ⟨xs,z,n,pref,h⟩ := prefix_path H hu wu
  exact ⟨_,_,_,_,pref,trivial,before_read hu H,h⟩

theorem earlier (F : Frame H) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)
    (ev : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (es : List (Entry Location)) (entry : Entry Location)
    (le : es ++ [entry] <+: beforeRead c t)
    (skip : ∀ x ∈ es ++ [entry], ∀ m, ¬ x.shape m r) :
    ∃ j < i, ∃ r m, (H.runs t)[j]? = some r ∧ entry.shape m r ∧ entry.reply r := by
  obtain ⟨xs,z,n,pref,⟨P⟩⟩ := prefix_path H ht warp
  have start := le.trans pref
  have first : xs[es.length]? = some entry := by
    obtain ⟨ys,eq⟩ := start
    rw [← eq,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have bound : es.length < P.done.length ∧ P.along.pos es.length < i := by
    rcases le_or_gt i P.pre.length with before|after
    · have effect : r ≠ ⟨[],[]⟩ := by
        obtain ⟨_,_,eq,ha⟩ := H.own ev
        cases eq
        rintro rfl
        simp [ownAt,hr] at ha
      obtain ⟨x,m,⟨j,hj,at_⟩,_,shape⟩ := Prepare.mark P hr effect before
      have later : es.length < j := by
        by_contra! small
        obtain ⟨ys,eq⟩ := start
        have lt : j < (es ++ [entry]).length := by simp; omega
        rw [← eq,List.getElem?_append_left lt] at hj
        exact skip _ (List.mem_of_getElem? hj) m shape
      have small : es.length < P.done.length := by omega
      refine ⟨small,?_⟩
      rcases at_ with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact P.along.strict later
      obtain ⟨_,_,lt,_⟩ := action P (List.getElem?_eq_getElem small)
      exact lt
    have post : P.post ≠ [] := by
      intro eq
      rw [P.steps_eq,eq,List.append_nil,List.getElem?_eq_none after.le] at hr
      contradiction
    have done := W15.past F P ht (K:=agenda grantOffers (fun _ => True))
      trivial pref (before_read ht H) (tables H warp) post
      (fun _ h => H.visible_before ev after h)
    have small : es.length < P.done.length := by
      have := le.length_le
      simp at this
      omega
    obtain ⟨_,_,lt,_⟩ := action P (List.getElem?_eq_getElem small)
    exact ⟨small,lt.trans after⟩
  rw [P.script_eq,List.getElem?_append_left bound.1] at first
  obtain ⟨r',hr',_,shape,good⟩ := action P first
  exact ⟨_,bound.2,r',_,hr',shape,good⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.earlier
