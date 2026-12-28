import Kernels.FA4SplitContext.MatrixProgressDistribution
import Kernels.FA4SplitContext.MatrixProgressTranspose

/-! # Reading the accumulator, publishing rows and redistributing stripes -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix

private def render (t : S.Thread) (h : Nat) (F : Final) :=
  let v := 4044+609*h
  let e := S.prog.env t
  Tile.fenceAt (v+1) .tcAfter :: Tile.fenceAt (v+2) (.proxy (.sp .shared)) ::
    (((List.range 16).flatMap (fun j => transfer e t.2.1.val t.2.2.val h j F)) ++
      [tensorWait e (done h) false,Tile.fenceAt (done h+1) .tcBefore,
        Tile.fenceAt (done h+2) (.proxy (.sp .shared))])

variable {F : Final}

private theorem transfer_count (is : List Nat) :
    meetings (is.flatMap (fun j => transfer (S.prog.env t) t.2.1.val t.2.2.val h j F)) =
      is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,W15.meetings_append,ih,List.length_cons,Nat.add_comm];rfl

private theorem render_count :
    meetings (render t h F)=17 := by
  unfold render
  simp only [show ∀ y : Entry Location, ∀ xs, meetings (y::xs)=y.meets+meetings xs from
    fun _ _ => rfl,W15.meetings_append,transfer_count,List.length_range]
  rfl

private theorem render_local : ∀ y ∈ render t h F, Local (S.prog.env t) y := by
  simp only [render,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,Local.fence,Local.tcDone,and_true,true_and]
  intro y hy
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hy
  simp only [transfer,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl <;> first | exact Local.tc | exact Local.four

private theorem outline {q : KLaunch} {Z : Packed} :
    B.stageOut q t h F Z =
      (stats (S.prog.env t) t.2.1.val t.2.2.val h F).take 6 ++
      (render t h F ++ (marker t h :: B.distribution q t.2.1.val t.2.2.val h Z)) := by
  simp only [Block.stageOut,publish,render,List.cons_append,List.append_assoc];rfl

theorem Bank.rendered (A : Bank σ t B) (hu : h<2)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.outIndex σ.H v h+6)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.lastAt σ.H v h) := by
  let ys (v : S.Thread) := render v h (B.finals σ.H v h)
  let zs (v : S.Thread) := B.distribution p.ℓ v.2.1.val v.2.2.val h (B.packed σ.H v h)
  let endPos (v : S.Thread) := B.outIndex σ.H v h+6+(ys v).length
  have at_ (v : S.Thread) : ∃ tail, (B.itinerary σ.H v).drop (B.outIndex σ.H v h+6) =
      ys v ++ (marker v h :: (zs v ++ tail)) := by
    obtain ⟨tail,eq⟩ := B.out_drop σ.H v hu
    refine ⟨tail,?_⟩
    rw [←List.drop_drop,eq,outline,List.append_assoc,List.append_assoc,List.cons_append]
    rfl
  have next : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) endPos := by
    refine R.chunk A.active (ys:=ys) (fun _ l => A.quotas l) ?_ (by intros;rfl) ?_
      (fun _ _ => render_local)
    · intro v _
      obtain ⟨_,eq⟩ := at_ v
      exact ⟨_,eq.symm⟩
    intro v u _ _ _ _
    exact render_count.trans render_count.symm
  have after_ (v : S.Thread) : ∃ tail, (B.itinerary σ.H v).drop (endPos v) =
      marker v h :: (zs v ++ tail) := by
    obtain ⟨tail,eq⟩ := at_ v
    unfold endPos
    rw [←List.drop_drop,eq,List.drop_left]
    exact ⟨tail,rfl⟩
  have mark := A.transpose hu next (by
    intro v _
    obtain ⟨tail,eq⟩ := after_ v
    rw [←Nat.add_zero (endPos v),←List.getElem?_drop,eq];rfl)
  refine mark.plain A.active (ys:=zs) (fun _ l => A.quotas l) ?_ ?_
    (fun _ _ => redistribution)
  · intro v _
    obtain ⟨tail,eq⟩ := after_ v
    rw [←List.drop_drop,eq]
    exact ⟨tail,rfl⟩
  intro v _
  have len : B.lastAt σ.H v h = B.outIndex σ.H v h +
      (B.stageOut p.ℓ v h (B.finals σ.H v h) (B.packed σ.H v h)).length := by
    interval_cases h <;> rfl
  rw [len,outline,List.length_append,List.length_append,List.length_cons]
  change _ + (6 + ((ys v).length+((zs v).length+1))) = _
  unfold endPos
  omega

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
