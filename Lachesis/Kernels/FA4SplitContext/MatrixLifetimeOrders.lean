import Kernels.FA4SplitContext.MatrixLifetimeEffects
import Kernels.FA4SplitContext.MatrixSlotsVisit
import Kernels.FA4SplitContext.CorrOverlayFinal

/-! # All products precede the last commit

The issuing warp must be active. After the last signal, only
the scheduler packet and the allocator operations remain. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

open Corr.Fix.Overlay

variable {b : Nat} {a0 : Entry Location} {ι : Nat → Nat}

private theorem no_opening (get : a0 ∈ opening c p t ++ choices (S.prog.env t) c (params t) b ++
    offsets c (words c p.ℓ) b) (shape : a0.shape m r) (busy : r.unit ≠ []) : False :=
  (by decide : (0:Fin 32) ≠ 1)
    ((opening_site (winner:=0) _ get shape busy).1.trans
      (opening_site (winner:=1) _ get shape busy).1.symm)

private theorem no_idle (get : a0 ∈ resting c p t) (shape : a0.shape m r)
    (busy : r.unit ≠ []) : False := by
  rw [resting,List.mem_append] at get
  rcases get with head | last
  · exact no_opening (b:=0) (List.mem_append_left _ (List.mem_append_left _ head)) shape busy
  have quiet (w : Fin 32) : ∀ y ∈ read 1517 (params t 17) c.batch :: Matrix.close (S.prog.env t) t.2.1.val,
      Corr.Fix.Overlay.Site (S.prog.env t) w t.2.1.val false y := by simp [Matrix.close]
  have impossible (w : Fin 32) := (quiet w _ last shape busy).1
  exact (by decide : (0:Fin 32) ≠ 1) ((impossible 0).trans (impossible 1).symm)

private theorem end_index (sched : Schedule c p f t b ι) (win : Corr.Fix.Overlay.elect f t=(S.prog.env t).lane)
    (get : (working c p f t b)[i]?=some a0) (shape : a0.shape m r)
    (busy : r.unit ≠ []) (fire : Index.Fires a0) : i < ι (5+1) := by
  let n := iterations c t.2.1.val b
  let pre := opening c p t ++ choices (S.prog.env t) c (params t) b ++ offsets c (words c p.ℓ) b
  let body := visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0 n
  unfold Corr.Fix.Overlay.elect at win
  have eq : working c p f t b = pre ++ (body ++
      (pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val)) := by
    rw [working,win,List.append_assoc,List.append_assoc]
  let signal' := Matrix.signal (2110+30*1) t.2.1.val (160+8*1)
  have key : body[40+62*n+32]?=some signal' := by
    apply Index.in_pair le_rfl
    simp only [Index.pair,if_pos rfl,lastPair,give,sums,products,only,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append]
    rfl
  have position : (working c p f t b)[pre.length+(40+62*n+32)]?=some signal' := by
    rw [eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp key).1]
    exact key
  let op := Access.signal (R:=Nat) (shared t.2.1.val (160+8*1) 8) (.mb 1 0) (.num 0)
  have index := Corr.Fix.Overlay.index sched (u:=1) (by decide) position
    (r:=⟨[[.issue .commit]],[[op]]⟩) (m:=0) ⟨.num 0,rfl⟩ ⟨by simp,.num 0,by simp [op]⟩
  rw [←index]
  rw [eq] at get
  rcases lt_or_ge i pre.length with small|large
  · omega
  rw [List.getElem?_append_right large] at get
  rcases lt_or_ge (i-pre.length) body.length with early|late
  · rw [List.getElem?_append_left early] at get
    obtain ⟨u,hu,j,hj,⟨d,hd,hit⟩|⟨d,hd,hit⟩⟩ := Index.all_slots get fire
    · unfold Index.q at hit
      split at hit <;> omega
    unfold Index.v Index.start at hit
    split_ifs at hit <;> omega
  rw [List.getElem?_append_right late] at get
  have tail (w : Fin 32) : ∀ y ∈ pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val,
      Corr.Fix.Overlay.Site (S.prog.env t) w t.2.1.val true y := by simp [pickup,Matrix.close]
  have none (w : Fin 32) := (tail w _ (List.mem_of_getElem? get) shape busy).1
  exact ((by decide : (0:Fin 32) ≠ 1) ((none 0).trans (none 1).symm)).elim

variable {product : Nat} {pair : Nat × Nat} {ws : Bool} {op : Access Location H.E .unit}

theorem ordered (F : Frame H) (E : W15.Election H)
    (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    (issue : H.X.ev d=.own t (t,i) 0 (.issue (.mma product pair ws)))
    (ev : H.X.ev e=.unit d op) :
    t.2.1.val<c.tickets c.batch ∧
      ∀ ⦃w⦄, Corr.Fix.Overlay.Posted H t.2.1.val 1 w → H.X.po d w := by
  obtain ⟨_,_,r,_,hr,busy,issued⟩ := H.issuer ev
  cases issued.symm.trans issue
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; exact busy rfl
  obtain ⟨G,D,R⟩ := W15.inputs F E
  obtain ⟨_,_,_,P,valid,⟨idle,rfl⟩|⟨_,hb,_,upper,rfl⟩⟩ :=
    Matrix.visible F D G R ht warp (Matrix.handles F t.2.1.val)
  · obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (valid.checked.seen issue) hr ne
    exact (no_idle (List.mem_of_getElem? get) shape busy).elim
  refine ⟨upper.trans_le (c.tickets_mono hb),?_⟩
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (valid.checked.seen issue) hr ne
  rintro j ⟨s,_,_,_,hs,hx,commit,sched,hw,_,_,Q,ok,pos⟩
  have win : Corr.Fix.Overlay.elect f s = (S.prog.env s).lane := by
    obtain ⟨_,_,entry,tag,_,_,mem⟩ := scheduled sched (u:=1) (by decide)
    exact winner entry tag (by intro bad; simp [bad] at mem)
  obtain rfl := elected hs ht hx hw warp win (winner get shape busy)
  obtain ⟨_,_,loc,get,shape⟩ := Combine.at_point Q (ok.seen issue) hr ne
  refine H.po issue commit (.inl ((loc.order pos).mpr (end_index sched win get shape busy
    ⟨_,_,shape,busy,product,pair,ws,?_⟩)))
  obtain ⟨_,_,eq,at_⟩ := H.own issue
  cases eq
  rw [ownAt,hr,Option.bind_some] at at_
  obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
  exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.ordered
