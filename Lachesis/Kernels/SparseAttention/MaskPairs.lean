import Kernels.SparseAttention.MaskRules

/-! # The word's slot is selected by the preceding release of the score -/
namespace Lachesis.SparseAttention.MaskRole.Watch
open Front
variable {k : KLaunch} {t : Thread k} {q : Tree}
    {r p I i j n a : Nat} {xs : List Nat}

theorem loadMask {next : Nat → Tree} (hw : wp t < 4)
    (more : ∀ b, Watch t (next b)) : Watch t (Tree.maskLoad t i next) := by
  refine complete (fence (fun _ => .ask ?_ ?_))
  · rintro _ _ _ _ rfl z _ hit
    simp [Touch] at hit
  rintro _ _ _ _ rfl
  refine .ask ?_ (fun _ _ _ _ _ => more _ _)
  rintro _ _ _ _ rfl z hz hit
  simp [Touch,smBytesAt,sm,Soft.maskAt] at hit
  rw [Mark,ite_eq_left hw]
  exact ⟨i,rfl,by omega⟩

theorem sendMask (hw : wp t = 9) (hl : ln t < 8) (more : Watch t q) :
    Watch t (Tree.emitMask t a r i q) := by
  refine fun _ => .ask ?_ ?_
  · rintro _ _ _ _ rfl z _ hit
    simp [Touch] at hit
  rintro _ _ _ _ rfl
  refine .ask ?_ (fun _ _ _ _ _ => arrive more _)
  rintro _ _ _ _ rfl z hz hit
  simp [Touch,sm] at hit
  rw [Mark,ite_eq_right (by omega)]
  refine ⟨a/3,?_⟩
  rw [show (z-229376)/8 = a%3 by omega]
  rfl

theorem nc {w : Nat} {ls : List (List Loc)} {f : Nat → Nat}
    (more : Watch t q) : Watch t (Tree.nc w ls f q) := by
  refine idle rfl ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl z hz ⟨st,h,_,mem,_,op⟩
  obtain rfl := Option.some.inj h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
  cases eq
  rcases op with ⟨_,bad⟩|⟨_,_,bad⟩ <;> cases bad

private theorem masks (hw : wp t = 9) (hl : ln t < 8) (more : Watch t q) :
    Watch t (Tree.maskTiles t r q I i n) := by
  induction n generalizing I i with
  | zero => exact more
  | succ n ih =>
    rw [Tree.maskTiles]
    exact nc (sendMask hw hl ih)

theorem producer (hw : wp t = 9) (hl : ln t < 8) : Watch t (Tree.program t xs) := by
  refine prologue ?_
  rw [Tree.dispatch,ite_eq_right (by omega),ite_eq_right (by omega),Tree.producers,ite_eq_left hw,
    Tree.warpNine,ite_eq_left hl]
  refine param (param (param (param (param ?_))))
  suffices ∀ r p I, Watch t (Tree.maskRows t r p I xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => record (by simp [Skip,Touch]) (fun _ => .done)
  | cons x xs ih =>
    intro r p I
    rw [Tree.maskRows]
    exact nc (masks hw hl (wait (read (clear (by decide)) (fun _ _ => arrive (ih _ _ _)))))

end Lachesis.SparseAttention.MaskRole.Watch
