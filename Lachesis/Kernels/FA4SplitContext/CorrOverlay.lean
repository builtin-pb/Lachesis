import Kernels.FA4SplitContext.CorrPadUnique
import Kernels.FA4SplitContext.CorrMarked

/-! # Ordered overwrite of the previous shared input tile

Each scalar store on the transposed tile follows the accumulator's
acquire wait and the shared proxy fence. The two halves use distinct
waits. The argument recovers the actual issuing positions from the
store, including stores on padded rows. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E} {q j u g d i v : Nat}
  {B : Block c} {A : Nat → Nat → Factors} {F : Nat → Final} {z : Nat → Packed}
  {x : Entry Location}

private theorem mem_stats (hu : u<2)
    (h : x ∈ stats (S.prog.env t) t.2.1.val t.2.2.val u (F u)) :
    x ∈ B.ending p f t F z := by
  have mem : x ∈ B.stageOut p.ℓ t u (F u) (z u) :=
    List.mem_append.mpr (.inl h)
  simp only [Block.ending,List.mem_append]
  rcases show u=0 ∨ u=1 by omega with rfl|rfl
  · exact .inl mem
  exact .inr (.inl mem)

private theorem after_proxy (hu : u<2) (hg : g<16) (hd : d<2) :
    4044+609*u+2 < writePC u g d := by
  have all : ∀ u : Fin 2, ∀ g : Fin 16, ∀ d : Fin 2, 4044+609*u.val+2 < writePC u g d :=
    by decide +kernel
  exact all ⟨u,hu⟩ ⟨g,hg⟩ ⟨d,hd⟩

def Protects (H : History c S p f a) (t : S.Thread) (u : Nat) (w : H.E) : Prop :=
  ∃ r b i j v, H.X.ev r = .own t (t,i) 1 (.acc
      ⟨shared t.2.1.val (160+8*u) 8,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩) ∧
    H.X.ev b = .own t (t,j) 0 (.fence (.proxy (.sp .shared))) ∧
    H.X.po r b ∧ H.X.po b w ∧ H.X.po r w

theorem protect {st : State} {n : Nat} {P : Combine.Path H t (B.trace p f t A F z) st n}
    (pos : Combine.Point P q ((B.earlyActions p f t A).length+j))
    (hu : u<2) (hg : g<16) (hd : d<2)
    (get : (B.ending p f t F z)[j]? = some x) (pc : x.pc=writePC u g d)
    (ev : H.X.ev w = .own t (t,q) 0
      (.acc ⟨atCell t u g d i,.write .weak v⟩)) : Protects H t u w := by
  let a := observe (4044+609*u) (shared t.2.1.val (160+8*u) 8) false
  let b := fenceAt (L:=Location) (4044+609*u+2) (.proxy (.sp .shared))
  have mem : a ∈ B.ending p f t F z := by
    apply mem_stats hu
    simp only [stats,List.mem_cons]
    exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have mem' : b ∈ B.ending p f t F z := by
    apply mem_stats hu
    simp only [stats,List.mem_cons]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp mem'
  let off := (B.earlyActions p f t A).length
  have prior {n y} (h : (B.ending p f t F z)[n]? = some y) :
      (B.trace p f t A F z)[off+n]? = some y := by
    rw [Block.separate,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact h
  have h₁ : k < m := (pc_lt (B.ending_order t F z) hk hm).mpr (by change 4044+609*u<4044+609*u+2; omega)
  have h₂ : m < j := (pc_lt (B.ending_order t F z) hm get).mpr (by rw [pc]; exact after_proxy hu hg hd)
  have xj := Nat.add_lt_add_left (lt_trans h₁ h₂) off
  have mj := Nat.add_lt_add_left h₂ off
  obtain ⟨lt,_,hk',⟨_,y,rfl⟩,_⟩ := pos.prior xj (prior hk)
  obtain ⟨lt',_,hm',shape,_⟩ := pos.prior mj (prior hm)
  cases shape
  have seen := H.visible_before ev lt hk'
  have seen' := H.visible_before ev lt' hm'
  obtain ⟨r,er⟩ := seen (k:=1) (j:=0)
    (x:=.acc ⟨shared t.2.1.val (160+8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) y⟩) rfl
  obtain ⟨fence,hf⟩ := seen' (k:=0) (j:=0)
    (x:=.fence (.proxy (.sp .shared))) rfl
  exact ⟨r,fence,_,_,y,er,hf,H.po er hf (.inl (P.along.strict (Nat.add_lt_add_left h₁ off))),
    H.po hf ev (.inl lt'),H.po er ev (.inl lt)⟩

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.protect
