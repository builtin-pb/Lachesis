import Kernels.FA4Backward.Main.HandleFrontLog
import Kernels.FA4Backward.Main.HandleSafeCensus

/-! # Sites up to the control load

A first sync at barrier five can be incomplete. Even in that case
all of the allocation instruction is in the earlier action log.
Every later record can instead use the cut at the handle load. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {n i j : Nat} {r : Record}
  {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}

theorem grant_index (D : Setup S) (t : S.Thread) :
    (prologue D t).length+1 < (granted D t).length ∧
    (granted D t)[(prologue D t).length+1]? = some (.alloc t) := by
  refine ⟨by simp [granted],?_⟩
  rw [granted,List.getElem?_append_right (by omega)]
  simp

theorem barrier_index (D : Setup S) (t : S.Thread) :
    (granted D t).length < (front D t).length ∧
    (front D t)[(granted D t).length]? = some (.barrier t 762 5 416 true) := by
  refine ⟨by simp [front],?_⟩
  rw [front,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem Cut.grant (c : Cut D H t n) :
    ∃ i j, i < j ∧ j < n ∧ Grant H t i ∧ Visit H t j true := by
  obtain ⟨pos,mono,endAt,prev⟩ := c.prior
  obtain ⟨one,index⟩ := grant_index D t
  obtain ⟨two,atB⟩ := barrier_index D t
  have atK : (front D t)[(prologue D t).length+1]? = some (.alloc t) := by
    rw [front,List.getElem?_append_left one,index]
  obtain ⟨_,_,hk,sk,_,pk⟩ := prev.seen _ (one.trans two) _ atK
  obtain ⟨_,_,hb,sb,_,pb⟩ := prev.seen _ two _ atB
  exact ⟨_,_,mono one,(mono two).trans_eq endAt,⟨_,_,hk,sk,pk⟩,⟨_,_,_,hb,sb,pb⟩⟩

theorem Paths.site (P : Paths D f finish) (h : Active D t) (hw : warp t = 12)
    (mono : StrictMono pos) (hit : (H.runs t)[i]? = some r)
    (tag : Label D H t (f t) pos i r) :
    (∃ a ∈ prologue D t ++ [firstAction t], ∃ m, shape t a m r) ∨
    (∃ m, shape t (.alloc t) m r) ∨
    ((∃ m, shape t (.barrier t 762 5 416 true) m r) ∧ ∃ j < i, Grant H t j) ∨
    Cut D H t i := by
  obtain ⟨g,seq⟩ := P.issuer t h hw
  obtain ⟨j,a,m,atJ,rfl,hs,bound,prev⟩ := tag
  rw [seq] at atJ
  rcases (bound hw).eq_or_lt with eq|lt
  · subst j
    rw [List.getElem?_append_right le_rfl,Nat.sub_self] at atJ
    cases atJ
    obtain ⟨v,rfl⟩ := hs
    refine .inr (.inr (.inr ⟨hw,⟨_,hit⟩,pos,mono,rfl,?_,prev.cover⟩))
    intro u hu b hb
    apply prev.seen u hu
    rwa [seq,List.getElem?_append_left hu]
  rw [List.getElem?_append_left lt] at atJ
  by_cases before : j < (granted D t).length
  · rw [front,List.getElem?_append_left before] at atJ
    have mem := List.mem_of_getElem? atJ
    have place : granted D t = (prologue D t ++ [firstAction t]) ++ [.alloc t] := by
      rw [List.append_assoc]; rfl
    rw [place] at mem
    rcases List.mem_append.mp mem with early|grant
    · exact .inl ⟨a,early,m,hs⟩
    obtain rfl := List.mem_singleton.mp grant
    exact .inr (.inl ⟨m,hs⟩)
  have eq : j = (granted D t).length := by simp [front] at lt; omega
  subst j
  rw [(barrier_index D t).2] at atJ
  cases atJ
  obtain ⟨one,index⟩ := grant_index D t
  have atK : (f t)[(prologue D t).length+1]? = some (.alloc t) := by
    rw [seq,List.getElem?_append_left (one.trans lt),front,List.getElem?_append_left one,index]
  obtain ⟨_,_,hk,sk,_,pk⟩ := prev.seen _ one _ atK
  exact .inr (.inr (.inl ⟨⟨m,hs⟩,_,mono one,_,_,hk,sk,pk⟩))

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Cut.grant
#print axioms Lachesis.Backward.Main.Handle.Paths.site
