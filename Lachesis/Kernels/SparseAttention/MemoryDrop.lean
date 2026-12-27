import Kernels.SparseAttention.MemoryFill
import Kernels.SparseAttention.RotaryCover

/-! # Global footprints of the three producers -/

namespace Lachesis.SparseAttention.Memory
open Front Box

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r i j u g c z l n s : Nat} {rot : Bool} {e : H.E}

theorem GridBytes.query (h : Setup k d) (hr : r < rows k) (hi : i < (Head.q rot).strips) :
    GridBytes ((Head.q rot).host k r i) := by
  intro a ha
  obtain ⟨⟨j,e,y⟩,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,he,hy⟩ := mem_indices.mp hq
  refine host h .q ?_ ?_
  all_goals cases rot <;> simp only [Head.atGlobal,Head.arr,Head.stride,Head.col,Head.width,
    Head.strips,Arr.size] at hi he hj hy ⊢ <;> omega

theorem GridBytes.gather (h : Setup k d) (hi : i < 8) :
    GridBytes (((indices 4 64).filter (live k r j u g)).map fun x => hostAt k (fetched k r j u g i x)) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hit,hv⟩ := List.mem_filter.mp hx
  obtain ⟨_,he,hy⟩ := mem_indices.mp hit
  have valid := of_decide_eq_true hv
  refine host h .kv ?_ ?_
  all_goals simp only [fetched,Arr.size];omega

theorem GridBytes.rope (h : Setup k d) (hs : s < pool k) :
    GridBytes ((List.range 16).map fun i => hostAt k (Rotary.source k s l + i)) := by
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hv
  refine host h .kv ?_ ?_
  all_goals simp only [Rotary.source,Arr.size];omega

theorem LocalBytes.map {α : Type} {xs : List α} {f : α → Nat} :
    LocalBytes c (xs.map fun i => sm c (f i)) := by
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨_,rfl⟩

theorem ropeFill {R : Rec} (he : (k.prog d).Executes H.runs H.X)
    (hr : (H.runs t)[i]? = some R)
    (form : Effect none R (Tree.rotaryCopy k t.1 l g s .done))
    (body : UnitOf H e t i .cpAsync none true) (hit : H.X.In e (sm t.1 z)) :
    Fill H t.1 z e t i .cpAsync := by
  obtain ⟨_,_,v,_,rfl⟩ := form
  obtain ⟨issuer,hx,hiss⟩ := body.head
  let dst := smBytesAt t.1 (Rotary.offset l g) 16
  have here : LocalBytes t.1 dst := LocalBytes.map
  have hw := body.writes.mpr rfl
  split at hr
  · rename_i hs
    obtain ⟨u,ix,head,one,ev,all⟩ := he.unit_events hr
    have src := GridBytes.rope (l := l) H.setup hs
    have read := ev 0 ⟨(List.range 16).map (fun i => hostAt k (Rotary.source k s l + i)),
      .read .weak (.feed .src) (v.unit 0 0)⟩ rfl
    have write := ev 1 ⟨dst,.copy 0⟩ rfl
    have unique (f : H.E) (issued : H.X.issueOf f = some u) (loc : H.X.In f (sm t.1 z)) :
        f = ix 1 := by
      obtain ⟨b,eb⟩ := Exec.unitOf_some issued
      obtain ⟨m,bound,rfl⟩ := all f b eb
      change m < 2 at bound
      rcases m with _|_|m
      · rw [Exec.In,Exec.fp,read] at loc
        exact (src.away loc).elim
      · rfl
      · omega
    obtain rfl := one _ _ hx
    obtain rfl := unique _ hiss hit
    refine ⟨body.head,hw,by rw [Exec.fp,write];exact here,.copied he head read write src,?_⟩
    intro y f hy hf _ inside
    rw [one _ _ hy] at hf
    exact (unique _ hf inside).symm
  · obtain ⟨u,ix,head,one,ev,all⟩ := he.unit_events hr
    have write := ev 0 ⟨dst,.write .weak 0⟩ rfl
    have unique (f : H.E) (issued : H.X.issueOf f = some u) : f = ix 0 := by
      obtain ⟨b,eb⟩ := Exec.unitOf_some issued
      obtain ⟨m,bound,rfl⟩ := all f b eb
      change m < 1 at bound
      rw [show m = 0 by omega]
    obtain rfl := one _ _ hx
    obtain rfl := unique _ hiss
    refine ⟨body.head,hw,by rw [Exec.fp,write];exact here,.padded head write,?_⟩
    intro y f hy hf _ _
    rw [one _ _ hy] at hf
    exact (unique _ hf).symm

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.ropeFill
