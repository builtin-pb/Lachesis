import Kernels.FA4SplitContext.PrepareUse
import Kernels.FA4SplitContext.PreparePublish
import Kernels.FA4SplitContext.CombineSlots

/-! # Every prepare access to the heap

The two cumulative lengths are read-only. Every write goes to one
of the three scheduler outputs. Every other buffer, including every
partial slot, is untouched by the first launch. -/

namespace Lachesis.FA4SplitContext
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E} {x y : Buffer} {l : Location}
  {i j b h s k : Nat}

theorem AtByte.same (hc : Host c p f a) (hi : i < c.bytes x) (hj : j < c.bytes y)
    (a₁ : AtByte f.ℓ (c.base x+i) l) (a₂ : AtByte f.ℓ (c.base y+j) l) : x=y ∧ i=j := by
  have eq := a₁.address a₂
  have same : x=y := by
    by_contra ne
    rcases hc.separate x y ne with h|h <;> omega
  subst y
  exact ⟨rfl,Nat.add_left_cancel eq⟩

namespace Prepare
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

theorem data_at (H : History c S p f a) (size : 4*b+4 ≤ c.bytes x)
    (offset : x=.counter → b=0) (hit : l ∈ (cells c p b x).map (I).byte) :
    ∃ j < c.bytes x, AtByte f.ℓ (c.base x+j) l := by
  have eq : (if x=.counter then 0 else 4*b) = 4*b := by
    split
    next h => rw [offset h]
    rfl
  rw [cells,eq,H.heap_names (i:=0) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x size))] at hit
  obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hj
  refine ⟨4*b+j,by omega,_,?_,rfl⟩
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x (4*b+j) (by omega)

theorem shared_space (H : History c S p f a) (hit : l ∈ scratch.map (I).byte) :
    H.X.space l = .shared := by
  obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  simp only [H.graph.space,Ids.byte,ids,Launches.host,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem parameter (H : History c S p f a) (ht : t.1.val = 0)
    (decl : scheduler.program.params[i]? = some (argVar scheduler.program i)) :
    S.launches[t.1].d.params[i]? = some (argVar scheduler.program i) := by
  rw [first H ht,kernel H,decl]

theorem heap (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf w = some t)
    (hit : H.X.In w l) (space : H.X.space l = .global) :
    ∃ x : Buffer, (x ∈ [.cuQ,.cuK] ∧ ¬H.X.Writes w ∨
        x ∈ [.counter,.blocks,.counts] ∧ ¬H.X.Reads w) ∧
      ∃ j < c.bytes x, AtByte f.ℓ (c.base x+j) l := by
  obtain ⟨i,k,y,ev,role⟩ := observe F ht who
  rw [In,fp_own ev] at hit
  cases role with
  | empty h _ => simp [h] at hit
  | arg i o k v decl =>
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    have sp := H.param_space _ (List.mem_of_getElem? (parameter H ht decl)) (o+j)
    exact (Space.noConfusion (sp.symm.trans space))
  | input x v which live =>
    have sz : 4*tid t+4 ≤ c.bytes x := by
      rcases which with rfl|rfl <;> change _ ≤ 4*(c.batch+1) <;> omega
    refine ⟨x,.inl ⟨by rcases which with rfl|rfl <;> simp,?_⟩,
      data_at H sz (by rcases which with rfl|rfl <;> simp) hit⟩
    simp [Writes,acc?,ev,Op.writes]
  | store x v live =>
    have sz : 4*tid t+4 ≤ c.bytes x := by
      rcases live with ⟨rfl,h⟩|⟨rfl|rfl,h⟩
      · rw [h]; exact le_rfl
      all_goals change _ ≤ 4*c.batch; omega
    refine ⟨x,.inr ⟨?_,by simp [Reads,acc?,ev,Op.reads]⟩,data_at H sz ?_ hit⟩
    · rcases live with ⟨rfl,h⟩|⟨rfl|rfl,h⟩ <;> simp
    rcases live with ⟨rfl,h⟩|⟨rfl|rfl,h⟩ <;> simp [h]
  | localR | localW | localA => exact Space.noConfusion ((shared_space H hit).symm.trans space)
  | warp m fp | bar fp =>
    simp only [fp,List.map_singleton,List.mem_singleton] at hit
    subst l
    simp only [History.meet,History.bar] at space
    simp only [Ids.byte,ids,Launches.host,H.graph.space,
      Launches.prog,Option.bind_some,List.getElem?_eq_getElem t.1.isLt,Option.elim_some,
      Vars.spaceOf] at space
    cases space

theorem confined (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf w = some t)
    (wr : H.X.Writes w) (hit : H.X.In w l) (space : H.X.space l = .global) :
    H.X.IsThread w ∧ (H.X.ctaOf w).1 = 0 ∧
      ∃ x ∈ [Buffer.counter,.blocks,.counts], ∃ j < c.bytes x, AtByte f.ℓ (c.base x+j) l := by
  obtain ⟨_,_,_,ev,_⟩ := writer F ht who wr
  obtain ⟨x,⟨_,no⟩|⟨hx,_⟩,out⟩ := heap F ht who hit space
  · exact (no wr).elim
  exact ⟨⟨_,_,_,_,ev⟩,by rw [ctaOf_own ev,H.cta_location,ht],x,hx,out⟩

theorem reads (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf w = some t)
    (rd : H.X.Reads w) (hit : H.X.In w l) (hj : j < c.bytes x)
    (at_ : AtByte f.ℓ (c.base x+j) l) : x ∈ [Buffer.cuQ,.cuK] := by
  have sp : H.X.space l = .global := by
    obtain ⟨_,_,rfl⟩ := at_
    rw [H.graph.space]; rfl
  obtain ⟨y,⟨hy,_⟩|⟨_,no⟩,k,hk,atY⟩ := heap F ht who hit sp
  · obtain rfl := (at_.same H.contract hj hk atY).1
    exact hy
  exact (no rd).elim

theorem unused (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf w = some t)
    (hit : H.X.In w l) (hb : b<c.batch) (hi : i<c.nq b) (hh : h<16) (hs : s<c.splits) :
    (∀ j < 512, ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s+j) l) ∧
    (∀ j < 4, ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s+j) l) := by
  have no (x : Buffer) (which : x=.part ∨ x=.logs) (k : Nat) (hk : k < c.bytes x)
      (atX : AtByte f.ℓ (c.base x+k) l) : False := by
    have sp : H.X.space l = .global := by
      obtain ⟨_,_,rfl⟩ := atX
      rw [H.graph.space]; rfl
    obtain ⟨y,hy,j,hj,atY⟩ := heap F ht who hit sp
    obtain rfl := (atX.same H.contract hk hj atY).1
    rcases which with rfl|rfl <;> simp at hy
  have hr := H.contract.query_lt hb hi
  constructor
  · intro j hj hx
    rw [Nat.add_assoc] at hx
    refine no .part (.inl rfl) _ ?_ hx
    have up := Call.vector_bound hr hh (e:=127) (by decide) hs
    unfold Call.vector at up ⊢
    omega
  · intro j hj hx
    rw [Nat.add_assoc] at hx
    refine no .logs (.inr rfl) _ ?_ hx
    have up := Call.logIndex_bound hr hh hs
    omega

end Prepare
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Prepare.confined
#print axioms Lachesis.FA4SplitContext.Prepare.unused
