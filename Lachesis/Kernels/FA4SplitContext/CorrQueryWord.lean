import Kernels.FA4SplitContext.CorrQueryBook
import Kernels.FA4SplitContext.CorrOverlayWord

/-! # The complete transaction history, for each Q stage in a visible prefix -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Exec Prepare Tile Loader Classical
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e z : H.E} {k x u b q i j : Nat}
  {r : Record} {v : State} {raw : Val}
  {P : Combine.Path H t (Loader.active c p f t b) v 89547}

private theorem Initial {h : H.E} (fresh : Low.Initial H t.2.1.val (8*u) h)
    (obj : H.X.MbObj (traffic H t.2.1.val (8*u)) h ⟨1,by decide⟩)
    (all : ∀ e ∈ traffic H t.2.1.val (8*u), Early P i u e ∨ Later P j u e)
    (mem : e ∈ traffic H t.2.1.val (8*u))
    (unit : H.X.ev e = .unit z (.signal (shared t.2.1.val (8*u) 8) (.mb 0 (-16384)) raw)) :
    ∃ C, QueryWord H t.2.1.val u C ∧ e ∈ C := by
  let D := traffic H t.2.1.val (8*u)
  let C := D.filter (Early P i u)
  have lower : ∀ e ∈ C, Early P i u e := fun _ he => (Finset.mem_filter.mp he).2
  have upper : ∀ a ∈ D, a∉C → Later P j u a := fun a ha late =>
    (all a ha).resolve_left (fun h => late (Finset.mem_filter.mpr ⟨ha,h⟩))
  obtain ⟨size,one⟩ := bounds lower
  refine ⟨C,⟨D,h,Query.count H,delta H,obj,fresh.fp,?_,fun _ _ => rfl,size,one,?_⟩,?_⟩
  · intro a ha
    obtain ⟨rd,wr,fp⟩ := (traffic_iff.mp ha).reading
    refine ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,fp,fresh.fp],?_⟩
    rcases all _ ha with (h|⟨_,_,h⟩)|⟨h,_⟩ <;> exact h.1
  · by_cases sub : D ⊆ C
    · exact .inl (Finset.Subset.antisymm sub (Finset.filter_subset _ _))
    obtain ⟨a,ha,late⟩ := Finset.not_subset.mp sub
    obtain ⟨charge,d,n,v,ev,po⟩ := upper a ha late
    have price : Query.count H a=1 := charge.2.1
    refine .inr ⟨a,d,t,(t,n),1,_,v,?_,price,by rw [delta,price]; rfl,ev,?_,po⟩
    · refine Finset.Subset.antisymm ?_ (Finset.insert_subset ha (Finset.filter_subset _ _))
      intro b hb
      by_cases here : b ∈ C
      · exact Finset.mem_insert_of_mem here
      rw [(upper b hb here).1.unique charge]
      exact Finset.mem_insert_self _ _
    intro l
    rw [In,In,W15.shared_fp ev,fresh.fp]
  by_contra late
  have price : Query.count H e=1 := (upper e mem late).1.2.1
  have no : ¬ H.X.IsThread e := by
    rintro ⟨_,_,_,_,own⟩
    cases unit.symm.trans own
  simp [Query.count,no] at price

theorem covers (L : Lane H t b) (U : H.Units)
    (ok : Combine.Checked P (Loader.active c p f t b).length)
    (hu : u<2)
    (unit : H.X.ev e = .unit z (.signal (shared t.2.1.val (8*u) 8) (.mb 0 (-16384)) raw)) :
    ∃ C, QueryWord H t.2.1.val u C ∧ e ∈ C := by
  have slot : Low.slot (8*u) := by unfold Low.slot; omega
  have hit : H.X.In e (Output.atByte t.2.1.val (8*u)) := by
    rw [In,fp_unit unit]
    simp only [Access.signal,shared,List.map_map]
    exact List.mem_map.mpr ⟨0,by simp,rfl⟩
  have mem : Output.atByte t.2.1.val (8*u) ∈ shared t.2.1.val (8*u) 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  have rd : H.X.Reads e := by rw [Exec.Reads,acc?,unit]; rfl
  have wr : H.X.Writes e := by rw [Writes,acc?,unit]; rfl
  have ob : H.X.obj e := by rw [obj,acc?,unit]; rfl
  obtain ⟨_,h,first,_⟩ := Low.read L.frame (barriers L.frame) slot rd (.inl ob) mem hit
  have object_ := object L.frame L.inputs L.setup L.receipts slot first
  have cap : (Low.site (8*u)).2=⟨1,by decide⟩ := by
    rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> rfl
  rw [cap] at object_
  obtain ⟨i,j,sites⟩ := positions c p f t b
  refine Initial first object_ (fun _ he => entries L U ok sites hu he) (traffic_iff.mpr ?_) unit
  rcases Low.write L.frame slot wr rd.not_init mem hit with ⟨_,_,_,_,own⟩|h
  · cases unit.symm.trans own
  exact h

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.covers
