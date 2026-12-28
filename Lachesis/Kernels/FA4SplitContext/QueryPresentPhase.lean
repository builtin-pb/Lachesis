import Kernels.FA4SplitContext.CopyProgressBlank
import Kernels.FA4SplitContext.MatrixQueryRead
import Kernels.FA4SplitContext.MatrixWindow

/-! # A successful query wait accounts for all three strips

There are four possible contributors to the initial phase. The successful
wait needs all four even if a final expectation has also appeared. The
loader script distinguishes the four by position and each position
contributes at most once. -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Prepare Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k n d : Nat}
  {e w q z : H.E} {v : Val}
namespace QueryReceipt

private theorem paid {C : Finset H.E}
    (first : ∀ e ∈ C, Query.Early R.path i s e)
    (size : C.card=4) (hd : d<3) :
    ∃ e ∈ C, Query.Charged R.path (i+10*s+5+2*d) false e := by
  have slots (e : H.E) : ∃ r : Nat, r<4 ∧ (e∈C → Query.Slot R.path i s r e) := by
    by_cases he : e ∈ C
    · rcases first e he with h|⟨n,hn,h⟩
      · exact ⟨0,by decide,fun _ => h⟩
      exact ⟨n+1,by omega,fun _ => by simpa [Query.Slot] using h⟩
    exact ⟨0,by decide,fun h => (he h).elim⟩
  choose g small holds using slots
  have inj : Set.InjOn g (↑C) := by
    intro x hx y hy eq
    have a := holds x hx
    rw [eq] at a
    have b := holds y hy
    unfold Query.Slot at a b
    split at a <;> split at b <;> first | contradiction | exact a.unique b
  have sub : C.image g ⊆ Finset.range 4 := by
    intro r hr
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (small _)
  have equal := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_range,Finset.card_image_of_injOn inj,size])
  have seen : d+1 ∈ C.image g := by rw [equal];exact Finset.mem_range.mpr (by omega)
  obtain ⟨e,he,tag⟩ := Finset.mem_image.mp seen
  exact ⟨e,he,by simpa [Query.Slot,tag] using holds e he⟩

theorem signal (R : Runner H B t) (U : H.Units) (hs : s<2) (hd : d<3)
    (ev : H.X.ev q=.own u (u,n) 1 (.acc ⟨shared t.2.1.val (8*s) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)) :
    ∃ e ∈ traffic H t.2.1.val (8*s),
      Query.Charged R.path (Loader.Runner.base c p f t B.b + (Loader.Index.query s + (5+2*d)))
        false e := by
  obtain ⟨z,obj,loc⟩ := Loader.Progress.fresh R (o:=8*s) (by unfold Low.slot;omega)
    (by interval_cases s <;> rfl) ⟨q,W15.shared_fp ev,
      by rw [Exec.Reads,acc?,ev];rfl,by rw [Exec.obj,acc?,ev];rfl⟩
  have same : H.X.SameFp q z := fun _ => by rw [In,In,W15.shared_fp ev,loc]
  obtain ⟨i,j,sites⟩ := Query.positions c p f t B.b
  let D := traffic H t.2.1.val (8*s)
  have all (e : H.E) (he : e ∈ D) : Query.Early R.path i s e ∨ Query.Later R.path j s e :=
    Query.entries R.lane U R.ok sites hs he
  have arr : ∀ w ∈ D, H.X.Reads w ∧ H.X.Writes w ∧ ¬H.X.IsInit w ∧
      H.X.SameFp w z ∧ Query.Payment H w := by
    intro w hw
    obtain ⟨rd,wr,fp⟩ := (traffic_iff.mp hw).reading
    refine ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,fp,loc],?_⟩
    rcases all w hw with (h|⟨_,_,h⟩)|⟨h,_⟩ <;> exact h.1
  have eq : Loader.Runner.base c p f t B.b + (Loader.Index.query s + (5+2*d)) =
      i+10*s+5+2*d := by
    have := Loader.Progress.origin R sites
    unfold Loader.Index.query
    omega
  rw [eq]
  change H.X.MbObj D z _ at obj
  by_cases done : ∀ e ∈ D, Query.Early R.path i s e
  · obtain ⟨size,one⟩ := Query.bounds done
    exact paid done (q_phase H.ok (da:=Query.count H) (dt:=Query.delta H)
      obj arr (fun _ _ => rfl) size one ev same).2.1 hd
  push Not at done
  obtain ⟨w,hw,late⟩ := done
  obtain ⟨charge,a,n,raw,step,po⟩ := (all w hw).resolve_left late
  have first : ∀ e ∈ D.erase w, Query.Early R.path i s e := by
    intro e he
    obtain ⟨ne,he⟩ := Finset.mem_erase.mp he
    exact (all e he).resolve_right fun h => ne (h.1.unique charge)
  obtain ⟨size,one⟩ := Query.bounds first
  have price : Query.count H w=1 := charge.2.1
  have there : H.X.SameFp a z := fun _ => by rw [In,In,W15.shared_fp step,loc]
  rw [←Finset.insert_erase hw] at obj arr
  have full := (q_rearmed H.ok (da:=Query.count H) (dt:=Query.delta H)
    obj arr (fun _ _ => rfl) size one price (by rw [Query.delta,price];rfl)
      step there po ev same).2.1
  obtain ⟨e,he,tag⟩ := paid first full hd
  exact ⟨e,(Finset.mem_erase.mp he).2,tag⟩

end QueryReceipt
end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.QueryReceipt.signal
