import Kernels.FA4SplitContext.SoftBell
import Kernels.FA4SplitContext.SoftBlocked

/-! # At a stall a pending return word needs a particular correction lane -/
namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {b : σ.E} {t : S.Thread} {i m u : Nat} {v y : Val}

private theorem sampled {H : History c S p f a} {r : H.E} {par : Bool}
    (hr : H.X.ev r = .own t (t,i) 0 (.acc ⟨bell t.2.1.val u,
      .read (.strong .relaxed .cta) (.test (.parity par)) y⟩)) :
    H.X.fp r = bell t.2.1.val u ∧ H.X.Reads r ∧ H.X.obj r := by
  refine ⟨W15.shared_fp hr,?_,?_⟩
  · rw [Exec.Reads,acc?,hr]; rfl
  rw [obj,acc?,hr]; rfl

theorem blocked_wake (F : Frame σ.H) (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (ht : t.1.val=1) (hw : t.2.2.val/128=u) (hu : u < 2)
    (wait : σ.X.WaitsAt σ.D b) (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨bell t.2.1.val u,listen m v⟩))
    (sample : ownAt σ.H.runs t i 0 0 = some (.acc ⟨bell t.2.1.val u,
      .read (.strong .relaxed .cta) (.test (.parity (m%2 == 0))) y⟩))
    (num : sequence σ.H t 1 (bell t.2.1.val u) i = m) :
    ∃ j, m=j+1 ∧ ∃ d < 128, ¬ ∃ a, returned σ.H t.2.1.val u j d a := by
  obtain ⟨r,hr⟩ := σ.before_wait wait ev (.inr ⟨rfl,by decide⟩) sample
  have active : ∃ e, σ.H.X.fp e = bell t.2.1.val u ∧ σ.H.X.Reads e ∧ σ.H.X.obj e := by
    exact ⟨r,sampled (H:=σ.H) hr⟩
  obtain ⟨z,hz,word⟩ := returned_word F hu (.inr active)
  have rules := exchange_rules F C R t.2.1.val hu
  have match_ : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    rw [In,In,hz,fp_own ev]
    simp only [Ev.fp,bell,Tile.shared,List.map_map]
    rfl
  have halt := rules.parity_halt σ.H.ok word blocked match_ (m:=m) rfl ev
  obtain ⟨j,eq,missing⟩ := halt.resolve_right
    (denied_return C (ordered C R _ hu) rules ht hw wait ev num)
  refine ⟨j,eq,?_⟩
  unfold Plan.Filled at missing
  rw [bell_slots] at missing
  push Not at missing
  obtain ⟨d,lt,lack⟩ := missing
  exact ⟨d,lt,fun ⟨a,h⟩ => lack a h⟩

end Lachesis.FA4SplitContext.Soft.Link
#print axioms Lachesis.FA4SplitContext.Soft.Link.blocked_wake
