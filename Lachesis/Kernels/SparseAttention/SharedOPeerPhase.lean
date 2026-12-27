import Kernels.SparseAttention.SharedOPeer

/-! # Peers cannot use the same byte at the same turns -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Soft

variable {k : KLaunch} {d : KDecoded} {H : History k d}
  {s t : Thread k} {a : Slot} {l r : Frame} {c z : Nat}
  {n : Nat} {fp : List Loc} {v : Val} {R S : Rec}

private theorem byParity (e : wp s%2 = wp t%2) : sync (wp s) = sync (wp t) := by
  simp [sync,e]

private theorem scalarPhase (hs : wp s < 4) (ht : wp t < 4)
    {u w : Nat} (hu : u < 4) (hw : w < 4) (eq : 4*s.2.val+u = other t+w) :
    sync (wp s) = sync (wp t) := by
  apply byParity
  have p : ∀ i < 128, (4*i ^^^ 256)/128%2 = i/32%2 := by decide +kernel
  have same : other t / 128 % 2 = wp t % 2 := p t.2.val (by unfold wp at ht; omega)
  have := (Walk.other_ok ht).2
  unfold wp at *
  omega

theorem separated (hs : wp s < 4) (ht : wp t < 4)
    (left : Scratch s l c z R ⟨fp,.write .weak n⟩)
    {ys : List Loc} (right : Scratch t r c z S ⟨ys,.read .weak .ret v⟩) :
    s.1 = t.1 ∧ sync (wp s) = sync (wp t) ∧ (l.x ≠ r.x ∨ l.y ≠ r.y) := by
  cases left with
  | store _ slot =>
    obtain ⟨a,fit,phase⟩ := slot
    cases right with
    | load ct data =>
      refine ⟨Fin.ext ((fits_cta fit).trans ct.symm),?_⟩
      generalize eq : sm c z = loc at fit
      have lx : ln t < 32 := Nat.mod_lt _ (by decide)
      have ls : ln s < 32 := Nat.mod_lt _ (by decide)
      have so := (Walk.other_ok ht).1
      have align := (Walk.other_ok ht).2
      cases fit with
      | score hi hu =>
        have pos := (sm_eq eq).2
        have small := exchange_range hs hi hu
        change l.x%2 = 1 at phase
        rcases data with ⟨j,hj,u,hv,load,even⟩|⟨b,hb,u,hv,load,_⟩
        · have same : peer (wp s) = wp t := by
            unfold exchange at pos load
            omega
          refine ⟨byParity ?_,.inl (by omega)⟩
          rw [← same]
          exact (by decide : ∀ i < 4, i%2 = peer i%2) _ hs
        · rcases hb with rfl|rfl <;> omega
      | scalar hb hu =>
        have pos := (sm_eq eq).2
        have big := scalar_range hs hb hu
        have small : s.2.val < 128 := by unfold wp at hs; omega
        rcases data with ⟨j,hj,u,hv,load,_⟩|⟨b,hb',u,hv,load,time⟩
        · unfold exchange at load
          omega
        · rcases hb with rfl|rfl <;> rcases hb' with rfl|rfl
          all_goals try omega
          all_goals
            refine ⟨scalarPhase hs ht hu hv (by omega),?_⟩
            simp at time phase
            omega

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.separated
