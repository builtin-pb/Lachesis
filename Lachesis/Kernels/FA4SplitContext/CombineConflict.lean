import Kernels.FA4SplitContext.CombineConflictShared
import Kernels.FA4SplitContext.CombineUnique

/-! # Race freedom in the combine grid -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t u : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {l : Location}

set_option maxHeartbeats 1000000 in
theorem no_conflict (F : Frame H) (G : Supply H) (U : H.Units) (all : ∀ t, H.Present t)
    (ht : t.1.val = 2) (hu : u.1.val = 2) (who : H.X.thOf w = some t) (other : H.X.thOf d = some u)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d) (hit : H.X.In w l) (atD : H.X.In d l) :
    w = d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  have ni : ¬H.X.IsInit w := by rintro ⟨_,_,h⟩; simp [thOf,h] at who
  have nd : ¬H.X.IsInit d := by rintro ⟨_,_,h⟩; simp [thOf,h] at other
  have data (off n : Nat) (local_ : H.X.fp w = localBytes t off n) :
      w = d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
    have raw := hit
    rw [In,local_] at raw
    obtain ⟨_,_,rfl⟩ := (Shared.member ht).mp raw
    exact (Shared.no_conflict F G U all hu other wr ni hit mem atD).imp_right Or.inr
  cases observe F G U ht (all t) who with
  | output A T ev =>
    left
    obtain ⟨_,_,loc⟩ := (H.combine_bytes (target_size H A T)).2 _ (fp_own ev) hit
    rw [Nat.add_assoc] at loc
    have sp := global_of H loc
    rcases mem with rd|wd
    · obtain ⟨_,_,x,hx,_,lim,at_⟩ := H.combine_confined ht who wr hit sp
      have := reads F G U hu (all u) other rd atD lim at_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp at this
    exact unique F G U all ht hu who other wr wd hit atD sp
  | transfer _ _ D which =>
    rcases which with rfl|rfl
    · simp [Exec.Writes,acc?,D.read,Op.writes] at wr
    exact data _ _ (D.footprint rfl)
  | own ev role =>
    cases role with
    | empty fp _ _ => simp [In,fp_own ev,fp] at hit
    | arg | localR | input => simp [Exec.Writes,acc?,ev,Op.writes] at wr
    | localW => exact data _ _ (Shared.fp ev)
    | warp m fp =>
      have eq : l = (S.prog.env t).meet full m := by
        rw [In,fp_own ev,fp,History.meet] at hit
        rw [History.meet]; exact List.mem_singleton.mp hit
      subst l
      rw [History.meet,ht] at hit atD
      exact .inr (.inl ((counted H (instances H) _ _ _ _).atomic (.inr wr) mem ni nd hit atD))
    | bar fp =>
      have eq : l = (S.prog.env t).bar 0 := by
        rw [In,fp_own ev,fp,History.bar] at hit
        rw [History.bar]; exact List.mem_singleton.mp hit
      subst l
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
          ((S.prog.env t).bar 0) := by rw [History.bar]; infer_instance
      exact .inr (.inl ((H.barWord t (barriers H) ht).atomic hit atD ni nd))

end Lachesis.FA4SplitContext.Combine

#print axioms Lachesis.FA4SplitContext.Combine.no_conflict
