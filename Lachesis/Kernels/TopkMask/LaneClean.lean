import Kernels.TopkMask.LaneSite
import Kernels.TopkMask.LaneMeet

/-! # No failed meetings

Use agreement only within the physical warp, and only after each
executed failure and offer has been assigned to a record. A complete
execution contains every offer in Met. For the shuffles, meeting count
also rules out a missing supplier.
-/

namespace Lachesis.TopkMask.Lane
open Front
variable {S : Launches}

theorem clean (H : History S) (hx : S.prog.Executes H.runs H.X)
    (sites : S.Thread → Nat → Nat)
    (uniform : ∀ t u : S.Thread, t.1 = u.1 → t.2.1.val = u.2.1.val →
      t.2.2.val / 32 = u.2.2.val / 32 → sites t = sites u)
    (locate : ∀ {e t i k x}, H.X.ev e = .own t (t,i) k x → Special x →
      ∃ m r, (H.runs t)[i]? = some r ∧ Meeting t m (sites t m) r)
    {e t i k} (fail : H.X.ev e = .own t (t,i) k .fail) : False := by
  obtain ⟨m,r,hr,hm⟩ := locate fail (.inl rfl)
  have offers : ∀ u i' k' j' o y,
      ownAt H.runs u i' k' j' = some (.meet ((S.prog.env t).meet full m) o y) →
      o.site = sites t m ∧ (IsBar (sites t m) → o.arg = 0) := by
    intro u i' k' j' o y h
    obtain ⟨b,hb⟩ := hx.own_event h
    obtain ⟨n,r',hr',hm'⟩ := locate hb (.inr ⟨_,_,_,rfl⟩)
    rw [ownAt,hr',Option.bind_some] at h
    obtain ⟨eq,site,arg⟩ := hm'.offer h
    rw [History.meet,History.meet] at eq
    obtain ⟨launch,loc⟩ := Prod.mk.inj eq
    obtain ⟨cta,warp,_,rfl⟩ := Loc.meet.inj loc
    rw [uniform t u (Fin.ext (Option.some.inj launch)) cta warp]
    exact ⟨site,arg⟩
  cases hm with
  | shuffle _ rep =>
    exact no_fail H hr rep (fun u i' k' j' o y h => (offers u i' k' j' o y h).1) fail
  | bar line y =>
    have h : ownAt H.runs t i 0 0 = some
        (.meet ((S.prog.env t).meet full m) ⟨sites t m,0⟩ y.ins) := by
      rw [ownAt,hr]
      split <;> rfl
    have ok : Bar.agrees (sites t m) y = true := by
      rw [Bar.agrees,Bool.and_eq_true]
      constructor
      · exact H.issued.2.1.all h (p := (·.site == sites t m))
          (fun u i' k' j' o z a => beq_iff_eq.mpr (offers u i' k' j' o z a).1)
      · exact H.issued.2.1.all h (p := (·.arg == 0))
          (fun u i' k' j' o z a => beq_iff_eq.mpr ((offers u i' k' j' o z a).2 line))
    rw [ite_eq_left ok] at hr
    obtain ⟨i',j,eq,hf⟩ := H.own fail
    have he : i = i' := congrArg Prod.snd eq
    subst i'
    rw [ownAt,hr,Option.bind_some] at hf
    have hf := mem_flat hf
    simp [Bar.arrival,syncEvs,meetEv,barEvs] at hf

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.clean
