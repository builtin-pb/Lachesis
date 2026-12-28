import Kernels.GemmListener.HeldMeets

/-! # The barriers are set up before anybody uses them

Each barrier is set up in the opening by one elected lane, which goes on over a fence to the cluster's barrier. Whoever is past that barrier has observed the lane's arrival there.
-/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' : Nat} {x x' : Entry} {e e' : E} {y y' : Ev Loc}

/-- **Whoever is past the cluster's barrier comes after the setting up of all the cluster's barriers.** -/
theorem Right.opened (R : W.Right) {b : Access Loc Empty .thread} (D : W.Do t i x j (.acc b) e) (hx : 362 < x.i) {c q : Nat} (hq : q < 43) (hc : c < k.nctas) (hcl : bl k c 0 = clu t) (hnc : ∀ v, b.op ≠ .nc v) (htc : W.H.tcgen05 e = false) :
    ∃ (u : Thread k) (iz : Nat) (xz : Entry) (n : MbCount) (z : E), (u.1 : Nat) = c ∧ W.Do u iz xz 0 (.acc ⟨mb u.1 (8 * q), .fresh n⟩) z ∧ W.H.Cause z e := by
  have hs : setAt[q]? = some setAt[q] := List.getElem?_eq_getElem hq
  obtain ⟨h1, h2⟩ := (by decide : ∀ p ∈ setAt, p.1 < 8 ∧ p.2 < 250) _ (List.mem_of_getElem? hs)
  obtain ⟨m, cnt, ld, hz⟩ := sets_up (k := k) (c := c) hs (chosen k c setAt[q].1)
  obtain ⟨z, u, iz, n, hu, Dz, -, ib, _, _, b', hib, Db, hp⟩ := R.set_before hc h1 rfl rfl (Nat.lt_succ_of_lt h2) rfl (fun _ _ => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz))) D (by omega) hcl.symm
  refine ⟨u, iz, _, n, z, hu, Dz, (hp.path (CausalPo.ordinary (W.po Db.ev D.ev (.inl hib)) (by simp [tcgen05, Db.ev]) htc).base).cause ?_ (proxy_own Dz.ev) (proxy_own D.ev fun fp v h => by cases h; exact hnc _ rfl)⟩
  rintro rfl
  obtain ⟨-, h, -⟩ := Event.own.inj (Dz.ev.symm.trans D.ev)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  cases Dz.tag.symm.trans D.tag; exact absurd (hx.trans h2) (by decide)
end World
end Lachesis.GemmListener
