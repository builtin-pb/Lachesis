import Kernels.TopkMask.LaneSync
import Proofs.Kit.Answer
import Kernels.MegaMoeEightGpus.Run

/-! # A CTA barrier cannot remain blocked once the CTA has arrived

The admitted graph is the one restricted to the done events. Its own
barrier history suffices for the count. No assumption about the values
of unfinished steps, including the wait itself, is needed.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec

variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}

theorem bar_answers {runs} (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)
    {b : E} {t : S.Thread} {i pc m : Nat} {x} {v : Told}
    (wait : X.WaitsAt D b) (hb : X.ev b = .own t (t,i) 3 x)
    (hr : (runs t)[i]? = some (Bar.arrival (S.prog.env t) pc m v))
    (all : let H := History.done hc ha hi hx hang hp ok
        ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
          ∃ a j y, D a ∧ X.ev a = .own u (u,j) 2 y ∧ H.barAt u j ∧
            H.barIndex u j = H.barIndex t i) : X.AnswersLast G b := by
  classical
  let H := History.done hc ha hi hx hang hp ok
  let l := (S.prog.env t).bar 0
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone l := by
    unfold l; rw [History.bar]; infer_instance
  have he := only_event hx.upTo hb hr (y := .acc ⟨[l],
    .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) rfl
  subst x
  have B : G.BarWord l (t.1.val,t.2.1.val) 0 1024 (fun _ => 1) H.barOrdinal := H.barWord t
  have arr : ownAt runs t i 2 0 = some (.acc ⟨[l],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 1024 1) none (v.own 2)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨a,ea⟩ := hx.own_event arr
  have da : D a := by
    obtain ⟨_,_,_,_,ro,_⟩ := hx.upTo
    exact wait.2.2 _ (Prog.po_own ro ea hb (.inr ⟨rfl,by decide⟩))
  have ga := hp.own (x := ⟨a,da⟩) ea
  have phase := B.phase ok (arrives (H := H) ga hr)
  have eq : (v.own 2).phase = H.barIndex t i := by
    change (H.X.rv ⟨a,da⟩).phase = H.barOrdinal ⟨a,da⟩ at phase
    change H.X.ev ⟨a,da⟩ = _ at ga
    simpa [rv,acc?,Op.rv?,History.barOrdinal,ga] using phase
  rw [eq] at hb
  refine Exec.past_phase ok B ?_ ⟨_,_,_,hb⟩ (H.cta_location t) ?_
  · obtain ⟨z,hz⟩ := MegaMoeEightGpus.inits_of hx l
    have init : X.IsInit z := ⟨_,_,hz⟩
    let z' : {e // D e} := ⟨z,hang.1 z init⟩
    exact ⟨z',(hp.IsInit z').mpr init,(hp.In z' l).mpr (by simp [In,fp,z',hz])⟩
  · intro u hu
    change H.X.cta u = _ at hu
    rw [H.cta_location] at hu
    obtain ⟨hk,hc⟩ := Prod.mk.inj hu
    obtain ⟨a,j,y,da,ea,⟨_,_,_,hr⟩,ord⟩ := all u (Fin.ext hk) hc
    have ga := hp.own (x := ⟨a,da⟩) ea
    have loc : (S.prog.env u).bar 0 = l := by
      unfold l; rw [History.bar,History.bar,hk,hc]
    refine ⟨⟨a,da⟩,loc ▸ arrives (H := H) ga hr,?_⟩
    change H.X.ev ⟨a,da⟩ = _ at ga
    simp only [History.barOrdinal,ga]
    exact ord

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.bar_answers
