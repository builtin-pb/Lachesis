import Proofs.Kit.Warp.Valid
import Proofs.Kit.Warp.Order
import Proofs.Kit.Protocol.Prefix

/-! # Returning a counted wait on a stall's done events

One arrival from every lane suffices. The performing lane's allocation
adds a further arrival after the warp's first wait.
-/

namespace Lachesis.Warp

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {a // D a}}

def Early (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (D : E → Prop)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (l : Loc) : Prop :=
  ∃ a r k sm x, D a ∧ k ≤ 1 ∧ G.ev a = .own t r k (.acc ⟨[l],.rmw sm .rendezvousArrive none x⟩)

def Extra (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (D : E → Prop)
    (l : Loc) : Prop :=
  ∃ a t r k sm x, D a ∧ 1 < k ∧ G.ev a = .own t r k (.acc ⟨[l],.rmw sm .rendezvousArrive none x⟩)

theorem answer (hw : ℓ.nthreads % 32 = 0)
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hp : G.RestrictsTo D H) (ha : H.Admitted)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {r k m n b sm v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet t.1 (t.2.val/32) m],.read sm (.wait (.reached n)) v⟩))
    (hall : ∀ u : Fin ℓ.nctas × Fin ℓ.nthreads, u.1 = t.1 → u.2.val/32 = t.2.val/32 →
      Early G D u (.meet t.1 (t.2.val/32) m))
    (hex : n = 32 ∨ n = 33 ∧ Extra G D (.meet t.1 (t.2.val/32) m)) :
    G.AnswersLast H b := by
  classical
  let l := Loc.meet t.1 (t.2.val/32) m
  let A := (Exec.Counted.finite hx.upTo l).toFinset.filter D
  have hA : ∀ a, a ∈ A ↔ G.Arrival l a ∧ D a := by simp [A]
  let lane (q : Fin 32) : Fin ℓ.nctas × Fin ℓ.nthreads :=
    (t.1,⟨t.2.val/32*32 + q.val,by have := q.isLt; have := t.2.isLt; omega⟩)
  have hLane (q : Fin 32) : Early G D (lane q) l :=
    hall (lane q) rfl (by dsimp [lane]; have := q.isLt; omega)
  choose a recd stage sem val has using hLane
  have hsub : Finset.univ.image a ⊆ A := by
    intro e he
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he
    exact (hA _).mpr ⟨⟨_,_,_,_,_,(has q).2.2⟩,(has q).1⟩
  have hinj : Function.Injective a := by
    intro q q' he
    have hE := (has q).2.2
    rw [he,(has q').2.2] at hE
    have hl := congrArg (fun t : Fin ℓ.nctas × Fin ℓ.nthreads => t.2.val) (Event.own.inj hE).1
    dsimp [lane] at hl
    exact Fin.ext (by omega)
  have hcard : (Finset.univ.image a).card = 32 := by rw [Finset.card_image_of_injective _ hinj]; simp
  have hle : n ≤ A.card := by
    rcases hex with rfl | ⟨rfl,z,_,_,k',_,_,hD,hk,hz⟩
    · exact hcard ▸ Finset.card_le_card hsub
    have hlt : (Finset.univ.image a).card < A.card := by
      refine Finset.card_lt_card ⟨hsub,fun hin => ?_⟩
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (hin ((hA z).mpr ⟨⟨_,_,_,_,_,hz⟩,hD⟩))
      rw [(has q).2.2] at hz
      have := (Event.own.inj hz).2.2.1
      have := (has q).2.1
      omega
    omega
  obtain ⟨w,hw⟩ := hx.initial l
  have hi : G.IsInit w := ⟨_,_,hw⟩
  have hC := meet_counted hr.later hx.upTo t.1 (t.2.val/32) m
  exact hC.enough hp ha hi (by simp [Exec.In,Exec.fp,hw,l]) (hh.1 _ hi) hA hb hle

end Lachesis.Warp
