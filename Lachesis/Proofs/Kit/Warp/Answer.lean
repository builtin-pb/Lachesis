import Proofs.Kit.Warp.Valid
import Proofs.Kit.Warp.Order
import Proofs.Kit.Protocol.Prefix

/-! # Returning a counted wait on a stall's done events

One arrival from every launched lane that the membermask names suffices. The performing lane's allocation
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

theorem answer (hd : Apart ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hp : G.RestrictsTo D H) (ha : H.Admitted)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {r k μ m n b sm v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet t.1 (t.2.val/32) μ m],.read sm (.wait (.reached n)) v⟩))
    (hall : ∀ u : Fin ℓ.nctas × Fin ℓ.nthreads, u.1 = t.1 → u.2.val/32 = t.2.val/32 → μ.testBit ((ℓ.prog d).env u).lane →
      Early G D u (.meet t.1 (t.2.val/32) μ m))
    (hex : n = ((ℓ.prog d).env t).peers μ ∨ n = ((ℓ.prog d).env t).peers μ + 1 ∧ Extra G D (.meet t.1 (t.2.val/32) μ m)) :
    G.AnswersLast H b := by
  classical
  let l := Loc.meet t.1 (t.2.val/32) μ m
  let A := (Exec.Counted.finite hx.upTo l).toFinset.filter D
  have hA : ∀ a, a ∈ A ↔ G.Arrival l a ∧ D a := by simp [A]
  let S := {q : Fin 32 // ((ℓ.prog d).env t).lanes.testBit q ∧ μ.testBit q}
  have hS : ((ℓ.prog d).env t).peers μ = Fintype.card S := by
    rw [Env.peers,Env.mates,← List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter _),Fintype.card_subtype]
    exact congrArg _ (by ext; simp)
  let lane (q : S) : Fin ℓ.nctas × Fin ℓ.nthreads := (t.1,⟨t.2.val/32*32 + q.1.val,(lane_launched q.1).1 q.2.1⟩)
  have hLane (q : S) : Early G D (lane q) l := by
    refine hall (lane q) rfl (by dsimp [lane]; have := q.1.isLt; omega) ?_
    have he : ((ℓ.prog d).env (lane q)).lane = q.1 := Fin.ext (show (t.2.val/32*32 + q.1.val) % 32 = q.1.val by have := q.1.isLt; omega)
    exact he ▸ q.2.2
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
    exact Subtype.ext (Fin.ext (by omega))
  have hcard : (Finset.univ.image a).card = ((ℓ.prog d).env t).peers μ := by
    rw [Finset.card_image_of_injective _ hinj,hS]; rfl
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
  have hC := meet_counted hd hr.later hx.upTo t.1 (t.2.val/32) μ m
  obtain ⟨⟨z,hz,hl,hlast⟩,hval⟩ :=
    hC.last hp ha hi (by simp [Exec.In,Exec.fp,hw,l]) (hh.1 _ hi) hA
  refine ⟨.arrived A.card,rfl,⟨z,l,by simp [Exec.In,Exec.fp,hb,Ev.fp,l],hz,hl,hlast⟩,
    ?_,by simp [Exec.acc?,hb,Op.withVal,Op.answers,Cond.eval,hle]⟩
  intro z l' hin hz hl hl'
  obtain rfl : l' = l := by simpa [Exec.In,Exec.fp,hb,Ev.fp,l] using hin
  exact hval z hz hl hl'

end Lachesis.Warp
