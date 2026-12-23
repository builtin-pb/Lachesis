import Proofs.Snapshot.Fp8Gemm.Traffic.Peers

/-! # Eight KiB per destination, including all zero-filled bytes -/
namespace Lachesis.Gemm.Traffic.Input
open Project Front Flow

variable {ℓ : KLaunch} {a b c u t r q off i k : Nat} {d : Input}
  {ad : Nat → Option Nat} {w : Win} {s : State} {cs : List (Src Nat)}
  {unit : List (Access Loc Nat .unit)}
  (h : Host ℓ program a b c)
local notation "E" => ℓ.env program u t

theorem footprint (d : Input) (ℓ : KLaunch) (a b r i : Nat) :
    Covers (d.tensor ℓ a b) (base r (d.offset i)) 8192 := by
  apply Covers.rows
  · cases d <;> simp only [offset,base,PTX.ctaSharedWindow] <;> omega
  · cases d <;> simp [tensor,operand]
  · cases d <;> simp [tensor,operand]
  · cases d <;> rfl

def payload (ℓ : KLaunch) (u q off j : Nat) := octet (ℓ.clusters.cta u q) (off+j)

include h

theorem landed (hr : r < 4) (hi : i < 8)
    (nth : ((E).dests .cluster (d.mask r))[k]? = some (w,ad))
    (p : Packet E s cs (base (mate r) (d.offset i)) (d.address) (base (r/2*2) (8*i)) true
        w ad (d.tensor ℓ a b) [] unit) :
    ∃ q, (d.peers r)[k]? = some q ∧
      Delivery E s cs (base (mate r) (d.offset i)) 8192 (d.tensor ℓ a b) [] unit
        (bytes (ℓ.clusters.cta u (q/2*2)) (8*i) 8) (payload ℓ u q (d.offset i)) := by
  rw [destinations _ d hr,List.getElem?_map] at nth
  obtain ⟨q,kth,eq⟩ := Option.map_eq_some_iff.mp nth
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨hq,same⟩ := rank (List.mem_of_getElem? kth) hr
  refine ⟨q,kth,p.deliver (t:=base (q/2*2) (8*i)) (footprint d ℓ a b (mate r) i) ?_
    (completionAt (u:=u) (t:=t) (off:=8*i) h hr hq (fun e => by rw [same e]; unfold mate; omega) (by omega))
    (h.barrier layout (.there _ (by omega)) (by omega) (by omega))⟩
  intro j hj l atL
  have room : d.offset i + j < 230400 := by cases d <;> simp only [offset] <;> omega
  have target : d.routeTo E q (base (mate r) (d.offset i+j)) = some (base q (d.offset i+j)) := by
    have determined := redirected (d:=d) (u:=u) (t:=t) h (mate_lt hr) hq room
    cases d with
    | A _ => exact determined
    | B => rw [same rfl]; rfl
  rw [base_add,target,Option.bind_some,h.located layout (.there _ hq) room (by decide) (Nat.mod_one _)] at atL
  exact (Option.some.inj atL).symm

end Lachesis.Gemm.Traffic.Input
