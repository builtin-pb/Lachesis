import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Kit.Warp.Count

/-! # Who performs the allocator's steps, and on whose words

Lane 0 of a warp performs them; the peer of a word of its CTA is the same word of the pair's other CTA, and the pair shares one
hand-over byte. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {t : Thread ℓ}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable (h : Host ℓ)
include h

/-- Lane 0 performs its warp's allocator operations. -/
theorem leads : (Eₜ).leads = decide (t.2.val % 32 = 0) := by
  have full : ∀ q : Fin 32, (Eₜ).lanes.testBit q.val := by
    have size : (Eₜ).peers = 32 := Warp.peers (by rw [h.threads]) t
    unfold Env.peers at size
    intro q
    exact List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist
      (by rw [size,List.length_finRange])) q (List.mem_finRange q)
  unfold Env.leads
  rw [show (List.finRange 32).find? (fun q => (Eₜ).lanes.testBit q.val) = some 0 by
    rw [List.finRange_succ]; exact List.find?_cons_of_pos (by exact full 0)]
  simp only [Option.some.injEq,Fin.ext_iff]
  change decide (0 = t.2.val % 32) = _
  simp only [eq_comm]

omit h in
theorem paired_env : (Eₜ).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped

theorem peer_eq : (pairOf ℓ.clusters t.1).peer (.alloc t.1) = some (.alloc (2 * pair t + (1 - rank t))) ∧
    ∀ r c, (pairOf ℓ.clusters t.1).peer (.cell t.1 r c) = some (.cell (2 * pair t + (1 - rank t)) r c) := by
  have ne : 1 - rank t ≠ rank t := by omega
  have tm := h.side_tm (t := t) (q := 1 - rank t) (by omega)
  simp only [side,ite_eq_right ne] at tm
  exact tm

theorem hand_eq : (pairOf ℓ.clusters t.1).hand = .hand (2 * pair t) := by
  have := rank_lt t
  change Loc.hand (ℓ.clusters.cta t.1 (ℓ.clusters.rank t.1 - ℓ.clusters.rank t.1 % 2)) = _
  rw [h.rank_eq,show rank t - rank t % 2 = 0 by omega,h.cta_eq,Nat.add_zero]

theorem window_rank : (Eₜ).rank (Eₜ).window = some (rank t) := by
  rw [← h.rank_eq t]; exact windowRank h.admits.tiles (by rw [h.volume]; decide) _ _

end Lachesis.Fp4.Valid
