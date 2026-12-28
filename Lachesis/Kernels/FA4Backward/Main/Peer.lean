import Kernels.FA4Backward.Main.Shared

/-! # Mapping addresses and routing signals in a two-CTA cluster

`mapa` substitutes the rank in an address. The tile copies use the
mbarrier's rank even when their destination has the other rank. A
multicast commit instead addresses the same offset in both CTAs.
-/

namespace Lachesis.Backward.Main
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {r q x p n al : Nat}

private theorem mapa_lift (t : S.Thread) :
    (S.prog.env t).mapa = mapaOf (PTX.vol (job t).ℓ.cluster) := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem route_pair (hr : r < 2) (hq : q < 2) : route true r q = q := by
  simp [route,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hq]

namespace Active
variable (h : Active D t)
include h

theorem mapa_window (hr : r < 2) (hq : q < 2) (hx : x < PTX.ctaSharedWindow) :
    (S.prog.env t).mapa (r * PTX.ctaSharedWindow + x) q =
      some (q * PTX.ctaSharedWindow + x) := by
  have size : (S.prog.env t).mapa = mapaOf 2 := by
    rw [mapa_lift,D.main t h.launch,D.inv.main.shape.2.2.1]; rfl
  have div : (r * PTX.ctaSharedWindow + x) / PTX.ctaSharedWindow = r := by
    unfold PTX.ctaSharedWindow at hx ⊢; omega
  have rem : (r * PTX.ctaSharedWindow + x) % PTX.ctaSharedWindow = x := by
    unfold PTX.ctaSharedWindow at hx ⊢; omega
  rw [size,mapaOf,div,rem,ite_eq_left ⟨hr,hq⟩]

theorem mapa_at (hr : r < 2) (hq : q < 2) (hp : p < 231424) :
    (S.prog.env t).mapa (r * PTX.ctaSharedWindow + 1024 + p) q =
      some (q * PTX.ctaSharedWindow + 1024 + p) := by
  have small : 1024+p < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
  rw [Nat.add_assoc,h.mapa_window hr hq small,← Nat.add_assoc]

theorem mapa (hr : r < 2) (hp : p < 231424) :
    (S.prog.env t).mapa (base t + p) r = some (r * PTX.ctaSharedWindow + 1024 + p) :=
  h.mapa_at (Nat.mod_lt (block t) Nat.two_pos) hr hp

theorem mapa_zero (hp : p < 231424) :
    (S.prog.env t).mapa (base t + p) 0 = some (1024+p) := by
  simpa only [Nat.zero_mul,Nat.zero_add] using h.mapa (by decide : 0 < 2) hp

theorem rank_of (hr : r < 2) (hx : x < PTX.ctaSharedWindow) :
    (S.prog.env t).rank (r * PTX.ctaSharedWindow + x) = some r := by
  unfold Env.rank
  rw [List.find?_range_eq_some]
  refine ⟨?_,List.mem_range.2 (by omega),fun j hj => ?_⟩
  · rw [h.mapa_window hr hr hx]
    exact beq_self_eq_true _
  · rw [h.mapa_window hr (show j < 2 by omega) hx,
      beq_eq_false_iff_ne.2 (by rw [Ne,Option.some.injEq]; unfold PTX.ctaSharedWindow; omega)]
    rfl

theorem rank_window : (S.prog.env t).rank (S.prog.env t).window = some (block t%2) := by
  rw [h.text.window]
  simpa only [Nat.add_zero] using h.rank_of (Nat.mod_lt (block t) Nat.two_pos)
    (by decide : 0 < PTX.ctaSharedWindow)

theorem rank_at (hr : r < 2) (hp : p < 231424) :
    (S.prog.env t).rank (r * PTX.ctaSharedWindow + 1024 + p) = some r := by
  rw [Nat.add_assoc]
  exact h.rank_of hr (by unfold PTX.ctaSharedWindow; omega)

theorem rank_shared (hp : p < 231424) :
    (S.prog.env t).rank (base t + p) = some (block t%2) :=
  h.rank_at (Nat.mod_lt (block t) Nat.two_pos) hp

theorem rank_zero (hp : p < 231424) : (S.prog.env t).rank (1024+p) = some 0 := by
  simpa only [Nat.zero_mul,Nat.zero_add] using h.rank_at (by decide : 0 < 2) hp

/-- This is also the rank-zero CTA's local mbarrier. -/
theorem mbar_zero (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    (S.prog.env t).mbar .cluster (1024+p) =
      some (sharedBytes (block t - block t%2) p 8) := by
  simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using
    h.cluster_mbar (by decide : 0 < 2) hp ha

/-- A cluster access via the rank of any thread in the pair names
exactly the bytes that thread sees locally. The cluster condition
is the one supplied by `Setup.rank_thread`. -/
theorem peer_bytes (hu : Active D u)
    (same : (job t).ℓ.clusters.clu (block u) = (job t).ℓ.clusters.clu (block t))
    (hp : p+n ≤ 231424) (hn : 0 < n) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).bytes .cluster al n (base u+p) =
      (S.prog.env u).bytes (.sp .shared) al n (base u+p) := by
  rw [D.main t h.launch,(D.main_even (block u)).1,(D.main_even (block t)).1] at same
  have key := h.cluster_bytes (Nat.mod_lt (block u) Nat.two_pos) hp hn ha hal
  rw [show block t - block t%2 + block u%2 = block u by omega] at key
  exact key.trans (hu.shared_bytes hp hn ha hal).symm

theorem peer_mbar (hu : Active D u)
    (same : (job t).ℓ.clusters.clu (block u) = (job t).ℓ.clusters.clu (block t))
    (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    ((S.prog.env t).mapa (base t+p) (block u%2)).bind ((S.prog.env t).mbar .cluster) =
      (S.prog.env u).mbar (.sp .shared) (base u+p) := by
  rw [h.mapa (Nat.mod_lt (block u) Nat.two_pos) (show p < 231424 by omega),Option.bind_some]
  exact h.peer_bytes hu same hp (by decide) ha rfl

/-! ## The two rank checks for a paired tile copy -/

theorem tile_guard (hp : p < 231424) (hx : x < 231424) :
    (do pure (route true (← (S.prog.env t).rank (base t+p))
      (← (S.prog.env t).rank (1024+x)))) = (S.prog.env t).rank (1024+x) := by
  simp only [h.rank_shared hp,h.rank_zero hx,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,route_pair (Nat.mod_lt (block t) Nat.two_pos) (by decide : 0 < 2)]

/-- A tile copy has no multicast mask. In its completion unit `ad`
is `some` and the route is computed from the signal address. -/
theorem tile_mbar (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    (do
      let a := 1024+p
      let b ← (S.prog.env t).mapa a (route true (← (S.prog.env t).rank a)
        (← (S.prog.env t).rank a))
      (S.prog.env t).mbar .cluster b) = some (sharedBytes (block t - block t%2) p 8) := by
  have small : p < 231424 := by omega
  have same : (S.prog.env t).mapa (1024+p) 0 = some (1024+p) := by
    simpa only [Nat.zero_mul,Nat.zero_add] using
      h.mapa_at (by decide : 0 < 2) (by decide : 0 < 2) small
  simp only [h.rank_zero small,Option.bind_eq_bind,Option.bind_some,
    route_pair (by decide : 0 < 2) (by decide : 0 < 2),same,h.mbar_zero hp ha]

/-- The address calculation in `Env.dests` for either member of
a multicast commit. This checks the original address before mapping. -/
theorem commit_mbar (hr : r < 2) (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    (do
      guard ((S.prog.env t).locate .cluster 1 (base t+p)).isSome
      let a ← (S.prog.env t).mapa (base t+p) r
      (S.prog.env t).mbar .cluster a) =
        some (sharedBytes (block t - block t%2 + r) p 8) := by
  have small : p < 231424 := by omega
  simp only [h.cluster_here small (Nat.mod_one _) rfl,Option.isSome_some,guard,↓reduceIte,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,h.mapa hr small,h.cluster_mbar hr hp ha]

/-- The low address expression in each sequence in `Main.base_text`
agrees with the one at rank zero used by `dq_start`, `score_start`
and `kv_start`. Both masks, 16320 and 32704, have this bound. -/
theorem descriptor_strip {m : Nat} (hp : p < 231424) (hm : m < 2^16) :
    AluOp.apply (.and 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [base t,p],4],m] =
    AluOp.apply (.and 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [1024,p],4],m] := by
  have low : (base t+p)/16 % 2^16 = (1024+p)/16 % 2^16 := by
    unfold base PTX.ctaSharedWindow
    omega
  simp only [Flow.a_add,Flow.a_shr_div (w := 32) (k := 4) (P := 16) rfl,
    Nat.mod_eq_of_lt (h.shared_lt hp),Nat.mod_eq_of_lt (show 1024+p < 2^32 by omega)]
  change (((base t+p)/16 &&& m) % 2^32) = (((1024+p)/16 &&& m) % 2^32)
  apply congrArg (fun v : Nat => v % 2^32)
  apply Nat.ext_div_mod (n := 2^16)
  · simp only [Nat.and_div_two_pow,Nat.div_eq_of_lt hm,Nat.and_zero]
  · rw [Nat.and_mod_two_pow,Nat.and_mod_two_pow,low]

end Active

/-- At PCs 229, 231, 232 and 516 the copy warp clears the window bit
of four mbarriers. The extra bits cleared by three masks do not
alter the selected offsets. -/
theorem tile_masks (t : S.Thread) :
    AluOp.apply (.and 32) [base t,4278190079] = 1024 ∧
    AluOp.apply (.and 32) [base t+16,4278189072] = 1024+16 ∧
    AluOp.apply (.and 32) [base t+304,4278189360] = 1024+304 ∧
    AluOp.apply (.and 32) [base t+320,4278189376] = 1024+320 := by
  unfold base
  rcases Nat.mod_two_eq_zero_or_one (block t) with e | e <;> rw [e] <;> decide +kernel

end Lachesis.Backward.Main
