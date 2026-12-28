import Kernels.FA4Backward.Main.Collective
import Kernels.FA4Backward.Coordinates
import Kernels.FA4Causal.Host
import Proofs.Kit.Flow.Arith

/-! # The backward kernel's dynamic shared array

The offset `p` starts at the first byte of the array. Its address also
includes the 1024-byte prefix and the CTA's window. Its location keeps
the launch, CTA and offset. This is the same `sm` used for paired MMA
operands. The rank in an address selects a CTA of the issuing cluster
even when the issuer has rank one.
-/

namespace Lachesis.Backward.Main
open Front Setup
open FA4Causal (sm smem sm_eq)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {c r p n j k al : Nat} {w : Win}

/-- The value broadcast from lane zero immediately after PC 24. -/
def base (t : S.Thread) : Nat := block t%2 * PTX.ctaSharedWindow + 1024

/-- Locations in order of increasing significance. -/
def sharedBytes (c p n : Nat) : List Place :=
  (List.range n).map fun j => (some 1,sm c (p+j))

theorem sharedBytes_get (hj : j < n) :
    (sharedBytes c p n)[j]? = some (some 1,sm c (p+j)) := by
  rw [sharedBytes,List.getElem?_map,List.getElem?_range hj]
  rfl

theorem mem_sharedBytes {z : Place} :
    z ∈ sharedBytes c p n ↔ ∃ j < n, (some 1,sm c (p+j)) = z := by
  simp only [sharedBytes,List.mem_map,List.mem_range]

theorem sharedBytes_overlap {d q m : Nat} {z : Place}
    (a : z ∈ sharedBytes c p n) (b : z ∈ sharedBytes d q m) :
    c = d ∧ p < q+m ∧ q < p+n := by
  obtain ⟨i,hi,rfl⟩ := mem_sharedBytes.mp a
  obtain ⟨j,hj,eq⟩ := mem_sharedBytes.mp b
  simp only [sm_eq] at eq
  obtain ⟨_,place,off⟩ := Loc.byte.inj (Prod.mk.inj eq).2
  have cta := (Prod.mk.inj (Option.some.inj place)).1
  exact ⟨cta.symm,by omega,by omega⟩

private theorem locate_lift (t : S.Thread) (w : Win) (al a : Nat) :
    (S.prog.env t).locate w al a =
      ((job t).ℓ.locate (job t).d (block t) (tid t) w al a).map
        (fun l => (some t.1.val,l)) := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

namespace Active
variable (h : Active D t)
include h

theorem base_lt : base t < 2^32 := by
  unfold base PTX.ctaSharedWindow
  omega

theorem shared_lt (hp : p < 231424) : base t + p < 2^32 := by
  unfold base PTX.ctaSharedWindow
  omega

theorem shared_src (s : TState Reg) :
    s.val (S.prog.env t) (.shared 1024) = some (base t) := by
  rw [TState.val,h.text.window]; rfl

theorem shared_disp {s : TState Reg} {d : Reg} {i : Int}
    (hd : s.regs d = some (base t + p)) (eq : (p : Int) + i = j) (hj : j < 231424) :
    s.val (S.prog.env t) (.disp d 32 i) = some (base t + j) := by
  rw [TState.val,hd]
  change some (ofInt 32 (((base t+p : Nat) : Int) + i)) = _
  exact congrArg some (Flow.ofInt_add (a := base t+p) (j := i) (by omega) (h.shared_lt hj))

theorem strip_window (hp : p < 231424) :
    (base t + p) % PTX.ctaSharedWindow = 1024 + p := by
  unfold base PTX.ctaSharedWindow
  omega

theorem shared_vars :
    (((job t).d.vars (job t).ℓ.dyn).vars.filter (·.space == .shared)) =
      [⟨smem,.shared,1024,231424,1024,[]⟩] := by
  rw [D.main t h.launch,D.inv.main.shape.2.2.2,D.entries.2.1]
  rfl

private theorem slot (c : Nat) (hp : p < 231424) (ha : p%al = 0) (hal : 1024%al = 0) :
    ((job t).d.vars (job t).ℓ.dyn).locate c (tid t) .shared al (1024+p) = some (sm c p) := by
  rw [Vars.locate,h.shared_vars]
  simp [sm_eq,ha,hal,show 1024+p < 232448 by omega]

/-- The common rule for both windows. A CTA-relative instruction
requires the local rank. Cluster addressing can use either rank. -/
theorem byte_at (hr : r < 2)
    (hw : w = .cluster ∨ w = .sp .shared ∧ r = block t%2)
    (hp : p < 231424) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).locate w al (r * PTX.ctaSharedWindow + 1024 + p) =
      some (some 1,sm (block t - block t%2 + r) p) := by
  have div : (r * PTX.ctaSharedWindow + 1024 + p) / PTX.ctaSharedWindow = r := by
    unfold PTX.ctaSharedWindow; omega
  have rem : (r * PTX.ctaSharedWindow + 1024 + p) % PTX.ctaSharedWindow = 1024+p := by
    unfold PTX.ctaSharedWindow; omega
  rw [locate_lift]
  rcases hw with rfl | ⟨rfl,rfl⟩
  · have size : PTX.vol (job t).ℓ.clusters.shape = 2 := by
      change PTX.vol (job t).ℓ.cluster = 2
      rw [D.main t h.launch,D.inv.main.shape.2.2.1]; rfl
    have cta : (job t).ℓ.clusters.cta (block t) r = block t - block t%2 + r := by
      rw [D.main t h.launch,D.main_cta _ hr]
    simp only [KLaunch.locate,Vars.locateIn,div,rem,size,hr,↓reduceIte,cta,
      h.slot (block t - block t%2 + r) hp ha hal,Option.map_some,h.launch]
  · have rank : (job t).ℓ.clusters.rank (block t) = block t%2 := by
      rw [D.main t h.launch,D.main_rank]
    simp only [KLaunch.locate,Vars.locateIn,div,rem,rank,↓reduceIte,
      h.slot (block t) hp ha hal,Option.map_some,h.launch,
      show block t - block t%2 + block t%2 = block t by omega]

theorem shared_byte (hp : p < 231424) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).locate (.sp .shared) al (base t + p) =
      some (some 1,sm (block t) p) := by
  have key := h.byte_at (Nat.mod_lt (block t) Nat.two_pos)
    (w := .sp .shared) (.inr ⟨rfl,rfl⟩) hp ha hal
  rw [show block t - block t%2 + block t%2 = block t by omega] at key
  exact key

theorem cluster_byte (hr : r < 2) (hp : p < 231424) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).locate .cluster al (r * PTX.ctaSharedWindow + 1024 + p) =
      some (some 1,sm (block t - block t%2 + r) p) :=
  h.byte_at hr (.inl rfl) hp ha hal

theorem cluster_here (hp : p < 231424) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).locate .cluster al (base t + p) =
      some (some 1,sm (block t) p) := by
  have key := h.cluster_byte (Nat.mod_lt (block t) Nat.two_pos) hp ha hal
  rw [show block t - block t%2 + block t%2 = block t by omega] at key
  exact key

/-! ## Byte lists, mbarriers and vector elements -/

theorem bytes_at (hr : r < 2)
    (hw : w = .cluster ∨ w = .sp .shared ∧ r = block t%2)
    (hp : p+n ≤ 231424) (hn : 0 < n) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).bytes w al n (r * PTX.ctaSharedWindow + 1024 + p) =
      some (sharedBytes (block t - block t%2 + r) p n) := by
  simp only [Env.bytes,h.byte_at hr hw (show p < 231424 by omega) ha hal,Option.isSome_some,
    guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some,sharedBytes]
  refine mapM_some fun j hj => ?_
  rw [List.mem_range] at hj
  rw [Nat.add_assoc _ p j]
  exact h.byte_at (p := p+j) hr hw (by omega) (Nat.mod_one _) rfl

theorem shared_bytes (hp : p+n ≤ 231424) (hn : 0 < n) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).bytes (.sp .shared) al n (base t + p) =
      some (sharedBytes (block t) p n) := by
  have key := h.bytes_at (Nat.mod_lt (block t) Nat.two_pos)
    (w := .sp .shared) (.inr ⟨rfl,rfl⟩) hp hn ha hal
  rw [show block t - block t%2 + block t%2 = block t by omega] at key
  exact key

theorem cluster_bytes (hr : r < 2)
    (hp : p+n ≤ 231424) (hn : 0 < n) (ha : p%al = 0) (hal : 1024%al = 0) :
    (S.prog.env t).bytes .cluster al n (r * PTX.ctaSharedWindow + 1024 + p) =
      some (sharedBytes (block t - block t%2 + r) p n) :=
  h.bytes_at hr (.inl rfl) hp hn ha hal

theorem shared_mbar (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    (S.prog.env t).mbar (.sp .shared) (base t + p) = some (sharedBytes (block t) p 8) :=
  h.shared_bytes hp (by decide) ha rfl

theorem cluster_mbar (hr : r < 2) (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    (S.prog.env t).mbar .cluster (r * PTX.ctaSharedWindow + 1024 + p) =
      some (sharedBytes (block t - block t%2 + r) p 8) :=
  h.cluster_bytes hr hp (by decide) ha rfl

theorem mbar_here (hp : p+8 ≤ 231424) (ha : p%8 = 0) :
    (S.prog.env t).mbar .cluster (base t + p) =
      some (sharedBytes (block t) p 8) := by
  have key := h.cluster_mbar (Nat.mod_lt (block t) Nat.two_pos) hp ha
  rw [show block t - block t%2 + block t%2 = block t by omega] at key
  exact key

theorem shared_elems (hp : p+k*n ≤ 231424) (hn : 0 < k*n)
    (ha : p%(k*n) = 0) (hal : 1024%(k*n) = 0) :
    (S.prog.env t).elems (.sp .shared) k n (base t + p) =
      some ((List.range n).map fun i => sharedBytes (block t) (p+i*k) k) := by
  simp only [Env.elems,h.shared_byte (show p < 231424 by omega) ha hal,Option.isSome_some,
    guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some,sharedBytes]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  rw [List.mem_range] at hi hj
  have up := Nat.mul_le_mul_right k (show i+1 ≤ n from hi)
  rw [Nat.succ_mul,Nat.mul_comm n k] at up
  rw [Nat.add_assoc (base t) p _, Nat.add_assoc (base t)]
  exact h.shared_byte (p := p+i*k+j) (by omega) (Nat.mod_one _) rfl

end Active
end Lachesis.Backward.Main
