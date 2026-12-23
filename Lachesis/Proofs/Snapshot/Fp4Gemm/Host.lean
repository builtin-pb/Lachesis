import Proofs.Snapshot.Fp4Gemm.Track
import Proofs.Kit.Launch
import Proofs.Kit.Admits

/-! # A launch of the host

What the contract gives, clause by clause, and with it every thread's role, numbers and first state. -/
namespace Lachesis.Fp4
open Front Static Project
open Flow (Term Valuation State)

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

/-- The contract's clauses that the proof uses by name. -/
structure Host (ℓ : KLaunch) : Prop where
  admits : ℓ.Admits program
  arch : ℓ.arch = Env.b300
  block : ℓ.block = (192, 1, 1)
  cluster : ℓ.cluster = (2, 1, 1)
  dyn : ℓ.dyn = 228352
  sizes : 512 < M ℓ ∧ M ℓ < 2 ^ 31 ∧ 0 < N ℓ ∧ N ℓ % 8 = 0 ∧ 0 < K ℓ ∧ K ℓ % 32 = 0
  fits : M ℓ * (K ℓ / 2) ≤ memory ∧ N ℓ * (K ℓ / 2) ≤ memory ∧ 2 * M ℓ * N ℓ ≤ memory
  grid : ∃ most, 0 < most ∧ ℓ.grid = (2, 1, min (tiles (M ℓ) 256 * tiles (N ℓ) 256) most)
  words : word ℓ 0 0 12 = 0 ∧ word ℓ 12 0 4 = tiles (M ℓ) 128 ∧ word ℓ 13 0 4 = tiles (N ℓ) 256 ∧
    ∀ p ∈ [(14, tiles (M ℓ) 256), (15, tiles (N ℓ) 256)], word ℓ p.1 0 4 = p.2 ∧ word ℓ p.1 4 4 = (divider p.2).1 ∧
      word ℓ p.1 8 1 = (divider p.2).2.1 ∧ word ℓ p.1 9 1 = (divider p.2).2.2
  maps : (ℓ.maps.map (·.1)).Perm ([2, 4, 6, 8, 10].map (param program)) ∧
    ℓ.maps.lookup (param program 2) = some (numbers (tensor ℓ program 2) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param program 4) = some (numbers (tensor ℓ program 4) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param program 6) = some (factors (tensor ℓ program 6) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param program 8) = some (factors (tensor ℓ program 8) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param program 10) = some (output (tensor ℓ program 10) (M ℓ) (N ℓ))
  aligned : tensor ℓ program 2 % 32 = 0 ∧ tensor ℓ program 4 % 32 = 0 ∧ alpha ℓ % 4 = 0
  held : ∀ x ∈ loaded ℓ program, Held ℓ program x
  room : ∀ j < (written ℓ program).2, (ℓ.allocLoc 1 ((written ℓ program).1 + j)).isSome
  apart : ∀ x ∈ loaded ℓ program, Apart (written ℓ program) x

theorem Host.of {ℓ : KLaunch} (h : Contract ℓ program) : Host ℓ := by
  obtain ⟨most,a,b,c,d,e,f,g,⟨p,i⟩,j,k,⟨l,m,n,o⟩,q,r⟩ := h
  exact ⟨a,b,c,d,e,f,g,⟨most,p,i⟩,j,k,⟨l,m,n⟩,o,q,r⟩

variable {ℓ : KLaunch}

/-- A thread's CTA in its pair, its cluster and its role; `win`: its lane is the one its warp's elections pick. -/
def rank (t : Thread ℓ) : Nat := t.1.val % 2
def pair (t : Thread ℓ) : Nat := t.1.val / 2
def kind (t : Thread ℓ) : Nat := if t.2.val / 32 = 4 ∨ t.2.val / 32 = 5 then t.2.val / 32 else if t.2.val / 32 = 0 then 0 else 1
def role (t : Thread ℓ) (win : Bool) : Role := ⟨rank t,kind t,win⟩

namespace Host
variable (h : Host ℓ)
include h

theorem threads : ℓ.nthreads = 192 := by rw [KLaunch.nthreads,h.block]; rfl

theorem grid_eq : ℓ.grid = (2,1,crowd ℓ) := by obtain ⟨m,_,g⟩ := h.grid; rw [crowd,g]

theorem ctas : ℓ.nctas = 2 * crowd ℓ := by rw [KLaunch.nctas,h.grid_eq]; simp [PTX.vol]

theorem crowd_le : crowd ℓ ≤ count ℓ := by
  obtain ⟨m,_,g⟩ := h.grid; rw [crowd,g]; exact min_le_left _ _

theorem crowd_small : crowd ℓ < 2^17 := by have := h.admits.1.2.2; unfold crowd; omega

set_option maxRecDepth 8000 in
theorem small : K ℓ < 2^31 ∧ N ℓ < 2^31 ∧ count ℓ < 2^24 := by
  obtain ⟨m0,m1,n0,n8,k0,_⟩ := h.sizes
  obtain ⟨a,_,c⟩ := h.fits
  unfold memory at a c
  have k : 513 * (K ℓ / 2) ≤ 275040 * 2^20 := (Nat.mul_le_mul_right _ m0).trans a
  have n : 513 * N ℓ ≤ M ℓ * N ℓ := Nat.mul_le_mul_right _ m0
  have mn : M ℓ * N ℓ ≤ 137520 * 2^20 := by rw [Nat.mul_assoc] at c; omega
  refine ⟨by omega,by omega,?_⟩
  unfold count high wide tiles
  by_cases one : N ℓ ≤ 256
  · simp only [show (N ℓ + 256 - 1) / 256 = 1 by omega,Nat.mul_one]; omega
  have a' : (M ℓ + 256 - 1) / 256 * 256 ≤ 2 * M ℓ := by omega
  have b' : (N ℓ + 256 - 1) / 256 * 256 ≤ 2 * N ℓ := by omega
  have := Nat.mul_le_mul a' b'
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 2] at this
  omega

theorem pair_lt (t : Thread ℓ) : pair t < crowd ℓ := by
  have := t.1.isLt; have := h.ctas; unfold pair; omega

omit h in
theorem kind_role (t : Thread ℓ) (win : Bool) : (role t win).Ok := by
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  simp only [role,kind,List.mem_cons,List.not_mem_nil,or_false]
  split_ifs <;> omega

theorem ranges (t : Thread ℓ) (win : Bool) : Ranges ℓ (role t win) t.2.val (pair t) where
  hK := ⟨h.sizes.2.2.2.2.1,h.small.1⟩
  hM := ⟨h.sizes.1,h.sizes.2.1⟩
  hN := ⟨h.sizes.2.2.1,h.small.2.1⟩
  few := h.small.2.2
  crowds := h.crowd_small
  place := ⟨h.pair_lt t,(h.pair_lt t).trans_le h.crowd_le⟩
  thread := by have := t.2.isLt; have := h.threads; omega
  role := kind_role t win
  own := by
    have := t.2.isLt; have := h.threads
    simp only [role,kind]
    split_ifs <;> first | omega | (simp_all; done)

theorem rank_eq (t : Thread ℓ) : ℓ.clusters.rank t.1 = rank t := by
  simp [Clusters.rank,Clusters.place,h.grid_eq,h.cluster,rank,pos,linearIndex]
  omega

theorem window (t : Thread ℓ) : ((ℓ.prog program).env t).window = rank t * PTX.ctaSharedWindow :=
  congrArg (· * PTX.ctaSharedWindow) (h.rank_eq t)

omit h in
set_option maxRecDepth 100000 in
theorem sregs : program.sregs = [.tid .x,.ctaid .x,.clusterCtarank,.ctaid .z,.clusterNctarank,.nctaid .y,.nctaid .x,.nctaid .z] := by
  by_reduction

/-- A thread starts with the numbers of its role. -/
theorem start (t : Thread ℓ) (win : Bool) :
    Cut.On ⟨0,(role t win).start⟩ (rho ℓ (role t win).rank (role t win).w t.2.val (pair t) 0 0) ((ℓ.prog program).env t).start := by
  refine ⟨rfl,rfl,FitsFields.holds ?_⟩
  have reg (d : Nat) : ((ℓ.prog program).env t).start.regs d = (program.sregs[d]?).map
      (sregOf ℓ.clusters ℓ.block ℓ.gridid t.1 ((ℓ.prog program).env t)) := rfl
  have tid : t.2.val < 192 := by have := t.2.isLt; have := h.threads; omega
  intro d v m
  simp only [Role.start,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  rw [reg,sregs]
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    refine ⟨_,rfl,Flow.fits_term.mpr ?_⟩
  · change _ = (pos ℓ.block t.2.val).1
    simp [h.block,pos,Term.eval,rho,Nat.mod_eq_of_lt tid]
  · change _ = (pos ℓ.grid t.1.val).1
    simp [h.grid_eq,pos,Term.eval,role,rank]
  · exact (h.rank_eq t).symm
  · change _ = (pos ℓ.grid t.1.val).2.2
    simp [h.grid_eq,pos,Term.eval,rho,pair]
  · change _ = PTX.vol ℓ.cluster
    rw [h.cluster]; rfl
  · change _ = ℓ.grid.2.1
    rw [h.grid_eq]; rfl
  · change _ = ℓ.grid.1
    rw [h.grid_eq]; rfl
  · rfl

end Host
end Lachesis.Fp4
