import Kernels.FA4SplitContext.MapProtectGlobal
import Kernels.FA4SplitContext.CombineGlobal
import Kernels.FA4SplitContext.PrepareArea

/-! # Allocation isolation for the scheduler running inside forward
This uses only the corridor of permitted addresses in either later
launch, before requiring any particular ticket or partial value. -/
namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {x : Buffer} {b i j : Nat} {w : H.E} {l : Loc}

theorem belongs (H : History c S p f a)
    (bound : i+j ≤ c.bytes x) (mem : l ∈ arrayBytes c p.ℓ x i j) :
    ∃ n < c.bytes x, AtByte f.ℓ (c.base x+n) (none,l) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hk
  refine ⟨i+k,by omega,_,?_,rfl⟩
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x (i+k) (by omega)

variable (F : Frame H) (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
include F R

theorem laterWrite
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (none,l))
    (hi : i < c.bytes x) (at_ : AtByte f.ℓ (c.base x+i) (none,l))
    (late : (H.X.ctaOf w).1 ≠ 0) :
    (x = .counter ∧ ∃ t : S.Thread, ∃ i v, t.1.val = 1 ∧ t.2.2.val = 480 ∧
      H.X.ev w = .own t (t,i) 0 (update c p v)) ∨
    x ∈ [Buffer.maps,.part,.logs,.out,.lse] := by
  obtain ⟨t,who,cta⟩ := H.by_thread ni
  have launch : t.1.val = 1 ∨ t.1.val = 2 := by
    have bound := t.1.isLt
    have len : S.launches.length = 3 := by rw [H.launches]; rfl
    omega
  rcases launch with ht|ht
  · rcases Tile.forwardWrite F (R t ht) ht who wr hit with ⟨lane,j,v,ev⟩|⟨⟨j,hj,atM⟩,_⟩|⟨y,hy,j,hj,atY⟩
    · left
      refine ⟨?_,t,j,v,ht,lane,ev⟩
      have fp : H.X.fp w = (arrayBytes c p.ℓ .counter 0 4).map (none,·) := by
        rw [fp_own ev]
        exact H.heap_names (i:=1) (by simp [H.launches])
          (fun _ => bytesAt.heap (H.bytes .counter (off:=0) (n:=4) (le_refl 4)))
      rw [In,fp] at hit
      obtain ⟨n,hn,atN⟩ := belongs H (x:=.counter) (i:=0) (j:=4) (le_refl 4) (by simpa using hit)
      exact (at_.same H.contract hi hn atN).1
    · right
      rw [(at_.same H.contract hi hj atM).1]
      simp
    right
    rw [(at_.same H.contract hi hj atY).1]
    simp at hy ⊢
    tauto
  obtain ⟨_,_,y,hy,j,hj,atY⟩ := H.combine_confined ht who wr hit (by rw [H.graph.space]; rfl)
  right
  rw [(at_.same H.contract hi hj atY).1]
  simp at hy ⊢
  tauto

theorem private_word (input : x ∈ [Buffer.cuQ,.cuK,.blocks,.counts])
    (bound : 4*b + 4 ≤ c.bytes x) : Prepare.Private H x b := by
  intro w l wr ni hit mem
  by_contra late
  obtain ⟨_,hn,at_⟩ := belongs H bound mem
  have h := laterWrite F R wr ni hit hn at_ late
  simp only [List.mem_cons,List.not_mem_nil,or_false] at input
  rcases input with rfl|rfl|rfl|rfl <;> simp at h

theorem domains (M : MailOnly H) : Domains H := by
  refine ⟨fun j hj => private_word F R (by simp) ?_,
    fun j hj => private_word F R (by simp) ?_,?_,M⟩
  · change 4*j+4 ≤ 4*(c.batch+1)
    omega
  · change 4*j+4 ≤ 4*c.batch
    omega
  intro w l wr ni hit mem late
  obtain ⟨_,hn,at_⟩ := belongs H (x:=.counter) (i:=0) (j:=4) (le_refl 4) mem
  exact ((laterWrite F R wr ni hit hn at_ late).resolve_right (by simp)).2

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.domains
