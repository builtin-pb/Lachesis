import Kernels.FA4Backward.Main.Reduction
import Proofs.Kit.Launches
import Proofs.Exist.Launches

/-! # Reading a four-byte spill inside one large bulk transfer

An object returned from a different part of the transfer could affect
the entire value. Exclude it using the numerical spills of all the
words. Then reconstruct one word using only its own four read-from
edges. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Exec

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {c p k j n val : Nat} {v : Val} {o r w : H.E} {q : S.Thread × Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem shared_map (S : Launches) (c p n : Nat) :
    (sharedBytes c p n).map (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte =
      sharedBytes c p n := by
  simp only [sharedBytes,List.map_map]
  apply List.map_congr_left
  intro i _
  exact Launches.byte_own (fun _ _ => by simp [FA4Causal.sm_eq])

theorem numeric
    (read : H.X.ev r = .unit o ⟨sharedBytes c p (4*k),.read .weak (.feed .src) v⟩)
    (words : ∀ j < k, ∃ w z, H.X.wv w = .num z ∧
      ∀ l ∈ sharedBytes c (p+4*j) 4, H.X.rf w l r) : v.obj = false := by
  have hr : H.X.Reads r := by rw [Exec.Reads,acc?,read]; rfl
  have rv : H.X.rv r = v := by rw [Exec.rv,acc?,read]; rfl
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv] at ret
  rcases ret with ⟨_,s,l,src,eq⟩ | ⟨⟨z,rfl,_⟩,_⟩
  · have hit := (H.ok.wf.rf_wf _ _ _ src).2.2.2
    rw [In,fp_unit read] at hit
    have place : l ∈ sharedBytes c p (4*k) := by rw [← shared_map S]; exact hit
    obtain ⟨i,hi,loc⟩ := mem_sharedBytes.mp place
    obtain ⟨w,z,num,edges⟩ := words (i/4) (by omega)
    have hr' : H.X.rf w l r := by
      apply edges
      refine mem_sharedBytes.mpr ⟨i%4,by omega,?_⟩
      rwa [Nat.add_assoc,show 4*(i/4)+i%4 = i by omega]
    simp only [eq,H.ok.wf.rf_unique _ _ _ _ src hr',num,Val.obj]
  rfl

theorem source (D : Setup S)
    (read : H.X.ev r = .unit o ⟨sharedBytes c p (4*k),.read .weak (.feed .src) v⟩)
    (ordinary : v.obj = false) (hj : j < k)
    (spill : H.X.ev w = .own t q n (.acc
      ⟨sharedBytes c (p+4*j) 4,.write .weak val⟩))
    (fit : val < 2^32)
    (feed : ∀ l ∈ sharedBytes c (p+4*j) 4, H.X.rf w l r) :
    v.part 32 j = some val := by
  have fw : H.X.fp w = sharedBytes c (p+4*j) 4 := by
    rw [fp_own spill]; exact shared_map S _ _ _
  have fr : H.X.fp r = sharedBytes c p (4*k) := by
    rw [fp_unit read]; exact shared_map S _ _ _
  have num : H.X.wv w = .num val := by rw [Exec.wv,acc?,spill]; rfl
  apply Bulk.source H.ok read ordinary num fit
  intro b hb
  refine ⟨(some 1,FA4Causal.sm c (p+4*j+b)),feed _ (mem_sharedBytes.mpr ⟨b,hb,rfl⟩),
    ?_,?_,?_⟩
  · rw [fr,Nat.add_assoc]
    exact sharedBytes_get (by omega)
  · rw [fw]
    exact sharedBytes_get hb
  rw [H.graph.space]
  simp [Launches.prog,D.ls,FA4Causal.sm_eq,Vars.spaceOf,Space.bits]

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.numeric
#print axioms Lachesis.Backward.Main.Reduction.source
