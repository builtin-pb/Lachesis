import Kernels.FA4Backward.Main.ComputeValueAcrossEvents

/-! # Exact byte membership on both sides of a dS transfer -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script Exec Issuer
open FA4Causal (sm spot)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {t u : S.Thread} {b : Nat → Nat}
  {i j k q n r c y a : Nat} {w o e f z : H.E} {p : Producer D}

theorem reads_byte (src : Load.DerivativeRead D H pos t i q n j e)
    (row : r/16 = n) (hk : k < 64) (hy : y < 2) :
    H.X.In e (some 1,sm (block t+j) (181248+16384*q+spot r k y)) := by
  obtain ⟨o,op,v,_,_,_,_,ev⟩ := src.read
  rw [In,fp_unit ev]
  refine List.mem_map.mpr ⟨(some 1,sm (block t+j) (181248+16384*q+spot r k y)),?_,
    Launches.byte_own (by simp [FA4Causal.sm_eq])⟩
  refine mem_sharedFp.mpr ⟨k,hk,r%16,by omega,y,hy,?_⟩
  rw [src.who.active.launch,Nat.add_assoc (128*q),show 16*n+r%16 = r by omega,
    spot_group hk hy,← Nat.add_assoc 181248]

theorem spill_byte {z' : Nat} {l : Place} (ev : H.X.ev w = .own u (u,z') 0
      (.acc ⟨sharedBytes (block u) a 4,.write .weak y⟩))
    (hit : l ∈ sharedBytes (block u) a 4) : H.X.In w l := by
  rwa [In,(fp_own ev).trans (Reduction.shared_map S (block u) a 4)]

theorem reads_local (src : Load.DerivativeRead D H pos t i q n q e)
    (pub : Exchange.Put D H pos u i q k w) (cta : block u = block t+q)
    (row : tid u%128/16 = n)
    (hit : H.X.In w (some 1,sm (block u) a)) :
    H.X.In e (some 1,sm (block u) a) := by
  obtain ⟨r,hr,z,hz,eq⟩ := pub.point hit
  have group := group_bound u
  have vec := pub.vec
  have axis := src.half
  have even := src.who.even
  have home : Exchange.origin u q = 181248 + 16384*q := by
    unfold Exchange.origin
    rw [ite_eq_left (by omega)]
  rw [eq,home,cta]
  exact reads_byte src row (by omega) hz

theorem reads_copy {x : H.E} (src : Load.DerivativeRead D H pos t i q n j e)
    (copy : Exchange.Move D H pos u i o f z w)
    (pub : Exchange.Put D H pos p.t i j k x)
    (sender : block u = block t+q) (cta : block p.t = block t+q)
    (remote : j ≠ q) (hit : H.X.In x (some 1,sm (block p.t) a)) :
    H.X.In f (some 1,sm (block p.t) a) := by
  have even := src.who.even
  have axis := src.half
  have home : Exchange.origin p.t j = 132096 := by
    unfold Exchange.origin
    rw [ite_eq_right (by omega)]
  obtain ⟨_,lo,hi⟩ := pub.span hit
  rw [home] at lo hi
  obtain ⟨_,ev⟩ := copy.rd
  rw [In,fp_unit ev,Reduction.shared_map,cta,sender]
  exact mem_sharedBytes.mpr ⟨a-132096,by omega,by rw [Nat.add_sub_of_le lo]⟩

theorem arrives
    (cp : H.X.ev w = .unit o ⟨sharedBytes (block t+j) (181248+16384*q) 16384,.copy f⟩)
    (hr : r < 128) (hk : k < 64) (hy : y < 2) :
    H.X.In w (some 1,sm (block t+j) (181248+16384*q+spot r k y)) := by
  rw [In,fp_unit cp,Reduction.shared_map]
  have bound := spot_row (r:=r) hk hy
  exact mem_sharedBytes.mpr ⟨spot r k y,by omega,rfl⟩

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.reads_local
#print axioms Lachesis.Backward.Main.Compute.Logged.reads_copy
