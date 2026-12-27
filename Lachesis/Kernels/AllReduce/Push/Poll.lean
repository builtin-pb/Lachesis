import Kernels.AllReduce.Push.PollGate
import Kernels.AllReduce.Push.Math

/-! # One summing thread, from the ownership test to the beginning of publication -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t}
  {r n x y u i : Nat} {w : Turn}

theorem poll (hp : t.1.val % 16 < 8) (hr : r < 8) (hx : x < 2048) (hy : y < 7) (hu : u < 128)
    (owner : x%8 = r) (p : P.toTrack.Walk i i 132 0 (fields C r n x y u w) []) :
    ∃ k rs V R, P.toTrack.Walk i k 606 0 (narrowed R (fields C r n x y u w)) rs ∧
      Poll.Result (S.prog.env t) 8 (w.ptr C r x (128*y+u)) rs V 8 32 ∧
      PushData R ∧ PushNarrow R ∧ PushPack R ∧
      (∀ q < 8, ∀ d < 4, R (136+4*q+d) = V q d) ∧ k ≤ i+474 := by
  obtain ⟨j,rs,V,walk,res,le⟩ := vectors hp hr hx hy hu owner p
  obtain ⟨k,R,took,add,narrow,pack,link,bound⟩ := math (H.push_text t hp) walk
    (V:=V) (fun _ hq _ hd => Poll.push_lookup hq hd) (b':=fields C r n x y u w) (by
      intro a v ha
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp ha
      have mem : (a,v) ∈ fields C r n x y u w := by rw [eq]; simp
      have small : a < 136 := below _ _ _ _ _ _ _ _ mem
      exact ⟨by omega,Poll.push_kept small ha⟩)
  exact ⟨k,rs,V,R,took,res,add,narrow,pack,link,by omega⟩

end Lachesis.AllReduce.Push
#print axioms Lachesis.AllReduce.Push.poll
