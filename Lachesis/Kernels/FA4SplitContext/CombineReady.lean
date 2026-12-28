import Kernels.FA4SplitContext.CombineCertificate
import Kernels.FA4SplitContext.CombineWitness

/-! # All participants in a completed warp -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i b h j : Nat}

theorem at_row (H : History c S p f a) (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16)
    (hj : j < 32) :
    ∃ t : S.Thread, Active c t b ∧
      t.2.1.val = 2*c.q b + (h*c.nq b+i)/8 ∧
      t.2.2.val/32 = (h*c.nq b+i)%8 ∧ t.2.2.val%32 = j ∧
      token c t b = c.q b+i ∧ head c t b = h := by
  let x := 2*c.q b + (h*c.nq b+i)/8
  let y := (h*c.nq b+i)%8
  obtain ⟨hx,lo,high,hw,hd,q⟩ := encode H.contract hb hi hh
  let κ := thirdIndex H
  have launch : S.launches[κ] = a := Option.some.inj (calc
    some S.launches[κ] = S.launches[κ.val]? := (List.getElem?_eq_getElem κ.isLt).symm
    _ = some a := by change S.launches[2]? = _; rw [H.launches]; rfl)
  have ca : x < S.launches[κ].ℓ.nctas := by
    rw [launch,KLaunch.nctas,H.contract.combine.1]
    rw [H.contract.combine.1] at hx
    simpa only [PTX.vol,Nat.mul_one,x] using hx
  have tb : 32*y+j < S.launches[κ].ℓ.nthreads := by
    rw [launch,KLaunch.nthreads,H.contract.combine.2.1]
    change 32*y+j < 256
    omega
  let t : S.Thread := ⟨κ,⟨x,ca⟩,⟨32*y+j,tb⟩⟩
  have warp : t.2.2.val/32 = (h*c.nq b+i)%8 := by change (32*y+j)/32 = y; omega
  refine ⟨t,⟨rfl,hb,lo,high⟩,rfl,warp,?_,?_,?_⟩
  · change (32*y+j)%32 = j; omega
  · rw [token,flat,warp]; exact congrArg (c.q b+·) q
  rw [head,flat,warp]; exact hd

theorem finished (F : Frame H) (G : Supply H) (U : H.Units)
    (all : ∀ t, H.Present t) (done : S.prog.Complete H.runs) (A : Active c t b) :
    ∃ z : State, ∃ P : Lane H t b z, P.done = trace t c p a b (expected H t b) := by
  obtain ⟨z,run,ex⟩ := done.run (done.not_cancels H.no_cancel) t
  have R : Route H t 790 (trace t c p a b (expected H t b)) := .active A
  obtain ⟨P⟩ := segment R.sim run.issues
  rcases ((R.certify F G U P).issued (all t)).2.2 with ⟨r,y,v⟩|⟨yes,_⟩
  · exact (Exited.stuck ex r y v).elim
  exact ⟨z,P,by simpa only [yes,List.append_nil] using P.script_eq.symm⟩

theorem contributions (F : Frame H) (G : Supply H) (U : H.Units)
    (all : ∀ t, H.Present t) (done : S.prog.Complete H.runs) (A : Active c t b) (hj : j < 32) :
    Contributions (expected H t b) (c.count b) j := by
  have lt := (H.combine_thread A.third).1
  obtain ⟨u,same,ux,uid⟩ := exists_tid H A.third (show 32*(t.2.2.val/32)+j < 256 by omega)
  have B := A.peer (u:=u) (congrArg Fin.val same) ux
  have warp : u.2.2.val/32 = t.2.2.val/32 := by omega
  have lane : (S.prog.env u).lane.val = j := by rw [History.combine_lane]; omega
  obtain ⟨z,P,full⟩ := finished F G U all done B
  have enough : firstBar u c p a b + 17 < P.done.length := by
    rw [full]
    exact (List.getElem?_eq_some_iff.mp weight_entry).1
  have actual := contributed F G U B (all u) enough
  rw [lane] at actual
  obtain ⟨_,peakEq,sumEq,we⟩ := expected_same H b ux warp
  obtain ⟨a,b',c',d,e,f',g,h,i,last⟩ := actual
  rw [padded_same H b ux warp,peakEq] at a b' c' d e f' g h i last
  rw [sumEq] at e f' g h i last
  rw [we] at last
  exact ⟨a,b',c',d,e,f',g,h,i,last⟩

end Lachesis.FA4SplitContext.Combine
