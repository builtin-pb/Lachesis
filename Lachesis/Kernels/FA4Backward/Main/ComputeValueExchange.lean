import Kernels.FA4Backward.Main.ComputeValueSpill

/-! # The peer exchange preserves dS

The sender's source and receiver's destination are both contiguous,
with the same internal swizzle. Cover the entire 16 KiB source via
the inverse swizzle to exclude an object response from any part of
the copy. The consumer needs only sixteen of its rows at a time. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Exec
open FA4Causal (spot sm spot_lt spot_onto mem_idx)
open Lachesis.Backward.Main.Reduction (shared_map)

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {o e r w : H.E} {v : Val}
  {c d base i : Nat} {f : Nat → Nat → Nat}

private theorem fp_sharedUnit {x : Op H.E .unit} {p n : Nat}
    (h : H.X.ev r = .unit o ⟨sharedBytes c p n,x⟩) :
    H.X.fp r = sharedBytes c p n := by
  rw [fp_unit h]; exact shared_map S c p n

private theorem from_spills (D : Setup S)
    (read : H.X.ev r = .unit o ⟨sharedBytes c 132096 16384,.read .weak (.feed .src) v⟩)
    (src : Spilled H r c 132096 (fun _ => True) f) :
    ∀ n < 128, ∀ j < 64, ∀ b < 2,
      v.part 8 (spot n j b) = some ((f n j).field b 1) := by
  have hr : H.X.Reads r := by rw [Reads,acc?,read]; rfl
  have rv : H.X.rv r = v := by rw [Exec.rv,acc?,read]; rfl
  have fr := fp_sharedUnit read
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv,fr] at ret
  rcases ret with ⟨obj,s,l,rf,eq⟩ | ⟨_,parts⟩
  · have hit := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [In,fr] at hit
    obtain ⟨k,hk,rfl⟩ := mem_sharedBytes.mp hit
    obtain ⟨x,inBox,place⟩ := spot_onto hk
    obtain ⟨n,j,b⟩ := mem_idx.mp inBox
    obtain ⟨a,_,edge,_,val⟩ := (src _ n trivial _ j).2 _ b
    rw [place] at edge
    rw [eq,H.ok.wf.rf_unique _ _ _ _ rf edge] at obj
    cases hw : H.X.wv a <;> simp [hw,Val.obj,Val.part] at obj val
  intro n hn j hj b hb
  let l : Place := (some 1,sm c (132096+spot n j b))
  have atR : (sharedBytes c 132096 16384)[spot n j b]? = some l :=
    sharedBytes_get (spot_lt hn hj hb)
  have width : (H.X.space l).bits = 8 := by
    rw [H.graph.space]
    simp [l,Launches.prog,D.ls,FA4Causal.sm_eq,Vars.spaceOf,Space.bits]
  obtain ⟨a,k,edge,atW,val⟩ := (src n hn trivial j hj).2 b hb
  have got := (parts a l edge).2 _ _ ((f n j).field b 1) atR atW (by rw [width]; exact val)
  rw [width] at got
  exact got

theorem Spilled.exchange (src : Spilled H r c 132096 (fun _ => True) f) (D : Setup S)
    (read : H.X.ev r = .unit o ⟨sharedBytes c 132096 16384,.read .weak (.feed .src) v⟩)
    (copy : H.X.ev w = .unit o ⟨sharedBytes d base 16384,.copy r⟩)
    (feed : ∀ n < 128, n/16 = i → ∀ j < 64, ∀ b < 2,
      H.X.rf w (some 1,sm d (base+spot n j b)) e) :
    Spilled H e d base (fun n => n/16 = i) f := by
  have fw := fp_sharedUnit copy
  have wv : H.X.wv w = v := by
    have eq : H.X.wv w = H.X.rv r := by simp [Exec.wv,acc?,copy]
    rw [eq,Exec.rv,acc?,read]; rfl
  intro n hn here j hj
  refine ⟨(src n hn trivial j hj).1,?_⟩
  intro b hb l
  refine ⟨w,spot n j b,feed n hn here j hj b hb,?_,?_⟩
  · rw [fw]
    exact sharedBytes_get (spot_lt hn hj hb)
  rw [wv]
  exact from_spills D read src n hn j hj b hb

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Spilled.exchange
