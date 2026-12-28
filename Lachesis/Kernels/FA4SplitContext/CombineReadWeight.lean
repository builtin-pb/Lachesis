import Kernels.FA4SplitContext.CombineReplace

/-! # Each visit sees the normalized weight of its split -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k b : Nat} {z : State}
  {P : Lane H t b z} {e : H.E} {v : Val}

set_option maxHeartbeats 1200000 in
theorem read_weight (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pt : Point P i j) (gt : secondBar t c p a b < j) (hk : k < 32)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc
      ⟨localBytes t (4*slot (8*k+t.2.2.val/32)) 4,.read .weak .ret v⟩)) :
    v = .num ((expected H t b).weight k % 2^32) ∧ Shared.SafeRead H e := by
  have lane_lt := (H.combine_thread A.third).1
  obtain ⟨u,same,ux,uid⟩ := exists_tid H A.third (show 32*(t.2.2.val/32)+k < 256 by omega)
  have B := A.peer (u:=u) (congrArg Fin.val same) ux
  have low : u.2.2.val%32 = k := by omega
  have warp : u.2.2.val/32 = t.2.2.val/32 := by omega
  obtain ⟨z',⟨Q⟩⟩ := lane H B
  have stage := visible_epoch A.third pt gt
  obtain ⟨enough,r,hr,shape,vis,path⟩ := receive A.third same ux ev stage
    (second_seat F G U B Q).ready (second_gt ..) weight_entry
  obtain ⟨m,_,rfl⟩ := shape
  obtain ⟨d,event⟩ := vis (k:=0) (j:=0) rfl
  have cause := H.ok.base_cause (path event) (proxy_own event) (proxy_own ev)
    (by rw [Exec.address,event,Exec.address,ev]; rfl)
  have bytes : logBytes u = localBytes t (4*slot (8*k+t.2.2.val/32)) 4 :=
    Shared.same_bytes (congrArg Fin.val same) ux (by rw [producer,warp,low])
  have wrD : H.X.Writes d := by rw [Writes,acc?,event]; rfl
  refine Shared.resolve A.third ev (Nat.mod_lt _ (by decide)) wrD (not_init_own event)
    ((Shared.fp event).trans bytes) ?_ cause ?_
  · have value := weight_word F G U B Q enough event
    rw [ux,warp,low] at value
    rw [wv,acc?,event]
    change Val.num (m%2^32) = .num (stored H t.2.1.val (t.2.2.val/32) k % 2^32)
    rw [value,Nat.mod_mod]
  intro w n hit wr ni ww _
  rw [← bytes,← ux] at hit
  have atW : H.X.In w (Shared.addr u.2.1.val n) := by rw [ux]; exact ww
  rcases replacement F G U B Q enough event hit wr ni atW with eq|⟨prior,further⟩
  · exact .inl eq
  exact .inr ⟨prior,further same.symm ux.symm ev (Nat.zero_lt_one.trans stage)⟩

end Lachesis.FA4SplitContext.Combine
