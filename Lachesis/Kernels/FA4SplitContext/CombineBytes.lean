import Kernels.FA4SplitContext.CombineLocal
import Kernels.FA4SplitContext.CombineWait

/-! # CTA boundaries and swizzle inversion -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Exec
open Dispatch (Location Record)

variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {x n m i j k off : Nat} {l : Location}

theorem member (ht : t.1.val = 2) :
    l ∈ localBytes t off n ↔ ∃ j < n, l = addr t.2.1.val (off+j) := by
  simp only [localBytes,List.mem_map,List.mem_range,ht,addr,eq_comm]

theorem at_addr (hit : addr x i ∈ localBytes t off n) :
    t.2.1.val = x ∧ off ≤ i ∧ i < off+n := by
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
  simp only [addr,Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at eq
  have := List.mem_range.mp hj
  exact ⟨by grind,by omega,by omega⟩

theorem same_bytes (same : u.1.val = t.1.val) (sameX : u.2.1.val = t.2.1.val) {off'}
    (eq : off' = off) : localBytes u off' n = localBytes t off n := by
  simp only [localBytes,same,sameX,eq]

theorem byte_eq (left : addr x i ∈ localBytes t (4*slot n) 4)
    (right : addr x i ∈ localBytes u (4*slot m) 4)
    (hn : n < 256) (hm : m < 256) : n = m := by
  have a := at_addr left
  have b := at_addr right
  exact slot_inj hn hm (by omega)

theorem ring_above (hit : addr x i ∈ stage t k) : 1152 ≤ i := by
  have h := (at_addr hit).2.1
  unfold ring at h
  omega

theorem index_above (hit : addr x i ∈ indexBytes t) : 1024 ≤ i := by
  have h := (at_addr hit).2.1
  omega

theorem below (hit : addr x i ∈ localBytes t (4*slot n) 4) (hn : n < 256) :
    i < 1024 := by
  have h := (at_addr hit).2.2
  have := slot_lt hn
  omega

theorem bits8 (H : History c S p f a) (ht : t.1.val = 2) (hl : l ∈ localBytes t off n) :
    (H.X.space l).bits = 8 := by
  obtain ⟨j,_,rfl⟩ := (member ht).mp hl
  simp only [addr,H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem fp {q e op}
    (ev : H.X.ev e = .own t q k (.acc ⟨localBytes t off n,op⟩)) :
    H.X.fp e = localBytes t off n := by
  rw [fp_own ev]
  simp only [Ev.fp,localBytes,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem local_addr {e y q op z} {m n} {d : Access Location Empty .thread}
    (ev : H.X.ev e = .own t q k (.acc ⟨localBytes t off (m+1),op⟩))
    (ev' : H.X.ev y = .own u z i (.acc d))
    (hf : d.fp = localBytes u j (n+1)) : H.X.address e = H.X.address y := by
  rw [Exec.address,ev,Exec.address,ev']
  simp only [Ev.fp,hf,localBytes,List.range_succ_eq_map,List.map_cons]
  rfl

end Lachesis.FA4SplitContext.Combine.Shared
