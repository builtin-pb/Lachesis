import Kernels.SpeculativeTree.FinalShared

/-! # Addressing the seven shared objects, including vector accesses -/

namespace Lachesis.SpeculativeTree.FinalShared
open Front AllReduce
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : SpeculativeTree.History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)

set_option maxRecDepth 8192

private theorem layout : (finalText.program.vars 2080).vars.filter (·.space == .shared) =
    [⟨scalarName 0,.shared,1024,4,4,[]⟩,⟨scalarName 1,.shared,1028,4,4,[]⟩,
     ⟨scalarName 2,.shared,1032,4,4,[]⟩,⟨planeName 0,.shared,1036,2048,4,[]⟩,
     ⟨planeName 1,.shared,3084,2048,4,[]⟩,⟨planeName 2,.shared,5132,2048,4,[]⟩,
     ⟨dynName,.shared,7184,2080,16,[]⟩] := by decide +kernel

include H ht

private theorem shared_at {k p : Nat} (hp : p < PTX.ctaSharedWindow) :
    (S.prog.env t).locate (.sp .shared) k p =
      ((finalText.program.vars 2080).locate t.2.1 t.2.2 .shared k p).map
        (fun l => (some t.1.val,l)) := by
  have rank : S.launches[t.1].ℓ.clusters.rank t.2.1 = 0 := by
    change Clusters.rank ⟨_, S.launches[t.1.val].ℓ.cluster⟩ t.2.1.val = 0
    rw [(H.stream.at_index t.1.isLt).2.2.2.2.1]
    exact Clusters.rank_one _ _
  simp only [SpeculativeTree.History.locate, H.final_program ht, (H.final_shape ht).2.2.1,
    KLaunch.locate, Vars.locateIn, rank, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, ↓reduceIte]

private theorem static_byte {k o s : Nat} (hs : s < 3) (he : o < 2048)
    (hal : o % k = 0) (hk : 4 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1036+2048*s+o) =
      some (some t.1.val, .byte (planeName s) (some (t.2.1.val, none)) o) := by
  rw [shared_at H ht (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout]
  interval_cases s <;>
    simp [hk,hal,show ¬1036+o < 1028 by omega, show ¬1036+o < 1032 by omega,
      show ¬1036+o < 1036 by omega, show 1036+o < 3084 by omega,
      show ¬3084+o < 1028 by omega, show ¬3084+o < 1032 by omega, show ¬3084+o < 1036 by omega,
      show ¬3084+o < 3084 by omega, show 3084+o < 5132 by omega,
      show ¬5132+o < 1028 by omega, show ¬5132+o < 1032 by omega,
      show ¬5132+o < 1036 by omega, show ¬5132+o < 3084 by omega,
      show ¬5132+o < 5132 by omega, show 5132+o < 7180 by omega]

theorem plane {s c : Nat} (hs : s < 3) (hc : c < 512) :
    (S.prog.env t).elems (.sp .shared) 4 1 (1036+2048*s+4*c) =
      some [bytes t (planeName s) (4*c)] := by
  rw [Env.elems_one,Option.map_eq_some_iff]
  refine ⟨bytes t (planeName s) (4*c),?_,rfl⟩
  simp only [Env.bytes, static_byte H ht hs (by omega : 4*c < 2048) (by omega : 4*c%4=0) rfl,
    Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  unfold bytes sharedBytes
  refine mapM_some fun i hi => ?_
  rw [Nat.add_assoc]
  exact static_byte H ht hs (by have := List.mem_range.mp hi; omega) (Nat.mod_one _) rfl

theorem scalar {s : Nat} (hs : s < 3) :
    (S.prog.env t).elems (.sp .shared) 4 1 (1024+4*s) =
      some [bytes t (scalarName s) 0] := by
  have at' {k o : Nat} (hk : 4%k = 0) (hal : o%k = 0) (ho : o < 4) :
      (S.prog.env t).locate (.sp .shared) k (1024+4*s+o) =
        some (some t.1.val, .byte (scalarName s) (some (t.2.1.val, none)) o) := by
    rw [shared_at H ht (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout]
    interval_cases s <;> interval_cases o <;> simp [hk,hal]
  have h0 := at' (k:=4) (o:=0) rfl rfl (by decide)
  rw [Nat.add_zero] at h0
  rw [Env.elems_one,Option.map_eq_some_iff]
  refine ⟨bytes t (scalarName s) 0,?_,rfl⟩
  simp only [Env.bytes,h0,Option.isSome_some,
    guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  unfold bytes sharedBytes
  refine mapM_some fun i hi => ?_
  simpa using at' (o:=i) (k:=1) rfl (Nat.mod_one _) (List.mem_range.mp hi)

private theorem dyn_byte {k o : Nat} (he : o < 2080) (hal : o % k = 0) (hk : 16 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (7184+o) =
      some (some t.1.val, .byte dynName (some (t.2.1.val, none)) o) := by
  rw [shared_at H ht (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout]
  simp [hk,hal,show ¬7184+o < 1028 by omega, show ¬7184+o < 1032 by omega,
    show ¬7184+o < 1036 by omega, show ¬7184+o < 3084 by omega,
    show ¬7184+o < 5132 by omega, show ¬7184+o < 7180 by omega,show 7184+o < 9264 by omega]

theorem dynamic {k u o : Nat} (hp : 0 < k*u) (he : o+k*u ≤ 2080)
    (hal : o % (k*u) = 0) (hk : 16 % (k*u) = 0) :
    (S.prog.env t).elems (.sp .shared) k u (7184+o) =
      some (sharedVec t.1.val t.2.1.val dynName o k u) := by
  simp only [Env.elems, dyn_byte H ht (by omega : o < 2080) hal hk, Option.isSome_some,
    guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have h := Nat.mul_le_mul_right k (List.mem_range.mp hi)
  rw [Nat.succ_mul, Nat.mul_comm u] at h
  have := List.mem_range.mp hj
  rw [Nat.add_assoc 7184, Nat.add_assoc 7184]
  exact dyn_byte H ht (by omega) (Nat.mod_one _) rfl

theorem dyn_bytes {k o : Nat} (hp : 0 < k) (he : o+k ≤ 2080)
    (hal : o % k = 0) (hk : 16 % k = 0) :
    (S.prog.env t).bytes (.sp .shared) k k (7184+o) =
      some (sharedBytes t.1.val t.2.1.val dynName o k) := by
  simp only [Env.bytes, dyn_byte H ht (by omega : o < 2080) hal hk, Option.isSome_some,
    guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => ?_
  rw [Nat.add_assoc]
  exact dyn_byte H ht (by have := List.mem_range.mp hi; omega) (Nat.mod_one _) rfl

end Lachesis.SpeculativeTree.FinalShared
