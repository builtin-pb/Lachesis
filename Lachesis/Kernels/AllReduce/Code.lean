import Kernels.AllReduce.Host
import Proofs.Kit.Flow.Rules

/-! # The two entries and the two grids

The extra start wait and jump are outside the original body. Each launch indexes the rows by x. A column of eight elements in a row belongs to one of the seven blocks in y in the push and to one thread of the single block in the norm. -/

namespace Lachesis.AllReduce
open Front Flow

namespace Site
abbrev pushEnd : Nat := 665
abbrev normEnd : Nat := 423
abbrev pushGrid : Nat := 11
abbrev publish : Nat := 15
abbrev trigger : Nat := 92
abbrev notify : Nat := 16
abbrev countSync : Nat := 48
abbrev countArrive : Nat := 54
abbrev residual : Nat := 97
abbrev weight : Nat := 156
abbrev warpSums : Nat := 287
abbrev normGrid : Nat := 372
abbrev countWait : Nat := 401
abbrev acquire : Nat := 406
end Site

theorem push_length : text.program.body.length = Site.pushEnd := by
  rw [text.body, List.length_map, List.length_range]

theorem norm_length : normText.program.body.length = Site.normEnd := by
  rw [normText.body, List.length_map, List.length_range]

namespace History
variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread)

theorem env_tid : (S.prog.env t).tid = t.2.2.val := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem meet (m n : Nat) : (S.prog.env t).meet m n =
    (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) m n) := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem bar (b : Fin 16) : (S.prog.env t).bar b = (some t.1.val, .bar t.2.1.val b) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem initial (r : Nat) :
    (S.prog.env t).start.regs r = S.launches[t.1].d.sregs[r]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

include H

theorem code : (S.prog.env t).code = S.launches[t.1].d.body ++
    if t.1.val < 8 then [] else [(none, .asyncWait .start), (none, .bra 0)] := by
  obtain ⟨κ,c,u⟩ := t
  have h := H.immediate κ
  simp only [Launches.prog]
  split
  next e => rw [ite_eq_left (h.mp e), List.append_nil]; rfl
  next e => rw [ite_eq_right (mt h.mpr e)]; rfl

theorem start : (S.prog.env t).start.pc = if t.1.val < 8 then 0 else S.launches[t.1].d.body.length := by
  obtain ⟨κ,c,u⟩ := t
  have h := H.immediate κ
  simp only [Launches.prog]
  split
  next e => rw [ite_eq_left (h.mp e)]; rfl
  next e => rw [ite_eq_right (mt h.mpr e)]; rfl

theorem window : (S.prog.env t).window = 0 := by
  obtain ⟨κ,c,u⟩ := t
  have hr : S.launches[κ].ℓ.clusters.rank c.val = 0 := by
    change Clusters.rank ⟨_, S.launches[κ].ℓ.cluster⟩ c.val = 0
    rw [(H.contract.call κ).cluster]
    exact Clusters.rank_one _ _
  simp only [Launches.prog]
  split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;>
    rw [hr, Nat.zero_mul]

theorem push_text (hk : t.1.val % 16 < 8) : OfText (S.prog.env t) text.line Site.pushEnd 0 := by
  refine ⟨fun {pc} hp => ?_, H.window t⟩
  have h : pc < Site.pushEnd := Nat.blt_eq.mp hp
  rw [H.code, (H.contract.pushing t.1 hk).1, List.getElem?_append_left (by rwa [push_length]), text.body]
  simp [h, Site.pushEnd] at *

theorem norm_text (hk : 8 ≤ t.1.val % 16) : OfText (S.prog.env t) normText.line Site.normEnd 0 := by
  refine ⟨fun {pc} hp => ?_, H.window t⟩
  have h : pc < Site.normEnd := Nat.blt_eq.mp hp
  rw [H.code, (H.contract.norming t.1 hk).1, List.getElem?_append_left (by rwa [norm_length]), normText.body]
  simp [h, Site.normEnd] at *

theorem push_dims (hk : t.1.val % 16 < 8) :
    t.2.1.val < C.rows.getD (t.1.val / 16) 0 * 7 ∧ t.2.2.val < 128 := by
  obtain ⟨_,_,grid,block⟩ := H.contract.pushing t.1 hk
  exact ⟨lt_of_lt_of_eq t.2.1.isLt (by rw [KLaunch.nctas, grid]; simp),
    lt_of_lt_of_eq t.2.2.isLt (by rw [KLaunch.nthreads, block]; rfl)⟩

theorem norm_dims (hk : 8 ≤ t.1.val % 16) :
    t.2.1.val < C.rows.getD (t.1.val / 16) 0 ∧ t.2.2.val < 896 := by
  obtain ⟨_,_,grid,block,_⟩ := H.contract.norming t.1 hk
  exact ⟨lt_of_lt_of_eq t.2.1.isLt (by rw [KLaunch.nctas, grid]; simp),
    lt_of_lt_of_eq t.2.2.isLt (by rw [KLaunch.nthreads, block]; rfl)⟩

theorem push_regs (hk : t.1.val % 16 < 8) (r : Nat) :
    let n := C.rows.getD (t.1.val / 16) 0
    (S.prog.env t).start.regs r =
      [t.2.1.val / n, 128, t.2.2.val, t.2.1.val % n, 7, n][r]? := by
  obtain ⟨hd,_,grid,block⟩ := H.contract.pushing t.1 hk
  obtain ⟨hc, hu⟩ := H.push_dims t hk
  have hy : t.2.1.val / C.rows.getD (t.1.val / 16) 0 < 7 :=
    (Nat.div_lt_iff_lt_mul (by have := H.contract.bounds t.1; omega)).mpr (by rwa [Nat.mul_comm])
  have regs : S.launches[t.1].d.sregs =
      [.ctaid .y, .ntid .x, .tid .x, .ctaid .x, .nctaid .y, .nctaid .x] := by rw [hd]; rfl
  dsimp only
  rw [initial, regs]
  rcases r with _|_|_|_|_|_|r
  · change some (_ / S.launches[t.1].ℓ.grid.1 % S.launches[t.1].ℓ.grid.2.1) = _
    rw [grid]; exact congrArg some (Nat.mod_eq_of_lt hy)
  · exact congrArg some (congrArg Prod.fst block)
  · change some (t.2.2.val % S.launches[t.1].ℓ.block.1) = _
    rw [block]; exact congrArg some (Nat.mod_eq_of_lt hu)
  · change some (t.2.1.val % S.launches[t.1].ℓ.grid.1) = _
    rw [grid]; rfl
  · exact congrArg some (congrArg (fun a => a.2.1) grid)
  · exact congrArg some (congrArg Prod.fst grid)
  · rfl

theorem norm_regs (hk : 8 ≤ t.1.val % 16) (r : Nat) :
    (S.prog.env t).start.regs r =
      [t.2.1.val, 896, t.2.2.val, 0, 0, C.rows.getD (t.1.val / 16) 0, 1, 1, 1, 0, 0, 1][r]? := by
  obtain ⟨hd,_,grid,block,_⟩ := H.contract.norming t.1 hk
  obtain ⟨hc,hu⟩ := H.norm_dims t hk
  have regs : S.launches[t.1].d.sregs =
      [.ctaid .x, .ntid .x, .tid .x, .ctaid .y, .ctaid .z, .nctaid .x, .nctaid .y,
       .ntid .y, .ntid .z, .tid .y, .tid .z, .nctaid .z] := by rw [hd]; rfl
  rw [initial, regs]
  rw [List.getD_eq_getElem?_getD] at hc
  rcases r with _|_|_|_|_|_|_|_|_|_|_|_|r <;>
    simp only [KLaunch.sreg, KLaunch.clusters, grid, block] <;>
    simp [sregOf, coord, pos,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hu]

end History
end Lachesis.AllReduce
