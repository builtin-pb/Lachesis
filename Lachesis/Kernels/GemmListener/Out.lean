import Kernels.GemmListener.OutPlaces
import Kernels.GemmListener.OutWritten
import Kernels.GemmListener.LifeBase
import Kernels.GemmListener.HeldPlaces
import Proofs.Kit.Cut

/-! # The result, number by number -/

namespace Lachesis.GemmListener
open Front Exec Quarter

attribute [local irreducible] outPairs

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t : Thread k} {i j : Nat} {l : Loc} {v q r c z : Nat}

namespace Out

/-- What a thread of the first storing warp has to copy out is copied out. -/
theorem copied (R : W.Right) (D : W.Done) (hL : W.Live t) (hw : wp t = 4) (hv : v < W.sq (World.clu t)) (hq : q < 4) (hr : r < 128) (hc : c < 32) (hz : z < 2)
    (hl : Arr.out.at k (firstCol k t.1 (W.ans (World.clu t)) v + 32 * q) (ownRow k t.1 (W.ans (World.clu t)) v) (slice k t.1 (W.ans (World.clu t)) v) r c z = some l) : ∃ u v' q' a s, Quarter.Out W u v' q' a s ∧ W.H.In a l := by
  obtain ⟨X, Y, Z, x, hx, S⟩ := ((in_quarter W t hv (by omega) hq).2.2.2 hw).1
  have T := stands (W := el t) hx
  unfold Stands at T; rw [S.2.2.2.1] at T
  obtain ⟨-, -, -, v0, -, h1, -, -, rfl, rfl, rfl⟩ := T
  obtain rfl : v0 = v := by have := S.1; omega
  obtain ⟨m, rc, O⟩ := D.all t hL x hx fun h => by rw [S.2.2.2.2] at h; cases h
  obtain ⟨_, hd⟩ := O.did
  rw [S.2.2.2.1] at hd
  generalize W.told t m = s at hd; generalize W.told t (m + 1) = s' at hd
  obtain ⟨U, hU, rfl⟩ : ∃ U, StoreUnit k t.1 (bufAt q) ((firstCol k t.1 (W.ans (World.clu t)) v0 + 32 * q) % 2 ^ 32) (ownRow k t.1 (W.ans (World.clu t)) v0) (slice k t.1 (W.ans (World.clu t)) v0) U ∧ rc = ⟨[[.issue .bulkGroup]], [U]⟩ := by
    cases hd with
    | bad hs => cases hs
    | loose _ ha => simp at ha
    | store hU => exact ⟨_, hU, rfl⟩
  obtain ⟨y, rfl⟩ := hU
  obtain ⟨i0, h0⟩ := O.all (j := 0) (n := 0) rfl
  obtain ⟨e, i1, b', he, -, name, hb⟩ := W.units h0 O.rec_ (u := 0) (n := 1) rfl rfl
  obtain ⟨fp, op⟩ := b'
  simp only [Access.mk.injEq] at hb
  obtain ⟨rfl, hb⟩ := hb
  cases op <;> simp [Op.mapR] at hb
  have hin : W.H.In e l := by
    simp only [Exec.In, Exec.fp, he]
    exact List.mem_map.2 ⟨_, mem_pairs hr hc hz (by rw [col_eq hq]; exact hl), rfl⟩
  obtain ⟨_, _, -, -, -, hh⟩ := allocLoc_byte (out_at hl).2.2
  rcases host_use R (.inl ⟨_, _, hh⟩) (by rintro ⟨_, _, h⟩; rw [he] at h; cases h) hin with ⟨u, v', q', s, h⟩ | h
  · exact ⟨u, v', q', e, s, h, hin⟩
  · exact (h.2.1 (by simp [Exec.Writes, acc?, he, Op.writes])).elim

/-- **Each number of the result ends as its sum, scaled.** -/
theorem holds (R : W.Right) (D : W.Done) (hC : (k.prog d).Complete W.runs) (hi : i < M k) (hj : j < N k) : ∃ V, Holds k W.H i j V ∧ ∀ y, sum k d i j = some y → Scaled y (rowScale k d i) (columnScale k d j) V := by
  -- the number's two bytes
  have hsz : 2 * (N k * i + j) + 2 ≤ Arr.out.size k := by
    have := Nat.mul_le_mul_left (N k) (show i + 1 ≤ M k from hi)
    rw [Nat.mul_add, Nat.mul_one] at this
    change _ ≤ 2 * (M k * N k); rw [Nat.mul_comm (M k)]; omega
  obtain ⟨hls, hlen, hget⟩ := W.set.gl_get W.set.host.output (a := Arr.out.addr k + 2 * (N k * i + j)) (w := 2) (by omega) (by omega)
  generalize gl k (Arr.out.addr k + 2 * (N k * i + j)) 2 = ls at hls hlen hget
  have byte {z : Nat} {l : Loc} : ls[z]? = some l ↔ z < 2 ∧ Byte k i j z l := by rw [hget z l, Nat.add_assoc]
  have in_ {l : Loc} (h : l ∈ ls) : ∃ z < 2, ls[z]? = some l ∧ Byte k i j z l := by obtain ⟨z, h⟩ := List.mem_iff_getElem?.1 h; exact ⟨z, (byte.1 h).1, h, (byte.1 h).2⟩
  have heap {l : Loc} (h : l ∈ ls) : ∃ x o, l = .heap x o := by obtain ⟨_, -, -, h⟩ := in_ h; obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact ⟨_, _, h⟩
  -- a copy that brings them
  obtain ⟨sq, hsq, hs0, hpl⟩ := placed W.set hi hj
  obtain ⟨L, v, ⟨t0, ht0, hL0⟩, hv, hco⟩ := made R D hC hsq hs0
  have hr : i / 128 % 2 + 2 * (j / 128 % 2) < 4 := by omega
  obtain ⟨t, ht, hw, -⟩ := W.set.thread (W.set.bl_lt t0.1.isLt hr) (w := 4) (l := 0) (by decide) (by decide)
  have hcl : World.clu t = L := (clu_of W.set hr ht).trans ht0
  have hco := (hco t hcl).1
  obtain ⟨p1, p2⟩ := hpl t.1.isLt hco (by rw [ht]; exact W.set.rk_bl t0.1.isLt hr)
  have hsl : slice k t.1 (W.ans L) v = 0 := by rw [slice, hco]
  subst hcl
  obtain ⟨l0, hl0⟩ : ∃ l, ls[0]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hb0 := (byte.1 hl0).2
  obtain ⟨u, v', q', a, s, A, hal⟩ := copied (l := l0) (r := i % 128) (c := j % 32) (z := 0) (q := j % 128 / 32) R D (by obtain ⟨t1, e, r, j', y, h1, h2⟩ := hL0; exact ⟨t1, e, r, j', y, h1.trans ht0, h2⟩) hw hv (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide) (by
    rw [p1, p2, hsl, Arr.at, show 128 * (j / 128) + 32 * (j % 128 / 32) + j % 32 = j by omega, show 128 * (i / 128) + i % 128 = i by omega]
    exact (ite_eq_left ⟨hj, hi, rfl⟩).trans hb0)
  obtain ⟨c1, c2, c3⟩ := at_ A hal hb0 hj (by decide)
  obtain ⟨n, V, hn, hV, hval, hby⟩ := written R D A c1 c2 c3 hi hj
  have h8 : ∀ l ∈ ls, (W.H.space l).bits = 8 := fun l hl => by
    obtain ⟨_, _, rfl⟩ := heap hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    rw [hsp]; rfl
  have wr {t v q a s} (A : Quarter.Out W t v q a s) : W.H.Writes a ∧ ¬W.H.IsInit a := by
    obtain ⟨_, _, h⟩ := A.copy; exact ⟨by simp [Exec.Writes, acc?, h, Op.writes], by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'⟩
  have al {l : Loc} (hl : l ∈ ls) : W.H.In a l := by obtain ⟨z, hz, -, hb⟩ := in_ hl; obtain ⟨p, hp⟩ := (hby z hz l hb).1; exact List.mem_of_getElem? hp
  -- whatever else writes there writes the same
  have same {e : E} {l : Loc} (hl : l ∈ ls) (he : W.H.Writes e) (hi' : ¬W.H.IsInit e) (hel : W.H.In e l) : W.H.fp a = W.H.fp e ∧ W.H.wv a = W.H.wv e := by
    rcases host_use R (.inl (heap hl)) hi' hel with ⟨_, _, _, _, B⟩ | h
    · obtain ⟨rfl, rfl, h⟩ := A.meet R B (al hl) hel
      have := A.same R B h; exact ⟨this.2.2.1, this.2.2.2.1⟩
    · exact (h.2.1 he).elim
  have last {l : Loc} (hl : l ∈ ls) := exists_last W.ha (Prog.ExecutesUpTo.finite_noninitial W.he) (wr A).1 (wr A).2 (al hl)
  have ends := returns_slice (G := W.H) (src := fun e l => e = a ∧ l ∈ ls) (y := V) (fun _ _ => Iff.rfl) hn (by rw [hlen]; exact hV) h8 fun z l hl => hby z (byte.1 hl).1 l (byte.1 hl).2
  refine ⟨V, ⟨ls, hls, fun w => ⟨fun h => ends.2 w (returns_alike (fun e l he => ?_) h), fun h => h ▸ returns_alike (fun e l he => ?_) ends.1⟩⟩, hval⟩
  · obtain ⟨rfl, hl⟩ := he
    obtain ⟨m, h1, h2, h3, h4⟩ := last hl
    obtain ⟨h5, h6⟩ := same hl h1 h2 h3
    exact ⟨m, ⟨hl, h1, h3, h4⟩, h5.symm, h6.symm⟩
  · obtain ⟨hl, h1, h3, h4⟩ := he
    have h2 : ¬W.H.IsInit e := fun h => h4 a (wr A).1 (al hl) (W.ha.wf.co_init _ _ h (wr A).1 ⟨l, h3, al hl⟩ fun e' => (wr A).2 (e' ▸ h))
    obtain ⟨h5, h6⟩ := same hl h1 h2 h3
    exact ⟨a, ⟨rfl, hl⟩, h5, h6⟩
end Out

/-- **The result.** -/
theorem elements (R : W.Right) (D : W.Done) (hC : (k.prog d).Complete W.runs) : (∀ i < M k, ∀ j < N k, Element k d W.H i j ∧ Close k d W.H i j) ∧ Confined k W.H := by
  refine ⟨fun i hi j hj => ?_, fun w l hw hi hl hs => ?_⟩
  · obtain ⟨V, h, hV⟩ := Out.holds R D hC hi hj
    refine ⟨⟨V, h, hV⟩, fun hc => ?_⟩
    obtain ⟨y, hy, hv⟩ := close_sum W.set.host.depth hc
    exact ⟨V, h, hv V (hV y hy)⟩
  · obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    have hm : (∃ i o, l = .heap i o) ∨ ∃ j, l = .byte par.name none j := by
      rcases places R hi (.inr hw) hl with ⟨c, -, ⟨p, -, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl⟩ | h | h | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · rw [(W.sp_sm c p).1] at hs; cases hs
      all_goals first | exact .inl h | exact .inr h | (rw [hsp] at hs; cases hs)
    rcases host_use R hm hi hl with ⟨_, _, _, _, A⟩ | h
    · obtain ⟨g, -, h⟩ := A.bytes hl
      obtain ⟨h1, h2, h3⟩ := out_at h
      refine ⟨_, ?_, h3⟩
      have := Nat.mul_le_mul_left (N k) (show _ + g / 64 + 1 ≤ M k from h2)
      rw [Nat.mul_add, Nat.mul_one] at this
      change _ < 2 * (M k * N k); rw [Nat.mul_comm (M k)]; omega
    · exact (h.2.1 hw).elim

end Lachesis.GemmListener
