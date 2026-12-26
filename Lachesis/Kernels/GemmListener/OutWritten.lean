import Kernels.GemmListener.QuarterHeap
import Kernels.GemmListener.Put
import Proofs.Kit.Value.Observe

/-! # What the copies of a store buffer leave in the result -/

namespace Lachesis.GemmListener.Out
open Front Exec

/-! ## Reading bytes that several writes of one number may have left -/

section
variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {a : E}

/-- Of writes that are alike it does not matter which is the last at which byte. -/
theorem returns_alike {src src' : E → I.Loc → Prop} {ls : List I.Loc} {n : Nat} (h : ∀ e l, src e l → ∃ e', src' e' l ∧ G.fp e' = G.fp e ∧ G.wv e' = G.wv e) (hr : G.Returns src' ls (.num n)) : G.Returns src ls (.num n) := by
  rcases hr with ⟨h', -⟩ | ⟨h1, h2⟩
  · cases h'
  refine .inr ⟨h1, fun e l he => ?_⟩
  obtain ⟨e', h3, h4, h5⟩ := h e l he
  rw [← h4, ← h5]; exact h2 e' l h3

/-- A byte that is written has a last write. -/
theorem exists_last (h : G.Admitted) (hf : {e | ¬G.IsInit e}.Finite) (hw : G.Writes a) (hi : ¬G.IsInit a) (hl : G.In a l) : ∃ e, G.Writes e ∧ ¬G.IsInit e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e' := by
  let S := {e // ¬G.IsInit e ∧ G.Writes e ∧ G.In e l}
  have : Finite S := Set.Finite.to_subtype (s := {e | ¬G.IsInit e ∧ G.Writes e ∧ G.In e l}) (hf.subset fun _ he => he.1)
  have : IsTrans S fun x y => G.co y x := ⟨fun x y z h1 h2 => h.wf.co_trans _ _ _ h2 h1 ⟨l, z.2.2.2, x.2.2.2⟩⟩
  have : Std.Irrefl fun x y : S => G.co y x := ⟨fun x => h.wf.co_irrefl _⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl fun x y : S => G.co y x).has_min Set.univ ⟨⟨a, hi, hw, hl⟩, trivial⟩
  refine ⟨m, m.2.2.1, m.2.1, m.2.2.2, fun e' hw' hl' hc => ?_⟩
  by_cases hi' : G.IsInit e'
  · exact h.co_cycle hc (h.wf.co_init _ _ hi' m.2.2.1 ⟨l, hl', m.2.2.2⟩ fun e => m.2.1 (e ▸ hi'))
  · exact hm ⟨e', hi', hw', hl'⟩ trivial hc
end

open Quarter

/-! ## Where a number lies in a buffer -/

theorem spot_put {q r c z : Nat} (hc : c < 32) (hz : z < 2) : bufAt q + Arr.out.spot r c z = putAt r q (c / 8) + 4 * (c / 2 % 4) + (2 * (c % 2) + z) := by
  change bufAt q + ((r * 64 + c * 2 + z) ^^^ (r * 64 + c * 2 + z) / 128 % 4 * 16) = _
  unfold putAt
  obtain ⟨f, hf⟩ : ∃ f, f = r / 2 % 4 := ⟨_, rfl⟩
  rw [show (r * 64 + c * 2 + z) / 128 % 4 = f by omega, ← hf, Nat.xor_comm f]
  have h1 := Nat.xor_div_two_pow (a := r * 64 + c * 2 + z) (b := f * 16) (n := 4)
  have h2 := Nat.xor_mod_two_pow (a := r * 64 + c * 2 + z) (b := f * 16) (n := 4)
  have h3 := Nat.xor_div_two_pow (a := 4 * r + c / 8) (b := f) (n := 2)
  have h4 := Nat.xor_mod_two_pow (a := 4 * r + c / 8) (b := f) (n := 2)
  rw [show (r * 64 + c * 2 + z) / 2 ^ 4 = 4 * r + c / 8 by omega, show f * 16 / 2 ^ 4 = f by omega] at h1
  rw [show f * 16 % 2 ^ 4 = 0 by omega, Nat.xor_zero] at h2
  rw [show f / 2 ^ 2 = 0 by omega, Nat.xor_zero] at h3
  rw [show (4 * r + c / 8) % 2 ^ 2 = c / 8 by omega, show f % 2 ^ 2 = f by omega] at h4
  omega

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i j : Nat} {x : Entry} {a b s w : E} {l : Loc} {v q r c z X Y Z : Nat}

/-- A byte of the result is copied from its place in the buffer. -/
theorem mem_pairs {n o : Nat} (hr : r < 128) (hc : c < 32) (hz : z < 2) (h : Arr.out.at k X Y Z r c z = some l) : (sm n (o + Arr.out.spot r c z), l) ∈ outPairs k n o X Y Z := by
  unfold outPairs
  refine List.mem_filterMap.2 ⟨64 * r + 2 * c + z, List.mem_range.2 (by omega), ?_⟩
  rw [show (64 * r + 2 * c + z) / 64 = r by omega, show (64 * r + 2 * c + z) / 2 % 32 = c by omega, show (64 * r + 2 * c + z) % 2 = z by omega, h]; rfl

/-- The byte `z` of the number at row `i` and column `j`. -/
abbrev Byte (k : KLaunch) (i j z : Nat) (l : Loc) : Prop := k.allocLoc 1 (Arr.out.addr k + (2 * (N k * i + j) + z)) = some l

theorem Byte.inj {i' j' z' : Nat} (h : Byte k i j z l) (h' : Byte k i' j' z' l) (hj : j < N k) (hj' : j' < N k) (hz : z < 2) (hz' : z' < 2) : i = i' ∧ j = j' ∧ z = z' := by
  have e := KLaunch.allocLoc_inj h h'
  have e1 : N k * i + j = N k * i' + j' := by omega
  have e2 : i = i' := by
    have := congrArg (· / N k) e1
    simpa [Nat.mul_add_div (by omega : 0 < N k), Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] using this
  subst e2; exact ⟨rfl, by omega, by omega⟩

/-- A quarter's columns are counted without a carry. -/
theorem col_eq (hq : q < 4) : (firstCol k c (W.ans z) v + 32 * q) % 2 ^ 32 = firstCol k c (W.ans z) v + 32 * q := by unfold firstCol; omega

/-- A copy that writes a byte of a number is of its square's quarter. -/
theorem at_ (h : Out W t v q a s) (hl : W.H.In a l) (hb : Byte k i j z l) (hj : j < N k) (hz : z < 2) :
    ownRow k t.1 (W.ans (World.clu t)) v + i % 128 = i ∧ W.col t v q + j % 32 = j ∧ slice k t.1 (W.ans (World.clu t)) v = 0 := by
  obtain ⟨g, hg, h1⟩ := h.bytes hl
  have hs : slice k t.1 (W.ans (World.clu t)) v = 0 := by unfold Arr.at at h1; split at h1; exacts [(‹_ ∧ _ ∧ _›).2.2, nomatch h1]
  obtain ⟨h2, -, h3⟩ := out_at h1
  rw [col_eq h.lt.1] at h2 h3
  obtain ⟨e1, e2, -⟩ := Byte.inj hb h3 hj h2 hz (Nat.mod_lt _ (by decide))
  have r1 : ownRow k t.1 (W.ans (World.clu t)) v % 128 = 0 := by unfold ownRow; omega
  have r2 : firstCol k t.1 (W.ans (World.clu t)) v % 32 = 0 := by unfold firstCol; omega
  unfold World.col
  exact ⟨by omega, by omega, hs⟩

/-- **A copy brings a number's two bytes from the word that holds it.** -/
theorem written (R : W.Right) (D : W.Done) (h : Out W t v q a s) (hr : ownRow k t.1 (W.ans (World.clu t)) v + i % 128 = i) (hc : W.col t v q + j % 32 = j) (hs : slice k t.1 (W.ans (World.clu t)) v = 0) (hi : i < M k) (hj : j < N k) :
    ∃ n V, W.H.wv a = .num n ∧ V < 2 ^ 16 ∧ (∀ y, sum k d i j = some y → Scaled y (rowScale k d i) (columnScale k d j) V) ∧
      ∀ z < 2, ∀ l, Byte k i j z l → (∃ p : Nat, (W.H.fp a)[p]? = some l) ∧ ∀ p : Nat, (W.H.fp a)[p]? = some l → (Val.num n).part 8 p = (Val.num V).part 8 z := by
  -- the store of the word
  obtain ⟨u, hu, hwu, hsu⟩ := Quarter.thread_at W (u := t) (s := i % 128) (Nat.mod_lt _ (by decide))
  have hclu : World.clu u = World.clu t := by unfold World.clu; rw [hu]
  have hq := h.lt.1
  have hv : v < W.sq (World.clu u) := by rw [hclu]; exact h.lt.2
  have hL : W.Live u := by obtain ⟨_, _, _, D0, -⟩ := h.do_; exact ⟨t, _, _, _, _, hclu.symm, D0.ev⟩
  obtain ⟨own, x, hx, S⟩ := (in_quarter W u hv hwu hq).1 (j % 32 / 8) (by omega)
  obtain ⟨m, r, O⟩ := D.all u hL x hx fun h => by rw [S.2.2.2.2] at h; cases h
  have eo : 8 * (j % 32 / 8) + 2 * (j / 2 % 4) + j % 2 = j % 32 := by omega
  have er : W.row u v = i := by unfold World.row; rw [hclu, hu]; change _ + seat u = i; rw [hsu]; exact hr
  have ec : W.col u v q + (8 * (j % 32 / 8) + 2 * (j / 2 % 4) + j % 2) = j := by unfold World.col at hc ⊢; rw [hclu, hu, eo]; exact hc
  obtain ⟨z0, hz0, hval⟩ := put_scaled R O S.2.2.2.1 S.1 (n := j / 2 % 4) (h := j % 2) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by rw [er]; exact hi) (by rw [ec]; exact hj)
  rw [er, ec] at hval
  obtain ⟨n, hn⟩ := h.num R
  refine ⟨n, _, by rw [h.wv, hn], Nat.mod_lt _ (by decide), hval, fun z hz l hl => ?_⟩
  obtain ⟨e0, he0⟩ := O.all hz0
  have hsp : bufAt q + Arr.out.spot (i % 128) (j % 32) z = putAt (seat u) q (j % 32 / 8) + 4 * (j / 2 % 4) + (2 * (j % 2) + z) := by
    rw [hsu, spot_put (Nat.mod_lt _ (by decide)) hz, show j % 32 / 2 % 4 = j / 2 % 4 by omega, show j % 32 % 2 = j % 2 by omega]
  have B0 : Buf W t.1 (bufAt q + Arr.out.spot (i % 128) (j % 32) z) v q 0 e0 :=
    .put ⟨O.tag, he0⟩ S.2.2.2.1 (congrArg Fin.val hu) hwu hv (by omega) (Nat.mod_lt _ (by decide)) S.on (by rw [hsp]; omega)
  obtain ⟨L, hL, f1, f2⟩ := h.fp
  rw [col_eq hq, hs] at hL
  have at0 {g : Nat} {l' : Loc} : Arr.out.at k (firstCol k t.1 (W.ans (World.clu t)) v + 32 * q) (ownRow k t.1 (W.ans (World.clu t)) v) 0 (g / 64) (g / 2 % 32) (g % 2) = some l' → Byte k i j z l' → g / 64 = i % 128 ∧ g / 2 % 32 = j % 32 ∧ g % 2 = z := fun h1 h2 => by
    obtain ⟨h3, -, h4⟩ := out_at h1
    unfold World.col at hc
    obtain ⟨e1, e2, e3⟩ := Byte.inj h2 h4 hj h3 hz (Nat.mod_lt _ (by decide))
    omega
  constructor
  · rw [f1]
    refine List.mem_iff_getElem?.1 (List.mem_map.2 ⟨(sm t.1 (bufAt q + Arr.out.spot (i % 128) (j % 32) z), l), ?_, rfl⟩)
    rw [hL]
    refine mem_pairs (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hz ?_
    unfold World.col at hc
    rw [Arr.at, ite_eq_left (by change _ < N k ∧ _ < M k ∧ _; omega), hr]
    change k.allocLoc 1 (Arr.out.addr k + (2 * (N k * i + (firstCol k t.1 (W.ans (World.clu t)) v + 32 * q + j % 32)) + z)) = _
    rw [hc]; exact hl
  · intro p hp
    rw [f1, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨⟨s0, _⟩, hp, rfl⟩ := hp
    have hm := List.mem_of_getElem? hp
    rw [hL] at hm
    obtain ⟨g, -, hg⟩ := List.mem_filterMap.1 hm
    obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨g1, g2, g3⟩ := at0 h1 hl
    rw [g1, g2, g3] at hp
    have hfs : (W.H.fp s)[p]? = some (sm t.1 (bufAt q + Arr.out.spot (i % 128) (j % 32) z)) := by rw [f2, List.getElem?_map, hp]; rfl
    obtain ⟨w, hw⟩ := W.ha.wf.rf_total s _ h.reads (List.mem_of_getElem? hfs)
    obtain ⟨p', e, B⟩ := h.source R hw
    obtain rfl := (sm_inj e).2
    obtain rfl := B.inj R B0
    have h8 : (W.H.space (sm t.1 (bufAt q + Arr.out.spot (i % 128) (j % 32) z))).bits = 8 := by rw [(W.sp_sm _ _).1]; rfl
    have hfw : (W.H.fp w)[2 * (j % 2) + z]? = some (sm t.1 (bufAt q + Arr.out.spot (i % 128) (j % 32) z)) := by
      rw [hsp, ← hu]; simp only [Exec.fp, he0, Ev.fp]; unfold by_
      rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
    have := (((W.ha.wf.rv_wf s h.reads).resolve_left (by rw [hn]; rintro ⟨h, -⟩; cases h)).2 w _ hw).2 p _ (z0 / 256 ^ (2 * (j % 2) + z) % 256) hfs hfw (by rw [h8, ← part_eight, show W.H.wv w = .num z0 by simp [Exec.wv, acc?, he0]])
    rw [h8, hn] at this
    rw [this, part_eight]
    have : j % 2 = 0 ∨ j % 2 = 1 := by omega
    have : z = 0 ∨ z = 1 := by omega
    rcases ‹j % 2 = 0 ∨ _› with h | h <;> rcases ‹z = 0 ∨ _› with rfl | rfl <;> rw [h] <;> norm_num <;> omega

end Lachesis.GemmListener.Out
