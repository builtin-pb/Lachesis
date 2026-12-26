import Kernels.MegaMoe.PoolM
import Kernels.MegaMoe.MidH

/-! # A loader reads the pool, and the numbers between the products, behind all that is written there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- **What is stored in the pool is there for whoever reads it.** -/
theorem pool_first {a b : W.E} {o : Nat} {l : Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Pooled o) (hw : W.H.Writes a) (hb : ¬W.H.Writes b) (hi : ¬W.H.IsInit a) (hi' : ¬W.H.IsInit b) (hl : W.H.In a l) (hl' : W.H.In b l) : W.H.Cause a b := by
  have TN := told_all_right W
  have hne : a ≠ b := fun h => hb (h ▸ hw)
  obtain ⟨t, i, q, hit, hp, hq, h, ht, hs⟩ := put_for TN hw hi hl ho hR
  obtain ⟨u, j, -, a2, a3, a4, -, a6, -⟩ := id ht
  obtain ⟨P, f, hseat, -⟩ := seat_of TN.toLanes a2 a3 a4
  rw [← a6] at hseat
  obtain ⟨v, iv, x, d1, d2⟩ := (take_heard hb hi' hl' ho hR).2 hseat ⟨t, i, hs⟩
  rcases put_heard TN h ht d1 with ⟨p1, p2⟩ | ⟨p0, f, p1, p2, p3⟩
  · rcases d2 with ⟨d0, -, d2⟩ | ⟨g, g1, g2, g3⟩
    · exact W.ha.base_cause (p2.trans d2) p1 d0
    · exact .inl (.cross hne (Exec.BasePath.reach (p2.trans g1)) (.inl p1) (.inr g2) g3)
  · rcases d2 with ⟨-, d3, -⟩ | ⟨g, g1, g2, g3⟩
    · exfalso
      rcases hs with ⟨-, x, x1, x2⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, h, -⟩
      · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at p0; omega
      · exact (by decide : ∀ p ∈ [537, 804, 823], p ∉ wtSt) _ p0 h
      · exact (by decide : ∀ p ∈ [537, 804, 823], ∀ x ∈ owSt, x.1 ≠ p) _ p0 _ h rfl
    · have hbk := (put_data TN h hw).2 p0
      exact .inl ⟨hne, .inr ⟨f, ⟨f, .single (.inl p1), .refl⟩, .inr (.inr (.inr ⟨hbk, p1, .inr p2⟩)), .inr ⟨g, g, g2, .inl ⟨by simp, Exec.BasePath.along (p3.trans g1) a⟩, .refl, Exec.BasePath.along g3 a⟩⟩⟩

/-- A unit's work in the device's memory is no barrier's. -/
theorem unit_plain_obj {e i0 : W.E} {b : Access Loc W.E .unit} {a x : Nat} (he : W.H.ev e = .unit i0 b) (hl : Loc.heap a x ∈ b.fp) : W.H.obj e = false := by
  obtain ⟨t, n, u, j, rc, b0, y, hr, h1, -, -, h5, -, h7, -⟩ := unit_pos he
  obtain ⟨hv, un, h8, h9⟩ := unit_valid hr h1
  rcases b with ⟨fp, op⟩
  cases op with
  | rmw s q w v =>
    exfalso
    have h10 := h7 s q w v rfl
    rcases unit_shape W.set (W.nx hr) hv (List.mem_of_getElem? h8) (List.mem_of_getElem? h9) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, -, hn⟩
    · rw [h] at h10; cases h10
    · rw [h] at h10; cases h10
    · rw [h] at h10; cases h10
    · obtain ⟨_, _, v1, v', sp, -, -, h11, h12⟩ := hn
      obtain ⟨c, o, -, -, h13⟩ := mb_named W.set h11 h12
      rw [h5, h13] at hl
      obtain ⟨_, -, h⟩ := List.mem_map.1 hl
      rw [sm_def] at h; cases h
  | _ => simp [Exec.obj, Exec.acc?, he, Op.obj]

/-- **And what is stored between the products** is there for the tokens' loader. -/
theorem mid_first {a b i0 : W.E} {o : Nat} {l : Loc} {c : Access Loc W.E .unit} {t : Thread k} {i : Nat} {y : Ev Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) (h1 : 246465792 ≤ o) (h2 : o < 300532992) (hw : W.H.Writes a) (hi : ¬W.H.IsInit a) (hl : W.H.In a l)
    (hb : W.H.ev b = .unit i0 c) (h0 : W.H.ev i0 = .own t (t, i) 0 y) (hpc : W.pc t i = 1518 ∨ W.pc t i = 1522) (hcw : c.op.writes = false) (hl' : W.H.In b l) : W.H.Cause a b := by
  have TN := told_all_right W
  have hR : Midway o := ⟨h1, by omega⟩
  obtain ⟨x0, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  have hne : a ≠ b := by rintro rfl; simp [Exec.Writes, Exec.acc?, hb] at hw; rw [hcw] at hw; cases hw
  -- the reader
  obtain ⟨b1, s1, S, hS⟩ : ∃ b1 s1, TakesMid W b t i b1 s1 ∧ ((∃ z < 240, ∃ q < 128, o = 246465792 + 2048 * (240 * b1 + z) + (128 * s1 + q)) ∨ ∃ z < 256, ∃ q < 4, o = 289719552 + 4 * (168960 * s1 + (256 * b1 + z)) + q) := by
    subst hla
    obtain ⟨t', i', y', g1, hil, hp, g⟩ := mid_copy TN hb hl' ho hR
    rw [h0] at g1; cases g1
    rcases g with ⟨g2, -⟩ | ⟨g2, ⟨g3, g4, g5⟩ | ⟨g3, g4, g5⟩ | ⟨g4, -⟩⟩
    · rw [hcw] at g2; cases g2
    · obtain ⟨ra, ⟨d, s, b', mb, hln⟩, -⟩ := col1518
      obtain ⟨I, v, hop⟩ := bulk_read TN hb h0 hcw (g4 ▸ hln) (.inr ⟨_, rfl⟩)
      exact ⟨_, _, ⟨⟨v, c.fp, by rw [← hop]; exact I⟩, .inl g4, g3, rfl, rfl, step_low hil hp (by omega)⟩, .inl g5⟩
    · obtain ⟨rb, ⟨d, s, a', mb, hln⟩, -⟩ := col1522
      obtain ⟨I, v, hop⟩ := bulk_read TN hb h0 hcw (g4 ▸ hln) (.inr ⟨_, rfl⟩)
      exact ⟨_, _, ⟨⟨v, c.fp, by rw [← hop]; exact I⟩, .inr g4, g3, rfl, rfl, step_low hil hp (by omega)⟩, .inr g5⟩
    · omega
  have hb87 : b1 < 88 := by rw [← S.block]; exact Nat.mod_lt _ (by decide)
  have hs16 := S.few
  -- the writer
  suffices h : ∃ u j b s, PutsMid W a u j b s ∧ b = b1 ∧ s = s1 by
    obtain ⟨u, j, b, s, F, rfl, rfl⟩ := h
    exact first_second F S hne
  rcases mid_use TN hi hl ho hR with ⟨u, j, hil, hp, hm, P⟩ | ⟨i1, c1, he⟩
  · obtain ⟨-, hw', -, hob, -, -, hOf, -⟩ := P.facts
    rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, cx, hx⟩
    · obtain ⟨n, b, s, y, g1, g2, a1, a2, a3, a4, a5, a7, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
      obtain ⟨z, z1, z2⟩ := a6 l hl
      have e1 := at_ z2
      have hli : ∀ x ∈ Epi.scaG, x.1 ∈ [3605, 4241, 4880, 3622, 4257, 4896] := by decide
      have h3 := W.wp_lt u
      have r1 := (sca_row hx hx).1
      have hy : y < 240 := by dsimp only at r1; omega
      have hroom := (scaB_room (y := y) a1 a2 (rk_lt u) hy z1).1
      rcases hS with ⟨z', z1', q, q1, e2⟩ | ⟨z', z1', q, q1, e2⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := sca_tile (e1.symm.trans e2) a1 (rk_lt u) hy z1 hb87 z1' q1
        exact ⟨u, j, _, _, ⟨hil, hp, hOf, hli _ hx, hw', hob, a1, n, g1, g2⟩, rfl, rfl⟩
    · exfalso
      obtain ⟨n, b, s, -, -, -, -, -, -, a6, -⟩ := Epi.out_is TN hOf hx rfl hl
      obtain ⟨z, z1, z2⟩ := a6 l hl
      have := at_ z2
      unfold Epi.outB at this; omega
  · subst hla
    obtain ⟨u, j, y1, g1, hil, hp, g⟩ := mid_copy TN he hl ho hR
    have hcw' : c1.op.writes = true := by simpa [Exec.Writes, Exec.acc?, he] using hw
    rcases g with ⟨g2, g3, -⟩ | ⟨g2, -⟩
    swap
    · rw [hcw'] at g2; cases g2
    have hOf : W.Of a u j := ⟨i1, 0, y1, g1, .inr (by simp [Exec.issueOf, he])⟩
    obtain ⟨n, b, s, a1, a2, a3, a4, a5, a6⟩ := Epi.mid_is TN hOf hw g3
    obtain ⟨y', z, b2, b3, b4, b5⟩ := (a6 _).1 hl
    have e1 := at_ b5
    have hli : ∀ p ∈ Epi.rowCp, p ∈ [3605, 4241, 4880, 3622, 4257, 4896] := by decide
    have r1 := (cp_row g3 g3).1
    have h3 := W.wp_lt u
    have hr2 := rk_lt u
    have hob : W.H.obj a = false := unit_plain_obj he (by simpa [Exec.In, Exec.fp, he] using hl)
    rcases hS with ⟨z', z1', q, q1, e2⟩ | ⟨z', z1', q, q1, e2⟩
    · refine ⟨u, j, b, s, ⟨hil, hp, hOf, hli _ g3, hw, hob, a3, n, a1, a2⟩, ?_⟩
      unfold Epi.midB at e1
      constructor <;> omega
    · exfalso; unfold Epi.midB at e1; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.pool_first
#print axioms Lachesis.MegaMoe.World.mid_first
