import Kernels.MegaMoe.NumS
import Kernels.MegaMoe.NumC
import Kernels.MegaMoe.MidM
import Kernels.MegaMoe.OwnFront
import Kernels.MegaMoe.PoolM

/-! # The rows' weights, as the lanes have them -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j : Nat} {c w l T : Nat}

/-- **What is read before the farewell is not from after it.** -/
theorem old_first (hx : (k.prog d).Executes W.runs W.H) (TN : Totals W N) : OldFirst W := fun {x e c o} hrf hO ho hi => by
  obtain ⟨hwx, hrd, hlx, hle⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨t, i, hof⟩ := of_any hi
  by_contra hno
  have h0 : cnt (W.st t) 5430 i ≠ 0 := fun h => hno ⟨t, i, hof, h⟩
  obtain ⟨wr, U⟩ := late_use TN (safe_results TN) hof h0 hi (.inr hwx) hlx ho
  have hne : e ≠ x := by
    rintro rfl
    exact W.ha.rf_self hrf hi
  exact W.ha.not_cause_rf hrf (old_late TN (all_old hx TN c o ho) hO (.inl hrd) hle ho U hne)

/-- **What puts a row in the pool is before whatever reads it there.** -/
theorem pooled_order (TN : Totals W (rowsOf C (rows k))) {o : Nat} {l : Loc} {a b : W.E} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Pooled o) (hw : W.H.Writes a) (hb : ¬W.H.Writes b) (hi : ¬W.H.IsInit a) (hi' : ¬W.H.IsInit b) (hl : W.H.In a l) (hl' : W.H.In b l) : W.H.Cause a b := by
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

theorem space_dev {A : Nat} {l : Loc} (h : k.allocLoc 1 A = some l) : (W.H.space l).bits = 8 := by
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h
  rw [hsp]; rfl

/-- **A word that is loaded from the pool is the word that was put there.** -/
theorem pool_word (TN : Totals W (rowsOf C (rows k))) {p x o v : Nat} {a : Src Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = p) (hl : line p = (none, .ld .weak (.sp .global) 4 [x] a)) (ha : (W.st t i).val (env k d t) a = some (bufA k + o)) (hR : ∀ b < 4, Pooled (o + b)) (hv : v < 2 ^ 32)
    (H : ∀ b < 4, W.Wrote (buf (o + b)) (bits v (8 * b) 8)) : W.ρ t (i + 1) (ans p 0) = v := by
  have hrc := List.getElem?_eq_getElem hi
  have hd : W.Done t i := hp i (Nat.lt_succ_self i)
  have hvv := good_valid hrc (fine_all TN hrc hd)
  have N0 := W.nx hrc
  obtain ⟨va, ls, u0, pk, b1, b2, b3, b4⟩ := N0.rec_ld ((congrArg line hpc).trans hl) hvv
  rw [ha] at b1; cases b1
  unfold Env.elems at b2
  replace b2 := bind_iff.1 b2; obtain ⟨_, -, b2⟩ := b2
  have hls : ls.length = 1 := by rw [mapM_len b2]; rfl
  obtain ⟨fp, rfl⟩ : ∃ fp, ls = [fp] := List.length_eq_one_iff.1 hls
  obtain ⟨m, c1, c2⟩ := mapM_nth b2 (n := 0) (y := fp) rfl
  obtain rfl : m = 0 := by simpa using c1.symm
  have hfl : fp.length = 4 := by rw [mapM_len c2]; rfl
  have byte : ∀ b < 4, fp[b]? = some (buf (o + b)) ∧ k.allocLoc 1 (bufA k + (o + b)) = some (buf (o + b)) := fun b hb => by
    obtain ⟨m, d1, d2⟩ := mapM_nth c2 (List.getElem?_eq_getElem (show b < fp.length by omega))
    rw [List.getElem?_range hb] at d1; cases d1
    rw [W.set.global, show bufA k + o + 0 * 4 + b = bufA k + (o + b) by omega] at d2
    have hloc : k.allocLoc 1 (bufA k + (o + b)) = some (.heap 0 (o + b)) := W.set.arr_loc .buffer (by have := hR b hb; unfold Pooled at this; change _ < 371311872; omega)
    rw [List.getElem?_eq_getElem (show b < fp.length by omega)]
    rw [hloc] at d2
    exact ⟨congrArg some (Option.some.inj d2).symm, hloc⟩
  obtain ⟨e, he⟩ := hd ((own_of hrc).2 (show ((W.runs t)[i].own[0]?).bind (·[0]?) = some (.acc ⟨fp, .read .weak .ret (u0 0)⟩) by rw [b3]; rfl))
  have hrd : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.mapR, Op.reads]
  have hnw : ¬W.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.mapR, Op.writes]
  have hrv : W.H.rv e = u0 0 := by simp [Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?]
  have hfp : W.H.fp e = fp := by simp only [Exec.fp, he, Ev.fp]
  have src : ∀ b < 4, ∀ w, W.H.rf w (buf (o + b)) e → ∃ q z, (W.H.fp w)[q]? = some (buf (o + b)) ∧ W.H.wv w = .num z ∧ bits z (8 * q) 8 = bits v (8 * b) 8 := fun b hb w hrf => by
    obtain ⟨⟨w', h1, h2, h3⟩, hL⟩ := H b hb
    obtain ⟨hw, -, hin, hle⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hc := pooled_order TN (byte b hb).2 (hR b hb) h1 hnw h2 (not_init_own he) h3 hle
    have hni : ¬W.H.IsInit w := fun h => W.ha.no_read_init hrf h h1 h3 h2 (by rintro rfl; exact hnw h1) hc
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hin
    obtain ⟨z, z1, z2⟩ := hL w q hw hni hq
    exact ⟨q, z, hq, z1, z2⟩
  obtain ⟨M, hM⟩ : ∃ M, W.H.rv e = .num M := (W.ha.wf.rv_wf e hrd).number fun w l hrf => by
    obtain ⟨-, -, -, hle⟩ := W.ha.wf.rf_wf _ _ _ hrf
    unfold Exec.In at hle; rw [hfp] at hle
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hle
    have hb4 : b < 4 := by have := (List.getElem?_eq_some_iff.1 hb).1; omega
    rw [(byte b hb4).1] at hb; cases hb
    obtain ⟨q, z, -, z1, -⟩ := src b hb4 w hrf
    rw [z1]; rfl
  have hbits : ∀ b < 4, bits M (8 * b) 8 = bits v (8 * b) 8 := fun b hb => by
    have hin : W.H.In e (buf (o + b)) := by unfold Exec.In; rw [hfp]; exact List.mem_of_getElem? (byte b hb).1
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ hrd hin
    obtain ⟨q, z, q1, z1, z2⟩ := src b hb w hrf
    rw [byte_read hrf (by rw [hfp]; exact (byte b hb).1) q1 z1 (space_dev (byte b hb).2) hM, z2]
  have hg := (W.way t).gave hi (k := 0) (r := x) (by rw [show line (W.st t i).pc = _ from (congrArg line hpc).trans hl]; rfl) (by decide)
  rw [show (W.st t i).pc = p from hpc, b4] at hg
  rw [hg]
  have : ((((([x] : List Nat).zipIdx.foldl (fun t (d, j) => t.set d ((u0 j).loaded 4 (pk j))) (W.st t i)).adv).regs x).getD 0) = (u0 0).loaded 4 (pk 0) := by simp [TState.adv, TState.set]
  rw [this, ← hrv, hM]
  show M % 2 ^ 32 = v
  rw [word_of_bytes hbits, Nat.mod_eq_of_lt hv]
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.old_first
#print axioms Lachesis.MegaMoe.Num.pool_word
