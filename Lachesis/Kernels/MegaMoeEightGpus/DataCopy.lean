import Kernels.MegaMoeEightGpus.LoadU
import Kernels.MegaMoeEightGpus.DataTiles

/-! # What a copy into a stage brings where: byte by byte -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem some_at {ps : List (Option Nat × Nat)} (h : ∀ p ∈ ps, p.1.isSome) (u : Nat) : (ps.filterMap (·.1))[u]? = ps[u]?.bind (·.1) := by
  induction ps generalizing u with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h p (List.mem_cons_self ..))
    rw [List.filterMap_cons_some ha]
    cases u with
    | zero => simp [ha]
    | succ u => simpa using ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) u

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **Byte `u` that copy `w` writes is the one that it has read at address `a`** of the device's memory. -/
def Carries (W : World k C) (w i0 : W.E) (u a : Nat) : Prop := ∃ (q : W.E) (fp ls : List Loc) (v : Val) (l : Front.Loc), W.H.ev w = .unit i0 ⟨fp, .copy q⟩ ∧ W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) v⟩ ∧ ls[u]? = some (k.own l) ∧ k.ℓ.allocLoc 1 a = some l

/-- **Behind each byte that a copy puts into a stage** is a byte of its tile: the tile's map says which byte of the device's memory, and the copy's reading has that at the same position. -/
theorem filled (TN : ToldAll W) {c j g u o : Nat} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g w t i i0 b) (hu : (W.H.fp w)[u]? = some (sm k c o)) :
    ∃ (dst src : Src Nat) (bs : List (Src Nat)) (mb0 : Src Nat) (vs : Nat) (cs : List Int) (m : Tmap) (ps : List (Option Nat × Nat)) (p : Option Nat × Nat),
      line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.tile [bs]) (some mb0) none false) ∧ (W.st t i).val (env k t) src = some vs ∧ bs.mapM (fun a => ((W.st t i).val (env k t) a).map (toInt 32)) = some cs ∧ (vs, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g) ∧
      m.bytes cs (adr c (stOff j (g % 6))) = some ps ∧ p ∈ ps ∧ p.2 = adr c o ∧ ∀ a, p.1 = some a → W.Carries w i0 u a := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hv := valid_ev TN F.issue
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  obtain ⟨-, dst, src, bs, mb0, hln, hdst, hV⟩ := put_place F.line hi hp F.step
  have hln' : line (W.st t i).pc = _ := hln
  have hmap : ∀ v, (W.st t i).val (env k t) (if (Win.sp .global) = .sp .global then src else dst) = some v → ((env k t).tmap v).isSome := fun v hv' => by
    have := tile_map hi hp (TN t i hi hp) hln
    unfold TState.num at this
    rwa [hv'] at this
  obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, k1, k2, -, k4, k5, k6, k7, k8, k9⟩ := N0.rec_bulk hln' hv (.inr hmap)
  rw [hdst] at k1; cases k1
  rw [F.cta] at k4
  rw [Env.copies_tile] at k4
  obtain ⟨cs, hcs, k4⟩ := bind_iff.1 k4
  obtain ⟨m, hm, k4⟩ := bind_iff.1 k4
  obtain ⟨_, -, k4⟩ := bind_iff.1 k4
  rw [ite_eq_left rfl] at k4
  obtain ⟨_, -, htile⟩ := bind_iff.1 k4
  -- the unit's event in its record
  obtain ⟨name, hinj, h2⟩ := W.named
  obtain ⟨t', n, u', j', rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 F.ev
  obtain ⟨rfl, rfl⟩ : t' = k.th t ∧ n = i := by
    obtain ⟨a, c', h11, h12, -⟩ := Prog.own_name h2 F.issue
    rw [h12] at h6; cases h6; cases h11; exact ⟨rfl, rfl⟩
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain ⟨h10, h11⟩ := Access.mk.inj h7
  have hfw : W.H.fp w = b.fp := (World.fp_unit F.ev).trans (map_lone fun l hl => by obtain ⟨o', rfl⟩ := F.fp l hl; infer_instance)
  have hfp : b0.fp[u]? = some (sm k c o) := by rw [← h10, ← hfw]; exact hu
  have back : ∀ {qs : List (Option Nat × Nat)} {l0 : List Loc}, qs.mapM (fun p => (env k t).locate .cluster 1 p.2) = some l0 → l0[u]? = some (sm k c o) → ∃ p, qs[u]? = some p ∧ p.2 = adr c o := fun {qs l0} h h' => by
    have h8 := (Front.mapM_getElem? h).2 u
    rw [h'] at h8
    obtain ⟨p, h9, h12⟩ := Option.bind_eq_some_iff.1 h8
    obtain ⟨c', o', -, -, -, h13, h14⟩ := W.set.both_inv t h12
    obtain ⟨rfl, rfl⟩ := sm_inj h14
    exact ⟨p, h9, h13⟩
  refine ⟨dst, src, bs, mb0, vs, cs, m, ps, ?_⟩
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
  rw [k9] at h8
  obtain ⟨rfl, hun⟩ : u' = 0 ∧ un = [⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld', .copy 0⟩] ++ sg.toList ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
    match u', h8 with
    | 0, h8 => exact ⟨rfl, (Option.some.inj h8).symm⟩
    | _ + 1, h8 => simp at h8
  have hmem := List.mem_of_getElem? h9
  rw [hun] at hmem
  have hsig : ∀ a ∈ sg.toList, a = b0 → False := fun a ha h => by
    cases hsg' : sg with
    | none => rw [hsg'] at ha; cases ha
    | some z =>
      rw [hsg'] at ha k8
      obtain rfl := Option.mem_toList.1 ha |> Option.some.inj
      cases vm with
      | none => cases k8
      | some mv =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at k8
        obtain ⟨_, ⟨l1, -, rfl⟩, h12⟩ := k8
        cases h12; subst h
        rcases F.op with ⟨q, h13⟩ | h13 <;> rw [h13] at h11 <;> simp [Op.mapR, Access.signal] at h11
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exfalso; rcases F.op with ⟨q, h13⟩ | h13 <;> rw [h13] at h11 <;> simp [Op.mapR] at h11
      · -- the copy
        obtain ⟨p, h12, h13⟩ := back k6 hfp
        refine ⟨p, hln, k2, hcs, tmap_placed W.set hm, htile, (List.mem_filter.1 (List.mem_of_getElem? h12)).1, h13, fun a ha => ?_⟩
        obtain ⟨q, hq, hqn⟩ : ∃ q, b.op = .copy q ∧ name q = .unit (k.th t) n 0 0 := by
          rcases F.op with ⟨q, h14⟩ | h14 <;> rw [h14] at h11 <;> simp [Op.mapR] at h11
          exact ⟨q, h14, h11⟩
        have hqe : W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) u0⟩ := by
          obtain ⟨i1, b1, q1, q2, q3⟩ := Prog.unit_ev h2 hqn hr (b0 := ⟨ls, .read .weak (.feed .src) u0⟩) (by rw [k9]; rfl)
          obtain rfl : i1 = i0 := hinj (q2.trans h6.symm)
          rw [q1]
          rcases b1 with ⟨f, op⟩
          obtain ⟨q4, q5⟩ := Access.mk.inj q3
          simp only at q4; subst q4
          cases op <;> simp [Op.mapR] at q5
          obtain ⟨rfl, rfl, rfl⟩ := q5; rfl
        have h16 := (Front.mapM_getElem? k5).2 u
        rw [some_at (fun p hp => (List.mem_filter.1 hp).2), h12, Option.bind_some, ha, Option.bind_some] at h16
        obtain ⟨l, hl⟩ : ∃ l, (env k t).locate (.sp .global) 1 a = some l := by
          have hlen := (Front.mapM_getElem? k5).1
          have hlt : u < ls.length := by
            rw [hlen]
            by_contra hc
            have := some_at (ps := ps.filter (·.1.isSome)) (fun p hp => (List.mem_filter.1 hp).2) u
            rw [h12, List.getElem?_eq_none_iff.2 (by omega)] at this
            simp [ha] at this
          exact ⟨_, h16.trans (List.getElem?_eq_getElem hlt)⟩
        have hg := hl
        rw [W.set.global] at hg
        obtain ⟨l', g1, g2⟩ := Option.map_eq_some_iff.1 hg
        rcases b with ⟨f, op⟩
        simp only at hq; subst hq
        exact ⟨q, f, ls, u0, l', F.ev, hqe, by rw [← h16, hl, g2], g1⟩
    · exact (hsig _ hmem rfl).elim
  · -- what is cleared
    split at hmem
    · cases hmem
    rw [List.mem_singleton] at hmem; subst hmem
    obtain ⟨p, h12, h13⟩ := back k7 hfp
    obtain ⟨h14, h15⟩ := List.mem_filter.1 (List.mem_of_getElem? h12)
    exact ⟨p, hln, k2, hcs, tmap_placed W.set hm, htile, h14, h13, fun a ha => by simp [ha] at h15⟩
end World
end Lachesis.MegaMoeEightGpus
