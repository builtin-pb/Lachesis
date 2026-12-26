import Kernels.MegaMoe.FillA
import Kernels.MegaMoe.LoadV

/-! # What a copy into a stage brings where: byte by byte -/

namespace Lachesis.MegaMoe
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

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- **Behind each byte that a copy puts into a stage** is a byte of its tile: the tile's map says which byte of the device's memory, and the copy's reading has that at the same position. -/
theorem copied (TN : Totals W N) {c j g u o : Nat} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g w t i i0 b) (hu : (W.H.fp w)[u]? = some (sm c o)) (ho : o < 205568) :
    ∃ (dst src : Src Nat) (bs : List (Src Nat)) (mb0 : Src Nat) (vs : Nat) (cs : List Int) (m : Tmap) (ps : List (Option Nat × Nat)) (p : Option Nat × Nat),
      line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.tile [bs]) (some mb0) none false) ∧ (W.st t i).val (env k d t) src = some vs ∧ bs.mapM (fun a => ((W.st t i).val (env k d t) a).map (toInt 32)) = some cs ∧ (vs, m) ∈ placed C.halves (Arr.addr k) ∧
      m.bytes cs (adr c (stOff j (g % 5))) = some ps ∧ p ∈ ps ∧ p.2 = adr c o ∧
      ∀ a, p.1 = some a → ∃ (q i1 : W.E) (ls : List Loc) (v : Val) (l : Loc), b.op = .copy q ∧ W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ ∧ (W.H.fp q)[u]? = some l ∧ k.allocLoc 1 a = some l := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hv := valid_ev TN F.issue
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  obtain ⟨dst, src, bs, mb0, hln, hdst⟩ := put_place F.line hi hp F.step
  have hln' : line (W.st t i).pc = _ := hln
  have hmap : ∀ v, (W.st t i).val (env k d t) (if (Win.sp .global) = .sp .global then src else dst) = some v → ((env k d t).tmap v).isSome := fun v hv' => by
    have := tile_map hi (told' TN hi hp).named hln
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
  obtain ⟨rfl, rfl⟩ : t' = t ∧ n = i := by
    obtain ⟨a, c', h11, h12, -⟩ := Prog.own_name h2 F.issue
    rw [h12] at h6; cases h6; cases h11; exact ⟨rfl, rfl⟩
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain ⟨h10, h11⟩ := Access.mk.inj h7
  have hfp : b0.fp[u]? = some (sm c o) := by
    have : W.H.fp w = b.fp := by simp only [Exec.fp, F.ev]
    rw [← h10, ← this]; exact hu
  have hln2 := hln
  have back : ∀ {qs : List (Option Nat × Nat)} {l0 : List Loc}, qs.mapM (fun p => (env k d t').locate .cluster 1 p.2) = some l0 → l0[u]? = some (sm c o) → ∃ p, qs[u]? = some p ∧ p.2 = adr c o := fun {qs l0} h h' => by
    have h8 := (Front.mapM_getElem? h).2 u
    rw [h'] at h8
    obtain ⟨p, h9, h12⟩ := Option.bind_eq_some_iff.1 h8
    obtain ⟨c', o', -, -, -, h13, h14⟩ := W.set.both_inv t' h12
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
        refine ⟨p, hln2, k2, hcs, tmap_placed W.set hm, htile, (List.mem_filter.1 (List.mem_of_getElem? h12)).1, h13, fun a ha => ?_⟩
        obtain ⟨q, hq, hqn⟩ : ∃ q, b.op = .copy q ∧ name q = .unit t' n 0 0 := by
          rcases F.op with ⟨q, h14⟩ | h14 <;> rw [h14] at h11 <;> simp [Op.mapR] at h11
          exact ⟨q, h14, h11⟩
        obtain ⟨i1, hqe⟩ : ∃ i1, W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) u0⟩ := by
          have h15 := h2 q
          rw [hqn] at h15
          simp only [Prog.evAt, hr, k9, List.getElem?_cons_zero, Option.bind_some, List.cons_append, List.nil_append, Option.map_some, Option.some.injEq] at h15
          cases hev : W.H.ev q with
          | init l v => rw [hev] at h15; cases h15
          | own t r k x => rw [hev] at h15; cases h15
          | unit i1 b1 =>
            rw [hev] at h15
            simp only [Event.mapE] at h15
            injection h15 with h16 h17
            injection h17 with h18 h19
            refine ⟨i1, ?_⟩
            rcases b1 with ⟨f, op⟩
            simp only at h18; subst h18
            cases op <;> simp [Op.mapR] at h19 ⊢
            obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨rfl, rfl, rfl⟩
        have h16 := (Front.mapM_getElem? k5).2 u
        rw [some_at (fun p hp => (List.mem_filter.1 hp).2), h12, Option.bind_some, ha, Option.bind_some] at h16
        obtain ⟨l, hl⟩ : ∃ l, (env k d t').locate (.sp .global) 1 a = some l := by
          have hlen := (Front.mapM_getElem? k5).1
          have hlt : u < ls.length := by
            rw [hlen]
            by_contra hc
            have := some_at (ps := ps.filter (·.1.isSome)) (fun p hp => (List.mem_filter.1 hp).2) u
            rw [h12, List.getElem?_eq_none_iff.2 (by omega)] at this
            simp [ha] at this
          exact ⟨_, h16.trans (List.getElem?_eq_getElem hlt)⟩
        exact ⟨q, i1, ls, u0, l, hq, hqe, by simp only [Exec.fp, hqe]; exact h16.symm.trans hl, (locGl W.set).1 hl⟩
    · exact (hsig _ hmem rfl).elim
  · -- what is cleared
    split at hmem
    · cases hmem
    rw [List.mem_singleton] at hmem; subst hmem
    obtain ⟨p, h12, h13⟩ := back k7 hfp
    obtain ⟨h14, h15⟩ := List.mem_filter.1 (List.mem_of_getElem? h12)
    exact ⟨p, hln2, k2, hcs, tmap_placed W.set hm, htile, h14, h13, fun a ha => by simp [ha] at h15⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.copied
