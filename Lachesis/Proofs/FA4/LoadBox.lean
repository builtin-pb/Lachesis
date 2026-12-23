import Proofs.FA4.Protocol.Records

/-! # A tensor load of the input, including the out-of-bounds fill -/

namespace Lachesis.FA4

open Lachesis.Front

def LoadBox (ℓ : KLaunch) (d : KDecoded) (c idx sh b : Nat) (r : StepOut Loc) : Prop :=
  ∃ src dst fill v w,
    r = ⟨[[.issue .bulkMb]], [[⟨src,.read .weak (.feed .src) v⟩, ⟨dst,.copy 0⟩,
      .signal (mbFp c b) (.mb 0 (-16384)) w] ++
      (if (fill : List Loc).isEmpty then [] else [⟨fill,.write .weak 0⟩])]⟩ ∧
    (dst ++ fill).Perm ((List.range 16384).map fun j => shared c (sh + j)) ∧
    ∀ l ∈ src, ∃ m ∈ mapAt ℓ d idx, ∃ n, Reaches m n ∧ ℓ.allocLoc 1 n = some l

theorem load_box {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    {c t idx sh b : Nat} (hi : idx ∈ [5,6,7]) (ha : sh % 128 = 0) (hs : sh + 16384 ≤ 232448)
    (hb : b % 8 = 0) (hm : b < 240) {s : TState Reg} {dst src mb : Src Reg} {cs : List (Src Reg)}
    (h₀ : s.val (ℓ.env d c t) dst = some (1024+sh))
    (h₁ : s.val (ℓ.env d c t) src = some (paramGeneric + (idx+1)*262144))
    (h₂ : s.val (ℓ.env d c t) mb = some (1024+b))
    {x y z w : Int}
    (h₃ : cs.mapM (fun a => (s.val (ℓ.env d c t) a).map (toInt 32)) = some [64*x,y,z,w]) :
    let i : Instr Reg := .cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false
    (∃ vs r s', Instr.step (ℓ.env d c t) s i vs = some (r,s')) ∧
    (∀ vs r s', Instr.step (ℓ.env d c t) s i vs = some (r,s') →
      s' = s.adv ∧ LoadBox ℓ d c idx sh b r) := by
  dsimp only
  obtain ⟨m, hmap, ht⟩ := hc.maps idx (List.mem_append_left [8] hi)
  have hlookup : (ℓ.env d c t).tmap (paramGeneric + (idx+1)*262144) = some m := by
    change ℓ.maps.lookup (paramGeneric + (idx+1)*262144) = some m
    rw [mapAt_eq hd] at hmap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact hmap
  obtain ⟨hok, hbase⟩ := map_admitted hc.admits hmap
  have halign : m.base % 16 = 0 := by
    by_contra h
    simp [KLaunch.allocLoc, h] at hbase
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp (ht.bytes_some hok halign x y z w (1024+sh))
  have ha' : (1024 + sh) % 128 = 0 := by omega
  have hfoot := ht.footprint hps ha'
  have hcredit := ht.credit hps ha'
  have hshared : (.sp .shared : Win) = .sp .shared ∨ (.sp .shared : Win) = .cluster := Or.inl rfl
  have hdst := locate_shared hd hc hshared c t (by omega : sh < 232448) (by decide) ha
  have hcopies : (ℓ.env d c t).copies s (.sp .shared) (.sp .global) (1024+sh)
      (paramGeneric + (idx+1)*262144) (some m) (.tile [cs]) = some ps := by
    simp [Env.copies, h₃, locate_global hd, hbase, Tmap.align, ht.unpadded hok, ht.2.2, hdst, Tmap.rows, hps, guard]
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (mapM_isSome_of_map h₃)
  have hmb : (ℓ.env d c t).bytes (.sp .shared) 8 8 (1024+b) = some (mbFp c b) :=
    shared_bytes hd hc hshared c t (by omega) (by omega) (by decide) hb
  have rank_zero (n : Nat) (hn : n < 232448) : (ℓ.env d c t).rank (1024+n) = some 0 := by
    have hw : 1024 + n < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
    have hmapa : (ℓ.env d c t).mapa (1024+n) 0 = some (1024+n) := by
      change Front.mapaOf (PTX.vol ℓ.cluster) (1024+n) 0 = _
      simp [Front.mapaOf, hc.cluster, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw]
    unfold Env.rank
    rw [show 32 = 31 + 1 by decide, List.range_succ_eq_map]
    exact List.find?_cons_of_pos (by simp [hmapa])
  have hrd := rank_zero sh (by omega)
  have hrm := rank_zero b (by omega)
  obtain ⟨cp, fl, hpart⟩ : ∃ cp fl, ps.partition (·.1.isSome) = (cp, fl) := ⟨_, _, rfl⟩
  have hperm : (cp ++ fl).Perm ps := by
    have hf := hpart
    rw [List.partition_eq_filter_filter, Prod.mk.injEq] at hf
    rw [← hf.1, ← hf.2]
    exact List.filter_append_perm _ _
  have hreach (n : Nat) (hn : n ∈ cp.filterMap (·.1)) : Reaches m n := by
    obtain ⟨p, hp, hp₁⟩ := List.mem_filterMap.mp hn
    exact ⟨_, _, ps, p, hps, hperm.mem_iff.mp (List.mem_append_left _ hp), hp₁⟩
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (mapM_isSome
    (l := cp.filterMap (·.1)) (f := (ℓ.env d c t).locate (.sp .global) 1) (by
      intro n hn
      have h := hc.inputs idx hi m hmap n (hreach n hn)
      rw [locate_global hd]
      cases he : ℓ.allocLoc 1 n with
      | none => simp [Holds, he] at h
      | some l => rfl))
  have hsrc : ∀ l ∈ ls, ∃ m ∈ mapAt ℓ d idx, ∃ n, Reaches m n ∧ ℓ.allocLoc 1 n = some l := by
    intro l hl
    obtain ⟨n, hn, he⟩ := mapM_mem hls l hl
    exact ⟨m, hmap, n, hreach n hn, (locate_global hd ℓ c t 1 n).symm.trans he⟩
  let loc (p : Option Nat × Nat) := shared c (p.2 - 1024)
  have hloc (p : Option Nat × Nat) (hp : p ∈ ps) :
      (ℓ.env d c t).locate (.sp .shared) 1 p.2 = some (loc p) := by
    obtain ⟨j, hj, he⟩ := List.mem_map.mp (hfoot.mem_iff.mp (List.mem_map_of_mem hp))
    have hj' := List.mem_range.mp hj
    dsimp only [loc]
    rw [← he, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact locate_shared hd hc hshared c t (by omega) (by decide) (Nat.mod_one _)
  have hld : cp.mapM (fun p => (ℓ.env d c t).locate (.sp .shared) 1 p.2) = some (cp.map loc) :=
    mapM_some fun p hp => hloc p (hperm.mem_iff.mp (List.mem_append_left _ hp))
  have hlf : fl.mapM (fun p => (ℓ.env d c t).locate (.sp .shared) 1 p.2) = some (fl.map loc) :=
    mapM_some fun p hp => hloc p (hperm.mem_iff.mp (List.mem_append_right _ hp))
  have hfootprint : (cp.map loc ++ fl.map loc).Perm ((List.range 16384).map fun j => shared c (sh+j)) := by
    rw [← List.map_append]
    refine (hperm.map loc).trans ?_
    simpa only [loc, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_sub_cancel_left]
      using hfoot.map (fun a => shared c (a - 1024))
  let record (v q : Val) : StepOut Loc :=
    ⟨[[.issue .bulkMb]], [[⟨ls,.read .weak (.feed .src) v⟩, ⟨cp.map loc,.copy 0⟩,
      .signal (mbFp c b) (.mb 0 (-16384)) q] ++
        (if (fl.map loc).isEmpty then [] else [⟨fl.map loc,.write .weak 0⟩])]⟩
  have hstep (vm : Option Val) (vs : List (Val × Val)) :
      Instr.step (ℓ.env d c t) s (.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false)
        (vm, vs) =
        match vm, vs with
        | none, [(v,q)] => some (record v q, s.adv)
        | _, _ => none := by
    rcases vm with _ | _ <;> rcases vs with _ | ⟨⟨v,q⟩, _ | ⟨_,_⟩⟩ <;>
      simp [-List.partition_eq_filter_filter, Instr.step, h₀, h₁, h₂, hxs, hlookup, hrd, hrm, route, hcopies, hpart,
        hls, Env.dests, guard, hld, hlf, hmb, hcredit, record]
  refine ⟨⟨(none, [(.num 0, .num 0)]), record (.num 0) (.num 0), s.adv, hstep _ _⟩, ?_⟩
  rintro ⟨vm, vs⟩ r s' h
  rw [hstep] at h
  rcases vm with _ | _ <;> rcases vs with _ | ⟨⟨v,q⟩, _ | ⟨_,_⟩⟩ <;>
    simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, ls, cp.map loc, fl.map loc, v, q, rfl, hfootprint, hsrc⟩

end Lachesis.FA4
