import Proofs.FA4.Addresses

/-! # A tensor store to O, including clipping at the global boundary -/

namespace Lachesis.FA4

open Lachesis.Front

def StoreBox (ℓ : KLaunch) (d : KDecoded) (c sh i k u : Nat) (r : StepOut Loc) : Prop :=
  ∃ src dst v,
    r = ⟨[[.issue .bulkGroup]], [[⟨src,.read .weak (.feed .src) v⟩, ⟨dst,.copy 0⟩]]⟩ ∧
    (∀ l ∈ src, ∃ j < 16384, l = shared c (sh+j)) ∧
    ∀ l ∈ dst, ∃ n, Output.Writes ℓ d (.o i k u) n ∧ ℓ.allocLoc 1 n = some l

theorem store_box {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    {c t sh i k u : Nat} (hi : i < tiles ℓ) (hk : k < 2) (hu : u < 2)
    (ha : sh % 128 = 0) (hs : sh + 16384 ≤ 232448)
    {s : TState Reg} {dst src : Src Reg} {cs : List (Src Reg)}
    (h₀ : s.val (ℓ.env d c t) src = some (1024+sh))
    (h₁ : s.val (ℓ.env d c t) dst = some (paramGeneric + 2359296))
    (h₂ : cs.mapM (fun a => (s.val (ℓ.env d c t) a).map (toInt 32)) = some (oCoords ℓ i k u)) :
    let op : Instr Reg := .cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false
    (∃ vs r s', Instr.step (ℓ.env d c t) s op vs = some (r,s')) ∧
    (∀ vs r s', Instr.step (ℓ.env d c t) s op vs = some (r,s') →
      s' = s.adv ∧ StoreBox ℓ d c sh i k u r) := by
  dsimp only
  obtain ⟨m, hm, ht⟩ := hc.maps 8 (by simp)
  have hmap : (ℓ.env d c t).tmap (paramGeneric + 2359296) = some m := by
    rw [mapAt_eq hd] at hm
    exact hm
  obtain ⟨hok, hbase⟩ := map_admitted hc.admits hm
  have hal : m.base % 16 = 0 := by
    unfold KLaunch.allocLoc at hbase
    split at hbase
    · assumption
    · simp at hbase
  have hcoords : ∀ z ∈ oCoords ℓ i k u, 0 ≤ z := by
    simp [oCoords, outputCoords, add_nonneg]
  have ends : m.endsWhole ((oCoords ℓ i k u).head?.getD 0) := ht.endsWhole hok (hc.columns m hm) u
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp
    (show (m.bytes (oCoords ℓ i k u) (1024 + sh)).isSome by
      simpa [oCoords, outputCoords] using ht.bytes_some hok hal (u : Int) (256 * query ℓ i + 128 * k)
        (head ℓ i) (batch ℓ i) (1024 + sh))
  have hfoot := ht.footprint hps (show (1024 + sh) % 128 = 0 by omega)
  let cp := ps.filterMap fun (g, a) => g.map (some a, ·)
  have hcopies :
      (ℓ.env d c t).copies s (.sp .global) (.sp .shared) (paramGeneric + 2359296) (1024 + sh) (some m)
        (.tile [cs]) = some cp := by
    have hsh := locate_shared hd hc (Or.inl rfl) c t (by omega : sh < 232448)
      (by decide : 1024 % 128 = 0) ha
    simp [Env.copies, h₂, locate_global hd, hbase, Tmap.align, ht.2.2, hsh, ht.unpadded hok, ends, ite_eq_left hcoords, Tmap.rows, hps, cp, guard]
  have hpair : ∀ p ∈ cp, ∃ a n, p = (some a, n) ∧ (some n, a) ∈ ps := by
    intro p hp
    obtain ⟨⟨g, a⟩, hg, he⟩ := List.mem_filterMap.mp hp
    cases g with
    | none => simp at he
    | some n => exact ⟨a, n, (Option.some.inj he).symm, hg⟩
  have hsome : ∀ p ∈ cp, p.1.isSome := by
    intro p hp
    obtain ⟨a, n, rfl, _⟩ := hpair p hp
    rfl
  have hpartition : cp.partition (·.1.isSome) = (cp, []) := by
    have hfill : cp.filter (not ∘ (·.1.isSome)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [hsome p hp]
    rw [List.partition_eq_filter_filter, List.filter_eq_self.mpr hsome, hfill]
  have hsrc : ∀ a ∈ cp.filterMap (·.1), ∃ j < 16384,
      (ℓ.env d c t).locate (.sp .shared) 1 a = some (shared c (sh + j)) := by
    intro a h
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    obtain ⟨b, n, rfl, hb⟩ := hpair p hp
    have hab : b = a := Option.some.inj he
    subst a
    obtain ⟨j, hj, he⟩ := List.mem_map.mp (hfoot.mem_iff.mp (List.mem_map_of_mem hb))
    rw [List.mem_range] at hj
    change 1024 + sh + j = b at he
    rw [← he, Nat.add_assoc]
    exact ⟨j, hj, locate_shared hd hc (Or.inl rfl) c t (by omega) (by decide) (Nat.mod_one _)⟩
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := (ℓ.env d c t).locate (.sp .shared) 1) (l := cp.filterMap (·.1)) fun a ha => by
      obtain ⟨_, _, he⟩ := hsrc a ha
      simp [he])
  obtain ⟨ld, hld⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := fun p => (ℓ.env d c t).locate (.sp .global) 1 p.2) (l := cp) fun p hp => by
      obtain ⟨a, n, rfl, hn⟩ := hpair p hp
      rw [locate_global hd]
      exact (hc.output m hm).1 n ⟨_, _, _, _, hps, hn, rfl⟩)
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (mapM_isSome_of_map h₂)
  have hstep (v w : Val) :
      Instr.step (ℓ.env d c t) s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false)
        (none, [(v, w)]) = some (⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩, s.adv) := by
    simp [-List.partition_eq_filter_filter, Instr.step, Env.dests, h₀, h₁, hxs, hmap, hcopies, hpartition, hls, hld,
      guard]
  refine ⟨⟨(none, [(.num 0, .num 0)]), _, _, hstep _ _⟩, ?_⟩
  rintro ⟨_ | _, vs⟩ r s' he
  swap
  · simp [Instr.step, h₀, h₁, hxs, hmap, guard] at he
  have hlen : vs.length = 1 := by
    by_contra hn
    simp [Instr.step, Env.dests, h₀, h₁, hxs, guard, hn] at he
  obtain ⟨⟨v, w⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [hstep] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨rfl, ls, ld, v, rfl, ?_, ?_⟩
  · intro l hl
    obtain ⟨a, ha, he⟩ := mapM_mem hls l hl
    obtain ⟨j, hj, hloc⟩ := hsrc a ha
    exact ⟨j, hj, Option.some.inj (he.symm.trans hloc)⟩
  · intro l hl
    obtain ⟨p, hp, he⟩ := mapM_mem hld l hl
    obtain ⟨a, n, rfl, hn⟩ := hpair p hp
    exact ⟨n, ⟨hi, hk, hu, m, hm, _, ps, a, hps, hn⟩, (locate_global hd ℓ c t 1 n).symm.trans he⟩

end Lachesis.FA4
