import Proofs.Exist.Timeline
import Proofs.Exist.Projection

/-!
# Labelling the accesses of a stage

Names include the original position within a unit. When the stage issues
work, the projection orders its accesses first by issuer, then by the
existing rank tier, then by their original position within that tier.
-/

namespace Lachesis.Exist

open Lachesis.Real
open Realizable (closed)

abbrev Entry (T L : Type) := Name T L × Effect L

namespace Entry

variable {T L : Type} {t : T} {i k j u : Nat}

def owned (t : T) (i k : Nat) (xs : List (Ev L)) : List (Entry T L) :=
  xs.zipIdx.filterMap fun p => (ownStep p.1).map (Name.own t i k p.2,·)

def work (t : T) (i u : Nat) (bs : List (Access L Nat .unit)) : List (Entry T L) :=
  (byTier Prod.fst bs.zipIdx).map fun p => (.unit t i u p.2, effect (unitRead bs) p.1)

def units (t : T) (i : Nat) (us : List (List (Access L Nat .unit))) : List (Entry T L) :=
  us.zipIdx.flatMap fun p => work t i p.2 p.1

def row (t : T) (i : Nat) (r : StepOut L) (k : Nat) : List (Entry T L) :=
  (if k = 0 then units t i r.unit else []) ++ owned t i k (r.own[k]?.getD [])

theorem owned_map (xs : List (Ev L)) : (owned t i k xs).map Prod.snd = xs.filterMap ownStep := by
  conv => rhs; rw [← List.zipIdx_map_fst 0 xs,List.filterMap_map]
  rw [owned,List.map_filterMap]
  apply List.filterMap_congr rfl
  intro p _
  cases h : ownStep p.1 <;> simp [h]

theorem work_map (bs : List (Access L Nat .unit)) : (work t i u bs).map Prod.snd = unitSteps bs := by
  rw [work,unitSteps,byTier,byTier,List.map_map,List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro n _
  conv => rhs; arg 2; arg 2; rw [← List.zipIdx_map_fst 0 bs]
  simp only [List.filter_map,List.map_map,Function.comp_def,id]

theorem units_map (us : List (List (Access L Nat .unit))) :
    (units t i us).map Prod.snd = us.flatMap unitSteps := by
  rw [units,List.map_flatMap]
  conv => rhs; rw [← List.zipIdx_map_fst 0 us,List.flatMap_map]
  exact List.flatMap_congr fun _ _ => work_map _

theorem row_map {r : StepOut L} {es : List (Effect L)}
    (h : (stages r)[k]? = some es) : (row t i r k).map Prod.snd = es := by
  rw [row,List.map_append,owned_map]
  unfold stages at h
  cases hr : r.own with
  | nil => simp [hr] at h
  | cons y ys =>
    rw [hr] at h
    cases k with
    | zero => simpa [units_map] using h
    | succ k =>
      simp only [List.getElem?_cons_succ,List.getElem?_map] at h
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [hw]

theorem owned_mem {xs : List (Ev L)} {x : Entry T L} :
    x ∈ owned t i k xs ↔
      ∃ j a, xs[j]? = some (.acc a) ∧ x = (.own t i k j, effect Empty.elim a) := by
  rw [owned,List.mem_filterMap]
  constructor
  · rintro ⟨⟨y,j⟩,hy,hx⟩
    rw [List.mem_zipIdx_iff_getElem?] at hy
    cases y <;> simp [ownStep] at hx
    exact ⟨_,_,hy,hx.symm⟩
  · rintro ⟨j,a,ha,rfl⟩
    exact ⟨_,mem_zipIdx_of_getElem? ha,rfl⟩

theorem work_mem {bs : List (Access L Nat .unit)} {x : Entry T L} :
    x ∈ work t i u bs ↔
      ∃ j a, bs[j]? = some a ∧ x = (.unit t i u j, effect (unitRead bs) a) := by
  rw [work,List.mem_map]
  constructor
  · rintro ⟨⟨a,j⟩,ha,rfl⟩
    exact ⟨j,a,List.mem_zipIdx_iff_getElem?.mp (mem_byTier.mp ha),rfl⟩
  · rintro ⟨j,a,ha,rfl⟩
    exact ⟨(a,j),mem_byTier.mpr (mem_zipIdx_of_getElem? ha),rfl⟩

theorem units_mem {us : List (List (Access L Nat .unit))} {x : Entry T L} :
    x ∈ units t i us ↔
      ∃ u bs j a, us[u]? = some bs ∧ bs[j]? = some a ∧ x = (.unit t i u j, effect (unitRead bs) a) := by
  rw [units,List.mem_flatMap]
  constructor
  · rintro ⟨⟨bs,u⟩,hu,hx⟩
    obtain ⟨j,a,ha,rfl⟩ := work_mem.mp hx
    exact ⟨u,bs,j,a,List.mem_zipIdx_iff_getElem?.mp hu,ha,rfl⟩
  · rintro ⟨u,bs,j,a,hu,ha,rfl⟩
    exact ⟨_,mem_zipIdx_of_getElem? hu,work_mem.mpr ⟨j,a,ha,rfl⟩⟩

theorem row_mem {r : StepOut L} {x : Entry T L} :
    x ∈ row t i r k ↔
      (k = 0 ∧ ∃ u bs j a, r.unit[u]? = some bs ∧ bs[j]? = some a ∧
        x = (.unit t i u j, effect (unitRead bs) a)) ∨
      ∃ ys j a, r.own[k]? = some ys ∧ ys[j]? = some (.acc a) ∧
        x = (.own t i k j, effect Empty.elim a) := by
  rw [row,List.mem_append,owned_mem]
  apply or_congr
  · split <;> simp [units_mem, *]
  · cases h : r.own[k]? <;> simp

end Entry

namespace Prefix

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} (p : Prefix P) {t : Th} {i k : Nat} {r : StepOut L}

theorem entry {x : Entry Th L} (hr : (p.rs t)[i]? = some r)
    (hx : x ∈ Entry.row t i r k) :
    ∃ e : Node p.rs, e.val = x.1 ∧ Matches p.full e x.2 := by
  rcases Entry.row_mem.mp hx with ⟨rfl,u,bs,j,b,hu,hb,rfl⟩ | ⟨ys,j,a,hy,ha,rfl⟩
  · have hg : Good p.rs (.unit t i u j) := Option.isSome_iff_exists.mpr
      ⟨b,by simp [unitAt,hr,hu,hb]⟩
    exact ⟨⟨_,hg⟩,rfl,p.unit_matches rfl hr hu hb⟩
  · have h : ownAt p.rs t i k j = some (.acc a) := by simp [ownAt,hr,hy,ha]
    have hg : Good p.rs (.own t i k j) := Option.isSome_iff_exists.mpr ⟨_,h⟩
    exact ⟨⟨_,hg⟩,rfl,p.thread_matches rfl h⟩

end Prefix

/-! ## Agreement of the within-stage scan and the position rank

An issuing stage contains only issues. Thus for the scan it suffices to
order the units and their work. Every other stage orders its own accesses
by position, omitting events with no access. -/

namespace Entry

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {p : Prefix P} {t : Th} {i k : Nat}
  {r : StepOut L}

private theorem own_lt_of {j j' : Nat} {x x' : Ev L}
    (key : ∀ n, p.key t i k n = p.key t i k 0)
    (hx : ownAt p.rs t i k j = some x) (hy : ownAt p.rs t i k j' = some x') (lt : j < j') :
    keyRank p.rs p.key (Fintype.equivFin Th) (.own t i k j) <
    keyRank p.rs p.key (Fintype.equivFin Th) (.own t i k j') := by
  have h0 : 0 < S p.rs := by unfold S; omega
  apply (keyRank_lt (Option.isSome_iff_exists.mpr ⟨_,hx⟩) (Option.isSome_iff_exists.mpr ⟨_,hy⟩)).mpr
  have ⟨hk,hj⟩ := bound (ownAt_mem hx)
  have ⟨hk',hj'⟩ := bound (ownAt_mem hy)
  refine .inr ⟨(key j).trans (key j').symm, .inr ⟨rfl,?_⟩⟩
  exact (posN_lt_iff hk hj h0 hk' hj' h0).mpr (.inr ⟨rfl,.inr ⟨rfl,.inl lt⟩⟩)

private theorem unit_lt_of {u u' j j' : Nat} {a b : Access L Nat .unit}
    (key : ∀ n, p.key t i 0 n = p.key t i 0 0)
    (ha : unitAt p.rs t i u j = some a) (hb : unitAt p.rs t i u' j' = some b)
    (lt : u < u' ∨ (u = u' ∧ (tier a < tier b ∨ tier a = tier b ∧ j < j'))) :
    keyRank p.rs p.key (Fintype.equivFin Th) (.unit t i u j) <
    keyRank p.rs p.key (Fintype.equivFin Th) (.unit t i u' j') := by
  have ⟨_,hu,hj,hp⟩ := unit_lt ha
  have ⟨_,hu',hj',_⟩ := unit_lt hb
  rw [keyRank_unit ha,keyRank_unit hb]
  apply rank_lt ((Fintype.equivFin Th) t).isLt hp
  refine .inr ⟨(key u).trans (key u').symm,.inr ⟨rfl,?_⟩⟩
  have h0 : 0 < M p.rs := by omega
  rw [posN_lt_iff h0 hu (digit_lt hj) h0 hu' (digit_lt hj')]
  refine .inr ⟨rfl,.inr ⟨rfl,lt.imp_right (fun ⟨e,h⟩ => ⟨e,?_⟩)⟩⟩
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_lt_add_iff_left]
  exact mix_lt hj h

private theorem own_order (hr : (p.rs t)[i]? = some r)
    (key : ∀ n, p.key t i k n = p.key t i k 0) :
    (owned t i k (r.own[k]?.getD [])).Pairwise fun a b =>
      keyRank p.rs p.key (Fintype.equivFin Th) a.1 < keyRank p.rs p.key (Fintype.equivFin Th) b.1 := by
  cases h : r.own[k]? with
  | none => exact List.Pairwise.nil
  | some ys =>
    rw [Option.getD_some,owned,List.pairwise_filterMap]
    apply (Timeline.zip_order ys).imp_of_mem
    rintro ⟨x,j⟩ ⟨y,j'⟩ hx hy lt a ha b hb
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [List.mem_zipIdx_iff_getElem?] at hx hy
    exact own_lt_of key (x := x) (x' := y) (j := j) (j' := j')
      (by simp [ownAt,hr,h,hx]) (by simp [ownAt,hr,h,hy]) lt

private theorem work_order (hr : (p.rs t)[i]? = some r)
    (key : ∀ n, p.key t i 0 n = p.key t i 0 0)
    {bs : List (Access L Nat .unit)} {u : Nat} (hu : r.unit[u]? = some bs) :
    (work t i u bs).Pairwise fun a b =>
      keyRank p.rs p.key (Fintype.equivFin Th) a.1 < keyRank p.rs p.key (Fintype.equivFin Th) b.1 := by
  have atMem {x : Access L Nat .unit} {j n : Nat}
      (h : (x,j) ∈ bs.zipIdx.filter (fun p => tier p.1 == n)) :
      unitAt p.rs t i u j = some x ∧ tier x = n := by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp h
    rw [List.mem_zipIdx_iff_getElem?] at h1
    exact ⟨by simp [unitAt,hr,hu,h1],eq_of_beq h2⟩
  rw [work,byTier,List.pairwise_map,List.pairwise_flatMap]
  constructor
  · intro n _
    apply ((Timeline.zip_order bs).filter (fun p => tier p.1 == n)).imp_of_mem
    rintro ⟨x,j⟩ ⟨y,j'⟩ hx hy lt
    obtain ⟨h,hx⟩ := atMem hx
    obtain ⟨g,hy⟩ := atMem hy
    exact unit_lt_of key h g (.inr ⟨rfl,.inr ⟨hx.trans hy.symm,lt⟩⟩)
  · apply List.pairwise_lt_range.imp
    rintro a b lt ⟨x,j⟩ mx ⟨y,j'⟩ my
    obtain ⟨h,ex⟩ := atMem mx
    obtain ⟨g,ey⟩ := atMem my
    exact unit_lt_of key h g (.inr ⟨rfl,.inl (by rw [ex,ey]; exact lt)⟩)

private theorem units_order (hr : (p.rs t)[i]? = some r)
    (key : ∀ n, p.key t i 0 n = p.key t i 0 0) :
    (units t i r.unit).Pairwise fun a b =>
      keyRank p.rs p.key (Fintype.equivFin Th) a.1 < keyRank p.rs p.key (Fintype.equivFin Th) b.1 := by
  rw [units,List.pairwise_flatMap]
  constructor
  · rintro ⟨bs,u⟩ hu
    exact work_order hr key (List.mem_zipIdx_iff_getElem?.mp hu)
  · apply (Timeline.zip_order r.unit).imp_of_mem
    rintro ⟨bs,u⟩ ⟨bs',u'⟩ hu hu' lt x hx y hy
    rw [List.mem_zipIdx_iff_getElem?] at hu hu'
    obtain ⟨j,a,h,rfl⟩ := work_mem.mp hx
    obtain ⟨j',b,g,rfl⟩ := work_mem.mp hy
    have h₁ : unitAt p.rs t i u j = some a := by simp [unitAt,hr,hu,h]
    have h₂ : unitAt p.rs t i u' j' = some b := by simp [unitAt,hr,hu',g]
    exact unit_lt_of key h₁ h₂ (.inl lt)

theorem order (hr : (p.rs t)[i]? = some r) (key : ∀ n, p.key t i k n = p.key t i k 0) :
    (row t i r k).Pairwise fun a b =>
      keyRank p.rs p.key (Fintype.equivFin Th) a.1 < keyRank p.rs p.key (Fintype.equivFin Th) b.1 := by
  by_cases h : k = 0 ∧ r.unit ≠ []
  · obtain ⟨rfl,hu⟩ := h
    obtain ⟨c,rest,ho⟩ := (closed (p.run t) r (List.mem_of_getElem? hr)).1 hu
    have empty : owned t i 0 (r.own[0]?.getD []) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨j,b,hb,_⟩ := owned_mem.mp ha
      simp only [ho,List.getElem?_cons_zero,Option.getD_some,List.getElem?_map] at hb
      obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp hb
      contradiction
    rw [row,ite_eq_left rfl,empty,List.append_nil]; exact units_order hr key
  have emp : (if k = 0 then units t i r.unit else []) = [] := by
    split
    · rename_i h₀
      have : r.unit = [] := by by_contra hn; exact h ⟨h₀,hn⟩
      rw [this]; rfl
    · rfl
  rw [row,emp,List.nil_append]
  exact own_order hr key

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
theorem key {x : Entry Th L} (hx : x ∈ row t i r k) (h : ∀ n, p.key t i k n = p.key t i k 0) :
    keyOf p.key x.1 = p.key t i k 0 ∧ ∀ l, x.1 ≠ .init l := by
  rcases row_mem.mp hx with ⟨rfl,u,_,_,_,_,_,rfl⟩ | ⟨_,j,_,_,_,rfl⟩
  · exact ⟨h u,fun _ => by simp⟩
  · exact ⟨h j,fun _ => by simp⟩

end Entry

end Lachesis.Exist
