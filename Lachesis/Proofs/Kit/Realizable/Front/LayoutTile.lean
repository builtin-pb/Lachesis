import Proofs.Kit.Realizable.Front.LayoutDecode
import Proofs.Kit.Realizable.Front.Layout
import Proofs.Kit.Realizable.Front.Geometry
import Proofs.Kit.TensorSeparation
import Proofs.Kit.TensorRows
import Proofs.Kit.Kit

/-!
# Each tile destination occurs once

Inside the tensor, use the separation of the actual coordinate digits.
On the shared side the high bits select the XOR mask, and row padding
can only increase the stride. A transfer is a sublist of these addresses
even after dropping out-of-bounds coordinates.
-/

namespace Lachesis.Realizable.Layout

open Front Geometry

/-- A rectangular enumeration, with distinct row and column indices. -/
theorem grid {α β γ : Type} {xs : List α} {ys : List β} {f : α → β → γ} {R : γ → γ → Prop}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys, ∀ x' ∈ xs, ∀ y' ∈ ys,
      ¬R (f x y) (f x' y') → x = x' ∧ y = y') :
    (xs.flatMap fun x => ys.map (f x)).Pairwise R := by
  refine List.pairwise_flatMap.mpr ⟨fun x mx => List.pairwise_map.mpr (hy.imp_of_mem ?_), hx.imp_of_mem ?_⟩
  · intro a b ma mb ne
    by_contra h
    exact ne (inj x mx a ma x mx b mb h).2
  · intro a b ma mb ne y my z mz
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp my
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mz
    by_contra h
    exact ne (inj a ma i mi b mb j mj h).1

private theorem samples (n : Axis → Nat) (as : List Axis) :
    let qs := as.foldr (fun a qs => qs.flatMap fun q => (List.range (n a)).map (· :: q)) [[]]
    qs.Nodup ∧ ∀ q ∈ qs, q.length = as.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    refine ⟨grid ih.1 List.nodup_range ?_,?_⟩
    · intro x _ i _ y _ j _ h
      exact And.symm (List.cons.inj (not_not.mp h))
    · intro q h
      obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      simp only [List.length_cons,ih.2 _ hr]

/-- Pair the two actual in-bounds coordinate lists with their axes.
Equal digits recover the samples, as each step is positive. -/
private theorem pair (as : List Axis) (cs : List Int) (q q' : List Nat)
    (hc : cs.length = as.length) (hq : q.length = as.length) (hr : q'.length = as.length)
    (steps : ∀ a ∈ as, 0 < a.step) :
    let xs := ((cs.zip as).zip q).map fun ((c,a),j) => (c + (j * a.step : Nat), a)
    let ys := ((cs.zip as).zip q').map fun ((c,a),j) => (c + (j * a.step : Nat), a)
    (∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 < (p.2.size : Int)) →
    (∀ p ∈ ys, 0 ≤ p.1 ∧ p.1 < (p.2.size : Int)) →
    ∃ ls : List AxisPair, ls.map Prod.fst = as ∧
      (∀ p ∈ ls, p.2.1 < p.1.size ∧ p.2.2 < p.1.size) ∧
      offset ls Prod.fst = (xs.map fun p => p.1.toNat * p.2.stride).sum ∧
      offset ls Prod.snd = (ys.map fun p => p.1.toNat * p.2.stride).sum ∧
      ((∀ p ∈ ls, p.2.1 = p.2.2) → q = q') := by
  induction as generalizing cs q q' with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at hc hq hr
    subst_vars
    exact fun _ _ => ⟨[],rfl,by simp,rfl,rfl,fun _ => rfl⟩
  | cons a as ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      cases q with
      | nil => simp at hq
      | cons i q =>
        cases q' with
        | nil => simp at hr
        | cons j q' =>
          simp only [List.length_cons,Nat.succ.injEq] at hc hq hr
          intro _ _ hx hy
          obtain ⟨ls,he,hi,ho,hp,hinj⟩ := ih cs q q' hc hq hr
            (fun b h => steps b (List.mem_cons_of_mem _ h))
            (fun x h => hx x (List.mem_cons_of_mem _ h)) (fun y h => hy y (List.mem_cons_of_mem _ h))
          let x := c + (i * a.step : Nat)
          let y := c + (j * a.step : Nat)
          have bx : 0 ≤ x ∧ x < a.size := hx _ List.mem_cons_self
          have by' : 0 ≤ y ∧ y < a.size := hy _ List.mem_cons_self
          refine ⟨(a,x.toNat,y.toNat) :: ls,congrArg (a :: ·) he,?_,?_,?_,?_⟩
          · intro p h
            rcases List.mem_cons.mp h with rfl | h
            · dsimp only; omega
            · exact hi p h
          · exact congrArg (x.toNat * a.stride + ·) ho
          · exact congrArg (y.toNat * a.stride + ·) hp
          · intro h
            have hxy : x.toNat = y.toNat := h _ List.mem_cons_self
            have eq : i * a.step = j * a.step := by unfold x y at *; omega
            have hij := Nat.eq_of_mul_eq_mul_right (steps a List.mem_cons_self) eq
            rw [hij, hinj (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem swizzle {m : Tmap} (ok : m.Ok)
    {x y : Nat} (he : x ^^^ x / 128 % (m.span / m.atom) * m.atom = y ^^^ y / 128 % (m.span / m.atom) * m.atom) :
    x = y := by
  have hm := List.contains_iff_mem.mp ok.1
  generalize m.span = span, m.atom = atom at hm he
  have small (z : Nat) : z / 128 % (span / atom) * atom < 128 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;> omega
  have high (z : Nat) : (z ^^^ z / 128 % (span / atom) * atom) >>> 7 = z / 128 := by
    rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (small z),Nat.xor_zero]
  have same := (high x).symm.trans ((congrArg (· >>> 7) he).trans (high y))
  rw [same] at he
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using
    congrArg (· ^^^ y / 128 % (span / atom) * atom) he

private theorem radix {m n k b c : Nat} (hb : b < k) (hc : c < k)
    (he : m * k + b = n * k + c) : m = n ∧ b = c := by
  have h := congrArg (· % k) he
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc] at h
  subst c
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel he),rfl⟩

private theorem shared {sh i j b c n w span : Nat}
    (hn : 0 < n) (hb : b < w) (hc : c < w)
    (he : sh + i / n * max (n * w) span + i % n * w + b =
      sh + j / n * max (n * w) span + j % n * w + c) :
    i = j ∧ b = c := by
  have row (x d : Nat) (hd : d < w) : x % n * w + d < max (n * w) span := by
    have := Nat.mul_le_mul_right w (Nat.mod_lt x hn)
    rw [Nat.succ_mul] at this
    exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  simp only [Nat.add_assoc, Nat.add_left_cancel_iff] at he
  have ⟨hi,hj⟩ := radix (row i b hb) (row j c hc) he
  have ⟨hk,hl⟩ := radix hb hc hj
  exact ⟨by rw [← Nat.mod_add_div i n, ← Nat.mod_add_div j n, hi,hk], hl⟩

/-- Distinct shared addresses, and distinct global addresses among
in-bounds bytes. No injectivity is required of the missing sources. -/
theorem tile {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (hm : ∀ a, m.axes.head? = some a → a.stride ≤ 16)
    (h : m.bytes cs sh = some ps) :
    (ps.map Prod.snd).Nodup ∧ (ps.filterMap Prod.fst).Nodup := by
  simp only [Tmap.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨a,ha,-,-,u,hg,rfl⟩ := h
  generalize cs.modifyHead (· / (m.pack : Int)) = cs at hg ⊢
  have ⟨ok,hc,_⟩ := (Option.guard_eq_some' u).mp hg
  let n (b : Axis) := (b.box + b.step - 1) / b.step
  let qs := m.axes.foldr (fun b qs => qs.flatMap fun q => (List.range (n b)).map (· :: q)) [[]]
  have hs := ok.2.2.2.2
  rw [ha] at hs
  simp only [Option.any_some,decide_eq_true_eq] at hs
  have hn : 0 < n a := by
    have hp := of_decide_eq_true (List.all_eq_true.mp ok.2.1 a (List.mem_of_head? ha))
    simpa [n,hs.1] using hp.2
  have hq : qs.Nodup ∧ ∀ q ∈ qs, q.length = m.axes.length := samples n m.axes
  have hi : qs.zipIdx.Nodup := List.Nodup.of_map Prod.fst (by simpa only [List.zipIdx_map_fst] using hq.1)
  constructor
  · apply List.pairwise_map.mpr
    apply grid hi List.nodup_range
    intro x hx b hb y hy c hc' he
    have hs := swizzle ok (not_not.mp he)
    rw [Tmap.pitch_head ha] at hs
    have ⟨h1,h2⟩ := shared hn (Nat.lt_add_right _ (List.mem_range.mp hb)) (Nat.lt_add_right _ (List.mem_range.mp hc')) hs
    have ex := List.mem_zipIdx_iff_getElem?.mp hx
    have ey := List.mem_zipIdx_iff_getElem?.mp hy
    rw [h1] at ex
    exact ⟨Prod.ext (Option.some.inj (ex.symm.trans ey)) h1,h2⟩
  · apply List.pairwise_filterMap.mpr
    apply grid hi List.nodup_range
    intro x hx b hb y hy c hc' he
    obtain ⟨u,hp⟩ := not_forall.mp he
    obtain ⟨hu,hp⟩ := not_imp.mp hp
    obtain ⟨v,hp⟩ := not_forall.mp hp
    obtain ⟨hv,hp⟩ := not_imp.mp hp
    obtain rfl := not_not.mp hp
    dsimp only at hu hv
    split at hu
    swap
    · cases hu
    rename_i h₁
    split at hv
    swap
    · cases hv
    rename_i h₂
    simp only [Option.map_some,Option.some.injEq] at hu hv
    have ex := List.mem_zipIdx_iff_getElem?.mp hx
    have ey := List.mem_zipIdx_iff_getElem?.mp hy
    obtain ⟨ls,he,inside,ho,hp,recover⟩ := pair m.axes cs x.1 y.1 hc
      (hq.2 _ (List.mem_of_getElem? ex)) (hq.2 _ (List.mem_of_getElem? ey)) ok.step_pos
      (fun p h => by simpa only [decide_eq_true_eq] using List.all_eq_true.mp h₁ p h)
      (fun p h => by simpa only [decide_eq_true_eq] using List.all_eq_true.mp h₂ p h)
    have ⟨hbc,hp'⟩ := separate ok ha (hm a ha) (List.mem_range.mp hb) (List.mem_range.mp hc') ls he inside
      (by rw [ho,hp]; exact Nat.add_left_cancel (n := m.base) (by rw [← Nat.add_assoc,← Nat.add_assoc,hu,hv]))
    have hfst := recover hp'
    have hsnd := hq.1.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp ex).1
      (ex.trans ((congrArg some hfst).trans ey.symm))
    exact ⟨Prod.ext hfst hsnd,hbc⟩

private theorem one_sample (n : Axis → Nat) (as : List Axis) (h1 : ∀ b ∈ as, n b = 1) :
    as.foldr (fun a qs => qs.flatMap fun q => (List.range (n a)).map (· :: q)) [[]] =
      [List.replicate as.length 0] := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldr_cons, ih fun b hb => h1 b (List.mem_cons_of_mem _ hb), h1 a List.mem_cons_self]
    simp [List.replicate_succ]

/-- The shared addresses of a box of one element on each axis past 0: one row of samples. -/
private theorem row {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (h1 : ∀ b ∈ m.axes.tail, b.box = 1) (h : m.bytes cs sh = some ps) :
    ∃ a, m.axes.head? = some a ∧ m.Ok ∧ ps.map Prod.snd =
      (List.range ((a.box + a.step - 1) / a.step)).flatMap fun i => (List.range a.stride).map fun b =>
        let z := sh + i / ((a.box + a.step - 1) / a.step) * m.pitch + i % ((a.box + a.step - 1) / a.step) * (a.stride + m.pad) + b
        z ^^^ z / 128 % (m.span / m.atom) * m.atom := by
  simp only [Tmap.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨a,ha,-,-,u,hg,rfl⟩ := h
  have ⟨ok,_,_⟩ := (Option.guard_eq_some' u).mp hg
  refine ⟨a,ha,ok,?_⟩
  obtain ⟨rest,hr⟩ : ∃ rest, m.axes = a :: rest := by
    cases hx : m.axes with
    | nil => simp [hx] at ha
    | cons b rest => simp only [hx, List.head?_cons, Option.some.injEq] at ha; exact ⟨rest, by rw [ha]⟩
  have hone : ∀ b ∈ rest, (b.box + b.step - 1) / b.step = 1 := by
    intro b hb
    have hbox := h1 b (by rw [hr]; exact hb)
    have hstep := ok.step_pos b (by rw [hr]; exact List.mem_cons_of_mem _ hb)
    rw [hbox, Nat.add_sub_cancel_left, Nat.div_self hstep]
  let qs := m.axes.foldr (fun b qs => qs.flatMap fun q =>
    (List.range ((b.box + b.step - 1) / b.step)).map (· :: q)) [[]]
  have hidx : qs.zipIdx.map Prod.snd = List.range ((a.box + a.step - 1) / a.step) := by
    have hq : qs = (List.range ((a.box + a.step - 1) / a.step)).map (· :: List.replicate rest.length 0) := by
      simp only [qs, hr, List.foldr_cons, one_sample (fun b => (b.box + b.step - 1) / b.step) rest hone]
      simp
    rw [List.zipIdx_map_snd, ← List.range_eq_range', hq, List.length_map, List.length_range]
  rw [← hidx]
  simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, qs]

/-- The shared addresses of rows of one-row boxes (`Tmap.rows`): a tile's of as many rows. -/
theorem rows_shared {m : Tmap} {ps : List (List Int)} {sh : Nat} {out : List (Option Nat × Nat)}
    (h1 : ∀ b ∈ m.axes.tail, b.box = 1) (h : m.rows ps sh = some out) :
    out = [] ∨ ∃ a, m.axes.head? = some a ∧ m.Ok ∧ out.map Prod.snd =
      (List.range (ps.length * ((a.box + a.step - 1) / a.step))).flatMap fun i => (List.range a.stride).map fun b =>
        let n := (a.box + a.step - 1) / a.step
        let z := sh + i / n * max (n * (a.stride + m.pad)) m.span + i % n * (a.stride + m.pad) + b
        z ^^^ z / 128 % (m.span / m.atom) * m.atom := by
  simp only [Tmap.rows,Option.map_eq_some_iff] at h
  obtain ⟨xs,hx,rfl⟩ := h
  have ⟨hlen,hget⟩ := mapM_getElem? hx
  cases ps with
  | nil => left; simp at hlen; simp [hlen]
  | cons p ps' =>
  right
  have h0 := hget 0
  simp only [List.zipIdx_cons, List.getElem?_cons_zero, Option.bind_some, Nat.zero_mul, Nat.add_zero] at h0
  obtain ⟨y0,hy0⟩ : ∃ y, xs[0]? = some y := ⟨_, (List.getElem?_eq_getElem (by simp [hlen])).trans rfl⟩
  obtain ⟨a,ha,ok,-⟩ := row h1 (h0.trans hy0)
  refine ⟨a,ha,ok,?_⟩
  generalize hps : p :: ps' = ps at hlen hget
  let n := (a.box + a.step - 1) / a.step
  have hn : 0 < n := by
    have hs := ok.2.2.2.2
    rw [ha] at hs
    simp only [Option.any_some,decide_eq_true_eq] at hs
    have hp := of_decide_eq_true (List.all_eq_true.mp ok.2.1 a (List.mem_of_head? ha))
    simpa [n,hs.1] using hp.2
  let sw := fun z => z ^^^ z / 128 % (m.span / m.atom) * m.atom
  have hrows : xs.map (List.map Prod.snd) = (List.range ps.length).map fun j =>
      (List.range n).flatMap fun i => (List.range a.stride).map fun b =>
        sw (sh + j * m.pitch + i / n * m.pitch + i % n * (a.stride + m.pad) + b) := by
    apply List.ext_getElem?
    intro j
    have hj := hget j
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hjl : j < ps.length
    · rw [List.getElem?_range hjl]
      rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hjl] at hj
      simp only [Option.map_some, Option.bind_some, Nat.zero_add] at hj
      obtain ⟨y,hy⟩ : ∃ y, xs[j]? = some y := ⟨_, List.getElem?_eq_getElem (by simp [hlen]; omega)⟩
      rw [hy] at hj ⊢
      obtain ⟨a',ha',-,he⟩ := row h1 hj
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      simp only [Option.map_some, he, Nat.add_assoc, sw, n]
    · rw [List.getElem?_eq_none (by simp [hlen]; omega), List.getElem?_eq_none (by simpa using hjl)]
      rfl
  rw [List.map_flatten, hrows, ← List.flatMap_def, ← Tmap.flatMap_range_mul, List.flatMap_assoc, Tmap.pitch_head ha]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  refine List.map_congr_left fun b _ => ?_
  have e1 : (j * n + i) / n = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.add_zero]
  have e2 : (j * n + i) % n = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp only [e1, e2, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_mul, Nat.add_zero, sw, n]

/-- Rows of one-row boxes (`Tmap.rows`) have distinct shared addresses. -/
theorem rows {m : Tmap} {ps : List (List Int)} {sh : Nat} {out : List (Option Nat × Nat)}
    (h1 : ∀ b ∈ m.axes.tail, b.box = 1) (h : m.rows ps sh = some out) : (out.map Prod.snd).Nodup := by
  rcases rows_shared h1 h with rfl | ⟨a,ha,ok,he⟩
  · simp
  rw [he]
  have hn : 0 < (a.box + a.step - 1) / a.step := by
    have hs := ok.2.2.2.2
    rw [ha] at hs
    simp only [Option.any_some,decide_eq_true_eq] at hs
    have hp := of_decide_eq_true (List.all_eq_true.mp ok.2.1 a (List.mem_of_head? ha))
    simpa [hs.1] using hp.2
  apply grid List.nodup_range List.nodup_range
  intro x _ b hb y _ c hc he
  exact shared hn (Nat.lt_add_right _ (List.mem_range.mp hb)) (Nat.lt_add_right _ (List.mem_range.mp hc)) (swizzle ok (not_not.mp he))

/-- Rows of one-row boxes (`Tmap.rows`) at distinct coordinates, all at one axis-0 coordinate, have distinct global
addresses: a byte two boxes share would make them overlap on every axis (`Tmap.boxes_overlap`). -/
theorem rows_global {m : Tmap} {ps : List (List Int)} {sh : Nat} {out : List (Option Nat × Nat)}
    (hm : ∀ a, m.axes.head? = some a → a.stride ≤ 16) (hp : m.Ok → ps.Nodup)
    (h0 : ∀ p ∈ ps, ∀ q ∈ ps, p.head? = q.head?) (h1 : ∀ b ∈ m.axes.tail, b.box = 1) (h : m.rows ps sh = some out) : (out.filterMap Prod.fst).Nodup := by
  simp only [Tmap.rows,Option.map_eq_some_iff] at h
  obtain ⟨xs,hx,rfl⟩ := h
  have ⟨hlen,hget⟩ := mapM_getElem? hx
  rw [List.length_zipIdx] at hlen
  have box (j) (hj : j < xs.length) : m.bytes ps[j] (sh + j * m.pitch) = some xs[j] := by
    have := hget j
    rw [List.getElem?_zipIdx, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj] at this
    simpa using this
  rw [List.filterMap_flatten, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact (tile hm (box j hj)).2
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro j k hj hk hjk g hg hg'
  obtain ⟨⟨o,u⟩,hu,ho⟩ := List.mem_filterMap.mp hg
  obtain ⟨⟨o',u'⟩,hu',ho'⟩ := List.mem_filterMap.mp hg'
  dsimp only at ho ho'
  subst ho ho'
  have ⟨ok,lj⟩ := Tmap.bytes_ok (box j hj)
  have lk := (Tmap.bytes_ok (box k hk)).2
  have same : ps[j] = ps[k] := by
    apply List.ext_getElem?
    intro i
    cases i with
    | zero =>
      rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?]
      exact h0 _ (List.getElem_mem _) _ (List.getElem_mem _)
    | succ i =>
      cases ha : m.axes[i+1]? with
      | none =>
        rw [List.getElem?_eq_none (by simp at ha; omega), List.getElem?_eq_none (by simp at ha; omega)]
      | some a =>
        have hi : i + 1 < m.axes.length := (List.getElem?_eq_some_iff.mp ha).1
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        have hb : a.box = 1 := h1 a (by
          rw [List.mem_iff_getElem?]
          exact ⟨i, by rw [List.getElem?_tail]; exact ha⟩)
        have := Tmap.boxes_overlap (fun a ha => hm a ha) (box j hj) (box k hk) hu hu' ha
          (by rw [List.getElem?_modifyHead_succ]; exact List.getElem?_eq_getElem (by omega))
          (by rw [List.getElem?_modifyHead_succ]; exact List.getElem?_eq_getElem (by omega))
        rw [hb] at this
        exact congrArg some (by omega)
  exact absurd ((hp ok).getElem_inj_iff.mp same) (by omega)

/-- `q` after `p` in an im2col column's order (`Im2col.next`): compared from the last coordinate, the spatial
ones `sp` first. -/
private def After : List (Axis × Int × Int) → List Int → List Int → Prop
  | _ :: sp, x :: p, y :: q => After sp p q ∨ (p = q ∧ x < y)
  | [], n :: _, n' :: _ => n < n'
  | _, _, _ => False

private theorem After.irrefl {sp : List (Axis × Int × Int)} {p : List Int} : ¬After sp p p := by
  induction sp generalizing p with
  | nil => cases p <;> simp [After]
  | cons a sp ih => cases p <;> simp [After, ih]

private theorem After.trans {sp : List (Axis × Int × Int)} {p q r : List Int}
    (h : After sp p q) (h' : After sp q r) : After sp p r := by
  induction sp generalizing p q r with
  | nil =>
    cases p <;> cases q <;> cases r <;> simp only [After] at h h' ⊢
    omega
  | cons a sp ih =>
    cases p <;> cases q <;> cases r <;> simp only [After] at h h' ⊢
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    · exact .inl (ih h h')
    · exact .inl h
    · exact .inl h'
    · exact .inr ⟨rfl, by omega⟩

private theorem After.next : ∀ {sp : List (Axis × Int × Int)} {p : List Int}, (∀ a ∈ sp, 0 < a.1.step) →
    sp.length < p.length → (Im2col.next sp p).length = p.length ∧ After sp p (Im2col.next sp p)
  | [], [], _, hp => absurd hp (by simp)
  | [], n :: p, _, _ => ⟨rfl, by simp [Im2col.next, After]⟩
  | _ :: _, [], _, hp => absurd hp (by simp)
  | (a, lo, hi) :: sp, x :: p, hs, hp => by
    have hstep : 0 < a.step := hs _ List.mem_cons_self
    have ⟨hl, ha⟩ := After.next (sp := sp) (p := p) (fun b hb => hs b (List.mem_cons_of_mem _ hb))
      (by simp at hp; omega)
    simp only [Im2col.next]
    split
    · refine ⟨rfl, ?_⟩
      simp only [After]
      exact .inr ⟨trivial, by omega⟩
    · refine ⟨by simp [hl], ?_⟩
      simp only [After]
      exact .inl ha

private theorem After.iterate {sp : List (Axis × Int × Int)} (hs : ∀ a ∈ sp, 0 < a.1.step) :
    ∀ (k : Nat) {p : List Int}, sp.length < p.length → (List.iterate (Im2col.next sp) p k).Pairwise (After sp)
  | 0, _, _ => List.Pairwise.nil
  | k + 1, p, hp => by
    have later (j : Nat) : ∀ {q}, sp.length < q.length → After sp p q →
        ∀ r ∈ List.iterate (Im2col.next sp) q j, After sp p r := by
      induction j with
      | zero => intro q _ _ r hr; simp [List.iterate] at hr
      | succ j ih =>
        intro q hq hpq r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hpq
        · have ⟨hl, hn⟩ := After.next hs hq
          exact ih (by rw [hl]; exact hq) (hpq.trans hn) r hr
    have ⟨hl, hn⟩ := After.next hs hp
    exact List.Pairwise.cons (later k (by rw [hl]; exact hp) hn) (After.iterate hs k (by rw [hl]; exact hp))

/-- An im2col column without offsets, a store's, has distinct pixels: each base position is after the last. -/
private theorem column_nodup {m : Tmap} {i : Im2col} {cs : List Int} (ok : m.Ok)
    (hc : cs.length = m.axes.length) (hr : 1 < cs.length) : (m.column i cs []).Nodup := by
  have hsp : ∀ a ∈ i.spatial m, 0 < a.1.step := fun a ha =>
    ok.step_pos _ (List.mem_of_mem_tail (List.drop_one ▸ List.mem_of_mem_dropLast (List.of_mem_zip ha).1))
  have hlen : (i.spatial m).length < cs.tail.length := by
    simp only [Im2col.spatial, List.length_zip, List.length_dropLast, List.length_drop, List.length_tail]
    omega
  have nd : (List.iterate (Im2col.next (i.spatial m)) cs.tail i.pixels).Nodup :=
    (After.iterate hsp _ hlen).imp fun {a b} (h : After _ a b) (e : a = b) => After.irrefl (e ▸ h)
  unfold Tmap.column
  refine nd.map ?_
  intro p q e
  simpa using congrArg List.tail e

/-- Destination uniqueness before placement or multicast, through a map the launch places. -/
theorem copies {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {dw sw : Win}
    {dst src a : Nat} {sz : Span Reg} {ps : List (Option Nat × Nat)} (hm : Elements ℓ)
    (h : (ℓ.env d c t).copies s dw sw dst src ((ℓ.env d c t).tmap a) sz = some ps) : (ps.map Prod.snd).Nodup := by
  have eq : (fun p : Option Nat × Nat => (p.1.map (some p.2, ·)).map Prod.snd) = Prod.fst := by
    funext p; cases p.1 <;> rfl
  cases sz with
  | bytes k =>
    simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    rw [List.map_map]
    exact List.nodup_range.map fun _ _ h => Nat.add_left_cancel h
  | tile bs =>
    simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨bs',_,m,hmap,u,hg,h⟩ := h
    change ℓ.maps.lookup _ = some m at hmap
    have hw := hm _ (lookup_mem hmap)
    have one : ∀ cs ys, m.rows [cs] ys = m.bytes cs ys := fun cs ys => by
      cases hb : m.bytes cs ys <;> simp [Tmap.rows,hb]
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      rcases ((Option.guard_eq_some' u).mp hg).2.2 with l | ⟨_,l⟩
      · obtain ⟨cs,rfl⟩ := List.length_eq_one_iff.mp l
        rw [one] at h
        exact (tile hw h).1
      exact rows (by simpa using l) h
    · rename_i off
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,xs,hx,rfl⟩ := h
      rcases ((Option.guard_eq_some' u).mp hg).2.2 with l | ⟨l,_⟩
      · obtain ⟨cs,rfl⟩ := List.length_eq_one_iff.mp l
        rw [one] at hx
        rw [List.map_filterMap,eq]
        exact (tile hw hx).2
      exact (off l).elim
  | im2col cs os =>
    simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨cs,_,os,_,m,hmap,i,_,u,hg,h⟩ := h
    change ℓ.maps.lookup _ = some m at hmap
    have ⟨_,hi,hc,_⟩ := (Option.guard_eq_some' u).mp hg
    have h3 : 3 ≤ m.axes.length := by simp only [Im2col.Ok] at hi; exact hi.1
    have h1 : ∀ b ∈ m.axes.tail, b.box = 1 := by simp only [Im2col.Ok] at hi; simpa using hi.2.2.2.2.2
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      exact rows h1 h
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨u,hg,xs,hx,rfl⟩ := h
      obtain ⟨_,rfl,_⟩ := (Option.guard_eq_some' u).mp hg
      rw [List.map_filterMap,eq]
      refine rows_global (hm _ (lookup_mem hmap)) (fun ok => column_nodup ok hc (by omega)) ?_ h1 hx
      intro p hp q hq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
      rfl

end Lachesis.Realizable.Layout
