import Proofs.Kit.Realizable.Front.LayoutDecode
import Proofs.Kit.Realizable.Front.Layout
import Proofs.Kit.Realizable.Front.Geometry
import Proofs.Kit.TensorSeparation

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
  obtain ⟨a,ha,u,hg,rfl⟩ := h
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
    have ⟨h1,h2⟩ := shared hn (List.mem_range.mp hb) (List.mem_range.mp hc') hs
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

/-- Destination uniqueness before placement or multicast, through a map the launch places. -/
theorem copies {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {dw sw : Win}
    {dst src a : Nat} {sz : Span Reg} {ps : List (Option Nat × Nat)} (hm : Elements ℓ)
    (h : (ℓ.env d c t).copies s dw sw dst src ((ℓ.env d c t).tmap a) sz = some ps) : (ps.map Prod.snd).Nodup := by
  cases sz with
  | bytes k =>
    simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    rw [List.map_map]
    exact List.nodup_range.map fun _ _ h => Nat.add_left_cancel h
  | tile cs =>
    simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨cs,_,m,hmap,_,_,h⟩ := h
    change ℓ.maps.lookup _ = some m at hmap
    have hw := hm _ (lookup_mem hmap)
    split at h
    · obtain ⟨_,_,h⟩ := (Option.bind_eq_some_iff.mp h)
      exact (tile hw h).1
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,xs,hx,rfl⟩ := h
      rw [List.map_filterMap]
      have eq : (fun p : Option Nat × Nat => (p.1.map (some p.2, ·)).map Prod.snd) = Prod.fst := by
        funext p; cases p.1 <;> rfl
      rw [eq]
      exact (tile hw hx).2

end Lachesis.Realizable.Layout
