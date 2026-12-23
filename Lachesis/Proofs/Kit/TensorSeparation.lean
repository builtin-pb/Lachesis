import Model.Syntax

/-! # Distinct boxes in a tensor map -/

namespace Lachesis.Tmap

/-- What the tensor's address or a stride is a multiple of (`Tmap.align`) is a multiple of 16. -/
theorem sixteen {m : Tmap} {n : Nat} (h : n % m.align = 0) : n % 16 = 0 := by
  unfold align at h
  split at h <;> omega

theorem Ok.step_pos {m : Tmap} (ok : m.Ok) (a : Axis) (ha : a ∈ m.axes) : 0 < a.step := by
  have ht := ok.2.2.1
  have hs := ok.2.2.2.2
  cases h : m.axes with
  | nil => simp [h] at ha
  | cons x xs =>
    rw [h] at ha ht hs
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [List.head?_cons, Option.any_some, decide_eq_true_eq] at hs
      exact hs.1.symm ▸ Nat.one_pos
    exact (of_decide_eq_true (List.all_eq_true.mp ht a ha)).1

/-- Axis 0's elements are padded only where 8 of 8 bytes make the box's row. -/
theorem Ok.padding {m : Tmap} {a : Axis} (ok : m.Ok) (ha : m.axes.head? = some a) :
    m.pad = 0 ∨ m.pad = 8 ∧ a.stride = 8 ∧ a.box = 8 := by
  have hs := ok.2.2.2.2
  simp only [ha, Option.any_some, decide_eq_true_eq] at hs
  tauto

/-- A map whose box's row is not of 64 bytes has no padding. -/
theorem Ok.unpadded {m : Tmap} {a : Axis} (ok : m.Ok) (ha : m.axes.head? = some a) (row : a.box * a.stride ≠ 64) :
    m.pad = 0 :=
  (ok.padding ha).resolve_right fun ⟨_, hs, hb⟩ => row (by rw [hs, hb])

/-- A map without padding whose axis 0's stride is even counts its elements one by one. -/
theorem Ok.pack_one {m : Tmap} {a : Axis} (ok : m.Ok) (ha : m.axes.head? = some a) (pad : m.pad = 0)
    (even : 2 ∣ a.stride) : m.pack = 1 := by
  have hs := ok.2.2.2.2
  simp only [ha, Option.any_some, decide_eq_true_eq] at hs
  obtain ⟨h8, hg⟩ : m.pack ∣ 8 ∧ m.pack.gcd a.stride = 1 := by
    rcases hs.2.2.2.2 with h | h
    · exact h.2
    · omega
  have odd : ¬2 ∣ m.pack := fun h => by
    have := Nat.dvd_gcd h even
    rw [hg] at this
    omega
  exact (by decide : ∀ p < 9, p ∣ 8 → ¬2 ∣ p → p = 1) _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h8)) h8 odd

/-- A tile's map is well formed and its coordinates one an axis. -/
theorem bytes_ok {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (h : m.bytes cs sh = some ps) : m.Ok ∧ cs.length = m.axes.length := by
  simp only [Tmap.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,-,-,u,hg,_⟩ := h
  have ⟨ok,hc,_⟩ := (Option.guard_eq_some' u).mp hg
  exact ⟨ok,by simpa using hc⟩

private theorem samples_in_box {as : List Axis} {q : List Nat}
    (hs : ∀ a ∈ as, 0 < a.step)
    (hq : q ∈ as.foldr (fun a qs => qs.flatMap fun q =>
      (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]]) :
    ∃ h : q.length = as.length, ∀ (i : Nat) (hi : i < as.length),
      q[i]'(h ▸ hi) * as[i].step < as[i].box := by
  induction as generalizing q with
  | nil =>
    simp at hq
    subst q
    exact ⟨rfl, fun i hi => nomatch hi⟩
  | cons a as ih =>
    simp only [List.foldr_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨q, hq, j, hj, rfl⟩ := hq
    obtain ⟨hl, h⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hq
    refine ⟨by simp [hl], ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      have hstep := hs a (List.mem_cons_self ..)
      have hj' := (Nat.le_div_iff_mul_le hstep).mp (Nat.succ_le_of_lt hj)
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hj'
      omega
    | succ i =>
      exact h i (by simpa using hi)

/-- Each actual global byte of a copy comes from an in-bounds element of its
box, in axis 0's packs. The address is the sum of the coordinate offsets and a byte within that
element. Padding between elements contributes no byte. -/
theorem byte_digits {m : Tmap} {cs : List Int} {sh : Nat}
    {ps : List (Option Nat × Nat)} {a0 : Axis} {n u : Nat}
    (ha0 : m.axes.head? = some a0) (hb : m.bytes cs sh = some ps) (hn : (some n, u) ∈ ps) :
    m.Ok ∧ ∃ (digits : Fin m.axes.length → Nat) (b : Nat), b < a0.stride ∧
      (∀ i, digits i < (m.axes.get i).size) ∧
      (∀ (i : Fin m.axes.length) {x : Int}, (cs.modifyHead (· / (m.pack : Int)))[i.val]? = some x →
        x ≤ (digits i : Int) ∧ (digits i : Int) < x + ((m.axes.get i).box : Int)) ∧
      n = m.base + ((List.finRange m.axes.length).map fun i => digits i * (m.axes.get i).stride).sum + b := by
  unfold Tmap.bytes at hb
  change m.axes.head?.bind _ = some ps at hb
  rw [Option.bind_eq_some_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb
  have : a = a0 := Option.some.inj (ha.symm.trans ha0)
  subst a
  change Option.bind (guard _) _ = some ps at hb
  rw [Option.bind_eq_some_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  change Option.bind (guard _) _ = some ps at hb
  rw [Option.bind_eq_some_iff] at hb
  obtain ⟨_, hg, hb⟩ := hb
  generalize cs.modifyHead (· / (m.pack : Int)) = cs at hg hb ⊢
  have ⟨hm, hcs⟩ : m.Ok ∧ cs.length = m.axes.length := by
    unfold guard at hg
    split at hg
    · rename_i h
      exact ⟨h.1, h.2.1⟩
    · cases hg
  rw [← Option.some.inj hb] at hn
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hn
  obtain ⟨⟨q, k⟩, hq, b, hb, hpair⟩ := hn
  obtain ⟨hql, hqbox⟩ := samples_in_box hm.step_pos (List.fst_mem_of_mem_zipIdx hq)
  let xs := ((cs.zip m.axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)
  have hn' := congrArg Prod.fst hpair
  change ((if xs.all fun (x, a) => 0 ≤ x ∧ x < a.size then
    some (m.base + (xs.map fun (x, a) => x.toNat * a.stride).sum) else none).map (· + b)) = some n at hn'
  split at hn'
  · rename_i hbounds
    let coord (i : Fin m.axes.length) : Int :=
      cs[i.val]'(by rw [hcs]; exact i.isLt) +
        (q[i.val]'(by rw [hql]; exact i.isLt) * (m.axes.get i).step : Nat)
    have hxs : xs = (List.finRange m.axes.length).map (fun i => (coord i, m.axes.get i)) := by
      apply List.ext_getElem
      · simp [xs, hcs, hql]
      · intro i hi hi'
        simp [xs, coord, List.getElem_zip, List.get_eq_getElem]
    have hcoord (i : Fin m.axes.length) : 0 ≤ coord i ∧ coord i < (m.axes.get i).size := by
      have hi : (coord i, m.axes.get i) ∈ xs := by
        rw [hxs]
        exact List.mem_map_of_mem (List.mem_finRange i)
      simpa using List.all_eq_true.mp hbounds _ hi
    refine ⟨hm, fun i => (coord i).toNat, b, hb, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hlo, hhi⟩ := hcoord i
      exact (Int.toNat_lt hlo).mpr hhi
    · intro i x hx
      have heq := (List.getElem?_eq_some_iff.mp hx).choose_spec
      have hj := hqbox i.val i.isLt
      change q[i.val]'(by rw [hql]; exact i.isLt) * (m.axes.get i).step < (m.axes.get i).box at hj
      dsimp only
      rw [Int.toNat_of_nonneg (hcoord i).1]
      unfold coord
      rw [heq]
      omega
    · rw [hxs, List.map_map] at hn'
      exact (Option.some.inj hn').symm
  · cases hn'

-- Removing the largest axis leaves a remainder smaller than its stride.
private theorem digits_below {ι : Type} {size stride digit : ι → Nat}
    {as : List ι} {b limit : Nat}
    (hb : b < limit) (hbyte : ∀ a ∈ as, b < stride a)
    (hd : ∀ a ∈ as, digit a < size a)
    (hnest : as.Pairwise (fun a c => size c * stride c ≤ stride a))
    (hlimit : ∀ a ∈ as, size a * stride a ≤ limit) :
    (as.map fun a => digit a * stride a).sum + b < limit := by
  induction as generalizing limit with
  | nil => simpa using hb
  | cons a as ih =>
    obtain ⟨ha, hnest⟩ := List.pairwise_cons.mp hnest
    have hbyte' := hbyte a (List.mem_cons_self ..)
    have htail := ih hbyte' (fun c hc => hbyte c (List.mem_cons_of_mem _ hc))
      (fun c hc => hd c (List.mem_cons_of_mem _ hc)) hnest ha
    have hd' : (digit a + 1) * stride a ≤ size a * stride a :=
      Nat.mul_le_mul_right _ (hd a (List.mem_cons_self ..))
    have hlimit' := hlimit a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.one_mul] at hd'
    omega

-- Dividing by the largest stride recovers its digit. Continue after cancelling it.
private theorem digits_eq {ι : Type} {size stride lhs rhs : ι → Nat}
    {as : List ι} {b c : Nat}
    (hb : ∀ a ∈ as, b < stride a) (hc : ∀ a ∈ as, c < stride a)
    (hl : ∀ a ∈ as, lhs a < size a) (hr : ∀ a ∈ as, rhs a < size a)
    (hnest : as.Pairwise (fun a d => size d * stride d ≤ stride a))
    (heq : (as.map fun a => lhs a * stride a).sum + b =
      (as.map fun a => rhs a * stride a).sum + c) :
    (∀ a ∈ as, lhs a = rhs a) ∧ b = c := by
  induction as with
  | nil => simpa using heq
  | cons a as ih =>
    obtain ⟨ha, hnest⟩ := List.pairwise_cons.mp hnest
    have hb' := hb a (List.mem_cons_self ..)
    have hbTail := fun d hd => hb d (List.mem_cons_of_mem a hd)
    have hcTail := fun d hd => hc d (List.mem_cons_of_mem a hd)
    have hlTail := fun d hd => hl d (List.mem_cons_of_mem a hd)
    have hrTail := fun d hd => hr d (List.mem_cons_of_mem a hd)
    have hleft := digits_below hb' hbTail hlTail hnest ha
    have hright := digits_below (hc a (List.mem_cons_self ..)) hcTail hrTail hnest ha
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc] at heq
    have hfirst : lhs a = rhs a := by
      have hdiv := congrArg (· / stride a) heq
      rw [Nat.add_comm (lhs a * stride a), Nat.add_comm (rhs a * stride a),
        Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hleft, Nat.div_eq_of_lt hright, Nat.zero_add, Nat.zero_add] at hdiv
      exact hdiv
    rw [hfirst] at heq
    obtain ⟨hrest, hbyte⟩ := ih hbTail hcTail hlTail hrTail hnest (Nat.add_left_cancel heq)
    exact ⟨fun d hd => (List.mem_cons.mp hd).elim (fun h => h ▸ hfirst) (hrest d), hbyte⟩

private theorem sum_active {ι : Type} {as : List ι} {size stride digit : ι → Nat}
    (hd : ∀ a ∈ as, digit a < size a) :
    ((as.filter (1 < size ·)).map fun a => digit a * stride a).sum =
      (as.map fun a => digit a * stride a).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ht := ih (fun d hd' => hd d (List.mem_cons_of_mem _ hd'))
    by_cases ha : 1 < size a
    · simp [ha, ht]
    · have : digit a = 0 := by
        have := hd a (List.mem_cons_self ..)
        omega
      simp [ha, ht, this]

private theorem address_digits_eq {m : Tmap} {a0 : Axis} {lhs rhs : Fin m.axes.length → Nat} {b c : Nat}
    (hm : m.Ok) (ha0 : m.axes.head? = some a0) (hw : a0.stride ≤ 16)
    (hb : b < a0.stride) (hc : c < a0.stride)
    (hl : ∀ i, lhs i < (m.axes.get i).size) (hr : ∀ i, rhs i < (m.axes.get i).size)
    (heq : ((List.finRange m.axes.length).map fun i => lhs i * (m.axes.get i).stride).sum + b =
      ((List.finRange m.axes.length).map fun i => rhs i * (m.axes.get i).stride).sum + c) :
    lhs = rhs ∧ b = c := by
  let axis := m.axes.get
  let indices := List.finRange m.axes.length
  let active := indices.filter (fun i => 1 < (axis i).size)
  let ordered := active.mergeSort (fun i j => (axis j).stride ≤ (axis i).stride)
  have hperm : ordered.Perm active := List.mergeSort_perm ..
  have haxes : indices.map axis = m.axes := by
    apply List.ext_getElem
    · simp [indices]
    · simp [indices, axis]
  have hactive (j : Fin m.axes.length) : j ∈ ordered ↔ 1 < (axis j).size := by
    simp [hperm.mem_iff, active, indices, List.mem_finRange]
  have hsym : ordered.Pairwise (fun i j =>
      (axis i).size * (axis i).stride ≤ (axis j).stride ∨
      (axis j).size * (axis j).stride ≤ (axis i).stride) := by
    have h := hm.2.2.2.1
    rw [← haxes, List.filter_map, List.pairwise_map] at h
    exact h.perm hperm.symm (fun h => h.symm)
  have horder : ordered.Pairwise (fun i j => (axis j).stride ≤ (axis i).stride) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun i j => decide ((axis j).stride ≤ (axis i).stride))
        (by intro i j k; simp only [decide_eq_true_eq]; omega)
        (by intro i j; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) active)
  have hwidth (j : Fin m.axes.length) (hj' : j ∈ ordered) : a0.stride ≤ (axis j).stride := by
    have hj : axis j ∈ m.axes := List.getElem_mem _
    have hpos : 0 < (axis j).stride :=
      (of_decide_eq_true (List.all_eq_true.mp hm.2.1 _ hj)).1 ((hactive j).mp hj')
    have hhead : a0 ∈ m.axes.head? := by simp [ha0]
    rw [List.eq_cons_of_mem_head? hhead, List.mem_cons] at hj
    rcases hj with hj | hj
    · rw [hj]
    · have hmod := sixteen (of_decide_eq_true (List.all_eq_true.mp hm.2.2.1 _ hj)).2
      omega
  have hnest : ordered.Pairwise (fun i j => (axis j).size * (axis j).stride ≤ (axis i).stride) := by
    refine (hsym.and horder).imp_of_mem (fun {i j} hi _ h => ?_)
    rcases h with ⟨h | h, horder⟩
    · have hpos : 0 < a0.stride := by omega
      have hlt := Nat.mul_lt_mul_of_pos_right ((hactive i).mp hi) (Nat.lt_of_lt_of_le hpos (hwidth i hi))
      simp only [Nat.one_mul] at hlt
      omega
    · exact h
  have hsum (digit : Fin m.axes.length → Nat) (hd : ∀ i, digit i < (axis i).size) :
      (ordered.map fun i => digit i * (axis i).stride).sum =
        (indices.map fun i => digit i * (axis i).stride).sum :=
    (hperm.map _).sum_nat.trans (sum_active (fun i _ => hd i))
  have hordered : (ordered.map fun i => lhs i * (axis i).stride).sum + b =
      (ordered.map fun i => rhs i * (axis i).stride).sum + c := by
    rw [hsum lhs hl, hsum rhs hr]
    exact heq
  obtain ⟨hd, hbyte⟩ := digits_eq (fun j hj => hb.trans_le (hwidth j hj))
    (fun j hj => hc.trans_le (hwidth j hj)) (fun j _ => hl j) (fun j _ => hr j) hnest hordered
  refine ⟨funext fun j => ?_, hbyte⟩
  by_cases hj : j ∈ ordered
  · exact hd j hj
  · have hsize : ¬1 < (m.axes.get j).size := fun h => hj ((hactive j).mpr h)
    have := hl j
    have := hr j
    omega

/-- A shared global byte forces the two sampling boxes to overlap on every axis, axis 0 in packs. The element width fits the map's stride alignment. -/
theorem boxes_overlap {m : Tmap} {cs ds : List Int} {s t : Nat} {ps qs : List (Option Nat × Nat)}
    (hw : ∀ a ∈ m.axes.head?, a.stride ≤ 16)
    (hp : m.bytes cs s = some ps) (hq : m.bytes ds t = some qs)
    {n u v : Nat} (hn : (some n, u) ∈ ps) (hn' : (some n, v) ∈ qs)
    {i : Nat} {a : Axis} {x y : Int} (ha : m.axes[i]? = some a)
    (hx : (cs.modifyHead (· / (m.pack : Int)))[i]? = some x) (hy : (ds.modifyHead (· / (m.pack : Int)))[i]? = some y) :
    x < y + (a.box : Int) ∧ y < x + (a.box : Int) := by
  cases ha0 : m.axes.head? with
  | none => simp [Tmap.bytes, ha0] at hp
  | some a0 =>
    obtain ⟨hm, lhs, b, hb, hl, hleft, hp⟩ := byte_digits ha0 hp hn
    obtain ⟨_, rhs, c, hc, hr, hright, hq⟩ := byte_digits ha0 hq hn'
    have haddr := hp.symm.trans hq
    simp only [Nat.add_assoc] at haddr
    have hw' := hw a0 (by simp [ha0])
    obtain ⟨hd, _⟩ := address_digits_eq hm ha0 hw' hb hc hl hr (Nat.add_left_cancel haddr)
    obtain ⟨hi, hai⟩ := List.getElem?_eq_some_iff.mp ha
    let j : Fin m.axes.length := ⟨i, hi⟩
    have haj : m.axes.get j = a := hai
    have hxl := hleft j hx
    have hyr := hright j hy
    rw [haj, hd] at hxl
    rw [haj] at hyr
    omega

end Lachesis.Tmap
