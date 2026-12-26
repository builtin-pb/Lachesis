import Kernels.MegaMoeEightGpus.SValid
import Kernels.MegaMoeEightGpus.Spots
import Proofs.Kit.Copy

/-! # The copies through maps have their step -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- One past a map's last byte, from its base. -/
def _root_.Lachesis.Tmap.extent (m : Tmap) : Nat := (m.axes.map fun a => (a.size - 1) * a.stride).sum + ((m.axes.head?.map (·.stride)).getD 0)

theorem ext_sum : ∀ {axes : List Axis} {cs : List Int} {q : List Nat}, (((cs.zip axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)).all (fun ((x : Int), (a : Axis)) => 0 ≤ x ∧ x < a.size) = true →
    ((((cs.zip axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)).map fun ((x : Int), (a : Axis)) => x.toNat * a.stride).sum ≤ (axes.map fun a => (a.size - 1) * a.stride).sum
  | [], cs, q, _ => by simp
  | a :: axes, [], q, _ => by simp
  | a :: axes, c :: cs, [], _ => by simp
  | a :: axes, c :: cs, j :: q, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (ext_sum h.2)
    have := h.1; omega

/-- A tile's bytes in the device's memory lie in its map's extent. -/
theorem tile_ext {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) : ∀ p ∈ ps, ∀ g, p.1 = some g → m.base ≤ g ∧ g < m.base + m.extent := by
  unfold Tmap.bytes at h
  cases ha : m.axes with
  | nil => simp [ha] at h
  | cons a axes =>
    have hhead : m.axes.head? = some a := by simp [ha]
    simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro p hp g hg
    obtain ⟨⟨q, i⟩, h1, h2⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
    rw [List.mem_range] at h3
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨g0, h4, rfl⟩ := hg
    split at h4
    · rename_i hall
      cases h4
      have h5 := ext_sum hall
      unfold Tmap.extent
      rw [ha] at h5 ⊢
      have h6 := Nat.add_lt_add_of_le_of_lt h5 h3
      refine ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), ?_⟩
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left h6 _
    · cases h4

/-- What a copy through a map asks of the map itself: its elements are bytes, or sixteen of four bits with as much padding behind them. -/
structure MapOk (k : KLaunch) (m : Tmap) : Prop where
  ok : m.Ok
  im : m.im2col = none
  kind : m.pad = 0 ∧ m.pack = 1 ∨ m.pad = 8 ∧ m.pack = 16
  base : m.base % 16 = 0
  tail : ∀ a ∈ m.axes.tail, a.stride % 16 = 0
  room : ∃ q n, k.Buffer q n ∧ q ≤ m.base ∧ m.base + m.extent ≤ q + n ∧ 16 ≤ m.extent
  loc : (k.allocLoc m.align m.base).isSome

/-- The first coordinate's bytes are a multiple of 16; and it is one of 128 where the elements are of four bits. -/
def startOk (m : Tmap) (c : Nat) : Prop := (∀ a ∈ m.axes.head?, 16 ∣ c * a.stride) ∧ (m.pack = 16 → 128 ∣ c)

theorem toInt_dvd {c s : Nat} (h : 16 ∣ c * s) (hs : s ∣ 16) : (16 : Int) ∣ toInt 32 c * s := by
  have h1 : (16 : Int) ∣ ((c % 2 ^ 32 : Nat) : Int) * s := by
    have : 16 ∣ c % 2 ^ 32 * s := by
      obtain ⟨q, hq⟩ := hs
      have h2 : 2 ^ 32 = 16 * 2 ^ 28 := by decide
      have h3 := Nat.div_add_mod c (2 ^ 32)
      have h4 : c * s = 16 * (2 ^ 28 * (c / 2 ^ 32) * s) + c % 2 ^ 32 * s := by
        calc c * s = (2 ^ 32 * (c / 2 ^ 32) + c % 2 ^ 32) * s := by rw [h3]
          _ = _ := by rw [h2]; ring
      rw [h4] at h
      exact (Nat.dvd_add_right (Nat.dvd_mul_right ..)).1 h
    exact_mod_cast this
  unfold toInt
  split
  · exact h1
  · rw [Int.sub_mul]
    refine Int.dvd_sub h1 ?_
    refine Dvd.dvd.mul_right ?_ _
    exact ⟨2 ^ 28, by norm_num⟩

theorem sum_dvd : ∀ {axes : List Axis} {cs : List Int}, (∀ a ∈ axes, a.stride % 16 = 0) → (16 : Int) ∣ ((cs.zip axes).map fun (c, a) => c * a.stride).sum
  | [], cs, _ => by simp
  | a :: axes, [], _ => by simp
  | a :: axes, c :: cs, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    refine Int.dvd_add ?_ (sum_dvd fun b hb => h b (.tail _ hb))
    exact Dvd.dvd.mul_left (by exact_mod_cast Nat.dvd_of_mod_eq_zero (h a (.head _))) _

theorem toInt_128 {c : Nat} (h : 128 ∣ c) : (128 : Int) ∣ toInt 32 c := by
  unfold toInt; split <;> omega

theorem tile_some {k : KLaunch} {m : Tmap} (H : MapOk k m) {c : Nat} {cs : List Nat} {sh : Nat} (hl : (c :: cs).length = m.axes.length) (hc : startOk m c) (hs : ∀ a ∈ m.axes.head?, a.stride ∣ 16) : ∃ ps, m.bytes ((c :: cs).map (toInt 32)) sh = some ps := by
  unfold Tmap.bytes
  cases ha : m.axes with
  | nil => rw [ha] at hl; cases hl
  | cons a axes =>
    have hhead : m.axes.head? = some a := by simp [ha]
    have g1 : guard ((List.map (toInt 32) (c :: cs)).headD 0 % (m.pack : Int) = 0 ∧ (m.pad = 0 ∨ (List.map (toInt 32) (c :: cs)).headD 0 % 128 = 0)) = (some () : Option Unit) := guard_iff.2 (by
      rcases H.kind with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [h2]; simp, .inl h1⟩
      · have := toInt_128 (hc.2 h2)
        rw [h2]; simp only [List.map_cons, List.headD_cons]; exact ⟨by omega, .inr (by omega)⟩)
    have e1 : (16 : Int) ∣ toInt 32 c / (m.pack : Int) * a.stride := by
      rcases H.kind with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]; simpa using toInt_dvd (hc.1 a hhead) (hs a hhead)
      · obtain ⟨z, hz⟩ := toInt_128 (hc.2 h2)
        rw [h2, hz, show ((128 : Int) * z) / ((16 : Nat) : Int) = 8 * z by omega]
        have hst : a.stride = 8 := by
          have h3 := H.ok.2.2.2.2
          rw [hhead, Option.any_some, decide_eq_true_eq] at h3
          obtain ⟨-, -, -, -, h4⟩ := h3
          rcases h4 with ⟨-, h5, -⟩ | ⟨-, -, h5, -⟩
          · rw [h2] at h5; omega
          · exact h5
        rw [hst]; exact ⟨4 * z, by push_cast; ring⟩
    have e : (16 : Int) ∣ (m.base : Int) + (((toInt 32 c / (m.pack : Int) :: cs.map (toInt 32)).zip (a :: axes)).map fun (c, a) => c * a.stride).sum := by
      refine Int.dvd_add (by exact_mod_cast Nat.dvd_of_mod_eq_zero H.base) ?_
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      exact Int.dvd_add e1 (sum_dvd fun b hb => H.tail b (by rw [ha]; exact hb))
    have hm : (List.map (toInt 32) (c :: cs)).modifyHead (· / (m.pack : Int)) = toInt 32 c / (m.pack : Int) :: cs.map (toInt 32) := rfl
    have g2 : guard (m.Ok ∧ (toInt 32 c / (m.pack : Int) :: cs.map (toInt 32)).length = (a :: axes).length ∧ ((m.base : Int) + (((toInt 32 c / (m.pack : Int) :: cs.map (toInt 32)).zip (a :: axes)).map fun (c, a) => c * a.stride).sum) % 16 = 0) = (some () : Option Unit) :=
      guard_iff.2 ⟨H.ok, by rw [ha] at hl; simpa using hl, Int.emod_eq_zero_of_dvd e⟩
    simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [g1, Option.bind_some, hm, g2]
    exact ⟨_, rfl⟩

variable {k : Job} {C : Calls}

/-- The tensors' allocations. -/
theorem arr_room (h : Setup k C) (x : Arr) : k.ℓ.Buffer (x.addr k.g) (x.size k.rows) ∧ 16 ∣ x.addr k.g := by
  have ht := congrArg (·[8 + x.nth]?) h.host.tensors
  have key : (arrs.map (Arr.size k.rows))[x.nth]? = some (x.size k.rows) := by cases x <;> rfl
  rw [List.getElem?_append_right (by simp)] at ht
  simp only [List.getElem?_map, List.length_replicate, Nat.add_sub_cancel_left] at ht
  rw [List.getElem?_map] at key
  rw [key] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  have ha : x.addr k.g = B.base := by unfold Arr.addr base; rw [hB]; rfl
  exact ⟨⟨B, List.mem_of_getElem? hB, by omega, by omega⟩, h.host.aligned x⟩

theorem line_extent {b w l s x : Nat} (hw : 0 < w) (hl : 0 < l) : (lineMap b w l s x).extent = w * l := by
  change (w - 1) * 1 + ((l - 1) * w + 0) + 1 = w * l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hw
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hl
  simp only [Nat.zero_add, Nat.add_sub_cancel]; ring
theorem scale_extent {b l c x : Nat} (h : 0 < l) (h' : 0 < c) : (scaleMap b l c x).extent = 4 * l * c := by
  change (l - 1) * 4 + ((c - 1) * (4 * l) + 0) + 4 = 4 * l * c
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h'
  simp only [Nat.zero_add, Nat.add_sub_cancel]; ring

/-- A map is in order where it lies in an allocation: the launch is admitted, so its form is. -/
theorem map_ok (h : Setup k C) {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g)) (im : m.im2col = none) (kind : m.pad = 0 ∧ m.pack = 1 ∨ m.pad = 8 ∧ m.pack = 16) (hb : m.base % 16 = 0) (ht : (m.axes.tail.all fun a => Nat.beq (a.stride % 16) 0) = true)
    {q z : Nat} (hB : k.ℓ.Buffer q z) (h1 : q ≤ m.base) (h2 : m.base + m.extent ≤ q + z) (h3 : 16 ≤ m.extent) : MapOk k.ℓ m := by
  obtain ⟨o, -, l⟩ := h.admits.maps _ (h.host.maps.mem_iff.2 hm)
  exact ⟨o, im, kind, hb, fun a ha => by have := List.all_eq_true.1 ht a ha; rwa [Nat.beq_eq] at this, ⟨q, z, hB, h1, h2, h3⟩, l⟩

/-- **Every map of the launch is in order.** -/
theorem placed_ok (W : World k C) {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g)) : MapOk k.ℓ m ∧ (∀ a ∈ m.axes.head?, a.stride ∣ 16) := by
  obtain ⟨hB, -, h128⟩ := buf_room W W.set.gpu
  have hsz : At.size = 3699186432 := rfl
  have hA := arr_room W.set
  have line : ∀ {off w l s x : Nat}, m = lineMap (C.buffer k.r k.r + off) w l s x → off % 16 = 0 → w % 16 = 0 → 0 < w → 0 < l → off + w * l ≤ At.size → 16 ≤ w * l → MapOk k.ℓ m ∧ (∀ a ∈ m.axes.head?, a.stride ∣ 16) := by
    rintro off w l s x rfl h1 h2 h3 h4 h5 h6
    refine ⟨map_ok W.set hm rfl (.inl ⟨rfl, rfl⟩) ?_ ?_ hB ?_ ?_ ?_, fun a ha => by cases ha; exact one_dvd _⟩
    · change (C.buffer k.r k.r + off) % 16 = 0; omega
    · change (Nat.beq (w % 16) 0 && true) = true; rw [h2]; rfl
    · exact Nat.le_add_right ..
    · rw [line_extent h3 h4]; change C.buffer k.r k.r + off + w * l ≤ _; omega
    · rw [line_extent h3 h4]; exact h6
  have scale : ∀ {b l c x q z : Nat}, m = scaleMap b l c x → b % 16 = 0 → 4 * l % 16 = 0 → 0 < l → 0 < c → k.ℓ.Buffer q z → q ≤ b → b + 4 * l * c ≤ q + z → 16 ≤ 4 * l * c → MapOk k.ℓ m ∧ (∀ a ∈ m.axes.head?, a.stride ∣ 16) := by
    rintro b l c x q z rfl h1 h2 h3 h4 hB h5 h6 h7
    refine ⟨map_ok W.set hm rfl (.inl ⟨rfl, rfl⟩) h1 ?_ hB h5 ?_ ?_, fun a ha => by cases ha; exact ⟨4, rfl⟩⟩
    · change (Nat.beq (4 * l % 16) 0 && true) = true; rw [h2]; rfl
    · rw [scale_extent h3 h4]; exact h6
    · rw [scale_extent h3 h4]; exact h7
  have weights : ∀ {x : Arr}, m.base = x.addr k.g → m.im2col = none → (m.pad = 0 ∧ m.pack = 1 ∨ m.pad = 8 ∧ m.pack = 16) → (m.axes.tail.all fun a => Nat.beq (a.stride % 16) 0) = true → m.extent ≤ x.size k.rows → 16 ≤ m.extent → (∀ a ∈ m.axes.head?, a.stride ∣ 16) → MapOk k.ℓ m ∧ (∀ a ∈ m.axes.head?, a.stride ∣ 16) := fun {x} h1 h2 h3 h4 h5 h6 h7 =>
    ⟨map_ok W.set hm h2 h3 (by rw [h1]; exact Nat.mod_eq_zero_of_dvd (hA x).2) h4 (hA x).1 h1.ge (by rw [h1]; omega) h6, h7⟩
  have se : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (sharedMap b n m).extent = n * m ∧ ((sharedMap b n m).axes.tail.all fun a => Nat.beq (a.stride % 16) 0) = true := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (sharedMap 0 _ _).extent = _ ∧ ((sharedMap 0 _ _).axes.tail.all _) = true; decide +kernel)
  have ee : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (expertMap b n m).extent = 48 * n * m / 2 ∧ ((expertMap b n m).axes.tail.all fun a => Nat.beq (a.stride % 16) 0) = true := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (expertMap 0 _ _).extent = _ ∧ ((expertMap 0 _ _).axes.tail.all _) = true; decide +kernel)
  have sc : ∀ {x : Arr} {l c z : Nat}, m = scaleMap (x.addr k.g) l c z → 4 * l % 16 = 0 → 0 < l → 0 < c → 4 * l * c ≤ x.size k.rows → 16 ≤ 4 * l * c → MapOk k.ℓ m ∧ (∀ a ∈ m.axes.head?, a.stride ∣ 16) := fun {x l c z} e h1 h2 h3 h4 h5 =>
    scale e (Nat.mod_eq_zero_of_dvd (hA x).2) h1 h2 h3 (hA x).1 le_rfl (by omega) h5
  have rs : ∀ {off l c z : Nat}, m = scaleMap (C.buffer k.r k.r + off) l c z → off % 16 = 0 → 4 * l % 16 = 0 → 0 < l → 0 < c → off + 4 * l * c ≤ At.size → 16 ≤ 4 * l * c → MapOk k.ℓ m ∧ (∀ a ∈ m.axes.head?, a.stride ∣ 16) := fun {off l c z} e h0 h1 h2 h3 h4 h5 =>
    scale e (by omega) h1 h2 h3 hB (by omega) (by omega) h5
  have h := hm
  unfold placed at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨m', i⟩, h1, h2⟩ := List.mem_map.1 h
    have h2 : m' = m := (Prod.mk.inj h2).2
    subst h2
    have h1 := List.fst_mem_of_mem_zipIdx h1
    simp only [eighteen, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact line e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨a1, a2⟩ := ee (Arr.addr k.g .first) 6144 7168 (.inl ⟨rfl, rfl⟩)
      subst e; exact weights (x := .first) rfl rfl (.inr ⟨rfl, rfl⟩) a2 (by rw [a1]; exact le_rfl) (by rw [a1]; decide) (fun a ha => by cases ha; exact ⟨2, rfl⟩)
    · exact sc (x := .firstScale) e (by decide) (by decide) (by decide) (by change _ ≤ 48 * 6144 * 7168 / 32; decide) (by decide)
    · exact line e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact line e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨a1, a2⟩ := ee (Arr.addr k.g .second) 7168 3072 (.inr ⟨rfl, rfl⟩)
      subst e; exact weights (x := .second) rfl rfl (.inr ⟨rfl, rfl⟩) a2 (by rw [a1]; exact le_rfl) (by rw [a1]; decide) (fun a ha => by cases ha; exact ⟨2, rfl⟩)
    · exact sc (x := .secondScale) e (by decide) (by decide) (by decide) (by change _ ≤ 48 * 7168 * 3072 / 32; decide) (by decide)
    · exact line e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨a1, a2⟩ := se (Arr.addr k.g .sharedFirst) 6144 7168 (.inl ⟨rfl, rfl⟩)
      subst e; exact weights (x := .sharedFirst) rfl rfl (.inl ⟨rfl, rfl⟩) a2 (by rw [a1]; exact le_rfl) (by rw [a1]; decide) (fun a ha => by cases ha; exact ⟨16, rfl⟩)
    · exact sc (x := .sharedFirstScale) e (by decide) (by decide) (by decide) (by change _ ≤ 6144 * 7168 / 32; decide) (by decide)
    · exact line e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact line e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨a1, a2⟩ := se (Arr.addr k.g .sharedSecond) 7168 3072 (.inr ⟨rfl, rfl⟩)
      subst e; exact weights (x := .sharedSecond) rfl rfl (.inl ⟨rfl, rfl⟩) a2 (by rw [a1]; exact le_rfl) (by rw [a1]; decide) (fun a ha => by cases ha; exact ⟨16, rfl⟩)
    · exact sc (x := .sharedSecondScale) e (by decide) (by decide) (by decide) (by change _ ≤ 7168 * 3072 / 32; decide) (by decide)
  · obtain ⟨⟨o, m'⟩, h1, h2⟩ := List.mem_map.1 h
    have h2 : m' = m := (Prod.mk.inj h2).2
    subst h2
    unfold low at h1
    obtain ⟨⟨⟨off, w, l⟩, t⟩, h3, h4⟩ := List.mem_flatMap.1 h1
    obtain ⟨q, -, h6⟩ := List.mem_map.1 h4
    have h6 : lineMap (C.buffer k.r k.r + off) w l 128 (8 * (q + 1)) = m' := (Prod.mk.inj h6).2
    have h7 := List.fst_mem_of_mem_zipIdx h3
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h7
    rcases h7 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact line h6.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
end Lachesis.MegaMoeEightGpus
