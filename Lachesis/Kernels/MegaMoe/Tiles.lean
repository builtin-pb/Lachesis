import Kernels.MegaMoe.Out
import Kernels.MegaMoe.Spots
import Proofs.Kit.Copy

/-! # The copies through maps have their step -/

namespace Lachesis.MegaMoe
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

/-- What a copy through a map asks of the map itself. -/
structure MapOk (k : KLaunch) (m : Tmap) : Prop where
  ok : m.Ok
  im : m.im2col = none
  pad : m.pad = 0
  pack : m.pack = 1
  base : m.base % 16 = 0
  tail : ∀ a ∈ m.axes.tail, a.stride % 16 = 0
  room : ∃ q n, k.Buffer q n ∧ q ≤ m.base ∧ m.base + m.extent ≤ q + n ∧ 16 ≤ m.extent

/-- The first coordinate's bytes are a multiple of 16. -/
def startOk (m : Tmap) (c : Nat) : Prop := ∀ a ∈ m.axes.head?, 16 ∣ c * a.stride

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

theorem tile_some {k : KLaunch} {m : Tmap} (H : MapOk k m) {c : Nat} {cs : List Nat} {sh : Nat} (hl : (c :: cs).length = m.axes.length) (hc : startOk m c) (hs : ∀ a ∈ m.axes.head?, a.stride ∣ 16) : ∃ ps, m.bytes ((c :: cs).map (toInt 32)) sh = some ps := by
  unfold Tmap.bytes
  cases ha : m.axes with
  | nil => rw [ha] at hl; cases hl
  | cons a axes =>
    have hhead : m.axes.head? = some a := by simp [ha]
    have e : (16 : Int) ∣ (m.base : Int) + ((((c :: cs).map (toInt 32)).zip (a :: axes)).map fun (c, a) => c * a.stride).sum := by
      refine Int.dvd_add (by exact_mod_cast Nat.dvd_of_mod_eq_zero H.base) ?_
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons]
      refine Int.dvd_add (toInt_dvd (hc a hhead) (hs a hhead)) (sum_dvd fun b hb => H.tail b (by rw [ha]; exact hb))
    have hm : (List.map (toInt 32) (c :: cs)).modifyHead (· / (m.pack : Int)) = (c :: cs).map (toInt 32) := by rw [H.pack]; simp
    have g1 : guard ((List.map (toInt 32) (c :: cs)).headD 0 % (m.pack : Int) = 0 ∧ (m.pad = 0 ∨ (List.map (toInt 32) (c :: cs)).headD 0 % 128 = 0)) = (some () : Option Unit) := guard_iff.2 ⟨by rw [H.pack]; simp, .inl H.pad⟩
    have g2 : guard (m.Ok ∧ (List.map (toInt 32) (c :: cs)).length = (a :: axes).length ∧ ((m.base : Int) + ((((c :: cs).map (toInt 32)).zip (a :: axes)).map fun (c, a) => c * a.stride).sum) % 16 = 0) = (some () : Option Unit) :=
      guard_iff.2 ⟨H.ok, by rw [List.length_map, hl, ha], Int.emod_eq_zero_of_dvd e⟩
    simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [g1, Option.bind_some, hm, g2]
    exact ⟨_, rfl⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The tensors' allocations. -/
theorem arr_room (h : Setup k d C) (x : Arr) : k.Buffer (x.addr k) (x.size k) ∧ 16 ∣ x.addr k := by
  have ht := congrArg (·[x.nth]?) h.host.tensors
  have key : ([Arr.buffer, .output, .first, .firstScale, .second, .secondScale].map (Arr.size k))[x.nth]? = some (x.size k) := by cases x <;> rfl
  simp only [List.getElem?_map] at ht
  rw [List.getElem?_map] at key
  rw [key] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  have ha : x.addr k = B.base := by unfold Arr.addr; rw [hB]; rfl
  exact ⟨⟨B, List.mem_of_getElem? hB, by omega, by omega⟩, h.host.aligned x⟩

theorem pool_form {span box base : Nat} (hs : (span, box) ∈ [(128, 120), (64, 40), (128, 8), (128, 16), (128, 24), (128, 32), (128, 40), (128, 48), (128, 56), (128, 64), (128, 72), (128, 80), (128, 88), (128, 96), (128, 104), (128, 112)]) : (poolMap span base box).Ok := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (change (poolMap _ 0 _).Ok; decide +kernel)
theorem pool_extent (span base box : Nat) : (poolMap span base box).extent = 43253760 := by
  change (poolMap 0 0 0).extent = 43253760; decide +kernel
theorem scale_form {rows cols box base : Nat} (hs : (rows, cols, box) ∈ [(168960, 16, 256), (4096, 256, 128), (2048, 256, 128)]) : (scaleMap base rows cols box).Ok := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (change (scaleMap 0 _ _ _).Ok; decide +kernel)
theorem scale_extent {rows cols box base : Nat} (h : 0 < rows) (h' : 0 < cols) : (scaleMap base rows cols box).extent = 4 * rows * cols := by
  change (rows - 1) * 4 + ((cols - 1) * (4 * rows) + 0) + 4 = 4 * rows * cols
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h'
  simp only [Nat.zero_add, Nat.add_sub_cancel]; ring
theorem matrix_form {n base : Nat} (H : Bool) (hs : n = 4096 ∨ n = 2048) : (matrixMap H base n).Ok := by
  rcases hs with rfl | rfl <;> cases H <;> (change (matrixMap _ 0 _).Ok; decide +kernel)
theorem matrix_extent {n base : Nat} (H : Bool) (hs : n = 4096 ∨ n = 2048) : (matrixMap H base n).extent = 16 * n * 2048 := by
  rcases hs with rfl | rfl <;> cases H <;> (change (matrixMap _ 0 _).extent = _; decide +kernel)

theorem pool_ok (h : Setup k d C) {span off box : Nat} (hs : (span, box) ∈ [(128, 120), (64, 40), (128, 8), (128, 16), (128, 24), (128, 32), (128, 40), (128, 48), (128, 56), (128, 64), (128, 72), (128, 80), (128, 88), (128, 96), (128, 104), (128, 112)]) (ho : off % 16 = 0) (ho' : off + 43253760 ≤ 371311872) : MapOk k (poolMap span (Arr.addr k .buffer + off) box) := by
  obtain ⟨hB, q, hq⟩ := arr_room h .buffer
  refine ⟨pool_form hs, rfl, rfl, rfl, ?_, ?_, _, _, hB, ?_, ?_, ?_⟩
  · change (Arr.addr k .buffer + off) % 16 = 0; omega
  · intro a ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨21120, 2048, box, 1⟩ : Axis)] from ha); change 2048 % 16 = 0; decide
  · exact Nat.le_add_right ..
  · rw [pool_extent]; change Arr.addr k .buffer + off + 43253760 ≤ Arr.addr k .buffer + 371311872; omega
  · rw [pool_extent]; decide
theorem scale_ok (h : Setup k d C) {x : Arr} {off rows cols box : Nat} (hs : (rows, cols, box) ∈ [(168960, 16, 256), (4096, 256, 128), (2048, 256, 128)]) (ho : off % 16 = 0) (hsz : off + 4 * rows * cols ≤ x.size k) : MapOk k (scaleMap (Arr.addr k x + off) rows cols box) := by
  obtain ⟨hB, q, hq⟩ := arr_room h x
  have h0 : 0 < rows ∧ 0 < cols ∧ 4 * rows % 16 = 0 ∧ 16 ≤ 4 * rows * cols := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  refine ⟨scale_form hs, rfl, rfl, rfl, ?_, ?_, _, _, hB, ?_, ?_, ?_⟩
  · change (Arr.addr k x + off) % 16 = 0; omega
  · intro a ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨cols, 4 * rows, 1, 1⟩ : Axis)] from ha); exact h0.2.2.1
  · exact Nat.le_add_right ..
  · rw [scale_extent h0.1 h0.2.1]; change Arr.addr k x + off + 4 * rows * cols ≤ Arr.addr k x + x.size k; omega
  · rw [scale_extent h0.1 h0.2.1]; exact h0.2.2.2
theorem matrix_ok (h : Setup k d C) {x : Arr} {n : Nat} (H : Bool) (hs : n = 4096 ∨ n = 2048) (hsz : 16 * n * 2048 ≤ x.size k) : MapOk k (matrixMap H (Arr.addr k x) n) := by
  obtain ⟨hB, q, hq⟩ := arr_room h x
  refine ⟨matrix_form H hs, rfl, rfl, rfl, ?_, ?_, _, _, hB, ?_, ?_, ?_⟩
  · change Arr.addr k x % 16 = 0; omega
  · intro a ha
    have ha : a ∈ [(⟨n / 2, 2048, 128, 1⟩ : Axis), ⟨2, (strides H n).1, 1, 1⟩, ⟨16, (strides H n).2, 1, 1⟩] := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases hs with rfl | rfl <;> cases H <;> rcases ha with rfl | rfl | rfl <;> decide
  · exact Nat.le_refl _
  · rw [matrix_extent H hs]; change Arr.addr k x + 16 * n * 2048 ≤ Arr.addr k x + x.size k; omega
  · rw [matrix_extent H hs]; omega

/-- **Every map of the launch is in order.** -/
theorem placed_ok (h : Setup k d C) {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed C.halves (Arr.addr k)) : MapOk k m ∧ (∀ a ∈ m.axes.head?, a.stride = 1 ∨ a.stride = 4) := by
  have hnine : ∀ m ∈ nine C.halves (Arr.addr k), MapOk k m ∧ (∀ a ∈ m.axes.head?, a.stride = 1 ∨ a.stride = 4) := by
    intro m hm
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pool_ok h (by decide) (by decide) (by decide), fun a ha => by cases ha; exact .inl rfl⟩
    · exact ⟨scale_ok h (x := .buffer) (by decide) (by decide) (by change _ ≤ 371311872; decide), fun a ha => by cases ha; exact .inr rfl⟩
    · exact ⟨matrix_ok h _ (.inl rfl) (x := .first) (by change 16 * 4096 * 2048 ≤ 16 * 4096 * 2048; decide), fun a ha => by cases ha; exact .inl rfl⟩
    · exact ⟨by have := scale_ok h (x := .firstScale) (off := 0) (rows := 4096) (cols := 256) (box := 128) (by decide) (by decide) (by change _ ≤ 16 * 4096 * 2048 / 32; decide); exact this, fun a ha => by cases ha; exact .inr rfl⟩
    · exact ⟨pool_ok h (by decide) (by decide) (by decide), fun a ha => by cases ha; exact .inl rfl⟩
    · exact ⟨pool_ok h (by decide) (by decide) (by decide), fun a ha => by cases ha; exact .inl rfl⟩
    · exact ⟨scale_ok h (x := .buffer) (by decide) (by decide) (by change _ ≤ 371311872; decide), fun a ha => by cases ha; exact .inr rfl⟩
    · exact ⟨matrix_ok h _ (.inr rfl) (x := .second) (by change 16 * 2048 * 2048 ≤ 16 * 2048 * 2048; decide), fun a ha => by cases ha; exact .inl rfl⟩
    · exact ⟨by have := scale_ok h (x := .secondScale) (off := 0) (rows := 2048) (cols := 256) (box := 128) (by decide) (by decide) (by change _ ≤ 16 * 2048 * 2048 / 32; decide); exact this, fun a ha => by cases ha; exact .inr rfl⟩
  unfold placed at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨m', i⟩, h1, h2⟩ := List.mem_map.1 hm
    cases h2
    exact hnine m ((List.mem_append.1 (List.fst_mem_of_mem_zipIdx h1)).elim id id)
  · obtain ⟨⟨o, m'⟩, h1, h2⟩ := List.mem_map.1 hm
    cases h2
    obtain ⟨⟨off, t⟩, h3, h4⟩ := List.mem_flatMap.1 h1
    obtain ⟨q, h5, h6⟩ := List.mem_map.1 h4
    cases h6
    rw [List.mem_range] at h5
    have ho : off = 192314112 ∨ off = 246465792 := by
      have := List.fst_mem_of_mem_zipIdx h3
      simpa using this
    refine ⟨pool_ok h ?_ (by rcases ho with rfl | rfl <;> decide) (by rcases ho with rfl | rfl <;> decide), fun a ha => by cases ha; exact .inl rfl⟩
    interval_cases q <;> decide
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.placed_ok
