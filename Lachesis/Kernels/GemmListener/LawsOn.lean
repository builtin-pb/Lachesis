import Kernels.GemmListener.LawsList

/-! # What stands on the lists: the waits, the fences, the setting up -/

namespace Lachesis.GemmListener
open Front

/-- On the list `L`, at this place, there is an entry that does `a`, for every lane or (`b`) for the elected one. -/
def OnList (L : List Entry) (v j i : Nat) (a : Act) (b : Bool := false) : Prop := ∃ m, (⟨v, j, i, m, a, b⟩ : Entry) ∈ L

variable {k : KLaunch} {c w l W V v j : Nat} {a : Nat → Nat}

theorem on_square {v' j i : Nat} {b : Act} {e : Bool} (hv : v < V) (h : OnList (visit k c w l W a v) v' j i b e) : OnList (acts k c w l W a V) v' j i b e := h.imp fun _ h => of_visit hv h
theorem on_open {v' j i : Nat} {b : Act} (h : OnList (opening k c w l W) v' j i b) : OnList (acts k c w l W a V) v' j i b :=
  h.imp fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem visit2 (hw : w = 2) : visit k c w l W a v = loading k c w l W a v := by simp [visit, hw]
theorem visit3 (hw : w = 3 ∧ rk k c % 2 = 1 ∧ l = W) : visit k c w l W a v = listening k c w v := by simp [visit, hw]
theorem visit1 (hw : w = 1) (hr : rk k c = 0) : visit k c w l W a v = asking w l v := by simp [visit, hw, hr]
theorem visit0 (hw : w = 0) : visit k c w l W a v = multiplying k c w v := by simp [visit, hw]
theorem visit4 (hw : 4 ≤ w) : visit k c w l W a v = storing k c w l a v := by
  unfold visit; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]

theorem on_empty (hv : v < V) (hw : w = 2) (hj : j < steps k) : OnList (acts k c w l W a V) (v + 1) (j + 1) (if j < 8 then 442 else 499) (.wait (emptyAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8)) .relaxed .cluster) := by
  refine on_square hv ?_
  rw [visit2 hw]
  refine ⟨m0 w + v * (steps k + 1) + j, ?_⟩
  unfold loading
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_loop.2 ⟨j, Nat.zero_le _, by omega, ?_⟩)))
  unfold load1
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  split <;> exact .head _
theorem on_step (hv : v < V) (hw : w = 0) (hr : rk k c % 2 = 0) (hj : j < steps k) {x : Entry} (h : x ∈ mul1 k v j (v * steps k + j) (m0 w + 3 + v * (5 * steps k + 1) + 5 * j)) : x ∈ acts k c w l W a V := by
  refine of_visit hv ?_
  rw [visit0 hw]
  unfold multiplying; dsimp only; rw [ite_eq_left hr]
  exact List.mem_append_left _ (List.mem_append_right _ (mem_loop.2 ⟨j, Nat.zero_le _, by omega, h⟩))
theorem on_full (hv : v < V) (hw : w = 0) (hr : rk k c % 2 = 0) (hj : j < steps k) : OnList (acts k c w l W a V) (v + 1) (j + 1) 903 (.wait (fullAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8 + 1)) .acquire .cta) :=
  ⟨_, on_step hv hw hr hj (List.mem_of_mem_take (i := 5) (.tail _ (.tail _ (.head _))))⟩
theorem on_after (hv : v < V) (hw : w = 0) (hr : rk k c % 2 = 0) (hj : j < steps k) : OnList (acts k c w l W a V) (v + 1) (j + 1) 905 (.fence .tcAfter) :=
  ⟨_, on_step hv hw hr hj (List.mem_of_mem_take (i := 5) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
theorem on_hear (hv : v < V) (hw : w = 3 ∧ rk k c % 2 = 1 ∧ l = W) (hj : j < steps k) {x : Entry} (h : x ∈ hear1 k c v j (v * steps k + j) (m0 w)) : x ∈ acts k c w l W a V := by
  refine of_visit hv ?_
  rw [visit3 hw]
  exact List.mem_append_left _ (mem_loop.2 ⟨j, Nat.zero_le _, by omega, h⟩)
theorem on_heard (hv : v < V) (hw : w = 3 ∧ rk k c % 2 = 1 ∧ l = W) (hj : j < steps k) : OnList (acts k c w l W a V) (v + 1) (j + 1) 1904 (.wait (fullAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8 + 1)) .acquire .cta) :=
  ⟨_, on_hear hv hw hj (.head _)⟩
theorem on_tempty (hv : v < V) (hw : w = 0) (hr : rk k c % 2 = 0) : OnList (acts k c w l W a V) (v + 1) 0 890 (.wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster) := by
  refine on_square hv ?_
  rw [visit0 hw]
  unfold multiplying; dsimp only; rw [ite_eq_left hr]
  exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _))))⟩
theorem on_tfull (hv : v < V) (hw : 4 ≤ w) : OnList (acts k c w l W a V) (v + 1) 0 1423 (.wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta) := by
  refine on_square hv ?_
  rw [visit4 hw]
  have wt {m i i' i'' : Nat} : (⟨v + 1, 0, 1423, m, .wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta, false⟩ : Entry) ∈ scaled k c w l a v 0 m i i' i'' :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))
  unfold OnList storing
  apply Exists.intro
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ wt
theorem on_back (hv : v < V) (hw : w = 1) (hr : rk k c = 0) : OnList (acts k c w l W a V) (v + 1) 0 740 (.wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster) := by
  refine on_square hv ?_
  rw [visit1 hw hr]; unfold OnList asking; simp
theorem on_go (hv : v < V) (hw : w = 1) (hr : rk k c = 0) : OnList (acts k c w l W a V) (v + 1) 0 731 (.wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta) := by
  refine on_square hv ?_
  rw [visit1 hw hr]; unfold OnList asking; simp
theorem on_asked (hv : v < V) (hw : w = 2) (hr : rk k c = 0) : OnList (acts k c w l W a V) (v + 1) 0 410 (.wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta) := by
  refine on_square hv ?_
  rw [visit2 hw]; unfold OnList loading; dsimp only; rw [ite_eq_left hr]
  exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))⟩
/-- A reader's wait for an answer, before it says that it has read. -/
theorem on_ans (hv : v < V) {j i : Nat} (h : w = 2 ∧ j = steps k + 1 ∧ i = 563 ∨ w = 1 ∧ rk k c = 0 ∧ j = 0 ∧ i = 787 ∨ w = 0 ∧ j = 0 ∧ i = 872 ∨ 4 ≤ w ∧ j = 0 ∧ i = 1160 ∨ w = 3 ∧ l = W ∧ rk k c % 2 = 1 ∧ j = steps k + 1 ∧ i = 1949) :
    ∃ i' < i, OnList (acts k c w l W a V) (v + 1) j i' (.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta) := by
  have key {i' : Nat} (hi : i' < i) (h : OnList (visit k c w l W a v) (v + 1) j i' (.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta)) :
      ∃ i' < i, OnList (acts k c w l W a V) (v + 1) j i' (.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta) := ⟨i', hi, on_square hv h⟩
  rcases h with ⟨hw, rfl, rfl⟩ | ⟨hw, hr, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, hl, hr, rfl, rfl⟩
  · refine key (i' := 546) (by decide) ?_
    rw [visit2 hw]; unfold loading; exact ⟨_, List.mem_append_right _ (.head _)⟩
  · refine key (i' := 769) (by decide) ?_
    rw [visit1 hw hr]; unfold asking; exact ⟨_, List.mem_append_right _ (.head _)⟩
  · refine key (i' := 855) (by decide) ?_
    rw [visit0 hw]; unfold multiplying; dsimp only; split
    · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))⟩
    · exact ⟨_, .head _⟩
  · refine key (i' := 1143) (by decide) ?_
    rw [visit4 hw]; unfold OnList storing
    apply Exists.intro
    iterate 15 apply List.mem_append_left
    exact .head _
  · refine key (i' := 1931) (by decide) ?_
    rw [visit3 ⟨hw, hr, hl⟩]; unfold listening; exact ⟨_, List.mem_append_right _ (.head _)⟩
theorem on_sync (hv : v < V) (hw : 4 ≤ w) {i : Nat} (h : field k 1304 1 = 1 ∧ i = 1369 ∨ i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) : OnList (acts k c w l W a V) (v + 1) 0 i (.barSync 1 128) := by
  refine on_square hv ?_
  rw [visit4 hw]; unfold OnList storing
  have sd {q m i i' i'' : Nat} : (⟨v + 1, 0, i'', if q = 3 then m + 2 else m + 1, .barSync 1 128, false⟩ : Entry) ∈ scaled k c w l a v q m i i' i'' := List.mem_append_right _ (.tail _ (.head _))
  have cp {q m i i' : Nat} : (⟨v + 1, 0, i', m, .barSync 1 128, false⟩ : Entry) ∈ copied k c w a v q m i i' := List.mem_append_right _ (.head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨h, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply Exists.intro
  · iterate 13 apply List.mem_append_left
    apply List.mem_append_right
    unfold scaleCol; rw [ite_eq_left h]; exact List.mem_append_right _ (.head _)
  · iterate 10 apply List.mem_append_left
    exact List.mem_append_right _ sd
  · iterate 9 apply List.mem_append_left
    exact List.mem_append_right _ cp
  · iterate 7 apply List.mem_append_left
    exact List.mem_append_right _ sd
  · iterate 6 apply List.mem_append_left
    exact List.mem_append_right _ cp
  · iterate 4 apply List.mem_append_left
    exact List.mem_append_right _ sd
  · iterate 3 apply List.mem_append_left
    exact List.mem_append_right _ cp
  · iterate 1 apply List.mem_append_left
    exact List.mem_append_right _ sd
  · exact List.mem_append_right _ cp

theorem on_come : OnList (acts k c w l W a V) 0 0 362 (.clu false) := by
  refine on_open ⟨u6 w + 1, ?_⟩
  unfold opening; exact List.mem_append_right _ (.tail _ (.tail _ (.head _)))
theorem on_initFence : OnList (acts k c w l W a V) 0 0 251 (.fence (.restricted .mbarInit)) := by
  refine on_open ⟨u6 w, ?_⟩
  unfold opening; exact List.mem_append_right _ (.head _)

/-- How many arrivals a barrier in use counts. -/
def Wd.count (k : KLaunch) : Wd → Nat
  | full c _ => 2 - rk k c % 2 | tfull .. | ans .. => 1 | empty c _ => 2 + 2 * (rk k c % 2) | tempty .. => 256 | back .. => 802 | go .. | asked .. | gone _ => 32 | bar .. => 0

/-- A block's elected lane sets each of its barriers up. -/
theorem on_init {o : Wd} (h : o.Ok k) (hb : ∀ c i, o ≠ .bar c i) : ∃ (w p : Nat) (x : Entry), w < 8 ∧ o.place = mb o.blk p ∧ p < 352 ∧ x.v = 0 ∧ x.j = 0 ∧ x.i < 251 ∧ x.act = .init p (o.count k) ∧ ∀ W a V, x ∈ acts k o.blk w W W a V := by
  have key {w i m p : Nat} {b : Bool} (hw : w < 8) (hp : o.place = mb o.blk p) (hp' : p < 352) (hi : i < 251) (h : ∀ W, (⟨0, 0, i, m, .init p (o.count k), b⟩ : Entry) ∈ opening k o.blk w W W) :
      ∃ (w p : Nat) (x : Entry), w < 8 ∧ o.place = mb o.blk p ∧ p < 352 ∧ x.v = 0 ∧ x.j = 0 ∧ x.i < 251 ∧ x.act = .init p (o.count k) ∧ ∀ W a V, x ∈ acts k o.blk w W W a V :=
    ⟨w, p, _, hw, hp, hp', rfl, rfl, hi, rfl, fun W a V => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h W)))⟩
  have up {i m i' p n : Nat} {xs : List (Nat × Nat × Nat)} (h : (i', p, n) ∈ xs) : (⟨0, 0, i', m, .init p n, true⟩ : Entry) ∈ setUp i m xs := .tail _ (List.mem_map.2 ⟨_, h, rfl⟩)
  have s0 {c i p n : Nat} (h : (i, p, n) ∈ inits0 k c) (W : Nat) : (⟨0, 0, i, 6, .init p n, true⟩ : Entry) ∈ opening k c 0 W W := by
    unfold opening
    iterate 13 apply List.mem_append_left
    exact List.mem_append_right _ (up h)
  have s4 {c i p n : Nat} (h : (i, p, n) ∈ inits4) (W : Nat) : (⟨0, 0, i, u4 4, .init p n, true⟩ : Entry) ∈ opening k c 4 W W := by
    unfold opening
    iterate 7 apply List.mem_append_left
    exact List.mem_append_right _ (up h)
  have s5 {c i p n : Nat} (h : (i, p, n) ∈ inits5) (W : Nat) : (⟨0, 0, i, u5 5, .init p n, true⟩ : Entry) ∈ opening k c 5 W W := by
    unfold opening
    iterate 5 apply List.mem_append_left
    exact List.mem_append_right _ (up h)
  have s6 {c i p n : Nat} (h : (i, p, n) ∈ inits6) (W : Nat) : (⟨0, 0, i, u6 3, .init p n, true⟩ : Entry) ∈ opening k c 3 W W := by
    unfold opening
    iterate 3 apply List.mem_append_left
    exact List.mem_append_right _ (up h)
  have l0 {c s : Nat} (hs : s < 8) : (74 + 4 * s, fullAt s, 2 - rk k c % 2) ∈ inits0 k c ∧ (76 + 4 * s, emptyAt s, 2 + 2 * (rk k c % 2)) ∈ inits0 k c :=
    ⟨mem_loop.2 ⟨s, Nat.zero_le _, by omega, .head _⟩, mem_loop.2 ⟨s, Nat.zero_le _, by omega, .tail _ (.head _)⟩⟩
  have l4 : ∀ s < 2, (178 + 5 * s, ansAt s, 1) ∈ inits4 ∧ (181 + 4 * s, backAt s, 802) ∈ inits4 := fun s hs => by interval_cases s <;> decide
  have l5 : ∀ s < 4, (202 + 4 * s + min s 1, tfullAt s, 1) ∈ inits5 ∧ (205 + 4 * s, temptyAt s, 256) ∈ inits5 := fun s hs => by interval_cases s <;> decide
  have l6 : ∀ s < 2, (234 + 4 * s, goAt s, 32) ∈ inits6 ∧ (236 + 4 * s, askedAt s, 32) ∈ inits6 := fun s hs => by interval_cases s <;> decide
  cases o <;> simp only [Wd.Ok] at h
  case full c s => exact key (by decide) rfl (by unfold fullAt; omega) (by omega) (s0 (l0 h.2).1)
  case empty c s => exact key (by decide) rfl (by unfold emptyAt; omega) (by omega) (s0 (l0 h.2).2)
  case tfull c s => exact key (by decide) rfl (by unfold tfullAt; omega) (by omega) (s5 (l5 s h.2).1)
  case tempty c s => exact key (by decide) rfl (by unfold temptyAt; omega) (by omega) (s5 (l5 s h.2.2).2)
  case ans c s => exact key (by decide) rfl (by unfold ansAt; omega) (by omega) (s4 (l4 s h.2).1)
  case back c s => exact key (by decide) rfl (by unfold backAt; omega) (by omega) (s4 (l4 s h.2.2).2)
  case go c s => exact key (by decide) rfl (by unfold goAt; omega) (by omega) (s6 (l6 s h.2.2).1)
  case asked c s => exact key (by decide) rfl (by unfold askedAt; omega) (by omega) (s6 (l6 s h.2.2).2)
  case gone c =>
    refine key (w := 0) (i := 249) (m := u6 0) (b := false) (by decide) rfl (by decide) (by decide) fun W => ?_
    unfold opening
    apply List.mem_append_left
    apply List.mem_append_right
    rw [ite_eq_left ⟨rfl, rfl⟩]; exact .head _
  case bar c i => exact (hb c i rfl).elim

end Lachesis.GemmListener
