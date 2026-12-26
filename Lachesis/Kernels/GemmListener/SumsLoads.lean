import Kernels.GemmListener.SumsArith
import Kernels.GemmListener.StagesHeld
import Kernels.GemmListener.QuarterHeap

/-! # What a filling leaves in a stage

The numbers of a square's rows and columns, wherever the arrays reach, and zeros past their ends.
-/

namespace Lachesis.GemmListener.Sums
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' v c p g : Nat} {x x' : Entry} {y y' : Ev Loc} {e a b r s w i0 : E} {l : Loc}

theorem bits_sm (W : World k d E) (c o : Nat) : (W.H.space (sm c o)).bits = 8 := by rw [(W.sp_sm c o).1]; rfl
theorem bits_heap (W : World k d E) (i o : Nat) : (W.H.space (.heap i o)).bits = 8 := by rw [W.he.space]; rfl
theorem bits_cell (W : World k d E) (c r q : Nat) : (W.H.space (.cell c r q)).bits = 32 := by rw [W.he.space]; rfl

/-- Event `e` leaves the number `n` at `l`. -/
def Leaves (W : World k d E) (e : E) (l : Loc) (n : Nat) : Prop := ∃ q : Nat, (W.H.fp e)[q]? = some l ∧ (W.H.wv e).part (W.H.space l).bits q = some n

/-- **What was left where a read gets its bytes from, it gets**, if all that it gets are numbers. -/
theorem gets (hr : W.H.Reads r) (hn : ∀ w l, W.H.rf w l r → ∃ n, W.H.wv w = .num n) (hrf : W.H.rf w l r) {n q : Nat} (hg : Leaves W w l n) (hq : (W.H.fp r)[q]? = some l) : (W.H.rv r).part (W.H.space l).bits q = some n := by
  have ret := W.ha.wf.rv_wf r hr
  obtain ⟨m, hm⟩ := ret.number fun w l h => by obtain ⟨n, h⟩ := hn w l h; rw [h]; rfl
  obtain ⟨z, h1, h2⟩ := hg
  rcases ret with ⟨h, -⟩ | ⟨-, h⟩
  · rw [hm] at h; cases h
  · exact (h w l hrf).2 q z n hq h1 h2

/-- What the host gave and nobody writes is read as it was. -/
theorem from_host (R : W.Right) (hg : Given k d l) (hrf : W.H.rf w l r) : ∃ n < 256, k.init d l = .num n ∧ W.H.wv w = .num n ∧ W.H.fp w = [l] := by
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hi : W.H.IsInit w := by
    by_contra hi
    rcases host_use R (.inl hg.1) hi hwl with ⟨_, _, _, _, h⟩ | h
    · exact h.not_given hwl (.inr hg)
    · exact h.2.1 hw
  obtain ⟨⟨m, o, rfl⟩, ⟨n, hn⟩, -⟩ := hg
  refine ⟨n, ?_, hn, by rw [W.init_val hi hwl, hn], ?_⟩
  · simp only [KLaunch.init, Loc.init] at hn
    split at hn
    · rename_i n' _; cases hn; exact n'.isLt
    · cases hn
  · obtain ⟨z, v, hz⟩ := hi
    have : Loc.heap m o = z := by simpa [Exec.In, Exec.fp, hz] using hwl
    simp [Exec.fp, hz, this]

/-- The number of the array at a place of a tile, or 0 past its end. -/
def tileNum (k : KLaunch) (d : KDecoded) (b : Arr) (X Y Z q1 q0 : Nat) : Nat := match (b.at k X Y Z q1 q0 0).map (k.init d) with | some (.num n) => n | _ => 0

/-- **A write of a copy's unit in a stage leaves the numbers of its tile.** -/
theorem load_leaves (R : W.Right) {ds : List Nat} {o o' X Y Z : Nat} {A : Arr} (D : W.Do t i x 0 y i0) (hx : x.act = .load ds o o' A X Y Z) (ho' : o' + 8 ≤ 33792) {b : Access Loc E .unit} (he : W.H.ev w = .unit i0 b) (hp : 33792 ≤ p) (hl : W.H.In w (sm c p)) :
    ∀ q1 < 64, ∀ q0 < 128, p = o + A.spot q1 q0 0 → Leaves W w (sm c p) (tileNum k d A X Y Z q1 q0) := by
  have h8 := bits_sm W c p
  obtain ⟨t', i', x', rc, c', u, n, b0, hr, D', -, hu, hfp, -, -, hwr, hcp⟩ := unit_rcd R he
  obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  cases D.tag.symm.trans D'.tag
  obtain ⟨_, hd⟩ := hr.did
  have h0 := hr.ptr
  rw [hx] at hd
  generalize W.told t i = q at hd h0; generalize W.told t (i + 1) = q' at hd
  have hl' : sm c p ∈ b0.fp := by rw [← hfp]; simpa [Exec.In, Exec.fp, he] using hl
  cases hd with
  | loose hp => exact (hp h0).elim
  | bad hs => cases hs
  | @load _ _ _ _ _ _ _ _ us hn hus =>
    obtain ⟨U, hU, hun⟩ := Option.bind_eq_some_iff.1 hu
    have hlt : u < ds.length := hn ▸ (List.getElem?_eq_some_iff.1 hU).1
    have hds := List.getElem?_eq_getElem hlt
    obtain ⟨U', hU', s, g, f, v, z, rfl, hs, hgf, hgd, hsg, hat⟩ := hus u _ hds
    cases hU.symm.trans hU'
    rcases n with _ | _ | _ | n
    · obtain rfl : _ = b0 := by simpa using hun
      obtain ⟨⟨_, _, h⟩, -⟩ := hs _ hl'; rw [sm_eq] at h; cases h
    · obtain rfl : _ = b0 := by simpa using hun
      obtain ⟨a, ha, hsrc⟩ := hcp 0 rfl
      obtain ⟨b', hb', hbf, hbo⟩ := hsrc ⟨s, .read .weak (.feed .src) v⟩ (by rw [hU]; rfl)
      have hbo := hbo _ _ _ rfl
      obtain ⟨fp, op⟩ := b; simp only at ha hfp; subst ha hfp
      obtain ⟨fp', op'⟩ := b'; simp only at hbo hbf; subst hbo hbf
      have hra : W.H.Reads a := by simp [Exec.Reads, acc?, hb', Op.reads]
      have hfa : W.H.fp a = fp' := by simp [Exec.fp, hb']
      have hwv : W.H.wv w = W.H.rv a := by simp [Exec.wv, he, acc?]
      have num : ∀ w l, W.H.rf w l a → ∃ n, W.H.wv w = .num n := fun w l h => by
        have := (W.ha.wf.rf_wf _ _ _ h).2.2.2
        rw [Exec.In, hfa] at this
        obtain ⟨n, -, -, h, -⟩ := from_host R (hs l this) h; exact ⟨n, h⟩
      intro q1 h1 q0 h2 e
      obtain rfl := (sm_mem.1 ((hgf _).1 (.inl hl'))).1
      subst e
      have := hat q1 h1 q0 h2
      unfold tileNum
      split at this
      · rename_i l' hl2
        obtain ⟨z, h3, h4, -⟩ := this
        have hg := hs l' (List.mem_of_getElem? h3)
        obtain ⟨w', hrf⟩ := W.ha.wf.rf_total a l' hra (by rw [Exec.In, hfa]; exact List.mem_of_getElem? h3)
        obtain ⟨n, h5, h6, h7, h8'⟩ := from_host R hg hrf
        have hb : (W.H.space l').bits = 8 := by obtain ⟨⟨_, _, rfl⟩, -⟩ := hg; exact bits_heap W _ _
        rw [hl2, Option.map_some, h6]
        refine ⟨z, by simp only [Exec.fp, he]; simpa using h4, ?_⟩
        rw [hwv, h8, ← hb]
        exact gets hra num hrf ⟨0, by rw [h8']; rfl, by rw [h7, hb]; simp [Val.part, bits, Nat.mod_eq_of_lt h5]⟩ (by rw [hfa]; exact h3)
      · exact (hgd _ hl' this).elim
    · obtain rfl : _ = b0 := by simpa using hun
      have := sm_mem.1 hl'; omega
    · split at hun
      · simp at hun
      rcases n with _ | n
      swap; · simp at hun
      obtain rfl : _ = b0 := by simpa using hun
      have hop := hwr _ _ rfl
      obtain ⟨fp, op⟩ := b; simp only at hop hfp; subst hop hfp
      have hwv : W.H.wv w = .num 0 := by simp [Exec.wv, he, acc?]
      intro q1 h1 q0 h2 e
      obtain rfl := (sm_mem.1 ((hgf _).1 (.inr hl'))).1
      subst e
      have := hat q1 h1 q0 h2
      unfold tileNum
      split at this
      · obtain ⟨z, -, h4, -⟩ := this
        exact (hgd _ (List.mem_of_getElem? h4) hl').elim
      · rename_i hl2
        rw [hl2]
        obtain ⟨z, hz⟩ := List.mem_iff_getElem?.1 hl
        exact ⟨z, hz, by rw [hwv]; simp [Val.part, bits]⟩

end Lachesis.GemmListener.Sums
