import Kernels.GemmListener.HeldSeats
import Kernels.GemmListener.Place
import Proofs.Kit.Warp.Protect

/-! # Where every access of the execution lies; the words of the meetings -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

theorem by_ne {c o n : Nat} (hn : 0 < n) : by_ c o n ≠ [] := fun h => by
  have : sm c o ∈ by_ c o n := mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
  rw [h] at this; cases this

/-- Bytes of a block's array are among the places of a block. -/
theorem byte_of {c o n : Nat} {l : Loc} (hc : c < k.nctas) (hn : o + n ≤ smBytes) (h : l ∈ by_ c o n) : ∃ c < k.nctas, (∃ p < smBytes, l = sm c p) ∨ (∃ r q, l = .cell c r q) ∨ l = .alloc c 2 ∨ l = .hand c := by
  obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h; exact ⟨c, hc, .inl ⟨p, by omega, rfl⟩⟩

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j : Nat} {x : Entry} {e e' i0 : E} {l : Loc} {y : Ev Loc}

theorem Right.sit (R : W.Right) (D : W.Do t i x j y e) : W.Sit t x := World.sit W.set x (R.mem D).1

/-- An access is a thread's own or a unit's. -/
theorem access (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) : (∃ t r j b, W.H.ev e = .own t r j (.acc b)) ∨ ∃ i0 b, W.H.ev e = .unit i0 b := by
  cases h : W.H.ev e with
  | init l v => exact (hi ⟨l, v, h⟩).elim
  | own t r j y =>
    cases y with
    | acc b => exact .inl ⟨t, r, j, b, rfl⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, h] at hm
  | unit i0 b => exact .inr ⟨i0, b, rfl⟩

theorem Pair.lt (h : Setup k d) {c : Nat} (hp : Pair k t.1 c) : c < k.nctas := by
  rcases hp with rfl | rfl
  · exact t.1.isLt
  · refine h.bl_lt t.1.isLt ?_
    have := h.rk_lt t.1; unfold mate; split <;> omega
end World

open World in
theorem places {E : Type} {W : World k d E} (R : W.Right) {e : E} (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) {l : Loc} (hl : W.H.In e l) :
    (∃ c < k.nctas, (∃ p < smBytes, l = sm c p) ∨ (∃ r q, l = .cell c r q) ∨ l = .alloc c 2 ∨ l = .hand c) ∨ (∃ i o, l = .heap i o) ∨ (∃ j, l = .byte par.name none j) ∨ (∃ c w m, l = .meet c w full m) ∨ (∃ c n, l = .cround c n) ∨ ∃ c i, l = .bar c i := by
  have hb : smBytes = 230400 := rfl
  have h := W.set
  have given (h : Given k d l) : ∃ i o, l = .heap i o := h.1
  rcases access hi hm with ⟨t, r, j, b, he⟩ | ⟨i0, b, he⟩
  · have hl : l ∈ b.fp := by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl
    rcases R.acc he with ⟨i, x, -, D, ha⟩ | ⟨-, -, hq | hq⟩
    · have hs := R.sit D
      unfold World.Sit at hs
      generalize x.act = a at ha hs
      have one {l' : Loc} (hl : l ∈ [l']) : l = l' := List.mem_singleton.1 hl
      cases ha
      case meetA | meetW => exact .inr (.inr (.inr (.inl ⟨_, _, _, one hl⟩)))
      case cluA | cluW => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, one hl⟩))))
      case barA | barW => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, one hl⟩))))
      case tmem => exact .inl ⟨_, h.bl_lt t.1.isLt (by have := h.rk_lt t.1; unfold lead; omega), .inr (.inr (.inl (one hl)))⟩
      case hand hc _ => exact .inl ⟨_, Pair.lt h hc, .inr (.inr (.inr (one hl)))⟩
      case cells hc _ _ => obtain ⟨c', r, q, hc, rfl⟩ := hc l hl; exact .inl ⟨c', Pair.lt h hc, .inr (.inl ⟨r, q, rfl⟩)⟩
      case scale hf _ => exact .inr (.inl (given (hf.2 l hl)))
      case ptrPut | ptr => exact .inl (byte_of t.1.isLt (by unfold ptrAt; omega) hl)
      case init => obtain ⟨q, rfl, hq, -⟩ := hs; have : q < 43 := (List.getElem?_eq_some_iff.1 hq).1; exact .inl (byte_of t.1.isLt (by omega) hl)
      case test | query | wait => exact .inl (byte_of t.1.isLt (by omega) hl)
      case arrive => exact .inl (byte_of (h.bl_lt t.1.isLt hs.1.1) (by omega) hl)
      case answer => exact .inl (byte_of t.1.isLt (by simp only at hs; unfold respAt; omega) hl)
      case stage => exact .inl (byte_of t.1.isLt (by simp only at hs; unfold scaleAt; omega) hl)
      case cols => exact .inl (byte_of t.1.isLt (by simp only at hs; unfold scaleAt; omega) hl)
      case put => exact .inl (byte_of t.1.isLt (by simp only at hs; omega) hl)
    · exact .inr (.inr (.inl (hq l hl)))
    · exact .inr (.inl (given (hq l hl)))
  · obtain ⟨t, i, x, o, b0, f, D, ha, rfl, -⟩ := R.unit he
    have hl : l ∈ b0.fp := by simpa [Exec.In, Exec.fp, he] using hl
    have hs := R.sit D
    unfold World.Sit at hs
    generalize x.act = a at ha hs
    have hr := h.rk_lt t.1
    have hp {h' : Nat} (hh : h' < 2) : lead (rk k t.1) + h' < 4 := by unfold lead; omega
    cases ha
    case tcld hq => obtain rfl := List.mem_singleton.1 hl; unfold ldCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; exact .inl ⟨_, t.1.isLt, .inr (.inl ⟨_, _, rfl⟩)⟩
    case askW hr => exact .inl (byte_of (h.bl_lt t.1.isLt hr) (by have := hs.1; unfold respAt; omega) hl)
    case askE hr => exact .inl (byte_of (h.bl_lt t.1.isLt hr) (by have := hs.1; unfold ansAt; omega) hl)
    case loadS hf => exact .inr (.inl (given (hf l hl)))
    case loadW hr hg => obtain ⟨hs, -⟩ := hs _ hr; exact .inl (byte_of (h.bl_lt t.1.isLt hs.1) (by omega) (hg l hl))
    case loadZ hr hg => obtain ⟨hs, -⟩ := hs _ hr; exact .inl (byte_of (h.bl_lt t.1.isLt hs.1) (by omega) (hg l hl))
    case loadE hr => obtain ⟨hs, -⟩ := hs _ hr; exact .inl (byte_of (h.bl_lt t.1.isLt hs.1) (by omega) hl)
    case storeS hf => exact .inl (byte_of t.1.isLt (by simp only at hs; unfold bufAt; omega) (hf l hl))
    case storeW hg =>
      obtain ⟨_, -, _, -, _, -, h⟩ := hg l hl
      unfold Arr.at at h; split at h
      · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact .inr (.inl ⟨_, _, h⟩)
      · cases h
    case mmaS hh hf =>
      simp only at hs
      rcases hf l hl with hf | hf
      · exact .inl (byte_of (h.bl_lt t.1.isLt (hp hh)) (by unfold rowsAt; omega) hf)
      · exact .inl (byte_of (h.bl_lt t.1.isLt (hp hh)) (by unfold colsAt; omega) hf)
    case mmaA hh => obtain ⟨r, -, q, -, rfl⟩ := mem_acc.1 hl; exact .inl ⟨_, h.bl_lt t.1.isLt (hp hh), .inr (.inl ⟨_, _, rfl⟩)⟩
    case mmaW hh => obtain ⟨r, -, q, -, rfl⟩ := mem_acc.1 hl; exact .inl ⟨_, h.bl_lt t.1.isLt (hp hh), .inr (.inl ⟨_, _, rfl⟩)⟩
    case commit hr => obtain ⟨h4, -⟩ := hs.2 _ hr; exact .inl (byte_of (h.bl_lt t.1.isLt h4) (by have := hs.1; omega) hl)

open World in
theorem empties {E : Type} {W : World k d E} (R : W.Right) (hf : W.H.Fed) {e : E} (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hfp : W.H.fp e = []) : W.H.Data e ∧ (W.H.Writes e → (W.H.wv e).owed = false) := by
  rcases access hi hm with ⟨t, r, j, b, he⟩ | ⟨i0, b, he⟩
  · exfalso
    have hb : b.fp = [] := by simpa [Exec.fp, he, Ev.fp] using hfp
    rcases R.acc he with ⟨i, x, -, D, ha⟩ | ⟨-, h, -⟩
    · generalize x.act = a at ha
      cases ha
      case cells hn _ _ _ => exact hn hb
      case scale hf _ => exact hf.1 hb
      case ptrPut | ptr | init | test | query | wait | arrive | answer | stage | cols | put => exact by_ne (by decide) hb
      all_goals cases hb
    · exact h hb
  · obtain ⟨t, i, x, o, b0, f, D, ha, rfl, hcp⟩ := R.unit he
    have hb : b0.fp = [] := by simpa [Exec.fp, he, Ev.fp] using hfp
    generalize x.act = a at ha
    have cp {g : Fp} {n : Nat} (he : W.H.ev e = .unit i0 ⟨g, .copy (f n)⟩) (hcp : ∃ s v, W.H.ev (f n) = .unit i0 ⟨s, .read .weak (.feed .src) v⟩) : W.H.Data e ∧ (W.H.Writes e → (W.H.wv e).owed = false) := by
      obtain ⟨s, v, h⟩ := hcp
      obtain ⟨n', hn⟩ := hf.value W.ha (r := f n) (by simp [Exec.Reads, acc?, h, Op.reads]) (by simp [Exec.obj, acc?, h, Op.obj])
      have : W.H.wv e = W.H.rv (f n) := by simp [Exec.wv, he, acc?]
      exact ⟨.copy he, fun _ => by rw [this, hn]; rfl⟩
    cases ha
    case tcld | loadS | storeS | mmaS | mmaA => exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes, Op.mapR]⟩
    case loadZ | mmaW => exact ⟨.unit_write he, fun _ => by simp [Exec.wv, acc?, he, Op.mapR, Val.owed]⟩
    case loadW | storeW => exact cp he (hcp _ rfl)
    case askW | askE | loadE | commit => exact (by_ne (by decide) hb).elim

end Lachesis.GemmListener
