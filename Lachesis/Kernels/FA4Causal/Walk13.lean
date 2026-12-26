import Kernels.FA4Causal.Tile

/-! # Warp 13 stores the output, warp 15 reads the scheduler's answers

A script wrote the steps.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {m : Nat}

theorem mod_flip (i : Nat) : AluOp.apply (.xor 32) [i % 2, 1] = (i + 1) % 2 := by rw [a_flip (Nat.mod_lt _ (by decide)) (by decide)]; omega

/-! ## Warp 15 -/

def regs15 (t : Thread k) (i : Nat) : Regs := [(251, i % 2), (250, adr 2344), (119, adr 2336), (136, adr 2352), (36, wp t)]

theorem loop15 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 15) : ∀ (r i m : Nat), i + (r + 1) = W.T → Go k d q t (20 * (r + 1)) 324 m (regs15 t i) (run (step15 W) (r + 1) i m) := by
  intro r
  induction r with
  | zero => exact fun i m hi => body15 (.inl ⟨by omega, rfl⟩)
  | succ r ih => exact fun i m hi => body15 (.inr ⟨by omega, ih (i + 1) m (by omega)⟩)
where
  body15 {i m n : Nat} {F : List Entry} (hc : (i + 1 = W.T ∧ F = []) ∨ (i + 1 < W.T ∧ Go k d q t n 324 m (regs15 t (i + 1)) F)) : Go k d q t (n + 20) 324 m (regs15 t i) (step15 W i m ++ F) := by
    have T := h.text t
    have hi : i < W.T := by rcases hc with h | h <;> omega
    refine Go.wait h rfl rfl (opd_adr (o := 2336) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
    refine Go.told h rfl rfl (by decide) (opd_adr (o := 2352) (n := 0) rfl rfl (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (told_pack _) ?_
    refine Go.query h rfl rfl rfl ?_
    rw [told_flag hW hi]
    refine Go.fence h rfl rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
    refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := 2344) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (mod_flip i) ?_
    rcases hc with ⟨hl, rfl⟩ | ⟨hl, cont⟩
    · rw [ind_zero (by omega)]
      refine Go.no h rfl rfl rfl ?_
      exact Flow.Go.jump T rfl rfl ((Go.leave_ (n := 0) h rfl (by omega)).mono (by omega))
    · rw [ind_one hl]
      exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont.mono (by omega)))

theorem walk15 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 15) :
    Go k d q t (enough q) 318 m (base k q t) (run (step15 W) W.T 0 m) := by
  have T := h.text t
  have hT := hW.few
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  refine Flow.Go.mono (n := 20 * (r + 1) + 6) ?_ (by have := enough_ge h; omega)
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) (by rw [hw]; rfl) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) (by rw [hw]; rfl) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  rw [hr]
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (loop15 h hW hw r 0 m (by omega))

/-! ## Warp 13 -/

/-- What stays the same while it stores. -/
def held13 (k : KLaunch) (q : Call) (t : Thread k) : Regs :=
  [(170, (k.arg 18).field 8 1), (171, (k.arg 18).field 9 1), (146, (k.arg 22).field 8 1), (147, (k.arg 22).field 9 1), (140, q.pairs / q.group), (141, q.group), (142, q.heads), (143, q.blocks),
   (179, adr 232), (180, adr 2344), (181, adr 19456), (182, adr 216), (183, adr 35840), (184, adr 52224), (185, adr 3072), (12, 2359296), (15, (k.arg 18).field 4 4), (16, q.heads),
   (17, (k.arg 20).field 8 1), (18, (k.arg 20).field 9 1), (19, (k.arg 20).field 4 4), (20, q.group), (23, (k.arg 22).field 4 4), (24, q.group * q.blocks),
   (25, (k.arg 24).field 8 1), (26, (k.arg 24).field 9 1), (27, (k.arg 24).field 4 4), (28, max (q.pairs % q.group) 1), (30, adr 0), (36, wp t), (104, adr 208), (114, adr 224), (119, adr 2336), (136, adr 2352)]
/-- And the tile `L`, in the block's tile `i`. -/
def regs13 (k : KLaunch) (q : Call) (t : Thread k) (i L : Nat) : Regs := [(166, q.tileX L), (176, q.tileB L), (178, q.tileH L), (186, i % 2), (187, i % 2)] ++ held13 k q t

theorem store13 (h : Setup k d q) (hw : wp t = 13) {i L m n : Nat} {F : List Entry} (hL : L < q.nblocks)
    (cont : Go k d q t n 265 m ([(201, 1), (187, (i + 1) % 2), (186, i % 2)] ++ held13 k q t) F) :
    Go k d q t (n + 40) 234 m (regs13 k q t i L)
      (⟨i + 1, 0, 0, .wait (laid 0) (odd (i + 1))⟩ :: ⟨i + 1, 0, 1, .store (outAt_ 0) 0 (q.row0 L) (q.tileH L) (q.tileB L)⟩ :: ⟨i + 1, 0, 2, .store (outAt_ 0 + 16384) 64 (q.row0 L) (q.tileH L) (q.tileB L)⟩ :: ⟨i + 1, 0, 3, .commitG⟩ ::
       ⟨i + 1, 0, 4, .wait (laid 1) (odd (i + 1))⟩ :: ⟨i + 1, 0, 5, .store (outAt_ 1) 0 (q.row0 L + 128) (q.tileH L) (q.tileB L)⟩ :: ⟨i + 1, 0, 6, .store (outAt_ 1 + 16384) 64 (q.row0 L + 128) (q.tileH L) (q.tileB L)⟩ :: ⟨i + 1, 0, 7, .commitG⟩ ::
       ⟨i + 1, 0, 8, .waitRead 1⟩ :: ⟨i + 1, 0, 9, .fence (.proxy (.sp .shared))⟩ :: ⟨i + 1, 0, 10, .arrive (sent 0) 0⟩ :: ⟨i + 1, 0, 11, .waitRead 0⟩ :: ⟨i + 1, 0, 12, .fence (.proxy (.sp .shared))⟩ :: ⟨i + 1, 0, 13, .arrive (sent 1) 0⟩ :: F) := by
  have T := h.text t
  have hr := row0_lt (L := L) h
  have hq := h.host.words.1
  have hb := And.intro (tileH_lt (L := L) h) (tileB_lt h hL)
  refine Go.seg h 3 [166, 176, 178, 186, 187, 170, 171, 146, 147, 140, 141, 142, 143, 179, 180, 181, 182, 183, 184, 185, 12, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 36, 104, 114, 119, 136] [234, 235, 236] [190] rfl (by decide +kernel) ?_
  rintro f ⟨e1, e2, e3, -⟩
  rw [show ([190].map fun r => (r, f r)) = [(190, f 190)] from rfl, row0_ h hL rfl e1 e2 e3]
  refine Go.wait h rfl rfl (opd_adr (o := 208) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 2359296) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := mapAt 3) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := mapAt 3) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.policy h rfl rfl rfl ?_
  refine Go.store h rfl rfl (opd_adr (o := 3072) (n := 0) rfl rfl (by decide)) rfl rfl rfl rfl rfl rfl (by omega) (by decide) hb (by decide) rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 64) rfl ?_
  refine Go.policy h rfl rfl rfl ?_
  refine Go.store h rfl rfl (opd_adr (o := 19456) (n := 0) rfl rfl (by decide)) rfl rfl rfl rfl rfl rfl (by omega) (by decide) hb (by decide) rfl rfl rfl rfl ?_
  refine Go.commitG h rfl rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 216) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (row0_or h) ?_
  refine Go.policy h rfl rfl rfl ?_
  refine Go.store h rfl rfl (opd_adr (o := 35840) (n := 0) rfl rfl (by decide)) rfl rfl rfl rfl rfl rfl (by omega) (by decide) hb (by decide) rfl rfl rfl rfl ?_
  refine Go.policy h rfl rfl rfl ?_
  refine Go.store h rfl rfl (opd_adr (o := 52224) (n := 0) rfl rfl (by decide)) rfl rfl rfl rfl rfl rfl (by omega) (by decide) hb (by decide) rfl rfl rfl rfl ?_
  refine Go.commitG h rfl rfl ?_
  refine Go.waitRead h rfl rfl ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.arrive h rfl rfl (.inl rfl) (opd_adr (o := 224) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
  refine Go.waitRead h rfl rfl ?_
  refine Go.fence h rfl rfl ?_
  refine Go.arrive h rfl rfl (.inl rfl) (opd_adr (o := 232) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (mod_flip i) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont.mono (by omega))

/-- The answer, and the next tile. -/
theorem next13 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 13) {i m n : Nat} {F : List Entry} (hi : i < W.T)
    (hc : (i + 1 = W.T ∧ F = []) ∨ (i + 1 < W.T ∧ Go k d q t n 234 m (regs13 k q t (i + 1) (W.block k t.1 (i + 1))) F)) :
    Go k d q t (n + 70) 265 m ([(201, 1), (187, (i + 1) % 2), (186, i % 2)] ++ held13 k q t) (answer W i 0 14 ++ F) := by
  have T := h.text t
  refine Go.wait h rfl rfl (opd_adr (o := 2336) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.answer h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (opd_adr (o := 2352) (n := 0) rfl rfl (by decide)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.keep (b' := [(218, crd (W.resp i) 48 16), (215, crd (W.resp i) 32 16), (212, crd (W.resp i) 0 32), (208, flagOf (W.resp i)), (201, 1), (187, (i + 1) % 2), (186, i % 2)] ++ held13 k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.seg h 31 [218, 215, 212, 208, 201, 187, 186, 170, 171, 146, 147, 140, 141, 142, 143, 179, 180, 181, 182, 183, 184, 185, 12, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 36, 104, 114, 119, 136] [283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313] [166, 176, 178] rfl (by decide +kernel) ?_
  rintro f ⟨e283, e284, e285, e286, e287, e288, e289, e290, e291, e292, e293, e294, e295, e296, e297, e298, e299, e300, e301, e302, e303, e304, e305, e306, e307, e308, e309, e310, e311, e312, e313, -⟩
  obtain ⟨hl, hL⟩ := crd_block (c := t.1) h hW hi e283 e284
  have hx := tile_x h hL hl rfl rfl (.inl e285) e286 e287 e288 e289 e290 e291 e292 e294 e295 e296 e297 e298 e299 e300 e301 e302 e303
  obtain ⟨hb, hh⟩ := tile_hb h hL hx rfl rfl e293 e304 e305 e306 e307 e308 e309 e310 e311 e312 e313
  rw [show ([166, 176, 178].map fun r => (r, f r)) = [(166, f 166), (176, f 176), (178, f 178)] from rfl, hx.1, hb, hh, flagOf_eq hW hi]
  refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := 2344) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (mod_flip i) ?_
  rcases hc with ⟨hl, rfl⟩ | ⟨hl, cont⟩
  · rw [ind_zero (by omega)]
    refine Go.no h rfl rfl rfl ?_
    exact Flow.Go.jump T rfl rfl ((Go.leave_ (n := 0) h rfl (by omega)).mono (by omega))
  · rw [ind_one hl]
    exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont.mono (by omega)))

theorem loop13 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 13) : ∀ (r i m : Nat), i + (r + 1) = W.T →
    Go k d q t (110 * (r + 1)) 234 m (regs13 k q t i (W.block k t.1 i)) (run (step13 k q t.1 W) (r + 1) i m) := by
  intro r
  induction r with
  | zero => exact fun i m hi => store13 h hw (hW.block (h.cta t) (by omega)) (next13 (n := 0) h hW hw (by omega) (.inl ⟨by omega, rfl⟩))
  | succ r ih => exact fun i m hi => store13 h hw (hW.block (h.cta t) (by omega)) (next13 h hW hw (by omega) (.inr ⟨by omega, ih (i + 1) m (by omega)⟩))

theorem walk13 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 13) :
    Go k d q t (enough q) 186 m (base k q t) (run (step13 k q t.1 W) W.T 0 m) := by
  have T := h.text t
  have hT := hW.few
  have hL := h.cta t
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  refine Flow.Go.mono (n := 110 * (r + 1) + 48) ?_ (by have := enough_ge h; omega)
  refine Go.par h (i := 26) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_full h]
  refine Go.par h (i := 17) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_group h]
  refine Go.par h (i := 15) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_heads h]
  refine Go.par h (i := 14) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_blocks h]
  refine Go.seg h 35 [143, 142, 141, 140, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224] [146, 147, 166, 170, 171, 176, 178] rfl (by decide +kernel) ?_
  rintro f ⟨e190, e191, e192, e193, e194, e195, e196, e197, e198, e199, e200, e201, e202, e203, e204, e205, e206, e207, e208, e209, e210, e211, e212, e213, e214, e215, e216, e217, e218, e219, e220, e221, e222, e223, e224, -⟩
  have hl := blockNo h hL e190 e191
  have hx := tile_x h hL hl (cvt_field e192) (cvt_field e193) (.inr e194) e195 e196 e197 e198 e199 e200 e201 e203 e204 e205 e206 e207 e208 e209 e210 e211 e212
  obtain ⟨hb, hh⟩ := tile_hb h hL hx (cvt_field e216) (cvt_field e217) e202 e213 e214 e215 e218 e219 e220 e221 e222 e223 e224
  rw [show ([146, 147, 166, 170, 171, 176, 178].map fun r => (r, f r)) = [(146, f 146), (147, f 147), (166, f 166), (170, f 170), (171, f 171), (176, f 176), (178, f 178)] from rfl, hx.1, hb, hh, cvt_field e192, cvt_field e193, cvt_field e216, cvt_field e217]
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 232) (adr_add32 (by decide)) ?_
  refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 19456) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 216) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 35840) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 52224) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 3072) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  rw [hr]
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (loop13 h hW hw r 0 m (by omega))
end Lachesis.FA4Causal
