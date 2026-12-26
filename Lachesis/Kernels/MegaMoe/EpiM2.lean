import Kernels.MegaMoe.EpiM
import Kernels.MegaMoe.EpiO8

/-! # Where the epilogue stores scales and results -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

theorem mapM_nth {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ {n : Nat} {y : β}, ys[n]? = some y → ∃ x, xs[n]? = some x ∧ f x = some y
  | [], ys, h, n, y, hy => by simp at h; subst h; simp at hy
  | a :: xs, ys, h, n, y, hy => by
    rw [List.mapM_cons] at h
    replace h := bind_iff.1 h; obtain ⟨z, h1, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨zs, h2, h⟩ := h
    cases h
    cases n with
    | zero => cases hy; exact ⟨a, rfl, h1⟩
    | succ n => exact mapM_nth h2 hy

/-- **What a store to the device's memory writes**: its bytes from its address on, each by an event of its own thread. -/
theorem gst_use {i w v : Nat} {a : Src Nat} {xs : List (Src Nat)} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hl : line (W.pc t i) = (none, .st .weak (.sp .global) w a xs)) (ha : (W.st t i).val (env k d t) a = some v) :
    (∀ e l, W.Of e t i → W.H.In e l → (∃ y, W.H.ev e = .own t (t, i) 0 y) ∧ W.H.Writes e ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧ ∃ z < w * xs.length, k.allocLoc 1 (v + z) = some l) ∧
      (W.Done t i → ∀ z < w * xs.length, ∀ l, k.allocLoc 1 (v + z) = some l → ∃ e, W.Of e t i ∧ W.H.In e l) := by
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', b1, h⟩ := h
  rw [ha] at b1; cases b1
  replace h := bind_iff.1 h; obtain ⟨ls, b2, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, b3, h⟩ := h
  have hy : ys.length = xs.length := mapM_len b3
  obtain rfl := (Prod.mk.inj (Option.some.inj h)).1
  constructor
  · intro e l ho hin
    obtain ⟨i0, j, y, h1, h2⟩ := ho
    have he : e = i0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exfalso
        obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit i0 b := by
          unfold Exec.issueOf at h2; split at h2
          · rename_i b hb; cases h2; exact ⟨b, hb⟩
          · cases h2
        obtain ⟨t', n, u, j', rc', b0, x, c1, c2, c3, -⟩ := unit_pos hb
        rw [h1] at c3; cases c3
        obtain rfl := Option.some.inj (hr.symm.trans c1)
        simp at c2
    subst he
    obtain ⟨i', n, rc', c1, c2, c3⟩ := own_pos h1
    cases c1
    obtain rfl := Option.some.inj (hr.symm.trans c2)
    obtain ⟨st, c4, c5⟩ := Option.bind_eq_some_iff.1 c3
    cases j with
    | succ j => simp at c4
    | zero =>
      cases c4
      obtain ⟨⟨fp, x⟩, c6, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? c5)
      refine ⟨⟨_, h1⟩, by simp [Exec.Writes, Exec.acc?, h1, Op.mapR, Op.writes], by simp [Exec.tcgen05, h1], proxy_own h1 (by simp), ?_⟩
      have hin : l ∈ fp := by unfold Exec.In at hin; simp only [Exec.fp, h1] at hin; exact hin
      obtain ⟨z, z1, z2⟩ := mem_elems b2 (List.of_mem_zip c6).1 hin
      exact ⟨z, z1, by rw [← W.set.global t]; exact z2⟩
  · intro hd z hz l hl2
    unfold Env.elems at b2
    replace b2 := bind_iff.1 b2; obtain ⟨_, -, b2⟩ := b2
    have h0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
    have hm : z / w < xs.length := Nat.div_lt_of_lt_mul hz
    have hls : ls.length = xs.length := by rw [mapM_len b2, List.length_range]
    obtain ⟨fp, c1⟩ : ∃ fp, ls[z / w]? = some fp := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨x, c2⟩ : ∃ x, ys[z / w]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (show (((ls.zip ys).map fun (l, x) => (Ev.acc ⟨l, .write .weak (x % 2 ^ (8 * w))⟩ : Ev Loc)) |> fun s => [s][0]?.bind (·[z / w]?)) = some (.acc ⟨fp, .write .weak (x % 2 ^ (8 * w))⟩) by
      change ((ls.zip ys).map _)[z / w]? = _
      rw [List.getElem?_map, List.getElem?_zip_eq_some (z := (fp, x)) |>.2 ⟨c1, c2⟩]; rfl))
    refine ⟨e, ⟨e, _, _, he, .inl rfl⟩, ?_⟩
    unfold Exec.In; simp only [Exec.fp, he]
    change l ∈ fp
    have c3 := (mapM_nth b2 c1)
    obtain ⟨m, c4, c5⟩ := c3
    rw [List.getElem?_range hm] at c4
    cases c4
    obtain ⟨l', c6, c7⟩ := mapM_get c5 (List.mem_range.2 (Nat.mod_lt z h0))
    rw [W.set.global, show v + z / w * w + z % w = v + z by rw [Nat.add_assoc, Nat.div_add_mod' z w], hl2] at c7
    cases c7; exact c6

/-! ## The scales -/

/-- A row of 240, as the text places its scale among those of its 128 columns. -/
def mixT (x : Term) : Term := .binary (.or 32) (.binary (.and 32) (.binary (.shr 32 false) x (.lit 5)) (.lit 3)) (.binary (.or 32) (.binary (.and 32) x (.lit 4294967168)) (.binary (.and 32) (.binary (.shl 32) x (.lit 2)) (.lit 124)))
theorem mix_num : ∀ x < 240, AluOp.apply (.or 32) [AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [x, 5], 3], AluOp.apply (.or 32) [AluOp.apply (.and 32) [x, 4294967168], AluOp.apply (.and 32) [AluOp.apply (.shl 32) [x, 2], 124]]] = 128 * (x / 128) + 4 * (x % 32) + x / 32 % 4 := by decide +kernel
/-- The number of a scale's word, and its byte in the tensor. -/
def idxT (m : Term) : Term := .binary (.add 64) (.binary (.mulWide 32 false) (.binary (.shr 32 false) orT (.lit 1)) (.lit 168960)) (.unary (.cvt 64 32 false) (.binary (.add 32) (.binary (.shl 32) (restT 23468) (.lit 8)) m))
def offT (m : Term) : Term := .binary (.or 64) (.binary (.shl 64) m (.lit 2)) (.binary (.shl 64) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 0) (.lit 0))) (.lit 1))
def adT (m : Term) : Term := .disp (.binary (.add 64) (.var 1036) m) 64 289719552
/-- The three loops: the store's line, the first of the round's rows, and the loop's row of the 40. -/
def scaG : List (Nat × Nat × Nat) := [(3605, 0, 144546), (4241, 40, 148384), (4880, 80, 152224)]
theorem sca_terms : (scaG.all fun x => match line x.1 with | (none, .st .weak (.sp .global) 2 a [_]) => true | _ => false) = true ∧
    ((gtaps (line 3605).2).all fun y => (rd (bankAt 3605) y.1).any fun t => sameT (strip t) (adT (offT (.var 28900)))) = true ∧ ((raw 3600).any fun t => sameT (strip t) (idxT (mixT (.var 144544))) && t.avoids (ans 3600 0) (ans 3605 8)) = true ∧
    ((gtaps (line 4241).2).all fun y => (rd (bankAt 4241) y.1).any fun t => sameT (strip t) (adT (.var 34012))) = true ∧ ((raw 4239).any fun t => sameT (strip t) (offT (idxT (.var 33940))) && t.avoids (ans 4239 0) (ans 4241 8)) = true ∧ ((raw 4230).any fun t => sameT (strip t) (mixT (.binary (.add 32) (.var 148384) (.binary (.add 32) hfT (.lit 40)))) && t.avoids (ans 4230 0) (ans 4241 8)) = true ∧
    ((gtaps (line 4880).2).all fun y => (rd (bankAt 4880) y.1).any fun t => sameT (strip t) (adT (.var 39124))) = true ∧ ((raw 4878).any fun t => sameT (strip t) (offT (idxT (.var 39052))) && t.avoids (ans 4878 0) (ans 4880 8)) = true ∧ ((raw 4869).any fun t => sameT (strip t) (mixT (.binary (.add 32) (.var 152224) (.binary (.add 32) hfT (.lit 80)))) && t.avoids (ans 4869 0) (ans 4880 8)) = true := by decide +kernel

theorem mixT_eval {ρ : Valuation} {x : Term} {y : Nat} (hx : x.eval ρ = y) (h : y < 240) : (mixT x).eval ρ = 128 * (y / 128) + 4 * (y % 32) + y / 32 % 4 := by
  simp only [mixT, Term.eval, hx]; exact mix_num y h
theorem or4 {n r : Nat} (hr : r < 2) (hn : 4 * n + 4 < 2 ^ 64) : AluOp.apply (.or 64) [4 * n, 2 * r] = 4 * n + 2 * r := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := 2) (b := 2 * r) (by omega) n
  rw [show 2 ^ 2 * n = 4 * n by norm_num] at h
  rw [op_or, ← h, Nat.mod_eq_of_lt (by omega)]
theorem idx_num {s b n : Nat} (h1 : s < 16) (h3 : b ≤ 87) (h4 : n < 256) : (s % 2 ^ 32 * (168960 % 2 ^ 32) + (b * 2 ^ 8 % 2 ^ 32 + n) % 2 ^ 32 % 2 ^ 32 % 2 ^ 64) % 2 ^ 64 = 168960 * s + (256 * b + n) := by
  have e1 : b * 2 ^ 8 % 2 ^ 32 = 256 * b := by omega
  have e2 : (256 * b + n) % 2 ^ 32 % 2 ^ 32 % 2 ^ 64 = 256 * b + n := by omega
  have e3 : s % 2 ^ 32 * (168960 % 2 ^ 32) = 168960 * s := by omega
  rw [e1, e2, e3]; omega
theorem idxT_eval {ρ : Valuation} {m : Term} {s r b n : Nat} (hs : ρ 23532 = s) (hr : ρ 0 = r) (hb : ρ 23468 = b) (h1 : s < 16) (h2 : r < 2) (h3 : b ≤ 87) (hm : m.eval ρ = n) (h4 : n < 256) : (idxT m).eval ρ = 168960 * s + (256 * b + n) := by
  have h5 : (restT 23468).eval ρ = b := (rest_eval (by omega)).trans (by rw [hb]; omega)
  have h6 : AluOp.apply (.shr 32 false) [2 * s + r, 1] = s := by rw [op_shr _ _ _ (by decide) (by decide)]; omega
  simp only [idxT, Term.eval, orT_eval hs hr h1 h2, h5, h6, hm, op_wide32, op_cvt, op_add, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)]
  exact idx_num h1 h3 h4
theorem offT_eval {ρ : Valuation} {m : Term} {r n : Nat} (hr : ρ 0 = r) (h2 : r < 2) (hm : m.eval ρ = n) (hn : n < 2 ^ 40) : (offT m).eval ρ = 4 * n + 2 * r := by
  have h1 : AluOp.apply (.shl 64) [AluOp.apply .selp [1, 0, AluOp.apply (.setp .ne 32 false) [r, 0]], 1] = 2 * r := by
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl <;> decide +kernel
  have h3 : AluOp.apply (.shl 64) [n, 2] = 4 * n := by rw [op_shl _ _ _ (by decide) (by decide)]; omega
  simp only [offT, Term.eval, hr, hm, h1, h3]
  exact or4 h2 (by omega)
theorem adT_eval {ρ : Valuation} {m : Term} {B n : Nat} (hB : ρ 1036 = B) (hB' : B + 371311872 ≤ 2 ^ 64) (hm : m.eval ρ = n) (hn : n < 10813440) : (adT m).eval ρ = B + 289719552 + n := by
  rw [adT, show (289719552 : Int) = ((289719552 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, hm, hB, op_add]; omega

/-- A loop's row is its lane's, or 32 on. -/
theorem lane_loop {H a z v : Nat} (h0 : H ≠ 0) (hl : H < len) (hc : (cutOf H).isSome) (hpr : predT H = [a, z]) (ha : 24 ≤ a) (hz : z < len) (hhd : headOf z = H) (hHz : H < z) (hv : 100000 ≤ v) (e1 : (v, some (Term.unary .mov (.unary .mov (.var 2)))) ∈ edge a H) (e2 : (v, some (Term.unary .mov (.binary (.add 32) (.var v) (.lit 32)))) ∈ edge z H)
    (a1 : (Term.unary .mov (.unary .mov (.var 2))).avoids (ans a 0) (ans a 8) = true) (a2 : (Term.unary .mov (.binary (.add 32) (.var v) (.lit 32))).avoids (ans z 0) (ans z 8) = true) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = H) : W.ρ t i v % 32 = ln t := by
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i v % 32 = ln t) h0 hl hc (fun j hj hq hpr' ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hln := ln_lt t
  rw [hpr] at hpr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr'
  rcases hpr' with h | h
  · have q1 := edge_far W hj h hq rfl e1 a1
    rw [q1]
    simp only [Term.eval, op_mov]
    rw [show W.ρ t j 2 = ln t from (fit hj.le hpj (by omega)).1.base 2 rfl]; omega
  · obtain ⟨m, st⟩ := at_head W (q := H) hj.le h hz hhd hHz
    have q1 := ih _ (Nat.sub_le ..) m (hpj.mono (Nat.sub_le ..))
    rw [← st v (.inl hv)] at q1
    rw [edge_far W hj h hq rfl e2 a2]
    simp only [Term.eval, op_mov, op_add]; omega
theorem lane_row {i p h v : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (p, h, v) ∈ scaG) (hpc : W.pc t i = p) : W.ρ t i v % 32 = ln t := by
  have fin : ∀ {H : Nat}, headOf p = H → H < p → 100000 ≤ v → (∀ {i}, i ≤ (W.runs t).length → W.Past t i → W.pc t i = H → W.ρ t i v % 32 = ln t) → W.ρ t i v % 32 = ln t := fun {H} h1 h2 h3 h4 => by
    obtain ⟨m, st⟩ := at_head W (q := H) hi.le hpc (hpc ▸ (W.way t).pc_lt hi) h1 h2
    rw [st v (.inl h3)]
    exact h4 (by omega) (hp.mono (Nat.sub_le ..)) m
  simp only [scaG, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact fin (H := 3590) (by decide +kernel) (by decide) (by decide) fun h1 h2 h3 => lane_loop (a := 3589) (z := 3611) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) h1 h2 h3
  · exact fin (H := 4223) (by decide +kernel) (by decide) (by decide) fun h1 h2 h3 => lane_loop (a := 4222) (z := 4245) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) h1 h2 h3
  · exact fin (H := 4862) (by decide +kernel) (by decide) (by decide) fun h1 h2 h3 => lane_loop (a := 4861) (z := 4884) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) h1 h2 h3

/-- **Where a loop stores a scale**: of a row of the round's 40, for the task's slice and the lane's rank. -/
theorem scale_at (TN : Totals W N) {i p h v : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (p, h, v) ∈ scaG) (hpc : W.pc t i = p) :
    ∃ a z, line (W.pc t i) = (none, .st .weak (.sp .global) 2 a [z]) ∧ ∃ x < 40, x = W.ρ t i v ∧ x % 32 = ln t ∧ (W.st t i).val (env k d t) a = some (bufA k + scaB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) (120 * ((wp t - 8) / 4) + h + x) 0) := by
  have T := W.way t
  have hpath : within path1 (W.pc t i) = true := by
    rw [hpc]; have : ∀ x ∈ scaG, within path1 x.1 = true := by decide
    exact this _ hx
  obtain ⟨n, -, -, hb, hs, -, hw⟩ := epi_job TN hi hp (.inl hpath)
  have h24 : 24 ≤ W.pc t i := by rw [hpc]; have : ∀ x ∈ scaG, 24 ≤ x.1 := by decide
                                 exact this _ hx
  have h284 : W.ρ t i 284 = wp t := (fit hi.le hp h24).1.base 284 rfl
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [(fit hi.le hp h24).1.base 4 rfl]; rfl
  have h0 := rank_at hi hp h24
  have hrk := rk_lt t
  have hbuf := buf hi.le hp (by rw [hpc]; have : ∀ x ∈ scaG, 118 ≤ x.1 := by decide
                                exact this _ hx) (T.pc_lt hi)
  have hB' : bufA k + 371311872 ≤ 2 ^ 64 := (buf_room W).2.1
  obtain ⟨g1, -⟩ := World.wide facts_ok ranges_ok owed_ok hi.le hp (owed_all TN t i hi.le hp)
  have hst := starts_ok W t
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := sca_terms
  -- the line and its operand
  obtain ⟨a, z, hl⟩ : ∃ a z, line (W.pc t i) = (none, .st .weak (.sp .global) 2 a [z]) := by
    have := List.all_eq_true.1 t1 _ hx
    rw [hpc]; split at this
    · rename_i a z hl; exact ⟨a, z, hl⟩
    · cases this
  have hgt : (a, 2) ∈ gtaps (line (W.pc t i)).2 := by rw [hl]; exact .head _
  refine ⟨a, z, hl, ?_⟩
  -- its value, from the row
  have fin : ∀ {m : Term} {y : Nat}, (∃ t0, rd (bankAt (W.pc t i)) a = some t0 ∧ sameT (strip t0) (adT m) = true) → m.eval (W.ρ t i) = 4 * (168960 * W.ρ t i 23532 + (256 * W.ρ t i 23468 + (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4))) + 2 * rk t → y < 240 → (W.st t i).val (env k d t) a = some (bufA k + scaB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) y 0) := fun {m y} h1 h2 h3 => by
    have N := W.nx (List.getElem?_eq_getElem hi)
    obtain ⟨t0, h5, h6⟩ := h1
    rw [rd_ok N.win N.lt32 N.on.2 h5, ← strip_eval, sameT_eq h6, adT_eval hbuf hB' h2 (by omega)]
    unfold scaB; congr 1; omega
  have tm : ∀ {m : Term} {q : Nat}, W.pc t i = q → ((gtaps (line q).2).all fun y => (rd (bankAt q) y.1).any fun t => sameT (strip t) (adT m)) = true → ∃ t0, rd (bankAt (W.pc t i)) a = some t0 ∧ sameT (strip t0) (adT m) = true := fun {m q} hq h1 => by
    have := List.all_eq_true.1 h1 _ (hq ▸ hgt)
    rw [hq]; exact (Option.any_eq_true _ _).1 this
  have gv : ∀ {q : Nat} {m : Term}, headOf (W.pc t i) ≤ q → q < W.pc t i → ((raw q).any fun t0 => sameT (strip t0) m && t0.avoids (ans q 0) (ans (W.pc t i) 8)) = true → W.ρ t i (ans q 0) = m.eval (W.ρ t i) := fun {q m} h1 h2 h3 => by
    obtain ⟨t0, h5, h6⟩ := (Option.any_eq_true _ _).1 h3
    rw [Bool.and_eq_true] at h6
    rw [T.gave_raw (i := i) hi.le rfl (T.pc_lt hi) h1 h2 h5 h6.2, ← strip_eval, sameT_eq h6.1]
  have hq2 : (wp t - 8) / 4 ≤ 1 := by omega
  have hrow := lane_row hi hp hx hpc
  simp only [scaG, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨m, st⟩ := at_head W (q := 3590) hi.le hpc (by decide) (by decide +kernel) (by decide)
    obtain ⟨a1, a2, -⟩ := loop3590 (i := i - (3605 - 3590)) (by omega) (hp.mono (Nat.sub_le ..)) m
    rw [← st 144544 (.inl (by decide)), ← st 144546 (.inl (by decide)), ← st 284 (.inr (by decide)), h284] at a2
    rw [← st 144546 (.inl (by decide))] at a1
    refine ⟨W.ρ t i 144546, by omega, rfl, hrow, ?_⟩
    have e1 := gv (q := 3600) (by rw [hpc]; decide +kernel) (by omega) (by rw [hpc]; exact t3)
    have e2 : (Term.var 28900).eval (W.ρ t i) = 168960 * W.ρ t i 23532 + (256 * W.ρ t i 23468 + _) := e1.trans (idxT_eval rfl h0 rfl (by omega) hrk hb (mixT_eval (x := .var 144544) (y := 120 * ((wp t - 8) / 4) + 0 + W.ρ t i 144546) (by simp only [Term.eval]; omega) (by omega)) (by omega))
    exact fin (tm hpc t2) (offT_eval h0 hrk e2 (by omega)) (by omega)
  · have h3 : W.ρ t i 148384 ≤ 39 := (inIv_zero hst (g1 (148384, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    refine ⟨W.ρ t i 148384, by omega, rfl, hrow, ?_⟩
    have e1 := gv (q := 4230) (by rw [hpc]; decide +kernel) (by omega) (by rw [hpc]; exact t6)
    rw [mixT_eval (y := 120 * ((wp t - 8) / 4) + 40 + W.ρ t i 148384) (by simp only [Term.eval, hfT_eval h284 hw, op_add]; omega) (by omega)] at e1
    have e2 := gv (q := 4239) (by rw [hpc]; decide +kernel) (by omega) (by rw [hpc]; exact t5)
    exact fin (tm hpc t4) (e2.trans (offT_eval h0 hrk (idxT_eval (m := .var 33940) rfl h0 rfl (by omega) hrk hb e1 (by omega)) (by omega))) (by omega)
  · have h3 : W.ρ t i 152224 ≤ 39 := (inIv_zero hst (g1 (152224, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    refine ⟨W.ρ t i 152224, by omega, rfl, hrow, ?_⟩
    have e1 := gv (q := 4869) (by rw [hpc]; decide +kernel) (by omega) (by rw [hpc]; exact t9)
    rw [mixT_eval (y := 120 * ((wp t - 8) / 4) + 80 + W.ρ t i 152224) (by simp only [Term.eval, hfT_eval h284 hw, op_add]; omega) (by omega)] at e1
    have e2 := gv (q := 4878) (by rw [hpc]; decide +kernel) (by omega) (by rw [hpc]; exact t8)
    exact fin (tm hpc t7) (e2.trans (offT_eval h0 hrk (idxT_eval (m := .var 39052) rfl h0 rfl (by omega) hrk hb e1 (by omega)) (by omega))) (by omega)
end Lachesis.MegaMoe.Epi
