import Kernels.MegaMoeEightGpus.FineA
import Kernels.MegaMoeEightGpus.Far

/-!
# The results' generic stores lie outside shared memory, whatever a thread has read

Such an address is a buffer's, as this rank's process has mapped it, and less than 8 GiB: the row and the copy are cut off, the tile's slice counts as it is, in 32 bits. No buffer ends in the last 8 GiB before the window of shared memory (`Setup.far`), and one behind lies past it. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A number times `c`, or `z` where the number is `n` or more. -/
def cutT (u : Term) (c z n : Nat) : Term := .ternary .selp (.binary (.mulWide 32 false) u (.lit c)) (.lit z) (.binary (.setp .lt 32 false) u (.lit n))
/-- The address of a result: of row `u`, copy `w` and place `v` in a tile's part, for the rank of number `q`. -/
def farT (u v w : Term) (q : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.add 64) (.binary (.add 64) (cutT u 14336 247711744 17279) (.unary (.cvt 64 32 false) v)) (cutT w 247726080 1486356480 6))) (.var q)) 64 ((1965103872 : Nat) : Int)
/-- The parts of such an address. -/
def farArgs : Term → Option (Term × Term × Term × Nat)
  | .disp (.binary _ (.binary _ _ (.binary _ (.binary _ (.ternary _ _ _ (.binary _ u _)) (.unary _ v)) (.ternary _ _ _ (.binary _ w _)))) (.var q)) _ _ => some (u, v, w, q)
  | _ => none
/-- A generic store of the text is of 16 bytes at such an address. -/
def farOk (p : Nat) : Bool := match line p with
  | (_, .st _ .generic n a xs) => Nat.beq (n * xs.length) 16 && Nat.ble 118 p && Nat.blt p 6503 && (rd (bankAt p) a).any fun t => (farArgs (expand [] p 40 t)).any fun (u, v, w, q) => sameT (farT u v w q) (expand [] p 40 t) &&
      peerLs.any fun l => Nat.beq q (ans l 0) && Nat.blt l p && domOk l [(l + 1, p + 1)]
  | _ => true
theorem far_ok : ((List.range len).all farOk) = true := by decide +kernel

theorem cut_le {u : Term} {c z n : Nat} (hz : (n - 1) * c ≤ z) (hn : n < 2 ^ 32) (hc : c < 2 ^ 32) (ρ : Valuation) : (cutT u c z n).eval ρ ≤ z := by
  change (if AluOp.apply (.setp .lt 32 false) [u.eval ρ, n] = 0 then z else AluOp.apply (.mulWide 32 false) [u.eval ρ, c]) ≤ z
  rw [op_lt, op_wide32, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]
  by_cases h2 : u.eval ρ % 2 ^ 32 < n
  · rw [ite_eq_left h2, ite_eq_right (by decide)]
    exact (Nat.mul_le_mul_right _ (by omega)).trans hz
  · rw [ite_eq_right h2, ite_eq_left rfl]

theorem far_eval {u v w : Term} {q B Bq : Nat} {ρ : Valuation} (h1 : ρ 1036 = B) (h2 : ρ q = (Bq + 2 ^ 64 - B) % 2 ^ 64) (hB : B < 2 ^ 64) : ∃ x, x + 16 ≤ 2 ^ 33 ∧ (farT u v w q).eval ρ = (Bq + x) % 2 ^ 64 := by
  have a1 := cut_le (u := u) (c := 14336) (z := 247711744) (n := 17279) (by decide) (by decide) (by decide) ρ
  have a2 := cut_le (u := w) (c := 247726080) (z := 1486356480) (n := 6) (by decide) (by decide) (by decide) ρ
  have a3 : (Term.unary (.cvt 64 32 false) v).eval ρ < 2 ^ 32 := by simp only [Term.eval, op_cvt]; omega
  unfold farT
  rw [disp_eval]
  simp only [Term.eval, op_add, h1, h2] at a3 ⊢
  generalize (cutT u 14336 247711744 17279).eval ρ = y1 at *
  generalize (cutT w 247726080 1486356480 6).eval ρ = y2 at *
  generalize AluOp.apply (.cvt 64 32 false) [v.eval ρ] = y3 at *
  exact ⟨y1 + y3 + y2 + 1965103872, by omega, by omega⟩

namespace World
/-- **What a thread adds for a rank** is to a buffer of the rank's as this process has mapped it, one of eight. -/
theorem peer_is {l p : Nat} (hl : l ∈ peerLs) (hD : domOk l [(l + 1, p + 1)] = true) (hlp : l < p) (h65 : p < 6503) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : ∃ q < 8, W.ρ t i (ans l 0) = (C.buffer k.r q + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
  have h := List.all_eq_true.1 peers_ok _ hl
  unfold peerOk at h
  split at h
  swap
  · cases h
  rename_i x a hln
  obtain ⟨j, h1, h2, h3⟩ := W.given_at hD ⟨by omega, by simp [within, blt_dec, ble_dec]⟩ hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by rw [hpc]; exact h65) (n := 0) (x := x) (by rw [hln]; rfl) (by decide)
  have hjl : j < (W.runs t).length := by omega
  obtain ⟨d, b, q, g1, g2, g3⟩ := peer_at hjl (hp.mono h1.le) (h2 ▸ hl)
  have g4 := World.param_at (v := _) hjl (hp j h1) rfl g1 g3 (by decide) (by omega) (show pars[3]? = some _ from rfl) (by change _ ≤ (592 : Nat); omega) rfl
  rw [h2, hln] at g1; cases g1
  rw [h3, g4, Option.getD_some, W.set.host.peers.2.1 q g2]
  split
  · exact ⟨q, ‹_›, rfl⟩
  · exact ⟨k.r, W.set.gpu, by rw [Nat.add_sub_cancel_left, Nat.mod_self]⟩

/-- **A generic address off the pair's window names no shared memory.** -/
theorem off_shared (W : World k C) {t : Thread k} {v c o : Nat} (h : v < 2 ^ 40 ∨ 2 ^ 40 + 2 * 2 ^ 24 ≤ v) : (env k t).locate .generic 1 v ≠ some (sm k c o) := fun hs => by
  rw [env_at] at hs
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.1 hs
  change k.ℓ.locate k.g.d t.1 t.2 .generic 1 v = some p at hp
  have hD := W.set.alone.dec
  have hn : (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 .generic 1 v = none := by
    have h3 : ¬(sharedGeneric ≤ v ∧ v - sharedGeneric < PTX.vol k.ℓ.clusters.shape * PTX.ctaSharedWindow) := by
      rw [W.set.vol]; change ¬(2 ^ 40 ≤ v ∧ v - 2 ^ 40 < 2 * 2 ^ 24); omega
    simp only [Vars.locateIn_generic, h3, ite_false]
    split
    · rw [k.g.d.vars_locate _ (sp := .local) (by decide)]; exact KDecoded.locate_none hD.nonshared par_space (sp := .local) (by decide) (by decide) _ _ _ _
    · rw [k.g.d.vars_locate _ (sp := .global) (by decide)]; exact KDecoded.locate_none hD.nonshared par_space (sp := .global) (by decide) (by decide) _ _ _ _
  simp only [KLaunch.locate, hn] at hp
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hp
  rw [sm_def] at hs; cases hs

/-- **The results' stores name no shared memory**, whatever the thread has read. -/
theorem generic_far {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {sem : Strength Wr} {n : Nat} {a : Src Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .st sem .generic n a xs)) {v j c o : Nat} (hv : (W.st t i).val (env k t) a = some v) (hj : j < n * xs.length) : (env k t).locate .generic 1 (v + j) ≠ some (sm k c o) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hf := List.all_eq_true.1 far_ok _ (List.mem_range.2 N.lt)
  unfold farOk at hf
  rw [show line (W.st t i).pc = _ from hl] at hf
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true] at hf
  obtain ⟨⟨⟨h16, h118⟩, h65⟩, tm, h1, ⟨u, x, w, q⟩, -, h2, h3⟩ := hf
  obtain ⟨l, h4, h5⟩ := List.any_eq_true.1 h3
  simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h5
  obtain ⟨⟨rfl, h5⟩, h6⟩ := h5
  have e := rd_ok N.win N.lt32 N.on.2 h1
  rw [hv] at e
  have e : v = (farT u x w (ans l 0)).eval (W.ρ t i) := by
    rw [Option.some.inj e, sameT_eq h2]
    exact (expand_same (fun v u hm => (W.way t).meant_ok (W.set.hmap t) hi.le rfl N.lt (by simp [asked]) hm) 40 tm).symm
  obtain ⟨r, hr, h7⟩ := peer_is h4 h6 h5 h65 hi hp rfl
  obtain ⟨-, h9, -⟩ := buf_room W W.set.gpu
  obtain ⟨⟨A, hA, a1, a2⟩, h10, -⟩ := buf_room W hr
  have hsz : At.size = 3699186432 := rfl
  obtain ⟨y, h11, h12⟩ := far_eval (u := u) (v := x) (w := w) (buf_at hi.le hp h118 h65) h7 (by omega)
  rw [h12] at e
  have w1 := W.set.admits.windows A hA .shared _ _ rfl
  have w1 : A.base + A.size ≤ 2 ^ 40 ∨ 2 ^ 40 + 2 * 2 ^ 24 ≤ A.base := by
    have hvol : PTX.vol k.ℓ.cluster = 2 := W.set.vol
    rw [hvol] at w1; exact w1
  have h13 := W.set.far k.r W.set.gpu r hr
  rw [h16] at hj
  exact W.off_shared (by omega)

/-- What a generic load goes by: the row's word (`nears`), and what to add for its rank. -/
def _root_.Lachesis.MegaMoeEightGpus.farLdT (p : Nat) : List (Nat × Iv) := nearAt p ++ [(ans 642 0, ⟨3, 0, 0, 0, 0⟩)]
/-- A generic load of the text is in a rank's buffer, by these. -/
def _root_.Lachesis.MegaMoeEightGpus.farLdOk (p : Nat) : Bool := match line p with
  | (_, .ld _ .generic n ds a) => Nat.ble 118 p && Nat.blt p 6503 && Nat.blt 642 p && domOk 642 [(642 + 1, p + 1)] && decide (n * ds.length ∣ 16) && Nat.blt 0 (n * ds.length) && (rd (bankAt p) a).any fun t => (rngAt (farLdT p) p [] t).any fun r =>
      (Nat.beq r.b 1 || Nat.beq r.b 4) && r.le ⟨r.b, 0, At.size - n * ds.length, n * ds.length, 0⟩
  | _ => true
theorem _root_.Lachesis.MegaMoeEightGpus.farLd_ok : ((List.range len).all farLdOk) = true := by decide +kernel

/-- **The generic loads name no shared memory**, where the word that the turn goes by is a row's: they are in a rank's buffer. -/
theorem generic_far_near {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : Near W t i) {sem : Strength Rd} {n : Nat} {a : Src Nat} {ds : List Nat} (hl : line (W.pc t i) = (none, .ld sem .generic n ds a)) {v j c o : Nat} (hv : (W.st t i).val (env k t) a = some v) (hj : j < n * ds.length) : (env k t).locate .generic 1 (v + j) ≠ some (sm k c o) := fun hs => by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hf := List.all_eq_true.1 farLd_ok _ (List.mem_range.2 N.lt)
  unfold farLdOk at hf
  rw [show line (W.st t i).pc = _ from hl] at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h118, h65⟩, h642⟩, hD⟩, h16⟩, h0⟩, tm, h1, r, h2, hb, h3⟩ := hf
  have h118 : 118 ≤ W.pc t i := h118
  have h65 : W.pc t i < 6503 := h65
  have hpe : InIv (starts k C t) (W.ρ t i (ans 642 0)) ⟨3, 0, 0, 0, 0⟩ := by
    obtain ⟨q, hq, h4⟩ := peer_is (l := 642) (by decide) hD h642 h65 hi hp rfl
    rw [h4]
    exact ⟨(C.buffer k.r q + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64, 0, ⟨q, hq, rfl⟩, by rw [Nat.add_zero], Nat.le_refl 0, Nat.le_refl 0, rfl⟩
  have hK := known (T := farLdT (W.pc t i)) hi hp ⟨h118, h65⟩ (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small fun x hx => (List.mem_append.1 hx).elim (hn x) fun hx => by
    rw [List.mem_singleton] at hx; subst hx; exact hpe
  have e := rd_ok N.win N.lt32 N.on.2 h1
  rw [hv] at e
  obtain ⟨q, hq, h5, h6, -, -⟩ := in_buf W (hK.at_ (starts_ok W t) (by simp) h2) ⟨h16, h0⟩ hb h3
  rw [← Option.some.inj e] at h5 h6
  rw [gen_eq W rfl hq (by omega) (by omega)] at hs
  obtain ⟨l, h7, h8⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h7
  rw [sm_def] at h8; cases h8
end World
end Lachesis.MegaMoeEightGpus
