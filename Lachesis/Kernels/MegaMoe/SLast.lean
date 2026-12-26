import Kernels.MegaMoe.Scales
import Kernels.MegaMoe.Reach

/-! # The last shared addresses -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem insm_own {t : Thread k} {pair : Bool} {n o v : Nat} (hv : v = rk t * 2 ^ 24 + 1024 + o) (ho : o + n ≤ smBytes) (h1 : o % n = 0) (h2 : 1024 % n = 0) (h3 : 0 < n) : InSm t pair n v :=
  ⟨t.1.val, o, fun _ => rfl, rfl, by rw [hv, adr_def], ho, h1, h2, h3⟩

namespace World
theorem countAt {t : Thread k} {i v : Nat} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 273 ∨ W.pc t i = 326) {a : Tp} (ha : a ∈ taps (line (W.pc t i)).2) (hv : (W.st t i).val (env k d t) a.src = some v) : a.n = 4 ∧ ∃ e < 16, v = rk t * 2 ^ 24 + 1024 + 4 * e := by
  have T := W.way t
  have h24 : 24 ≤ W.pc t i := by omega
  have hb := (fit hi'.le hp h24).1.base 4 rfl
  have hb' : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [hb]; rfl
  have hr := rk_lt t
  have N := W.nx (List.getElem?_eq_getElem hi')
  rcases h with h | h
  · rw [h] at ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨.disp 193 32 0, 4, false, true⟩ : Tp)] from ha)
    refine ⟨rfl, ?_⟩
    have h1 := T.passed1 (i := i) (p := 273) (q := 268) (r := 189) (u := 274) (c := .binary (.setp .ne 64 false) (.binary (.and 64) (.var 2220) (.lit 4294967280)) (.lit 0)) hi'.le h (by decide) (by decide +kernel) (by decide) rfl (by rfl) (by rfl)
    have h2 : W.ρ t i 2220 % 2 ^ 32 < 16 := low4 (by
      simp only [Term.eval, op_ne, op_and, Nat.mod_mod] at h1
      by_contra h3
      rw [ite_eq_left (by simpa using h3)] at h1; cases h1)
    have h3 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 193 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.unary (.cvt 32 64 false) (.var 2220)) (.lit 2))) 32 0) by rw [show (W.st t i).pc = 273 from h]; rfl)
    rw [hv] at h3
    have h4 := Option.some.inj h3
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl] at h4
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb'] at h4
    exact ⟨W.ρ t i 2220 % 2 ^ 32, h2, by omega⟩
  · rw [h] at ha
    obtain rfl := List.mem_singleton.1 (show a ∈ [(⟨.disp 233 32 0, 4, false, true⟩ : Tp)] from ha)
    refine ⟨rfl, ?_⟩
    have h1 := T.passed1 (i := i) (p := 326) (q := 322) (r := 230) (u := 336) (c := .binary (.setp .gt 32 false) (.var 2660) (.lit 15)) hi'.le h (by decide) (by decide +kernel) (by decide) rfl (by rfl) (by rfl)
    have h2 : W.ρ t i 2660 % 2 ^ 32 < 16 := by
      simp only [Term.eval, op_gt] at h1
      by_contra h3
      rw [ite_eq_left (by omega)] at h1; cases h1
    have h3 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 233 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.var 2660) (.lit 2))) 32 0) by rw [show (W.st t i).pc = 326 from h]; rfl)
    rw [hv] at h3
    have h4 := Option.some.inj h3
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl] at h4
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb'] at h4
    exact ⟨W.ρ t i 2660 % 2 ^ 32, h2, by omega⟩


/-- A scale's place, from the loops' counters. -/
def scaT (v : Nat) : Term := let q := Term.binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)
  .disp (.binary (.add 32) (.ternary (.madLo 32) q (.lit 4294962256) (.ternary (.madLo 32) q (.lit 4294962176) (.ternary (.madLo 32) q (.lit 10240) (.disp (.var 4) 64 1024)))) (.binary (.shl 32) (.var v) (.lit 1))) 32 27648
theorem sca_num {w r x : Nat} (hw : 8 ≤ w ∧ w < 16) (hr : r < 2) (hx : x ≤ 39) :
    (((((w + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 * 4294962256 + ((w + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 * 4294962176 + ((w + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 * 10240 + (r * 2 ^ 24 + 1024) % 2 ^ 64) % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 + x * 2 ^ 1 % 2 ^ 32) % 2 ^ 32 + 27648) % 2 ^ 32) = r * 2 ^ 24 + 1024 + (27648 + 80 * ((w - 8) / 4) + 2 * x) := by
  have e3 : (w + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 = (w - 8) / 4 := by omega
  rw [e3]
  have : (w - 8) / 4 ≤ 1 := by omega
  generalize (w - 8) / 4 = q at *
  have : q = 0 ∨ q = 1 := by omega
  rcases this with rfl | rfl <;> omega
theorem sca_eval {ρ : Valuation} {v r : Nat} (hw : 8 ≤ ρ 284 ∧ ρ 284 < 16) (hr : r < 2) (h4 : ρ 4 = r * 2 ^ 24) (hx : ρ v ≤ 39) : (scaT v).eval ρ = r * 2 ^ 24 + 1024 + (27648 + 80 * ((ρ 284 - 8) / 4) + 2 * ρ v) := by
  rw [← sca_num hw hr hx, scaT, show (27648 : Int) = ((27648 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
  simp only [disp_eval, Term.eval, ofInt_add, op_add, op_mad, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), h4]
theorem sca_ok : ([(4234, 148384), (4873, 152224)].all fun (p, v) => (taps (line p).2).all fun x => Nat.beq x.n 2 && (rd (bankAt p) x.src).any fun t => sameT (strip t) (scaT v)) = true := by decide +kernel
theorem s3598_ok : ((taps (line 3598).2).all fun x => Nat.beq x.n 2 && (rd (bankAt 3598) x.src).any fun t => sameT (strip t) (.disp (.var 144545) 32 0)) = true := by decide +kernel

theorem saddr_sca {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (hb : W.pc t i ∈ [3598, 4234, 4873]) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hsm : smBytes = 205940 := rfl
  have hr : 2836 ≤ W.pc t i ∧ W.pc t i < 5396 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  have hf := (fit hi.le hp (by omega)).1
  have hw : 8 ≤ W.ρ t i 284 ∧ W.ρ t i 284 < 16 := by rw [hf.base 284 rfl]; exact late_warp hi hp hr
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [hf.base 4 rfl]; rfl
  have fin : ∀ {tm : Term} {o : Nat}, rd (bankAt (W.pc t i)) x.src = some tm → tm.eval (W.ρ t i) = rk t * 2 ^ 24 + 1024 + o → x.n = 2 → o % 2 = 0 → o ≤ 27900 → ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := fun h1 h2 h3 h4 h5 =>
    ⟨_, rd_ok N.win N.lt32 N.on.2 h1, insm_own h2 (by rw [h3]; omega) (by rw [h3]; exact h4) (by rw [h3]) (by rw [h3]; decide)⟩
  obtain ⟨g1, -⟩ := wide facts_ok ranges_ok owed_ok hi.le hp hg
  have hs := starts_ok W t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h
  · have h5 := List.all_eq_true.1 s3598_ok x (h ▸ hx)
    rw [Bool.and_eq_true, Nat.beq_eq] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    obtain ⟨m, st⟩ := at_head W (q := 3590) hi.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨a1, a2, a3⟩ := loop3590 (i := i - (3598 - 3590)) (by omega) (hp.mono (Nat.sub_le ..)) m
    rw [← st 144545 (.inl (by decide)), ← st 144546 (.inl (by decide)), ← st 284 (.inr (by decide)), ← st 4 (.inr (by decide)), h4] at a3
    rw [← st 144546 (.inl (by decide))] at a1
    refine fin (o := 27648 + 80 * ((W.ρ t i 284 - 8) / 4) + 2 * W.ρ t i 144546) (by rw [h]; exact h1) ?_ h5.1 (by omega) (by omega)
    have := rk_lt t
    rw [← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, a3]; omega
  · have h5 := List.all_eq_true.1 (List.all_eq_true.1 sca_ok (4234, 148384) (by find)) x (h ▸ hx)
    rw [Bool.and_eq_true, Nat.beq_eq] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    have h3 : W.ρ t i 148384 ≤ 39 := (inIv_zero hs (g1 (148384, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    refine fin (o := 27648 + 80 * ((W.ρ t i 284 - 8) / 4) + 2 * W.ρ t i 148384) (by rw [h]; exact h1) ?_ h5.1 (by omega) (by omega)
    rw [← strip_eval, sameT_eq h2]
    exact sca_eval hw (rk_lt t) h4 h3
  · have h5 := List.all_eq_true.1 (List.all_eq_true.1 sca_ok (4873, 152224) (by find)) x (h ▸ hx)
    rw [Bool.and_eq_true, Nat.beq_eq] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    have h3 : W.ρ t i 152224 ≤ 39 := (inIv_zero hs (g1 (152224, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    refine fin (o := 27648 + 80 * ((W.ρ t i 284 - 8) / 4) + 2 * W.ρ t i 152224) (by rw [h]; exact h1) ?_ h5.1 (by omega) (by omega)
    rw [← strip_eval, sameT_eq h2]
    exact sca_eval hw (rk_lt t) h4 h3

/-- The lines that signal the leader's barrier through its address. -/
def mapLs : List Nat := [2983, 4623, 4950, 5340]
def mapOk (p : Nat) : Bool := Nat.blt (headOf p) p && (match line (p - 1) with
  | (none, .mapa _ a b) => (match rd (bankAt (p - 1)) a, rd (bankAt (p - 1)) b with
    | some a, some b => a.avoids (ans (p - 1) 0) (ans p 8) && b.avoids (ans (p - 1) 0) (ans p 8) && (rngAt (allAt facts (ranges ++ owed) (p - 1)) (p - 1) [] a).any (·.le ⟨2, 206784, 206792, 8, 0⟩) && sameT (strip b) (.lit 0)
    | _, _ => false)
  | _ => false) && (taps (line p).2).all fun x => Nat.beq x.n 8 && x.pair && (rd (bankAt p) x.src).any fun t => sameT (strip t) (.disp (.var (ans (p - 1) 0)) 32 0)
theorem maps_ok : (mapLs.all mapOk) = true := by decide +kernel

theorem saddr_map {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (hb : W.pc t i ∈ mapLs) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have T := W.way t
  have hs := starts_ok W t
  have hsm : smBytes = 205940 := rfl
  have h := List.all_eq_true.1 maps_ok _ hb
  have hlow : ∀ p ∈ mapLs, 119 < p := by decide
  have hlow := hlow _ hb
  unfold mapOk at h
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨hh, h1⟩, h2⟩ := h
  have h2 := List.all_eq_true.1 h2 x hx
  simp only [Bool.and_eq_true, Nat.beq_eq] at h2
  obtain ⟨⟨hn, hpair⟩, h2⟩ := h2
  obtain ⟨tm, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
  split at h1
  swap
  · cases h1
  rename_i d0 a b hl
  split at h1
  swap
  · cases h1
  rename_i ta tb hta htb
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h1
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := W.pc t i - 1) hi.le rfl N.lt (by change headOf (W.pc t i) ≤ _; omega) (by change _ < W.pc t i; omega)
  have hj : i - (W.pc t i - (W.pc t i - 1)) = i - 1 := by omega
  have hj0 : 1 ≤ i := by change W.pc t i - (W.pc t i - 1) ≤ i at m1; omega
  change (W.st t (i - (W.pc t i - (W.pc t i - 1)))).pc = _ at m2
  rw [hj] at m2
  have hi' : i - 1 < (W.runs t).length := by omega
  have hp' := hp.mono (Nat.sub_le i 1)
  have hg' : Owed W t (i - 1) := fun j hj => hg j (by omega)
  obtain ⟨g1, g2⟩ := wide facts_ok ranges_ok owed_ok hi'.le hp' hg'
  have m2 : W.pc t (i - 1) = W.pc t i - 1 := m2
  have hK : Known (starts k t) (allAt facts (ranges ++ owed) (W.pc t (i - 1))) (W.pc t (i - 1)) (W.ρ t (i - 1)) :=
    known hi' hp' (by omega) (fun _ _ => rfl) (fit hi'.le hp' (by omega)).1.small fun x hx => (List.mem_append.1 hx).elim (g2 (T.pc_lt hi') x) (g1 x)
  rw [m2] at hK
  obtain ⟨r, h9, h10⟩ := (Option.any_eq_true _ _).1 h7
  obtain ⟨y, e1, e2, e3, e4⟩ := le_ok (hK.at_ hs (by simp) h9) h10
  rw [starts_two] at e1
  have e2 : 206784 ≤ y := e2
  have e3 : y ≤ 206792 := e3
  have e4 : y % 8 = 0 % 8 := e4
  have sa : ta.eval (W.ρ t i) = ta.eval (W.ρ t (i - 1)) := by
    have := T.still' (q := W.pc t i - 1) hi.le rfl N.lt (by change headOf (W.pc t i) ≤ _; omega) (by change _ ≤ W.pc t i; omega) h5
    rw [this]; congr 2
  have sb : tb.eval (W.ρ t i) = 0 := by rw [← strip_eval, sameT_eq h8]; rfl
  have hrk := rk_lt t
  have hrk' : rk t = t.1.val % 2 := rfl
  have e5 := T.gave_mapa (W.set.hmap t) hi.le rfl N.lt (q := W.pc t i - 1) (by change headOf (W.pc t i) ≤ _; omega) (by change _ < W.pc t i; omega) hl hta htb h5 h6 (by rw [sa, e1]; omega) (by rw [sb]; decide)
  rw [sa, sb, e1] at e5
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 h3, ld t.1.val, y - 1024, by rw [hpair]; simp, by unfold ld; omega, ?_, by omega, by rw [hn]; omega, by rw [hn], by omega⟩
  rw [← strip_eval, sameT_eq h4, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, adr_def]
  change (W.ρ t i (ans (W.pc t i - 1) 0) + 0) % 2 ^ 32 = _
  rw [e5]; unfold ld; omega

theorem saddr_count {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 273 ∨ W.pc t i = 326) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hsm : smBytes = 205940 := rfl
  obtain ⟨v, hv⟩ : ∃ v, (W.st t i).val (env k d t) x.src = some v := by
    rcases h with h | h
    · rw [h] at hx; obtain rfl := List.mem_singleton.1 (show x ∈ [(⟨.disp 193 32 0, 4, false, true⟩ : Tp)] from hx)
      exact ⟨_, rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 193 32 0) = some _ by rw [show (W.st t i).pc = 273 from h]; rfl)⟩
    · rw [h] at hx; obtain rfl := List.mem_singleton.1 (show x ∈ [(⟨.disp 233 32 0, 4, false, true⟩ : Tp)] from hx)
      exact ⟨_, rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.disp 233 32 0) = some _ by rw [show (W.st t i).pc = 326 from h]; rfl)⟩
  obtain ⟨hn, e, he, h1⟩ := countAt hi hp h hx hv
  exact ⟨v, hv, insm_own h1 (by rw [hn]; omega) (by rw [hn]; omega) (by rw [hn]) (by rw [hn]; decide)⟩

/-- **Every shared address lies in its window, on its size.** -/
theorem saddr_all {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  cases hb : sByHand.any (Nat.beq (W.pc t i)) with
  | false => exact saddr hi hp hb hx
  | true =>
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hb
    rw [Nat.beq_eq] at h2
    rw [← h2] at h1
    have key : ∀ p ∈ sByHand, (p = 273 ∨ p = 326) ∨ p ∈ sRange ∨ p ∈ sHeld ∨ p ∈ mapLs ∨ p ∈ [3598, 4234, 4873] := by decide
    rcases key _ h1 with h | h | h | h | h
    · exact saddr_count hi hp h hx
    · exact saddr_range hi hp hg h hx
    · exact saddr_held hi hp h hx
    · exact saddr_map hi hp hg h hx
    · exact saddr_sca hi hp hg h hx
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.saddr_all
