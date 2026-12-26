import Kernels.TopK.G4

/-! # PROBE1's count -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ

/-- An atomic at a word behind the staged scores is there, or nowhere. -/
theorem atom_any {R : Loc → Prop} {op : AtomOp} {o v : Nat} (ho : 1280 + o < 2 ^ 24) (h4 : o % 4 = 0) (hR : o + 4 ≤ 156416 → ∀ l ∈ wd (blk h hρ r) o, R l) : (Act.atom op (win k (tb h hρ r q) + (1280 + o)) v).into (eb h hρ r q) R := by
  by_cases h2 : o + 4 ≤ 156416
  · exact atom_intoR h hρ (o := o) rfl h2 h4 (hR h2)
  · intro fp he
    exfalso
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨_, h3, -⟩ := he
    have h5 : (eb h hρ r q).locate (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + o)) = none := by
      rw [h.locate_sh]
      obtain ⟨g1, g2⟩ := win_div (tb h hρ r q) (a := 1280 + o) (by change _ < 2 ^ 24; omega)
      rw [g1, g2, ite_eq_left rfl]; exact shLoc_out (by omega)
    rw [h5] at h3; simp [guard] at h3

omit h hρ in
/-- The probe's address of the key difference `x`. -/
theorem pb_adr {w x : Nat} (hw : w + 1280 + 2 ^ 24 ≤ 2 ^ 32) (hx : x < 2 ^ 32) : dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.and 32).apply [(AluOp.shr 32 false).apply [x, 9], 8388604]]) 148096 = w + (1280 + (148096 + 4 * (x / 2048 % 2 ^ 21))) := by
  have e : (AluOp.and 32).apply [(AluOp.shr 32 false).apply [x, 9], 8388604] = 4 * (x / 2048 % 2 ^ 21) := by
    rw [a_shr, a_and, show Nat.min (9 % 2 ^ 32) 32 = 9 from rfl, show 8388604 = (2 ^ 21 - 1) * 2 ^ 2 from rfl, and_mid, Nat.shiftRight_eq_div_pow]; omega
  rw [e, a_add, Nat.mod_eq_of_lt (by omega)]
  exact (disp (j := 148096) (by omega)).trans (by omega)

/-- The sub-bin of the score at place `p` of the block, in the probed bin `b`. -/
def sb1 (k : KLaunch) (d : KDecoded) (ρ L r b p : Nat) : Nat := (ek (val k d ρ L (st L r + p)) - bs b) / 2048

/-- PROBE1's turn at a score. -/
theorem Lw.pbE {L b p n j : Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hb : b < 1024) (hp : probed b) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (148096 + 4 * t) x)
    (hX : ∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gc (blk h hρ r) 148096 (fun p => kb k d ρ L r p = b) (sb1 k d ρ L r b) p x) X) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (TopK.pbE (win k (tb h hρ r q) + 1280) b (bs b) j (val k d ρ L (TopK.st L r + p)) X) := by
  have hw := win_r h hρ (q := q) hr
  have hv := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := TopK.st L r + p)
  have hk : kb k d ρ L r p = sbn (val k d ρ L (TopK.st L r + p)) := kb_sbn
  simp only [gc, sb1, hk] at hX
  generalize val k d ρ L (TopK.st L r + p) = u at *
  refine .pick (AluOp.gives_total _ (by decide) _) fun y hy => ?_
  have hsl := sbn_lt hv
  beta_reduce
  rw [List.getD_cons_zero, scB_16 hv hy, k16_eq hv, a_ne, Nat.mod_eq_of_lt (show sbn u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), ind_iff (show ¬b = sbn u ↔ ¬sbn u = b from not_congr eq_comm)]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := not_not.1 (ind_eq.1 hc)
    obtain ⟨g1, g2⟩ := bs_in hv hc hp
    have g3 := ek_lt hv
    rw [show (AluOp.sub 32).apply [ek u, bs b] = ek u - bs b from sb_eq g1 g3, pb_adr (by omega) (by omega), Nat.mod_eq_of_lt (show (ek u - bs b) / 2048 < 2 ^ 21 by omega)]
    refine Lw.atomR h hρ (o := 148096 + 4 * ((ek u - bs b) / 2048)) rfl (by omega) (by omega) (hh _ (by omega)) fun x hx => ?_
    have := hX x hx
    rwa [ite_eq_left hc] at this
  · have hc := ind_ne.1 hc
    have := hX 0 (by decide)
    rw [ite_eq_right hc, List.append_nil] at this
    exact this.mono (by omega)

/-- Its value-free side, for a score that is known; and for one that is not. -/
theorem Free.pbK {M1 : Mem} {I1 R A : Loc → Prop} {L b p r' j : Nat} {X : Tree} (hr : r < 8) (hb : b < 1024) (hp : probed b) (hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (148096 + 4 * t), A l) (hX : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' X) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (TopK.pbE (win k (tb h hρ r q) + 1280) b (bs b) j (val k d ρ L (TopK.st L r + p)) X) := by
  have hw := win_r h hρ (q := q) hr
  have hv := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := TopK.st L r + p)
  generalize val k d ρ L (TopK.st L r + p) = u at *
  refine .inr (.inl ⟨trivial, fun ys hys => ?_⟩)
  obtain ⟨y, rfl, hy⟩ : ∃ y, ys = [y] ∧ cvS.gives [(AluOp.shl 32).apply [u, 16]] y = true := hys.2
  have hsl := sbn_lt hv
  beta_reduce
  rw [List.getD_cons_zero, scB_16 hv hy, k16_eq hv, a_ne, Nat.mod_eq_of_lt (show sbn u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), ind_iff (show ¬b = sbn u ↔ ¬sbn u = b from not_congr eq_comm)]
  refine Free.br' (fun hc => ?_) fun _ => hX
  have hc := not_not.1 (ind_eq.1 hc)
  obtain ⟨g1, g2⟩ := bs_in hv hc hp
  have g3 := ek_lt hv
  rw [show (AluOp.sub 32).apply [ek u, bs b] = ek u - bs b from sb_eq g1 g3, pb_adr (by omega) (by omega), Nat.mod_eq_of_lt (show (ek u - bs b) / 2048 < 2 ^ 21 by omega)]
  exact .inr (.inl ⟨atom_intoR h hρ (o := 148096 + 4 * ((ek u - bs b) / 2048)) rfl (by omega) (by omega) fun l hl => ⟨hA _ (by omega) l hl, by simp⟩, fun _ _ => hX⟩)
theorem Free.pbA {M1 : Mem} {I1 R A : Loc → Prop} {z b1 bz r' j u : Nat} {X : Tree} (hr : r < 8) (hz : z = win k (tb h hρ r q) + 1280) (hA : ∀ o, 148096 ≤ o → o < 156416 → A (sr (blk h hρ r) o)) (hX : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' X) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (TopK.pbE z b1 bz j u X) := by
  have hw := win_r h hρ (q := q) hr
  subst hz
  refine .inr (.inl ⟨trivial, fun ys _ => Free.br' (fun _ => ?_) fun _ => hX⟩)
  rw [pb_adr (by omega) (by rw [a_sub]; unfold ofInt; omega)]
  exact .inr (.inl ⟨atom_any h hρ (by omega) (by omega) fun ho l hl => ⟨by obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact hA _ (by omega) (by omega), by simp⟩, fun _ _ => hX⟩)

omit h hρ in
set_option maxRecDepth 100000 in
theorem T11367_eq {t : Thread k} {F m L s n b0 rm bz g i : Nat} : T11367 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz g i = br ((AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [i, 1], g]) (T11372 (t := t) F L s n b0 rm g bz)
    (T10934 (t := t) F m L s n b0 rm bz g ((AluOp.add 32).apply [i, 1])) := rfl

/-- The start of stage `i`'s places, where thread `q` begins; and how many scores there are from there. -/
theorem stage_adr {n i : Nat} (hr : r < 8) (hq : q < 1024) (hi : i < 4) (hn : n < 2 ^ 32) (hin : 16384 * i ≤ n) : win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) = (AluOp.add 32).apply [(AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k (tb h hρ r q)] + 17024 ∧
    n - 16384 * i = (AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]] := by
  have hw := win_r h hρ (q := q) hr
  constructor
  · rw [v1342, show v2 k (tb h hρ r q) = q from th_val h hq, a_shl, a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl, show Nat.min (15 % 2 ^ 32) 32 = 15 from rfl, a_add, a_add]; omega
  · rw [a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, show (AluOp.sub 32).apply [n, i * 2 ^ 14 % 2 ^ 32] = n - i * 2 ^ 14 % 2 ^ 32 from sb_eq (by omega) hn]; omega

/-- The loop's rounds. -/
def prl (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q F L s b0 rm bz m i : Nat) : Tree := T10934 (t := tb h hρ r q) F m L s (ln L r) b0 rm bz (sg L r) i
set_option maxRecDepth 100000 in
theorem prl_eq {F L s b0 rm bz m i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) :
    prl k d h hρ r q F L s b0 rm bz (m + 1) i = .tau (TopK.vT (TopK.pbE (win k (tb h hρ r q) + 1280) b0 bz) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384)
      (if i + 1 = sg L r then T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) bz else prl k d h hρ r q F L s b0 rm bz m (i + 1)) 16 0) := by
  have hw := win_r h hρ (q := q) hr
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  obtain ⟨a1, a2⟩ := stage_adr h hρ (q := q) (n := ln L r) (i := i) hr hq (by omega) (by omega) (by omega)
  unfold prl
  rw [T10934_eq (t := tb h hρ r q) (th_val h hq) hq a2 (by omega) a1 (by omega), T11367_eq, show (AluOp.add 32).apply [i, 1] = i + 1 from ad_eq (by omega), show (AluOp.setp Cmp.ne 32 false).apply [i + 1, sg L r] = ind (¬i + 1 = sg L r) by rw [a_ne]; exact ind_iff (by omega)]
  congr 2
  split
  · rename_i hc; exact br_not (not_not.2 hc) _ _
  · rename_i hc; exact br_yes hc _ _

/-- What PROBE1's count leaves: how many of the block's scores lie in each sub-bin of the margin's bin. -/
structure Pc3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r b0 : Nat) (M : Mem) : Prop extends S3 k d h hρ L r M where
  hist : ∀ t < 2048, Holds4 M (blk h hρ r) (148096 + 4 * t) (num (ln L r) fun p => kb k d ρ L r p = b0 ∧ sb1 k d ρ L r b0 p = t)

theorem prb1 {F L B n b b0 : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {rdU : Loc → Prop} (hrU : ∀ o, rdU (sr (blk h hρ r) o)) (hF : 5 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hp : probed b0) (hM : Rc3 k d h hρ L r b0 148096 M) {s rm : Nat}
    (hT : ∀ q < 1024, ∃ y, cvB.gives [bh b0] y = true ∧ Ts q = prB (t := tb h hρ r q) F L s (ln L r) b0 rm (bs' y) (sg L r))
    (next : ∀ M Ts, Pc3 k d h hρ L r b0 M → (∀ q < 1024, Ts q = (T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) (bs b0)).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU (X3 k d h hρ r) (Dl k (blk h hρ r)) false (B + 200) Fin n (b + 1) M Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU (X3 k d h hρ r) (Dl k (blk h hρ r)) false (B + 200) Fin (n + 1) b M Ts := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  have hT' (q : Nat) (hq : q < 1024) : Ts q = prl k d h hρ r q F L s b0 rm (bs b0) F 0 := by
    obtain ⟨y, hy, e⟩ := hT q hq
    rw [e, bs_eq hb0 hp hy]
    unfold prB prl
    rw [a_eq, br_not (by omega)]
  have hoff {p j t : Nat} (hp : p < 8 * ((ln L r + 7) / 8)) (hj : j < 2) : sr (blk h hρ r) (17024 + 2 * p + j) ∉ wd (blk h hρ r) (148096 + 4 * t) := fun hl => by
    obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
  have hix {l : Loc} (hl : Ixs k d h hρ L r l) : rdU l ∧ ∃ y, M l = .num y := by
    obtain ⟨p, hp, j, hj, rfl⟩ := hl
    exact ⟨hrU _, _, hM.score p hp j hj⟩
  have hTe {q : Nat} : (T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) (bs b0)).rests ∧ (T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) (bs b0)).halts := ⟨rfl, rfl⟩
  have hend {M1 : Mem} {I1 R A : Loc → Prop} {q r0 : Nat} : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r0 (T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) (bs b0)) := .inl rfl
  refine Cta.count h hρ (o := 148096) (K := 2048) (n := ln L r) (V := vz (sg L r) (ln L r)) (vz_cover (by omega)) (by omega) (cnd := fun p => kb k d ρ L r p = b0) (f := sb1 k d ρ L r b0) (fun p _ hb => ?_) (by omega)
    hM.plain (fun _ _ h => by cases h) (fun t ht l hl => ⟨wd_x3 h hρ (by omega) hl, by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact hrU _⟩) hM.zero (fun q T => T = T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) (bs b0)) (fun q T e => by rw [e]; exact hTe.2)
    (M1 := M) (I1 := Ixs k d h hρ L r) (.inr ⟨rfl, fun l => ∃ o, 148096 ≤ o ∧ o < 156416 ∧ l = sr (blk h hρ r) o, by simp, fun q hq => ?_, fun l hl => ⟨?_, by simp, (hix hl).1, (fun h => by cases h), (hix hl).2⟩⟩) (fun q hq => ?_) (fun q hq rd' hrd => ?_) fun M' Ts' hpl hs hh hP => ?_
  · unfold sb1; rw [kb_sbn] at hb
    have := (bs_in val_lt hb hp).2; omega
  · rw [hT' q hq]
    exact (Free.vloop h hρ (c1 := 0) (r0 := 0) (fun m i hi => prl_eq h hρ hr hq hL2 hi) (fun _ => rfl) (E := fun _ => TopK.pbE (win k (tb h hρ r q) + 1280) b0 (bs b0)) (fun _ j u r' X hX => Free.pbA h hρ hr rfl (fun o h1 h2 => ⟨o, h1, h2, rfl⟩) hX) hend F 0 hpos).up (by omega)
  · rintro ⟨o, h1, _, e⟩
    obtain ⟨p, hp, j, hj, rfl⟩ := hl
    have := sr_inj e; omega
  · rw [hT' q hq]
    refine (Free.vloopK h hρ (w := fun _ => 0) (r0 := 0) hq hL2 (fun m i hi => prl_eq h hρ hr hq hL2 hi) (fun _ => rfl) hM.toS3 (fun _ h => h) (E := fun _ => TopK.pbE (win k (tb h hρ r q) + 1280) b0 (bs b0)) (fun i _ j _ r' X hp1 hX => ?_) hend F 0 hpos).up (by simp)
    exact Free.pbK h hρ hr hb0 hp (fun t ht l hl => ⟨t, ht, hl⟩) hX
  · rw [hT' q hq]
    have := Lw.vloop h hρ (M := M) (rd := rd') (Q := fun es T => Vs (gc (blk h hρ r) 148096 (fun p => kb k d ρ L r p = b0) (sb1 k d ρ L r b0)) (vz (sg L r) (ln L r) q) es ∧ T = T11372 (t := tb h hρ r q) F L s (ln L r) b0 rm (sg L r) (bs b0)) (lp := prl k d h hρ r q F L s b0 rm (bs b0))
      (g := gc (blk h hρ r) 148096 (fun p => kb k d ρ L r p = b0) (sb1 k d ρ L r b0)) (E := fun _ => TopK.pbE (win k (tb h hρ r q) + 1280) b0 (bs b0)) (Pd := fun es => ∀ x ∈ es, ∀ l ∈ x.locs, ¬Ixs k d h hρ L r l) (c0 := 2) (n0 := 0) hq hL2 (fun m i hi => prl_eq h hρ hr hq hL2 hi) hM.toS3 (fun es p x _ hP y hy => (List.mem_append.1 hy).elim (hP y) fun hy l hl => ?_)
      (fun l hl => ⟨hrd l (hix hl).1 (fun h => by cases h) fun t ht hl' => ?_, fun es hP x hx hl' => hP x hx l hl' hl⟩) (fun i hi j hj hlt n' es X _ hX => Lw.pbE h hρ hr hb0 hp (fun t ht => ⟨0, by decide, hM.zero t ht⟩) hX) (fun es _ hs => .stop ⟨hs, rfl⟩ hTe.1) (sg L r - 1) 0 [] [] F (by omega) (by omega) (by simp) Vs.nil rfl
    · exact this.mono (by omega)
    · unfold gc at hy; split at hy
      · rw [List.mem_singleton.1 hy] at hl; rintro ⟨p', h1, j, h2, rfl⟩; exact hoff h1 h2 hl
      · cases hy
    · obtain ⟨p, h1, j, h2, rfl⟩ := hl; exact hoff h1 h2 hl'
  · refine .inr ⟨⟨4372, fun q hq => by rw [hP q hq]; exact ⟨_, rfl⟩⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM.toS3.next h hρ hpl (fun l hl => hs l fun t ht hl' => hl (wd_x3 h hρ (by omega) hl')) fun p hp j hj => hs _ fun t _ => hoff hp hj, hh⟩ fun q hq => by rw [hT'' q hq, hP q hq]⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.prb1
