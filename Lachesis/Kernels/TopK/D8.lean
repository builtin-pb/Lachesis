import Kernels.TopK.D7

/-! # Bent trees, and a phase whose tickets are bounded by what the threads load -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What a thread is taken to be answered: at the word `x`, 0 instead of a number beyond the bound. -/
noncomputable def bendA (e : Env Reg Loc) (x : Fp) (B : Nat) (a : Act) (as : List Nat) : List Nat := match a with
  | .atom _ p _ => open Classical in if e.bytes (.sp .shared) 4 4 p = some x ∧ (∃ y, as = [y] ∧ ¬y < B) then [0] else as
  | _ => as
/-- The tree bent so, up to the next barrier. -/
noncomputable def cap (e : Env Reg Loc) (x : Fp) (B : Nat) : Tree → Tree
  | .done => .done
  | .more => .more
  | .tau T => .tau (cap e x B T)
  | .act a K => .act a (if a.ends = true then K else fun as => cap e x B (K (bendA e x B a as)))

theorem cap_bend {e : Env Reg Loc} {x : Fp} {B : Nat} : Bend e (fun fp y => fp = x → y < B) (cap e x B) where
  done := rfl
  more := rfl
  tau _ := rfl
  act a K := by
    refine ⟨_, rfl, fun h => ite_eq_left h, fun h as hb => ?_⟩
    rw [ite_eq_right (by rw [h]; decide)]
    congr 2
    unfold bendA
    cases a with
    | atom op p v =>
      simp only
      split
      · rename_i hc
        obtain ⟨hc, y, rfl, hy⟩ := hc
        exact absurd (hb op p v x y rfl hc rfl rfl) hy
      · rfl
    | _ => rfl
theorem cap_br {e : Env Reg Loc} {x : Fp} {B w : Nat} {T0 T1 : Tree} : cap e x B (br w T0 T1) = br w (cap e x B T0) (cap e x B T1) := by unfold br; split <;> rfl
theorem cap_act {e : Env Reg Loc} {x : Fp} {B : Nat} {a : Act} {K : List Nat → Tree} (h : a.ends = false) : cap e x B (.act a K) = .act a fun as => cap e x B (K (bendA e x B a as)) := by
  rw [cap, ite_eq_right (by rw [h]; decide)]

/-- The same with a word `x` that the phase only adds ones to, and bent trees. -/
theorem Ph.phaseX {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D : Loc → Prop} {first : Bool} {B b : Nat} {Fin After : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {R : Nat → Loc → Prop} {A : Loc → Prop} {x : Fp} {v0 r0 : Nat} {bd : Fp → Nat → Prop} {cp : Nat → Tree → Tree} (P : Nat → List Eff → Tree → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, O l → first = true → b ≤ 1 → ¬D l) (hx : x = [] ∨ M.word [] x = some v0 ∧ v0 + 1024 * r0 < 2 ^ 32) (hA : ∀ l, A l ∨ l ∈ x → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∀ t < 1024, ¬R t l)
    {M1 : Mem} {I1 : Loc → Prop} (hsh : Shown e M0 Inp M rd D first b Ts x v0 r0 M1 I1) (free : ∀ t < 1024, Free (e t) M1 I1 (R t) A x (v0 + 1024 * r0) r0 (Ts t))
    (hcp : ∀ t < 1024, Bend (e t) bd (cp t)) (htt : Tight e M rd D first b Ts R A x v0 bd)
    (run : ∀ w < 32, Ww e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ x ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) fun t => cp t (Ts t))
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, O l)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ l, O l → (M' l).plain) → (∀ l, ¬Wrote es l → M' l = M l) → (∀ l, ¬O l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → After M' Ts'') :
    Ph e M0 Inp rd O D first B Fin After b M Ts := by
  refine ⟨R, A, x, v0, r0, fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q)), ?_⟩
  have hw' {es : Nat → List Eff} {Ts' : Nat → Tree} (hP : ∀ t < 1024, P t (es t) (Ts' t)) : ∀ l, Wrote es l → O l := fun l ⟨t, ht, x, hx, hl⟩ => (own t ht _ _ (hP t ht) x hx).2 l hl
  constructor
  · exact hx
  · exact hA
  · exact ⟨M1, I1, hsh, free⟩
  · exact ⟨_, _, hcp, htt, run⟩
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨g1, g2⟩ := agree es fin Ts' hP hL
    have hw {t} (ht : t < 1024) {x} (hx : x ∈ es t) := own t ht _ _ (hP t ht) x hx
    refine ⟨⟨fun t ht t' ht' hne x hx y hy => ?_, fun t ht => ?_⟩, hw' hP, fun t ht fp v hx => ⟨fun l hl => hO l ((hw ht hx).2 l hl), fun h1 h2 l hl => hD l ((hw ht hx).2 l hl) h1 h2⟩, fun t ht _ _ _ hx => ((hw ht hx).1).elim, fun t ht _ _ hx => ((hw ht hx).1).elim, fun t ht _ _ hx => ((hw ht hx).1).elim⟩
    · have := g1 t ht t' ht' hne x hx y hy
      cases x <;> cases y <;> exact this
    · refine (List.Pairwise.imp_of_mem (R := Agree) (S := Follow) (fun {x y} hx hy h => ?_) (g2 t ht))
      have h1 := (hw ht hx).1; have h2 := (hw ht hy).1
      cases x <;> cases y <;> first | exact h | trivial | exact h1.elim | exact h2.elim
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨g1, g2⟩ := agree es fin Ts' hP hL
    obtain ⟨M', k1, k2, k3, k4⟩ := settle (M := M) fin (fun t ht x hx => (own t ht _ _ (hP t ht) x hx).1) g1 g2
    refine ⟨M', k1, next es fin Ts' M' hP hL (fun l hl => ?_) k2 (fun l hl => k2 l fun hw => hl (hw' hP l hw)) k3 k4⟩
    by_cases hw : Wrote es l
    · obtain ⟨t, ht, x, hx, hl'⟩ := hw
      have := (own t ht _ _ (hP t ht) x hx).1
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl'
      cases x
      case put => rw [k3 t ht _ _ hx i l hi]; trivial
      case tick => rw [k4 t ht _ _ _ _ hx i l hi]; trivial
      all_goals exact this.elim
    · rw [k2 l hw]; exact hO l hl
theorem Cta.phaseX {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D : Loc → Prop} {first : Bool} {B n b : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {R : Nat → Loc → Prop} {A : Loc → Prop} {x : Fp} {v0 r0 : Nat} {bd : Fp → Nat → Prop} {cp : Nat → Tree → Tree} (P : Nat → List Eff → Tree → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, O l → first = true → b ≤ 1 → ¬D l) (hx : x = [] ∨ M.word [] x = some v0 ∧ v0 + 1024 * r0 < 2 ^ 32) (hA : ∀ l, A l ∨ l ∈ x → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∀ t < 1024, ¬R t l)
    {M1 : Mem} {I1 : Loc → Prop} (hsh : Shown e M0 Inp M rd D first b Ts x v0 r0 M1 I1) (free : ∀ t < 1024, Free (e t) M1 I1 (R t) A x (v0 + 1024 * r0) r0 (Ts t))
    (hcp : ∀ t < 1024, Bend (e t) bd (cp t)) (htt : Tight e M rd D first b Ts R A x v0 bd)
    (run : ∀ w < 32, Ww e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ x ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) fun t => cp t (Ts t))
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, O l)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ l, O l → (M' l).plain) → (∀ l, ¬Wrote es l → M' l = M l) → (∀ l, ¬O l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta e M0 Inp rd O D first B Fin n (b + 1) M' Ts'') :
    Cta e M0 Inp rd O D first B Fin (n + 1) b M Ts :=
  .inr (Ph.phaseX P hO hD hx hA hsh free hcp htt run own agree next)


section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

/-- The counter's place, and how a ticket beyond the bound is bent. -/
def ff (N y : Nat) : Nat := if y < N then y else 0

theorem byt {a o : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) : (eb h hρ r q).bytes (.sp .shared) 4 4 a = some (wd (blk h hρ r) o) := h.bytes_sr _ (o := o) ha h2 rfl h4 (by omega)

/-- The bent turn. -/
noncomputable def sTc (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q N b0 bn p v : Nat) (Y : Tree) : Tree :=
  br (ind (bn ≤ b0)) (.act (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 128) 1) fun y => .act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + 1280, AluOp.apply (.shl 32) [(bendA (eb h hρ r q) (wd (blk h hρ r) 128) N (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 128) 1) y).getD 0 0, 2]]) 148096) [p]) fun _ => Y)
        (br (ind (¬bn = b0)) (.act (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 256) 1) fun y => br (gtU (y.getD 0 0) 2047) (.act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + 1280, AluOp.apply (.shl 32) [y.getD 0 0, 3]]) 528) [p, v]) fun _ => Y) (Y)) (Y))

theorem cap_sT {N b0 bn p v : Nat} {X : Tree} : cap (eb h hρ r q) (wd (blk h hρ r) 128) N (sT id (win k (tb h hρ r q) + 1280) b0 bn p v X) = sTc k d h hρ r q N b0 bn p v (cap (eb h hρ r q) (wd (blk h hρ r) 128) N X) := by
  have hne : (eb h hρ r q).bytes (.sp .shared) 4 4 (win k (tb h hρ r q) + 1280 + 256) ≠ some (wd (blk h hρ r) 128) := by
    rw [byt h hρ (o := 256) (by omega) (by omega) (by omega)]
    intro e; have := wd_inj (Option.some.inj e); omega
  have e2 (y : List Nat) : bendA (eb h hρ r q) (wd (blk h hρ r) 128) N (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 256) 1) y = y := by
    unfold bendA; exact ite_eq_right fun h => hne h.1
  unfold sT sTc
  simp only [cap_br, cap_act (a := .atom _ _ _) rfl, cap_act (a := .st _ _ _ _) rfl, e2, id]
  try rfl

/-- The turn in a stage's visits, bent. -/
noncomputable def sEc (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q N b0 s0 e j u K : Nat) (Y : Tree) : Tree := sTc k d h hρ r q N b0 (cb e K) (s0 + 2048 * j + 2 * q + e) (sv3 e u) Y
theorem cap_v8 {N b0 s0 a0 m : Nat} {X : Tree} : ∀ n j, cap (eb h hρ r q) (wd (blk h hρ r) 128) N (v8G (sE id (win k (tb h hρ r q) + 1280) b0 s0 q) a0 q m X n j) = v8G (sEc k d h hρ r q N b0 s0) a0 q m (cap (eb h hρ r q) (wd (blk h hρ r) 128) N X) n j
  | 0, j => rfl
  | n + 1, j => by
    rw [v8G, v8G, cap_br, cap_act rfl]
    refine congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => ?_)) rfl
    refine (cap_act rfl).trans (congrArg (Tree.act _) (funext fun _ => (cap_act rfl).trans (congrArg (Tree.act _) (funext fun _ => (cap_act rfl).trans (congrArg (Tree.act _) (funext fun _ => (cap_act rfl).trans (congrArg (Tree.act _) (funext fun _ => ?_))))))))
    change cap _ _ _ (sT id _ _ _ _ _ _) = _
    rw [cap_sT, cap_br]
    change _ = sTc k d h hρ r q N b0 _ _ _ _
    congr 1
    refine congrArg₂ (br _) ?_ (cap_v8 n (j + 1))
    change cap _ _ _ (sT id _ _ _ _ _ _) = _
    rw [cap_sT, cap_v8 n (j + 1)]; rfl

/-- The scatter's loop over the stages, at stage `i`. -/
noncomputable def lps (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q F m L b0 i : Nat) : Tree := T2195 (t := tb h hρ r q) F m (st L r) (ln L r) (sg L r) b0 i
theorem lps_eq0 {F m L b0 i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) :
    lps k d h hρ r q F (m + 1) L b0 i = .tau (v8G (sE id (win k (tb h hρ r q) + 1280) (b0 % 2 ^ 32) (16384 * i) q) (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) q (lm L r i) (if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else lps k d h hρ r q F m L b0 (i + 1)) 8 0) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  have hn := ln_le (r := r) hL2.2
  have h4 := sg_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  have hm : 0 < lm L r i ∧ lm L r i ≤ 16384 := by omega
  have e4 : AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [ln L r, AluOp.apply (.shl 32) [i, 14]], 16384] = lm L r i := by
    rw [a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, show AluOp.apply (.sub 32) [ln L r, i * 2 ^ 14 % 2 ^ 32] = ln L r - 16384 * i from (sb_eq (by omega) (by omega)).trans (by omega), min_eq h hρ (by omega) (by omega)]; rfl
  have e5 : AluOp.apply (.add 32) [AluOp.apply (.add 32) [v50 k (tb h hρ r q), AluOp.apply (.shl 32) [i, 15]], v54 k (tb h hρ r q)] = win k (tb h hρ r q) + (1280 + 32768 * i) + 4 * q := by
    rw [v50, v54, h19, a_shl, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, show Nat.min (15 % 2 ^ 32) 32 = 15 from rfl, a_add, a_add]; omega
  have h92 : v1342 k (tb h hρ r q) = 2 * q := by rw [v1342, h19, a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega
  have ho0 (j : Nat) (hj : j < 8) : AluOp.apply (.or 32) [2 * q, 2048 * j] = 2 * q + 2048 * j := by
    rw [a_or, Nat.or_comm, Nat.mul_comm 2048 j, show 2048 = 2 ^ 11 from rfl, or_add (by omega)]; omega
  have ho1 (j : Nat) (hj : j < 8) : AluOp.apply (.or 32) [2 * q, 2048 * j + 1] = 2 * q + 2048 * j + 1 := by
    rw [a_or, show 2048 * j + 1 = 2048 * j ||| 1 by rw [show 2048 * j = (1024 * j) * 2 ^ 1 by omega, or_add (by decide)], ← Nat.or_assoc, Nat.or_comm (2 * q), Nat.mul_comm 2048 j, show 2048 = 2 ^ 11 from rfl, or_add (by omega), show j * 2 ^ 11 + 2 * q = (1024 * j + q) * 2 ^ 1 by omega, or_add (by decide)]; omega
  have hd (j : Nat) (hj : j < 8) : dis 32 (win k (tb h hρ r q) + (1280 + 32768 * i) + 4 * q) ((17024 + 4096 * j : Nat) : Int) = win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q)) + 4096 * j := (disp (by omega)).trans (by omega)
  have hpb : AluOp.apply (.add 32) [2 * q, AluOp.apply (.shl 32) [i, 14]] = 16384 * i + 2 * q := by rw [a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, a_add]; omega
  have hY : T2683 (t := tb h hρ r q) F (T2195 (t := tb h hρ r q) F m) (st L r) (ln L r) (sg L r) b0 i = if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else lps k d h hρ r q F m L b0 (i + 1) := by
    rw [T2683_eq, show AluOp.apply (.add 32) [i, 1] = i + 1 from ad_eq (by omega), a_ne, show ind (¬(i + 1) % 2 ^ 32 = sg L r % 2 ^ 32) = ind (¬i + 1 = sg L r) from ind_iff (by omega)]
    split
    · exact br_not (not_not.2 ‹_›) _ _
    · exact br_yes ‹_› _ _
  rw [← hY]
  refine T2195_eq.trans (congrArg Tree.tau ?_)
  rw [e4, e5, h92, hpb]
  have hc0 : AluOp.apply (.add 32) [16384 * i + 2 * q, 2048] = 16384 * i + 2 * q + 2048 := ad_eq (by omega)
  have ad1 (c o : Nat) (ho : c + o < 2 ^ 32) : AluOp.apply (.add 32) [c, o] = c + o := ad_eq ho
  have o' (v j : Nat) (hv : v = AluOp.apply (.or 32) [v1342 k (tb h hρ r q), 2048 * j]) (hj : j < 8) : v = 2 * q + 2048 * j := by rw [hv, h92]; exact ho0 j hj
  have o1 (v j : Nat) (hv : v = AluOp.apply (.or 32) [v1342 k (tb h hρ r q), 2048 * j + 1]) (hj : j < 8) : v = 2 * q + 2048 * j + 1 := by rw [hv, h92]; exact ho1 j hj
  refine pair_eq (n := 7) (j := 0) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (by omega) (o1 _ 0 rfl (by omega)) hq (by omega) hm.2 rfl (hd 0 (by omega)) (by omega) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2243_eq (shr_lt32 _ _)) ?_
  refine T2263_eq.trans ?_
  refine pair_eq (n := 6) (j := 1) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 1 rfl (by omega)) (o1 _ 1 rfl (by omega)) hq (by omega) hm.2 rfl (hd 1 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2303_eq (shr_lt32 _ _)) ?_
  refine T2323_eq.trans ?_
  refine pair_eq (n := 5) (j := 2) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 2 rfl (by omega)) (o1 _ 2 rfl (by omega)) hq (by omega) hm.2 rfl (hd 2 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2363_eq (shr_lt32 _ _)) ?_
  refine T2383_eq.trans ?_
  refine pair_eq (n := 4) (j := 3) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 3 rfl (by omega)) (o1 _ 3 rfl (by omega)) hq (by omega) hm.2 rfl (hd 3 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2423_eq (shr_lt32 _ _)) ?_
  refine T2443_eq.trans ?_
  refine pair_eq (n := 3) (j := 4) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 4 rfl (by omega)) (o1 _ 4 rfl (by omega)) hq (by omega) hm.2 rfl (hd 4 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2483_eq (shr_lt32 _ _)) ?_
  refine T2503_eq.trans ?_
  refine pair_eq (n := 2) (j := 5) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 5 rfl (by omega)) (o1 _ 5 rfl (by omega)) hq (by omega) hm.2 rfl (hd 5 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2543_eq (shr_lt32 _ _)) ?_
  refine T2563_eq.trans ?_
  refine pair_eq (n := 1) (j := 6) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 6 rfl (by omega)) (o1 _ 6 rfl (by omega)) hq (by omega) hm.2 rfl (hd 6 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2603_eq (shr_lt32 _ _)) ?_
  refine T2623_eq.trans ?_
  refine pair_eq (n := 0) (j := 7) (s0 := 16384 * i) (f := id) (z := win k (tb h hρ r q) + 1280) (o' _ 7 rfl (by omega)) (o1 _ 7 rfl (by omega)) hq (by omega) hm.2 rfl (hd 7 (by omega)) (by (try simp only [hc0]); first | omega | (rw [ad1 _ _ (by omega)] <;> omega)) (by (try simp only [hc0]); first | (rw [ad1 _ _ (by omega)] <;> omega) | (rw [ad1 _ _ (by omega), ad1 _ _ (by omega)] <;> omega)) (fun u x => T2663_eq (shr_lt32 _ _)) ?_
  rfl
theorem lps_eq {F m L b0 i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb : b0 < 1024) (hi : i < sg L r) :
    lps k d h hρ r q F (m + 1) L b0 i = .tau (v8G (sE id (win k (tb h hρ r q) + 1280) b0 (16384 * i) q) (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) q (lm L r i) (if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else lps k d h hρ r q F m L b0 (i + 1)) 8 0) := by
  have := lps_eq0 h hρ (F := F) (m := m) (b0 := b0) hr hq hL2 hi
  rwa [Nat.mod_eq_of_lt (show b0 < 2 ^ 32 by omega)] at this
end
end Lachesis.TopK
