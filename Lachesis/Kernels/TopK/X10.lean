import Kernels.TopK.X9
import Kernels.TopK.Order

/-! # The emission's phases, and the rescan whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem Free.tau' {e : Env Reg Loc} {M0 : Mem} {Inp : Loc → Prop} {R A : Loc → Prop} {x : Fp} {B r : Nat} {T : Tree} (hT : Free e M0 Inp R A x B r T) : Free e M0 Inp R A x B r (.tau T) := hT

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem Free.outG {q b c g : Nat} {X : Tree} {R A : Loc → Prop} (hb : b = v41 k (th h (blk h hρ 0) q)) (hR : ∀ g < 2048, ∀ l ∈ outw k ρ g, R l) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 X) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (TopK.outS b c g X) := by
  refine Free.br' (fun hg => Free.st' ?_ fun _ => hX) fun _ => hX
  rw [gtU, a_gtu, show 2047 % 2 ^ 32 = 2047 from rfl, ind_eq] at hg
  have e : AluOp.apply (.mulWide 32 false) [g, 4] = AluOp.apply (.mulWide 32 false) [g % 2 ^ 32, 4] := by rw [a_mulWide, a_mulWide, Nat.mod_mod]
  intro fps he fp hf l hl
  rw [e, out_adr h hρ hb (by omega), show [c].length = 1 from rfl, out_elems h _ hρ (show g % 2 ^ 32 < 2048 by omega) rfl] at he
  cases he
  rw [List.mem_singleton.1 hf] at hl
  exact hR _ (by omega) l hl

theorem Lw.em {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n P up i K : Nat} {Kf : Nat → Nat} {es : List Eff} {X : Tree} (hP : P < 2 ^ 32) (hi : i < 2 ^ 32) (hK : K = Kf i) (hK2 : K < 2 ^ 32)
    (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 8328 x) (h0 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 0 x)
    (hX : ∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ gem k ρ (blk h hρ 0) Kf P up i x) X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 2) es (emT (v41 k (th h (blk h hρ 0) q)) (win k (th h (blk h hρ 0) q)) P up i K X) := by
  subst hK
  unfold emT
  rw [leU, c_leu h hρ hK2 hP, neU, a_ne, Nat.mod_eq_of_lt hK2, Nat.mod_eq_of_lt hP, win0 h _ (rk0 h hρ)]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    refine Lw.atomS h hρ (n := n + 1) (o := 8328) (by omega) (by omega) (by omega) h1 fun x hx => ?_
    have := hX x hx
    unfold gem at this; rw [ite_eq_left (show P < Kf i by omega)] at this
    refine Lw.out h hρ (n := n) rfl hi (by rw [List.getD_cons_zero]; exact hx) ?_
    rw [List.getD_cons_zero]; simpa using this
  · have hc := ind_ne.1 hc
    refine Lw.br' (fun hc' => ?_) fun hc' => ?_
    · have hc' := not_not.1 (ind_eq.1 hc')
      refine Lw.atomS h hρ (n := n + 1) (o := 0) (by omega) (by omega) (by omega) h0 fun x hx => ?_
      have := hX x hx
      unfold gem at this; rw [ite_eq_right (show ¬P < Kf i by omega), ite_eq_left hc'] at this
      refine Lw.out h hρ (n := n) rfl hi (by rw [List.getD_cons_zero, ad, a_add]; exact Nat.mod_lt _ (by decide)) ?_
      rw [List.getD_cons_zero, ad, a_add]; simpa using this
    · have hc' := ind_ne.1 hc'
      have := hX 0 (by decide)
      unfold gem at this; rw [ite_eq_right (show ¬P < Kf i by omega), ite_eq_right hc', List.append_nil] at this
      exact this.mono (by omega)

theorem emit1 {n F B b L P rem : Nat} {M : Mem} {Ts : Nat → Tree} (hM : Mid k d ρ (blk h hρ 0) M) (hP : P < 2 ^ 32) (hMp : Holds4 M (blk h hρ 0) 8320 P) (hMr : Holds4 M (blk h hρ 0) 8324 rem)
    (hT : ∀ q < 1024, Ts q = (r22079 (th h (blk h hρ 0) q) (ck F L q)).next [])
    (next : ∀ M Ts, Mid k d ρ (blk h hρ 0) M → Holds4 M (blk h hρ 0) 8328 0 → Holds4 M (blk h hρ 0) 0 0 → Holds4 M (blk h hρ 0) 8324 rem → (∀ q < 1024, Ts q = (r22085 (th h (blk h hρ 0) q) (ck F L q) P).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  let Te (q p : Nat) : Tree := r22085 (th h (blk h hρ 0) q) (ck F L q) p
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wd (blk h hρ 0) 8328) 0, .put (wd (blk h hρ 0) 0) 0] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : ∃ o, (o = 8328 ∨ o = 0) ∧ e = .put (wd (blk h hρ 0) o) 0 := by
    simp only [lg] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
    · cases he
  have h20 {q : Nat} (hq : q < 1024) : v52 k (th h (blk h hρ 0) q) = ind (¬q = 0) := by rw [v52, (regs7 h hρ hq).1, a_ne]; exact ind_iff (by omega)
  refine Solo.phase h hρ (R := fun q l => q = 0 ∧ (l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0)) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = Te q P)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, r22079_next, h20 hq]
    have fX (p : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => q = 0 ∧ (l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0)) (fun _ => False) [] (0 + 1024 * 0) 0 (Te q p) := .inl rfl
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun hc => ?_) fun _ => fX _⟩)
    have hc := not_not.1 (ind_eq.1 hc)
    refine Free.st' (st_into h hρ (o := 8328) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ⟨hc, .inl ?_⟩) fun _ => Free.st' (st_into h hρ (o := 0) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ⟨hc, .inr ?_⟩) fun _ => fX _
    all_goals
      obtain rfl : i = 0 := by simpa using hi
      exact hl
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q P) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, r22079_next, h20 hq1]
    refine Lw.ldS h hρ (n := B + 44) (o := 8320) (x := fun _ => P) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (fun i hi => ⟨?_, hP⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) ?_
    · obtain rfl : i = 0 := by simpa using hi
      exact hMp
    · obtain rfl : i = 0 := by simpa using hi
      rcases hr.2 with hr | hr
      · exact wd_disj (o := 8320 + 4 * 0) (o' := 8328) (by omega) l hl hr
      · exact wd_disj (o := 8320 + 4 * 0) (o' := 0) (by omega) l hl hr
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := not_not.1 (ind_eq.1 hc)
      exact Lw.stS h hρ (n := B + 43) (o := 8328) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (Lw.stS h hρ (n := B + 42) (o := 0) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (.stop ⟨by simp only [lg]; rw [ite_eq_left hc]; simp, rfl⟩ rfl))
    · have hc := ind_ne.1 hc
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right hc], rfl⟩ rfl
  · rw [hP.1]; intro e he
    obtain ⟨_, _, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨o, h1, rfl⟩ := mem hx; obtain ⟨o', h2, rfl⟩ := mem hy
      by_cases he : o = o'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have e0 : es 0 = [.put (wd (blk h hρ 0) 8328) 0, .put (wd (blk h hρ 0) 0) 0] := by rw [(hP 0 (by omega)).1]; rfl
    refine ⟨⟨2034, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun j hj => hput 0 (by omega) _ _ (by rw [e0]; exact .head _) j _ (by simp [wd, hj])) (fun j hj => hput 0 (by omega) (wd (blk h hρ 0) 0) 0 (by rw [e0]; exact .tail _ (.head _)) j _ (by simp [wd, hj]))
      (hMr.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2]; exact ⟨_, rfl⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨o, ho, rfl⟩ := mem hx
      exact wd_disj (o := 8324) (o' := o) (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2]

theorem emit2 {n F B b L P rem : Nat} {M : Mem} {Ts : Nat → Tree} (hF : 4 ≤ F) (hL : L = len k ρ) (hL2 : 2048 < L ∧ L ≤ 16384) (hs0 : 0 < stride k) (hbd : sbase k ρ + 2 * stride k ≤ 2 ^ 64) (hM : Mid k d ρ (blk h hρ 0) M) (hP : P < 2 ^ 32) (hrem : rem ≤ 2048) (hup : (num L fun i => P < ske k d ρ i) = 2048 - rem)
    (heq : rem ≤ num L fun i => ske k d ρ i = P) (h1 : Holds4 M (blk h hρ 0) 8328 0) (h0 : Holds4 M (blk h hρ 0) 0 0) (hMr : Holds4 M (blk h hρ 0) 8324 rem)
    (hT : ∀ q < 1024, Ts q = (r22085 (th h (blk h hρ 0) q) (ck F L q) P).next []) : Solo h hρ (B + 46) (n + 2) b M Ts := by
  classical
  have hst := (len_le h hρ).1
  let g := gem k ρ (blk h hρ 0) (ske k d ρ) P (2048 - rem)
  have hoff : Off k g := fun i x e he l hl => not_given h (ρ := ρ) ((gem_own h hρ he).2 l hl)
  let c (q : Nat) : Ck := ck F L q
  have hTl (q up : Nat) (hq : q < 1024) : r22200 (th h (blk h hρ 0) q) (c q) P up = if m4 L + q < L then .tau (.act (.ld (.sp .global) 2 1 (sbase k ρ + 2 * (m4 L + q))) fun a => emT (v41 k (th h (blk h hρ 0) q)) (win k (th h (blk h hρ 0) q)) P up (m4 L + q) (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (r22348 (th h (blk h hρ 0) q) F)) else r22348 (th h (blk h hρ 0) q) F :=
    r22200_eq (c q) P up _ (ob43 h hρ hs0) (by simp only [c, ck]; omega) (by simp only [c, ck]; omega) (by simp only [c, ck]; omega) (by simp only [c, ck]; omega)
  have hptr {q : Nat} (hq : q < 1024) : AluOp.apply (.add 64) [v9 k (th h (blk h hρ 0) q), v71851 k (th h (blk h hρ 0) q)] = (sbase k ρ + 2 * (4 * q)) % 2 ^ 64 := by
    have e := ob43 h hρ (q := q) hs0
    rw [v43, a_add64] at e
    rw [v71851, show v2244 k (th h (blk h hρ 0) q) = 8 * q from (regs7 h hρ hq).2.2.2.1, a_add64, a_add64]; omega
  have hnx (q : Nat) (hq : q < 1024) : (r22085 (th h (blk h hρ 0) q) (c q) P).next [] = .act (.ld (.sp .shared) 4 1 (win k (th h (blk h hρ 0) q) + 9604)) fun a => br (AluOp.apply (.setp .ge 32 false) [4 * q, m4 L])
      (r22094 (th h (blk h hρ 0) q) (c q) P (sb 2048 (a.getD 0 0)) F ((sbase k ρ + 2 * (4 * q)) % 2 ^ 64) (4 * q)) (r22200 (th h (blk h hρ 0) q) (c q) P (sb 2048 (a.getD 0 0))) := by
    rw [r22085_next]
    refine congrArg _ (funext fun a => ?_)
    unfold r22094
    simp only [c, ck, hptr hq, (regs7 h hρ hq).2.2.1, ad_eq (show 4 * q + 1 < 2 ^ 32 by omega)]
  have mem {q : Nat} {es : List Eff} (hq : q < 1024) (hs : Vs g (vis L q) es) {e : Eff} (he : e ∈ es) : ∃ i x, e ∈ g i x := by
    obtain ⟨y, _, rfl⟩ := hs
    obtain ⟨i, _, he⟩ := List.mem_flatMap.1 he
    exact ⟨i, _, he⟩
  have hA (l : Loc) (hl : l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) (g : Nat) (hg : g < 2048) : l ∉ outw k ρ g := fun h2 => hl.elim (outw_wd h hρ hg l h2) (outw_wd h hρ hg l h2)
  refine Solo.phase h hρ (R := fun _ l => ∃ g < 2048, l ∈ outw k ρ g) (A := fun l => l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) (B := B + 46) (fun q es T => (q < 1024 ∧ Vs g (vis L q) es) ∧ T = r22348 (th h (blk h hρ 0) q) F)
    hM (fun l hl => ⟨hl.elim wd_own wd_own, fun _ _ ⟨g, hg, h2⟩ => hA l hl g hg h2⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, hnx q hq]
    have fE : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun l => l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) [] (0 + 1024 * 0) 0 (r22348 (th h (blk h hρ 0) q) F) := by obtain ⟨K, e⟩ := (r22348_next (t := th h (blk h hρ 0) q) F).1; rw [e]; exact .inl rfl
    have fT (up i K : Nat) (X : Tree) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun l => l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) [] (0 + 1024 * 0) 0 X) :
        Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun l => l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) [] (0 + 1024 * 0) 0 (emT (v41 k (th h (blk h hρ 0) q)) (win k (th h (blk h hρ 0) q)) P up i K X) := by
      have hO (b : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun l => l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) [] (0 + 1024 * 0) 0 (outS (v41 k (th h (blk h hρ 0) q)) i b X) := Free.outG h hρ rfl (fun g hg l hl => ⟨g, hg, hl⟩) hX
      unfold emT; rw [win0 h _ (rk0 h hρ)]
      exact Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 8328) (by omega) (by omega) (by omega) fun l hl => ⟨.inl hl, by simp⟩, fun _ _ => hO _⟩)) fun _ => Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 0) (by omega) (by omega) (by omega) fun l hl => ⟨.inr hl, by simp⟩, fun _ _ => hO _⟩)) fun _ => hX
    have fTl (up : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun l => l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0) [] (0 + 1024 * 0) 0 (r22200 (th h (blk h hρ 0) q) (c q) P up) := by
      rw [hTl q up hq]; split
      · refine Free.tau' (.inr (.inl ⟨trivial, fun a _ => ?_⟩))
        beta_reduce
        with_reducible exact fT up (m4 L + q) _ _ fE
      · exact fE
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => ?_) fun _ => fTl _⟩)
    exact Free.quads h hρ (L := L) (E := emT (v41 k (th h (blk h hρ 0) q)) (win k (th h (blk h hρ 0) q)) P (sb 2048 (a.getD 0 0))) (fT _) (R := r22094 (th h (blk h hρ 0) q) (c q) P (sb 2048 (a.getD 0 0))) (fun _ _ => rfl) (fun m a i hi => r22094_step (c q) P _ m a i hi) hL2.2 (fTl _) F _ (4 * q) (by omega)
  · refine Ww.lanes (P := fun q es T => (q < 1024 ∧ Vs g (vis L q) es) ∧ T = r22348 (th h (blk h hρ 0) q) F) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, hnx q' hq1]
    let rd' : Nat → Loc → Prop := fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ (¬(l ∈ wd (blk h hρ 0) 8328 ∨ l ∈ wd (blk h hρ 0) 0)) ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ g < 2048, l ∈ outw k ρ g
    have hrd (l : Loc) (hl : Given k l) : rd' q' l := ⟨rd0_given h hl, fun _ _ => id, fun h' => not_given h (ρ := ρ) (h'.elim wd_own wd_own) hl, by simp, fun _ _ _ ⟨g, hg, h'⟩ => not_given h (ρ := ρ) (c := blk h hρ 0) (.inr (outw_mine h hρ hg l h')) hl⟩
    have hsb : sb 2048 rem = 2048 - rem := sb_eq (by omega) (by decide)
    have hE : ∀ i < L, ∀ n es X, (∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => (q' < 1024 ∧ Vs g (vis L q') es) ∧ T = r22348 (th h (blk h hρ 0) q') F) n (es ++ g i x) X) →
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => (q' < 1024 ∧ Vs g (vis L q') es) ∧ T = r22348 (th h (blk h hρ 0) q') F) (n + 2) es (emT (v41 k (th h (blk h hρ 0) q')) (win k (th h (blk h hρ 0) q')) P (2048 - rem) i (ske k d ρ i) X) :=
      fun i hi n es X hX => Lw.em h hρ (Kf := ske k d ρ) hP (by omega) rfl (tk_lt _) ⟨0, by decide, h1⟩ ⟨0, by decide, h0⟩ hX
    have tail (es : List Eff) (hs : Vs g (vecs L q' 0) es) : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => (q' < 1024 ∧ Vs g (vis L q') es) ∧ T = r22348 (th h (blk h hρ 0) q') F) 4 es (r22200 (th h (blk h hρ 0) q') (c q') P (2048 - rem)) := by
      have hrest : (r22348 (th h (blk h hρ 0) q') F).rests := rfl
      rw [hTl q' _ hq1]
      by_cases ht : m4 L + q' < L
      · have hv : vis L q' = vecs L q' 0 ++ [m4 L + q'] := by unfold vis; rw [ite_eq_left ht]
        rw [ite_eq_left ht]
        refine .tau (Lw.sco1 h hρ (n := 2) hM.given (fun l hl => ⟨hrd l hl, fun e he hc => hs.off h hρ hoff e he l hc hl⟩) (i := m4 L + q') (by omega) rfl ?_)
        rw [List.getD_cons_zero, half1 (sco_lt _ _ _ _)]
        refine hE _ ht 0 es _ fun x hx => .stop ⟨⟨hq1, ?_⟩, rfl⟩ hrest
        rw [hv]
        exact hs.step (i := m4 L + q') (fun hm => by obtain ⟨e, _, h1, r, hr, h2⟩ := vecs_mem.1 hm; omega) hx
      · have hv : vis L q' = vecs L q' 0 := by unfold vis; rw [ite_eq_right ht, List.append_nil]
        rw [ite_eq_right ht]
        exact .stop ⟨⟨hq1, by rw [hv]; exact hs⟩, rfl⟩ hrest
    refine Lw.ldS h hρ (n := B + 44) (o := 8324) (x := fun _ => rem) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, ?_, by simp, fun _ _ _ ⟨g, hg, h'⟩ => outw_wd h hρ hg l h' hl⟩, by simp⟩) ?_
    · obtain rfl : i = 0 := by simpa using hi
      exact hMr
    · obtain rfl : i = 0 := by simpa using hi
      rintro (hl' | hl')
      · exact wd_disj (o := 8324 + 4 * 0) (o' := 8328) (by omega) l hl hl'
      · exact wd_disj (o := 8324 + 4 * 0) (o' := 0) (by omega) l hl hl'
    · change Lw _ _ rd' _ _ _ _ (br _ (r22094 _ (c q') P (sb 2048 rem) F _ _) (r22200 _ (c q') P (sb 2048 rem)))
      rw [a_geu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hsb]
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := ind_eq.1 hc
        have := Lw.quads h hρ (q := q') (c := 2) (n0 := 4) (g := g) (E := emT (v41 k (th h (blk h hρ 0) q')) (win k (th h (blk h hρ 0) q')) P (2048 - rem)) hM.given hrd hoff hL hL2.2 hE (R := r22094 (th h (blk h hρ 0) q') (c q') P (2048 - rem)) (fun m a i hi => r22094_step (c q') P _ m a i hi) 4 0 F [] [] (by omega) hF (by omega) Vs.nil (by simp) fun es hs => tail es (by simpa using hs)
        rw [show 4 * q' + 4096 * 0 = 4 * q' by omega] at this
        exact this.mono (m := B + 44) (by omega)
      · have hc := ind_ne.1 hc
        exact (tail [] (by rw [vecs_end (by omega)]; exact Vs.nil)).mono (m := B + 44) (by omega)
  · intro e he
    obtain ⟨i, x, he⟩ := mem hP.1.1 hP.1.2 he
    exact gem_own h hρ he
  · have ag := (emitted h hρ hL2.2 hf h1 h0 hup fun q hq => (hP q hq).1.2).1
    exact ⟨fun q hq q' hq' _ x hx y hy => ag q hq q' hq' x hx y hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag q hq q hq x hx y hy⟩
  · right
    refine ⟨⟨2296, fun q hq => ?_⟩, fun Ts'' hT'' => Solo.done h hρ (fun q hq => ?_) ?_⟩
    · rw [(hP q hq).2]; exact (r22348_next F).1
    · rw [hT'' q hq, (hP q hq).2]; exact (r22348_next F).2
    · obtain ⟨-, f, g1, g2⟩ := emitted h hρ hL2.2 hf h1 h0 hup fun q hq => (hP q hq).1.2
      have hs (i : Nat) : ske k d ρ i = ek (sco k d ρ i) := tk_ek (sco_lt _ _ _ _)
      have at_ {j : Nat} (hj : j < 2048) := g1 j hj (by omega)
      refine Lead.won (by omega) (Lead.of_pivot (A := 2048 - rem) (pv := P) (f := f) (fun j hj => ?_) (fun j hj => hL ▸ (at_ hj).1) (fun j hj j' hj' => g2 j (by omega) j' (by omega)) ?_ (by omega) (fun j hj => ?_) fun j hj hA => ?_)
      · obtain ⟨q, hq, h2⟩ := (at_ hj).2.1; exact hput q hq _ _ h2
      · rw [← hL]; exact ((num_congr fun i _ => by rw [hs]).trans hup).le
      · have := (at_ (j := j) (by omega)).2.2; rwa [ite_eq_left hj, hs] at this
      · have := (at_ hj).2.2; rwa [ite_eq_right (by omega), hs] at this
end
end Lachesis.TopK
#print axioms Lachesis.TopK.emit2
