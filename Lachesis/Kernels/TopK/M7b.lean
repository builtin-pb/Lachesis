import Kernels.TopK.M7

/-! # A radix round: the digits' counts -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What holds between two rounds: the candidates' marks, the places filled and still to fill. -/
structure Rok (C : Cand) (S : Rou) : Prop where
  mark : ∀ j < 2048, C.ac j ≤ 1
  id : ∀ j < 2048, C.id j < 2 ^ 32
  fill : S.a + S.m = 2048
  some : 0 < S.m
  left : S.m ≤ allD C

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- The digits' counts cleared; counted; summed by warps. -/
structure DZero (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (M : Mem) : Prop extends Kept k d ρ c W M where
  hist : ∀ b < 256, Holds4 M c (144 + 4 * b) 0
  zero : Holds4 M c 0 0
structure DCount (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (C : Cand) (s : Nat) (M : Mem) : Prop extends Kept k d ρ c W M where
  hist : ∀ b < 256, Holds4 M c (144 + 4 * b) (cntD C s b)
  zero : Holds4 M c 0 0
structure DSum (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (C : Cand) (s : Nat) (M : Mem) : Prop extends Kept k d ρ c W M where
  warp : ∀ w < 8, Holds4 M c (1168 + 4 * w) (cumD C s (32 * w + 32) - cumD C s (32 * w))
  zero : Holds4 M c 0 0

/-- One candidate's count. -/
noncomputable def one1 (c : Nat) (C : Cand) (s j x : Nat) : List Eff := if C.ac j = 1 then [.tick (wd c (144 + 4 * dig (C.ke j) s)) (.alu (.add 32)) 1 x] else []

theorem ticks_one1 {c s j x b : Nat} {C : Cand} : (ticksAt (wd c (144 + 4 * b)) (one1 c C s j x)).length = (if C.ac j = 1 ∧ dig (C.ke j) s = b then 1 else 0) ∧ ∀ y ∈ ticksAt (wd c (144 + 4 * b)) (one1 c C s j x), y.1 = .alu (.add 32) ∧ y.2.1 = 1 := by
  classical
  unfold one1
  by_cases h1 : C.ac j = 1
  · rw [ite_eq_left h1]
    by_cases h2 : dig (C.ke j) s = b
    · rw [ite_eq_left ⟨h1, h2⟩, h2]; simp [ticksAt]
    · rw [ite_eq_right fun h => h2 h.2]
      have : ¬wd c (144 + 4 * dig (C.ke j) s) = wd c (144 + 4 * b) := fun h => h2 (by have := wd_inj h; omega)
      simp [ticksAt, this]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]; simp [ticksAt]
theorem one1_mem {c s j x : Nat} {C : Cand} {e : Eff} (he : e ∈ one1 c C s j x) : e = .tick (wd c (144 + 4 * dig (C.ke j) s)) (.alu (.add 32)) 1 x := by
  unfold one1 at he; split at he
  · exact List.mem_singleton.1 he
  · cases he

theorem Lw.cnt1 {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n b j s : Nat} {C : Cand} {es : List Eff} {X : Tree} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hj : C.ac j ≤ 1) (hM : ∀ b < 256, ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) (144 + 4 * b) x)
    (hX : ∀ x, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ one1 (blk h hρ 0) C s j x) X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (br (eq16 (fl (C.ac j))) (bump (digA b (C.ke j) s) X) X) := by
  rw [(fl_eq hj).1, (fl_eq hj).2]
  have hd := dig_lt (C.ke j) s
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have h1 : C.ac j = 1 := by have := ind_eq.1 hc; omega
    refine Lw.atomS h hρ (n := n) (o := 144 + 4 * dig (C.ke j) s) (by rw [hb, win0 h _ (rk0 h hρ)]; exact digA_eq _ _) (by omega) (by omega) (hM _ hd) fun x _ => ?_
    have := hX x
    unfold one1 at this; rwa [ite_eq_left h1] at this
  · have h1 : ¬C.ac j = 1 := by have := ind_ne.1 hc; omega
    have := hX 0
    unfold one1 at this; rw [ite_eq_right h1, List.append_nil] at this
    exact this.mono (by omega)

/-- What a counter's word holds after a phase of additions, and what is apart from all of them. -/
theorem radix2 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} (hR : Rok C S) (hM : DZero k d ρ (blk h hρ 0) W M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t1525 (th h (blk h hρ 0) q) F N C q S).next [])
    (next : ∀ M Ts, DCount k d ρ (blk h hρ 0) W C (ad S.s 24) M → (∀ q < 1024, Ts q = (t1544 (th h (blk h hρ 0) q) F N C q S).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize hs0 : ad S.s 24 = s at next
  have shape (q : Nat) : (t1525 (th h (blk h hρ 0) q) F N C q S).next [] = br (eq16 (fl (C.ac q))) (bump (digA (v50 k (th h (blk h hρ 0) q)) (C.ke q) s) (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k (th h (blk h hρ 0) q)) (C.ke (q + 1024)) s) (t1544 (th h (blk h hρ 0) q) F N C q S)) (t1544 (th h (blk h hρ 0) q) F N C q S)))
      (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k (th h (blk h hρ 0) q)) (C.ke (q + 1024)) s) (t1544 (th h (blk h hρ 0) q) F N C q S)) (t1544 (th h (blk h hρ 0) q) F N C q S)) := by rw [t1525_next, hs0]
  have mem {q : Nat} {es : List Eff} {e : Eff} (hes : ∃ x y, es = one1 (blk h hρ 0) C s q x ++ one1 (blk h hρ 0) C s (q + 1024) y) (he : e ∈ es) : ∃ b < 256, ∃ x, e = .tick (wd (blk h hρ 0) (144 + 4 * b)) (.alu (.add 32)) 1 x := by
    obtain ⟨x, y, rfl⟩ := hes
    rcases List.mem_append.1 he with he | he <;> exact ⟨_, dig_lt _ _, _, one1_mem h hρ he⟩
  refine Solo.phaseK h hρ (R := fun _ _ => False) (A := fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (144 + 4 * b)) (B := B + 46)
    (fun q es T => (∃ x y, es = one1 (blk h hρ 0) C s q x ++ one1 (blk h hρ 0) C s (q + 1024) y) ∧ T = t1544 (th h (blk h hρ 0) q) F N C q S) hM.toKept
    (fun l ⟨b, _, hl⟩ => ⟨wd_own hl, fun _ _ => id⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, shape q]
    have ff {b K : Nat} {X : Tree} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (144 + 4 * b)) [] (0 + 1024 * 0) 0 X) :
        Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (144 + 4 * b)) [] (0 + 1024 * 0) 0 (bump (digA b K s) X) :=
      .inr (.inl ⟨atom_into h hρ (o := 144 + 4 * dig K s) (by rw [hb, win0 h _ (rk0 h hρ)]; exact digA_eq _ _) (by have := dig_lt K s; omega) (by omega) fun l hl => ⟨⟨_, dig_lt _ _, hl⟩, by simp⟩, fun _ _ => hX⟩)
    have fX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (144 + 4 * b)) [] (0 + 1024 * 0) 0 (t1544 (th h (blk h hρ 0) q) F N C q S) := by
      unfold t1544 T1544; exact .inl rfl
    exact Free.br' (fun _ => ff rfl (Free.br' (fun _ => ff rfl fX) fun _ => fX)) fun _ => Free.br' (fun _ => ff rfl fX) fun _ => fX
  · refine Ww.lanes (P := fun q es T => (∃ x y, es = one1 (blk h hρ 0) C s q x ++ one1 (blk h hρ 0) C s (q + 1024) y) ∧ T = t1544 (th h (blk h hρ 0) q) F N C q S) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; unfold t1544 T1544; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, shape q']
    have hh : ∀ b < 256, ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) (144 + 4 * b) x := fun b hb => ⟨0, by decide, hM.hist b hb⟩
    refine Lw.cnt1 h hρ (n := B + 44) rfl (hR.mark q' (by omega)) hh fun x => Lw.cnt1 h hρ (n := B + 43) rfl (hR.mark _ (by omega)) hh fun y => .stop ⟨⟨x, y, by simp⟩, rfl⟩ ?_
    unfold t1544 T1544; exact rfl
  · intro e he
    obtain ⟨b, hb, x, rfl⟩ := mem hP.1 he
    exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      obtain ⟨b, hb, x, rfl⟩ := mem (hP q hq).1 hx
      obtain ⟨b', hb', x', rfl⟩ := mem (hP q' hq').1 hy
      by_cases he : b = b'
      · exact .inl (by rw [he])
      · exact .inr (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨3245, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM', fun b hb => ?_, hM.zero.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t1544 T1544; exact ⟨_, rfl⟩
    · have hle := (cumD_succ C s b).symm.le.trans ((cumD_le C s _).trans (allD_le C))
      have := settled_ones (n := fun q => (if C.ac q = 1 ∧ dig (C.ke q) s = b then 1 else 0) + if C.ac (q + 1024) = 1 ∧ dig (C.ke (q + 1024)) s = b then 1 else 0) hf (hM.hist b hb) (fun q hq => ?_) (by change 0 + cntD C s b < _; omega) (fun q hq x hx => ?_) hs htick
      · rw [Nat.zero_add] at this; exact this
      · obtain ⟨⟨x, y, hxy⟩, _⟩ := hP q hq
        obtain ⟨g1, g2⟩ := ticks_one1 h hρ (c := blk h hρ 0) (s := s) (j := q) (x := x) (b := b) (C := C)
        obtain ⟨g3, g4⟩ := ticks_one1 h hρ (c := blk h hρ 0) (s := s) (j := q + 1024) (x := y) (b := b) (C := C)
        have e : ticksAt (wd (blk h hρ 0) (144 + 4 * b)) (es q) = ticksAt (wd (blk h hρ 0) (144 + 4 * b)) (one1 (blk h hρ 0) C s q x) ++ ticksAt (wd (blk h hρ 0) (144 + 4 * b)) (one1 (blk h hρ 0) C s (q + 1024) y) := by
          rw [hxy]; unfold ticksAt; exact List.filterMap_append ..
        rw [e, List.length_append, g1, g3]
        exact ⟨rfl, fun z hz => (List.mem_append.1 hz).elim (g2 z) (g4 z)⟩
      · obtain ⟨b', hb', x', rfl⟩ := mem (hP q hq).1 hx
        by_cases he : b' = b
        · exact .inl ⟨_, _, _, by rw [he]⟩
        · exact .inr (wd_disj (by omega))
    · obtain ⟨b', hb', x', rfl⟩ := mem (hP q hq).1 hx
      exact wd_disj (o := 0) (o' := 144 + 4 * b') (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK
