import Kernels.TopK.E9
import Kernels.TopK.M8

/-! # The ties of a long row, ranked by block 0 from the workspace: the radix rounds

The rounds are those of a middle row (`M7`), of other lines, and with the counts and counters 148,096 bytes further on in the block's memory. -/

namespace Lachesis.TopK.Far
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What block 0 may change: its own memory but the mbarriers, and the row's. -/
def Own0 (k : KLaunch) (ρ c : Nat) (l : Loc) : Prop := ((∃ v u o, l = .byte v (some (c, u)) o) ∧ ∀ o < 32, l ≠ sr c o) ∨ Mine k ρ l
theorem wd_own {ρ c o : Nat} {l : Loc} (h : l ∈ wd c o) (ho : 32 ≤ o := by omega) : Own0 k ρ c l := by
  obtain ⟨j, _, rfl⟩ := wd_mem.1 h
  exact .inl ⟨⟨_, _, _, rfl⟩, fun o' h' e => by have := sr_inj e; omega⟩
structure Mid (k : KLaunch) (d : KDecoded) (ρ c : Nat) (M : Mem) : Prop where
  given : ∀ l, Given k l → M l = mem0 k d l
  plain : ∀ l, Own0 k ρ c l → (M l).plain


section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
omit h in
theorem own0 (_ : Setup k d) {c : Nat} {l : Loc} (hl : Own0 k ρ c l) : TopK.Own0 k ρ c l := hl.imp (fun h => h.1) id
include h in
theorem rd0_own {c : Nat} {l : Loc} (hl : Own0 k ρ c l) : Rd0 k ρ c l := TopK.rd0_own h (own0 h hl)

/-- The phases still to come of block 0. -/
abbrev Solo (B n b : Nat) (M : Mem) (Ts : Nat → Tree) : Prop :=
  Cta (fun q => env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Rd0 k ρ (blk h hρ 0)) (Own0 k ρ (blk h hρ 0)) (Dl k (blk h hρ 0)) false B (fun M Ts => (∀ t < 1024, Ts t = .done) ∧ Won k d ρ M) n b M Ts

variable {M : Mem} {R : Nat → Loc → Prop} {A : Loc → Prop} {B n b : Nat} {Ts : Nat → Tree} (P : Nat → List Eff → Tree → Prop)

/-- **One phase**: thread `t` ends it with a log and a tree of which `P t` holds. -/
theorem Solo.phase (hM : Mid k d ρ (blk h hρ 0) M) (hA : ∀ l, A l → Own0 k ρ (blk h hρ 0) l ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (env k d (th h (blk h hρ 0) t)) (mem0 k d) (Given k) (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run' : ∀ w < 32, Ww (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, Own0 k ρ (blk h hρ 0) l)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → Mid k d ρ (blk h hρ 0) M' → (∀ l, ¬Wrote es l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (∀ t < 1024, Ts' t = .done) ∧ Won k d ρ M' ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Solo h hρ B n (b + 1) M' Ts'') :
    Solo h hρ B (n + 1) b M Ts := by
  have run : ∀ w < 32, Ww (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (false = true → b ≤ 1 → ¬Dl k (blk h hρ 0) l) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts := by
    have e : (fun (t : Nat) (l : Loc) => Rd0 k ρ (blk h hρ 0) l ∧ (false = true → b ≤ 1 → ¬Dl k (blk h hρ 0) l) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) = fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l := by
      funext t l; simp
    rw [e]; exact run'
  refine .inr ⟨R, A, [], 0, 0, fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q)), ?_⟩
  have hO {es : Nat → List Eff} {Ts' : Nat → Tree} (hP : ∀ t < 1024, P t (es t) (Ts' t)) : ∀ l, Wrote es l → Own0 k ρ (blk h hρ 0) l := fun l ⟨t, ht, x, hx, hl⟩ => (own t ht _ _ (hP t ht) x hx).2 l hl
  constructor
  · exact .inl rfl
  · intro l hl
    replace hl : A l := by simpa using hl
    exact ⟨rd0_own h (hA l hl).1, (fun h => by cases h), (hA l hl).2⟩
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, free⟩
  · exact ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, run⟩
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨g1, g2⟩ := agree es fin Ts' hP hL
    have hw {t} (ht : t < 1024) {x} (hx : x ∈ es t) := own t ht _ _ (hP t ht) x hx
    refine ⟨⟨fun t ht t' ht' hne x hx y hy => ?_, fun t ht => ?_⟩, hO hP, fun t ht fp v hx => ⟨fun l hl => hM.plain l ((hw ht hx).2 l hl), (fun h => by cases h)⟩, fun t ht _ _ _ hx => ((hw ht hx).1).elim, fun t ht _ _ hx => ((hw ht hx).1).elim, fun t ht _ _ hx => ((hw ht hx).1).elim⟩
    · have := g1 t ht t' ht' hne x hx y hy
      cases x <;> cases y <;> exact this
    · refine (List.Pairwise.imp_of_mem (R := Agree) (S := Follow) (fun {x y} hx hy h => ?_) (g2 t ht))
      have h1 := (hw ht hx).1; have h2 := (hw ht hy).1
      cases x <;> cases y <;> first | exact h | trivial | exact h1.elim | exact h2.elim
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨g1, g2⟩ := agree es fin Ts' hP hL
    obtain ⟨M', g3, g4, g5, g6⟩ := settle (M := M) fin (fun t ht x hx => (own t ht _ _ (hP t ht) x hx).1) g1 g2
    have hM' : Mid k d ρ (blk h hρ 0) M' := by
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · rw [g4 l fun hw => not_given h (own0 h (hO hP l hw)) hl]; exact hM.given l hl
      · by_cases hw : Wrote es l
        · obtain ⟨t, ht, x, hx, hl'⟩ := hw
          have := (own t ht _ _ (hP t ht) x hx).1
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl'
          cases x
          case put => rw [g5 t ht _ _ hx i l hi]; trivial
          case tick => rw [g6 t ht _ _ _ _ hx i l hi]; trivial
          all_goals exact this.elim
        · rw [g4 l hw]; exact hM.plain l hl
    refine ⟨M', g3, ?_⟩
    rcases next es fin Ts' M' hP hL hM' g4 g5 g6 with h' | h'
    · exact .inl ⟨.inl h'.1, h'⟩
    · exact .inr h'
end

/-- The memory as always, and the row's output and workspace as in `W`. -/
structure Kept (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W M : Mem) : Prop extends Mid k d ρ c M where
  out : ∀ l, Mine k ρ l → M l = W l

/-- **One phase that stores in shared memory only.** -/
theorem Solo.phaseK (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {W M : Mem} {R : Nat → Loc → Prop} {A : Loc → Prop} {B n b : Nat} {Ts : Nat → Tree} (P : Nat → List Eff → Tree → Prop) (hM : Kept k d ρ (blk h hρ 0) W M) (hA : ∀ l, A l → Own0 k ρ (blk h hρ 0) l ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (env k d (th h (blk h hρ 0) t)) (mem0 k d) (Given k) (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ w < 32, Ww (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, ∃ o, 32 ≤ o ∧ l ∈ wd (blk h hρ 0) o)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → Kept k d ρ (blk h hρ 0) W M' → (∀ l, ¬Wrote es l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (∀ t < 1024, Ts' t = .done) ∧ Won k d ρ M' ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Solo h hρ B n (b + 1) M' Ts'') :
    Solo h hρ B (n + 1) b M Ts :=
  Solo.phase h hρ P hM.toMid hA free run (fun t ht es T hP x hx => ⟨(own t ht es T hP x hx).1, fun l hl => let ⟨_, a, b⟩ := (own t ht es T hP x hx).2 l hl; wd_own b a⟩) agree
    fun es fin Ts' M' hP hL hM' hs => next es fin Ts' M' hP hL ⟨hM', fun l hl => (hs l fun ⟨t, ht, x, hx, hl'⟩ => by
      obtain ⟨o, -, ho⟩ := (own t ht _ _ (hP t ht) x hx).2 l hl'
      obtain ⟨_, _, e⟩ := mine_heap h hl; obtain ⟨_, _, e'⟩ := wd_mem.1 ho; rw [e'] at e; cases e).trans (hM.out l hl)⟩ hs

section
variable {t : Thread k}

/-- How far the round's byte is shifted down. -/
def sh (S : Rou) : Nat := AluOp.apply (.sub 32) [24, AluOp.apply (.shl 32) [S.fb, 3]]
noncomputable def hd (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T2968 (t := t) F n S.a (C.ac q) (C.id q) (C.ke q) (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m
noncomputable def t2972 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T2972 (t := t) F (T2968 (t := t) F n) S.a (C.ac q) (C.id q) (C.ke q) (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m (sh S)
theorem hd_succ (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : hd t F (n + 1) C q S = .tau (br (v1140 k t) (.act (.st (.sp .shared) 4 (dis 32 (v1291 k t) 148240) [0]) fun _ => t2972 t F n C q S) (t2972 t F n C q S)) := rfl

abbrev digA (b K s : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, s], 2], 1020]]) 148240
noncomputable def t2991 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T2991 (t := t) F (T2968 (t := t) F n) S.a (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m (sh S) (fl (C.ac q)) (fl (C.ac (q + 1024)))
theorem t2972_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : (t2972 t F n C q S).next [] =
    br (eq16 (fl (C.ac q))) (bump (digA (v50 k t) (C.ke q) (sh S)) (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k t) (C.ke (q + 1024)) (sh S)) (t2991 t F n C q S)) (t2991 t F n C q S)))
      (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k t) (C.ke (q + 1024)) (sh S)) (t2991 t F n C q S)) (t2991 t F n C q S)) := by
  unfold t2972 T2972 T2982; rfl

noncomputable def t3019 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (c : Nat) : Tree := T3019 (t := t) F (T2968 (t := t) F n) S.a (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m (sh S) (fl (C.ac q)) (fl (C.ac (q + 1024))) c
theorem t2991_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : (t2991 t F n C q S).next [] =
    br (v1140 k t) (.act (.ld (.sp .shared) 4 1 (dis 32 (v1291 k t) 148240)) fun a =>
      sc 9784 1 (t.2.val % 32) (v393 k t) (a.getD 0 0) fun x1 => sc 9787 2 (t.2.val % 32) (v398 k t) x1 fun x2 => sc 9790 4 (t.2.val % 32) (v403 k t) x2 fun x3 => sc 9793 8 (t.2.val % 32) (v408 k t) x3 fun x4 => sc 9796 16 (t.2.val % 32) (v413 k t) x4 fun x5 =>
        br (v416 k t) (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 149264) [x5]) fun _ => t3019 t F n C q S (a.getD 0 0)) (t3019 t F n C q S (a.getD 0 0))) (t3019 t F n C q S 0) := by
  unfold t2991 T2991; rfl

noncomputable def t3059 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T3059 (t := t) F (T2968 (t := t) F n) S.a (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m (sh S) (fl (C.ac q)) (fl (C.ac (q + 1024)))
noncomputable def t3026 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (c x : Nat) : Tree := .act (.coll 9814 (x % 2 ^ 32) (reduxF (.add 32) 0)) fun a => .act (.coll 9816 (AluOp.apply .selp [x, 0, v423 k t] % 2 ^ 32) (reduxF (.add 32) 0)) fun a_1 =>
      sc 9817 1 (t.2.val % 32) (v393 k t) c fun x1 => sc 9820 2 (t.2.val % 32) (v398 k t) x1 fun x2 => sc 9823 4 (t.2.val % 32) (v403 k t) x2 fun x3 => sc 9826 8 (t.2.val % 32) (v408 k t) x3 fun x4 => sc 9829 16 (t.2.val % 32) (v413 k t) x4 fun x5 =>
        br (AluOp.apply (.or 1) [leU S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), AluOp.apply (.setp .lt 32 false) [ad (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)) c, S.m]])
          (.act (.st (.sp .shared) 4 (win k t + 149504) [v2 k t, sb (a.getD 0 0) (ad (a_1.getD 0 0) x5), sb S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), 0]) fun _ => t3059 t F n C q S) (t3059 t F n C q S)
theorem t3019_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (c : Nat) : (t3019 t F n C q S c).next [] =
    br (v1140 k t) (br (v1187 k t) (.act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 149264)) fun a => t3026 t F n C q S c (a.getD 0 0)) (t3026 t F n C q S c 0)) (t3059 t F n C q S) := by
  unfold t3019 T3019 T3026; rfl

/-- A candidate's turn: a higher digit is chosen; the threshold's digit waits, or in the last round takes a place from the end; a lower one is dropped. -/
def turnT (b z a on fa id K s d : Nat) (Y : Nat → Tree) : Tree :=
  br (eq16 fa) (br (leU (dig K s) d) (.act (.atom (.alu (.add 32)) (z + 149376) 1) fun x => outS b id (ad (x.getD 0 0) a) (Y 0))
    (br (AluOp.apply (.or 1) [AluOp.apply (.setp .lt 32 false) [dig K s, d], on]) (.act (.atom (.alu (.add 32)) (z + 149512) 4294967295) fun x => outS b id (sb 2048 (x.getD 0 0)) (Y 1))
      (Y (AluOp.apply .selp [1, 0, AluOp.apply (.setp .ge 32 false) [dig K s, d]])))) (Y 0)

noncomputable def t3119 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (fA fB up : Nat) : Tree := T3119 (t := t) F (T2968 (t := t) F n) S.a fA (C.id q) (C.ke q) fB (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m up
theorem T3090_eq (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (fA s fB d up : Nat) : T3090 (t := t) F (T2968 (t := t) F n) S.a fA (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.m s fB d up =
    turnT (v41 k t) (win k t) S.a (neU S.fb S.lb) fB (C.id (q + 1024)) (C.ke (q + 1024)) s d fun fB => t3119 t F n C q S fA fB up := by
  unfold turnT
  rw [br_flip]
  unfold T3090; rfl
theorem t3059_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : (t3059 t F n C q S).next [] = .act (.ld (.sp .shared) 4 2 (win k t + 149504)) fun a =>
    turnT (v41 k t) (win k t) S.a (neU S.fb S.lb) (fl (C.ac q)) (C.id q) (C.ke q) (sh S) (a.getD 0 0) fun fA => turnT (v41 k t) (win k t) S.a (neU S.fb S.lb) (fl (C.ac (q + 1024))) (C.id (q + 1024)) (C.ke (q + 1024)) (sh S) (a.getD 0 0) fun fB => t3119 t F n C q S fA fB (a.getD 1 0) := by
  simp only [← T3090_eq]
  unfold t3059 T3059; rfl

theorem t3119_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (fA fB up : Nat) : (t3119 t F n C q S fA fB up).next [] = .act (.st (.sp .shared) 4 (win k t + 149376) [0]) fun _ => .act (.bar 9944) fun _ =>
    br (gtU (ad S.fb 1) S.lb) (T2968 (t := t) F n (S.nx up).a fA (C.id q) (C.ke q) fB (C.id (q + 1024)) (C.ke (q + 1024)) (S.nx up).fb (S.nx up).lb (S.nx up).m) .done := by
  unfold t3119 T3119; rfl
end

theorem digA_eq (K s : Nat) : digA 1280 K s = 1280 + (148240 + 4 * dig K s) := by
  have h1 : AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, s], 2], 1020] = 4 * dig K s := by
    rw [dig_eq]
    generalize AluOp.apply (.shr 32 false) [K, s] = X
    rw [a_shl, a_and, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
    have : (X * 2 ^ 2 % 2 ^ 32) &&& 1020 = 4 * (X % 256) := by
      have hc : ∀ i < 10, Nat.testBit 1020 i = decide (2 ≤ i) := by decide +kernel
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, show 4 * (X % 256) = X % 2 ^ 8 * 2 ^ 2 by omega, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < 10
      · rw [hc i hi]; by_cases h2 : 2 ≤ i <;> simp [h2, show i < 32 by omega, show i - 2 < 8 ↔ i < 10 by omega, hi]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 1020 < 2 ^ 10 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [show ¬i - 2 < 8 by omega]
    rw [this]; omega
  unfold digA
  rw [h1, a_add, Nat.mod_eq_of_lt (by have := dig_lt K s; omega)]
  exact (disp (j := 148240) (by have := dig_lt K s; omega)).trans (by omega)
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- The digits' counts cleared; counted; summed by warps. -/
structure DZero (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (M : Mem) : Prop extends Kept k d ρ c W M where
  hist : ∀ b < 256, Holds4 M c (148240 + 4 * b) 0
  zero : Holds4 M c 148096 0
structure DCount (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (C : Cand) (s : Nat) (M : Mem) : Prop extends Kept k d ρ c W M where
  hist : ∀ b < 256, Holds4 M c (148240 + 4 * b) (cntD C s b)
  zero : Holds4 M c 148096 0
structure DSum (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (C : Cand) (s : Nat) (M : Mem) : Prop extends Kept k d ρ c W M where
  warp : ∀ w < 8, Holds4 M c (149264 + 4 * w) (cumD C s (32 * w + 32) - cumD C s (32 * w))
  zero : Holds4 M c 148096 0

/-- One candidate's count. -/
noncomputable def one1 (c : Nat) (C : Cand) (s j x : Nat) : List Eff := if C.ac j = 1 then [.tick (wd c (148240 + 4 * dig (C.ke j) s)) (.alu (.add 32)) 1 x] else []

theorem ticks_one1 {c s j x b : Nat} {C : Cand} : (ticksAt (wd c (148240 + 4 * b)) (one1 c C s j x)).length = (if C.ac j = 1 ∧ dig (C.ke j) s = b then 1 else 0) ∧ ∀ y ∈ ticksAt (wd c (148240 + 4 * b)) (one1 c C s j x), y.1 = .alu (.add 32) ∧ y.2.1 = 1 := by
  classical
  unfold one1
  by_cases h1 : C.ac j = 1
  · rw [ite_eq_left h1]
    by_cases h2 : dig (C.ke j) s = b
    · rw [ite_eq_left ⟨h1, h2⟩, h2]; simp [ticksAt]
    · rw [ite_eq_right fun h => h2 h.2]
      have : ¬wd c (148240 + 4 * dig (C.ke j) s) = wd c (148240 + 4 * b) := fun h => h2 (by have := wd_inj h; omega)
      simp [ticksAt, this]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]; simp [ticksAt]
theorem one1_mem {c s j x : Nat} {C : Cand} {e : Eff} (he : e ∈ one1 c C s j x) : e = .tick (wd c (148240 + 4 * dig (C.ke j) s)) (.alu (.add 32)) 1 x := by
  unfold one1 at he; split at he
  · exact List.mem_singleton.1 he
  · cases he

theorem Lw.cnt1 {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n b j s : Nat} {C : Cand} {es : List Eff} {X : Tree} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hj : C.ac j ≤ 1) (hM : ∀ b < 256, ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) (148240 + 4 * b) x)
    (hX : ∀ x, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ one1 (blk h hρ 0) C s j x) X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (br (eq16 (fl (C.ac j))) (bump (digA b (C.ke j) s) X) X) := by
  rw [(fl_eq hj).1, (fl_eq hj).2]
  have hd := dig_lt (C.ke j) s
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have h1 : C.ac j = 1 := by have := ind_eq.1 hc; omega
    refine Lw.atomS h hρ (n := n) (o := 148240 + 4 * dig (C.ke j) s) (by rw [hb, win0 h _ (rk0 h hρ)]; exact digA_eq _ _) (by omega) (by omega) (hM _ hd) fun x _ => ?_
    have := hX x
    unfold one1 at this; rwa [ite_eq_left h1] at this
  · have h1 : ¬C.ac j = 1 := by have := ind_ne.1 hc; omega
    have := hX 0
    unfold one1 at this; rw [ite_eq_right h1, List.append_nil] at this
    exact this.mono (by omega)

/-- What a counter's word holds after a phase of additions, and what is apart from all of them. -/
theorem radix2 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} (hR : Rok C S) (hM : DZero k d ρ (blk h hρ 0) W M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t2972 (th h (blk h hρ 0) q) F N C q S).next [])
    (next : ∀ M Ts, DCount k d ρ (blk h hρ 0) W C (sh S) M → (∀ q < 1024, Ts q = (t2991 (th h (blk h hρ 0) q) F N C q S).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize hs0 : sh S = s at next
  have shape (q : Nat) : (t2972 (th h (blk h hρ 0) q) F N C q S).next [] = br (eq16 (fl (C.ac q))) (bump (digA (v50 k (th h (blk h hρ 0) q)) (C.ke q) s) (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k (th h (blk h hρ 0) q)) (C.ke (q + 1024)) s) (t2991 (th h (blk h hρ 0) q) F N C q S)) (t2991 (th h (blk h hρ 0) q) F N C q S)))
      (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k (th h (blk h hρ 0) q)) (C.ke (q + 1024)) s) (t2991 (th h (blk h hρ 0) q) F N C q S)) (t2991 (th h (blk h hρ 0) q) F N C q S)) := by rw [t2972_next, hs0]
  have mem {q : Nat} {es : List Eff} {e : Eff} (hes : ∃ x y, es = one1 (blk h hρ 0) C s q x ++ one1 (blk h hρ 0) C s (q + 1024) y) (he : e ∈ es) : ∃ b < 256, ∃ x, e = .tick (wd (blk h hρ 0) (148240 + 4 * b)) (.alu (.add 32)) 1 x := by
    obtain ⟨x, y, rfl⟩ := hes
    rcases List.mem_append.1 he with he | he <;> exact ⟨_, dig_lt _ _, _, one1_mem h hρ he⟩
  refine Solo.phaseK h hρ (R := fun _ _ => False) (A := fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (148240 + 4 * b)) (B := B + 46)
    (fun q es T => (∃ x y, es = one1 (blk h hρ 0) C s q x ++ one1 (blk h hρ 0) C s (q + 1024) y) ∧ T = t2991 (th h (blk h hρ 0) q) F N C q S) hM.toKept
    (fun l ⟨b, _, hl⟩ => ⟨wd_own hl, fun _ _ => id⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, shape q]
    have ff {b K : Nat} {X : Tree} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (148240 + 4 * b)) [] (0 + 1024 * 0) 0 X) :
        Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (148240 + 4 * b)) [] (0 + 1024 * 0) 0 (bump (digA b K s) X) :=
      .inr (.inl ⟨atom_into h hρ (o := 148240 + 4 * dig K s) (by rw [hb, win0 h _ (rk0 h hρ)]; exact digA_eq _ _) (by have := dig_lt K s; omega) (by omega) fun l hl => ⟨⟨_, dig_lt _ _, hl⟩, by simp⟩, fun _ _ => hX⟩)
    have fX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 256, l ∈ wd (blk h hρ 0) (148240 + 4 * b)) [] (0 + 1024 * 0) 0 (t2991 (th h (blk h hρ 0) q) F N C q S) := by
      unfold t2991 T2991; exact .inl rfl
    exact Free.br' (fun _ => ff rfl (Free.br' (fun _ => ff rfl fX) fun _ => fX)) fun _ => Free.br' (fun _ => ff rfl fX) fun _ => fX
  · refine Ww.lanes (P := fun q es T => (∃ x y, es = one1 (blk h hρ 0) C s q x ++ one1 (blk h hρ 0) C s (q + 1024) y) ∧ T = t2991 (th h (blk h hρ 0) q) F N C q S) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; unfold t2991 T2991; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, shape q']
    have hh : ∀ b < 256, ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) (148240 + 4 * b) x := fun b hb => ⟨0, by decide, hM.hist b hb⟩
    refine Lw.cnt1 h hρ (n := B + 44) rfl (hR.mark q' (by omega)) hh fun x => Lw.cnt1 h hρ (n := B + 43) rfl (hR.mark _ (by omega)) hh fun y => .stop ⟨⟨x, y, by simp⟩, rfl⟩ ?_
    unfold t2991 T2991; exact rfl
  · intro e he
    obtain ⟨b, hb, x, rfl⟩ := mem hP.1 he
    exact ⟨wd_nodup, fun l hl => ⟨_, by omega, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      obtain ⟨b, hb, x, rfl⟩ := mem (hP q hq).1 hx
      obtain ⟨b', hb', x', rfl⟩ := mem (hP q' hq').1 hy
      by_cases he : b = b'
      · exact .inl (by rw [he])
      · exact .inr (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨9774, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM', fun b hb => ?_, hM.zero.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t2991 T2991; exact ⟨_, rfl⟩
    · have hle := (cumD_succ C s b).symm.le.trans ((cumD_le C s _).trans (allD_le C))
      have := settled_ones (n := fun q => (if C.ac q = 1 ∧ dig (C.ke q) s = b then 1 else 0) + if C.ac (q + 1024) = 1 ∧ dig (C.ke (q + 1024)) s = b then 1 else 0) hf (hM.hist b hb) (fun q hq => ?_) (by change 0 + cntD C s b < _; omega) (fun q hq x hx => ?_) hs htick
      · rw [Nat.zero_add] at this; exact this
      · obtain ⟨⟨x, y, hxy⟩, _⟩ := hP q hq
        obtain ⟨g1, g2⟩ := ticks_one1 h hρ (c := blk h hρ 0) (s := s) (j := q) (x := x) (b := b) (C := C)
        obtain ⟨g3, g4⟩ := ticks_one1 h hρ (c := blk h hρ 0) (s := s) (j := q + 1024) (x := y) (b := b) (C := C)
        have e : ticksAt (wd (blk h hρ 0) (148240 + 4 * b)) (es q) = ticksAt (wd (blk h hρ 0) (148240 + 4 * b)) (one1 (blk h hρ 0) C s q x) ++ ticksAt (wd (blk h hρ 0) (148240 + 4 * b)) (one1 (blk h hρ 0) C s (q + 1024) y) := by
          rw [hxy]; unfold ticksAt; exact List.filterMap_append ..
        rw [e, List.length_append, g1, g3]
        exact ⟨rfl, fun z hz => (List.mem_append.1 hz).elim (g2 z) (g4 z)⟩
      · obtain ⟨b', hb', x', rfl⟩ := mem (hP q hq).1 hx
        by_cases he : b' = b
        · exact .inl ⟨_, _, _, by rw [he]⟩
        · exact .inr (wd_disj (by omega))
    · obtain ⟨b', hb', x', rfl⟩ := mem (hP q hq).1 hx
      exact wd_disj (o := 148096) (o' := 148240 + 4 * b') (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2]
end
attribute [local irreducible] cntD cumD allD
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem adr1135 {q : Nat} (hq : q < 1024) : dis 32 (v1291 k (th h (blk h hρ 0) q)) 148240 = 1280 + (148240 + 4 * q) := by
  have h19 : v2 k (th h (blk h hρ 0) q) = q := th_val h hq
  rw [v1291, v1274, v50, v1090, v54, h19, win0 h _ (rk0 h hρ), a_shl, a_shl, a_add, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show AluOp.apply (.sub 32) [(0 + 1280 + q * 2 ^ 3 % 2 ^ 32) % 2 ^ 32, q * 2 ^ 2 % 2 ^ 32] = 1280 + 4 * q from (sb_eq (by omega) (by omega)).trans (by omega)]
  exact (disp (j := 148240) (by omega)).trans (by omega)
theorem adr418' {q : Nat} (hq : q < 1024) : dis 32 (v418 k (th h (blk h hρ 0) q)) 149264 = 1280 + (149264 + 4 * (q / 32)) := by
  rw [v418, v417, v50, (v41s h hρ (r := 0) hq).2, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact (disp (j := 149264) (by omega)).trans (by omega)
theorem adr421' {q : Nat} (hq : q < 1024) : dis 32 (v421 k (th h (blk h hρ 0) q)) 149264 = 1280 + (149264 + 4 * (q % 32)) := by
  rw [v421, v50, v419, (v41s h hρ (r := 0) hq).1, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact (disp (j := 149264) (by omega)).trans (by omega)
theorem v1158_ {q : Nat} (hq : q < 1024) : v1140 k (th h (blk h hρ 0) q) = ind (255 < q) ∧ v1140 k (th h (blk h hρ 0) q) = ind (255 < q) ∧ v1140 k (th h (blk h hρ 0) q) = ind (255 < q) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  rw [v1140, v2, hv, a_gtu, Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]; exact ⟨rfl, rfl, rfl⟩

noncomputable def log7 (c : Nat) (C : Cand) (s q : Nat) : List Eff := if q % 32 = 31 ∧ q < 256 then [.put (wd c (149264 + 4 * (q / 32))) (cumD C s (q + 1) - cumD C s (32 * (q / 32)))] else []
theorem radix3 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} (hM : DCount k d ρ (blk h hρ 0) W C (sh S) M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t2991 (th h (blk h hρ 0) q) F N C q S).next [])
    (next : ∀ M Ts, DSum k d ρ (blk h hρ 0) W C (sh S) M → (∀ q < 1024, Ts q = (t3019 (th h (blk h hρ 0) q) F N C q S (dcnt C (sh S) q)).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize sh S = s at *
  have hcl (n : Nat) : cumD C s n < 2 ^ 32 := ((cumD_le C s n).trans (allD_le C)).trans_lt (by decide)
  have rest (q c : Nat) : (t3019 (th h (blk h hρ 0) q) F N C q S c).halts ∧ (t3019 (th h (blk h hρ 0) q) F N C q S c).rests := by unfold t3019 T3019; exact ⟨rfl, rfl⟩
  refine Solo.phaseK h hρ (R := fun q l => q % 32 = 31 ∧ q < 256 ∧ l ∈ wd (blk h hρ 0) (149264 + 4 * (q / 32))) (A := fun _ => False) (B := B + 46)
    (fun q es T => es = log7 (blk h hρ 0) C s q ∧ T = t3019 (th h (blk h hρ 0) q) F N C q S (dcnt C s q)) hM.toKept (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, t2991_next, (v1158_ h hρ hq).1]
    have fX (c : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => q % 32 = 31 ∧ q < 256 ∧ l ∈ wd (blk h hρ 0) (149264 + 4 * (q / 32))) (fun _ => False) [] (0 + 1024 * 0) 0 (t3019 (th h (blk h hρ 0) q) F N C q S c) := by
      unfold t3019 T3019; exact .inl rfl
    refine Free.br' (fun h1 => .inr (.inl ⟨trivial, fun a _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun hb => ?_) fun _ => fX _⟩)) fun _ => fX _
    have h1160 : v416 k (th h (blk h hρ 0) q) = ind (¬q % 32 = 31) := (lanes_v h hρ hq).2.2.2.2.2
    rw [h1160, ind_eq, not_not] at hb
    refine Free.st' (st_into h hρ (adr418' h hρ hq) (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨hb, by have := ind_eq.1 h1; omega, ?_⟩) fun _ => fX _
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hv {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    by_cases hw8 : 8 ≤ w
    · refine Ww.lanes (P := fun q es T => es = log7 (blk h hρ 0) C s q ∧ T = t3019 (th h (blk h hρ 0) q) F N C q S (dcnt C s q)) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _ _).1
      rw [hT _ (hq0 hq), t2991_next, (v1158_ h hρ (hq0 hq)).1, br_pos (ind_ne.2 (by omega))]
      have e : dcnt C s (32 * w + q) = 0 := by unfold dcnt; rw [ite_eq_right (by omega)]
      exact .stop ⟨by unfold log7; rw [ite_eq_right (by omega)], by rw [e]⟩ (rest _ _).2
    · refine .run (n := B + 45) (fun q es T => es = [] ∧ T = sc 9784 1 q (v393 k (th h (blk h hρ 0) (32 * w + q))) (cntD C s (32 * w + q)) fun x1 => sc 9787 2 q (v398 k (th h (blk h hρ 0) (32 * w + q))) x1 fun x2 => sc 9790 4 q (v403 k (th h (blk h hρ 0) (32 * w + q))) x2 fun x3 => sc 9793 8 q (v408 k (th h (blk h hρ 0) (32 * w + q))) x3 fun x4 => sc 9796 16 q (v413 k (th h (blk h hρ 0) (32 * w + q))) x4 fun x5 =>
        br (v416 k (th h (blk h hρ 0) (32 * w + q))) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (th h (blk h hρ 0) (32 * w + q))) 149264) [x5]) fun _ => t3019 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S (cntD C s (32 * w + q))) (t3019 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S (cntD C s (32 * w + q)))) (fun q hq => ?_) fun es Ts' hP => ?_
      · rw [hT _ (hq0 hq), t2991_next, (v1158_ h hρ (hq0 hq)).1, br_zero (ind_eq.2 (by omega)), hv hq]
        have hq1 := hq0 hq
        have hlt : 32 * w + q < 256 := by omega
        generalize 32 * w + q = q' at *
        refine Lw.ldS h hρ (n := B + 44) (x := fun _ => cntD C s q') (adr1135 h hρ hq1) (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, by have := cumD_succ C s q'; have := hcl (q' + 1); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) (.stop ⟨rfl, by simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero]⟩ rfl)
        · obtain rfl : i = 0 := by simpa using hi
          exact hM.hist q' hlt
        · obtain rfl : i = 0 := by simpa using hi
          exact wd_disj (o := 148240 + 4 * q' + 4 * 0) (o' := 149264 + 4 * (t' / 32)) (by omega) l hl hr.2.2
      · have hl {q : Nat} (hq : q < 32) := lanes_v h hρ (hq0 hq)
        refine Ww.scan5 (n := B + 40) (D := cumD C s) (x0 := fun q => cntD C s (32 * w + q)) (fun _ _ => cumD_mono C s) hcl (fun q hq => (hP q hq).2) (fun q hq => by have := cumD_succ C s (32 * w + q); omega) (fun q hq => ?_) fun T1 h1 => ?_
        · have := hl hq; rw [show (32 * w + q) % 32 = q by omega] at this
          exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
        refine Ww.lanes (P := fun q es T => es = log7 (blk h hρ 0) C s q ∧ T = t3019 (th h (blk h hρ 0) q) F N C q S (dcnt C s q)) (n := B + 39) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _ _).1
        rw [h1 q hq, (hP q hq).1]
        have h1160 : v416 k (th h (blk h hρ 0) (32 * w + q)) = ind (¬(32 * w + q) % 32 = 31) := (hl hq).2.2.2.2.2
        have hq1 := hq0 hq
        have hlt : 32 * w + q < 256 := by omega
        have hqw : 32 * w = 32 * ((32 * w + q) / 32) := by omega
        rw [h1160, hqw]
        rw [← hqw]
        have e : dcnt C s (32 * w + q) = cntD C s (32 * w + q) := by unfold dcnt; rw [ite_eq_left hlt]
        have hv5 := hcl (32 * w + q + 1)
        refine Lw.br' (fun hb => ?_) fun hb => ?_
        · have hb := ind_eq.1 hb
          refine Lw.stS h hρ (n := B + 38) (adr418' h hρ hq1) (by simp <;> omega) (by simp) (by simp <;> omega) (.stop ⟨?_, by rw [e]⟩ (rest _ _).2)
          unfold log7
          rw [ite_eq_left ⟨by omega, hlt⟩, ← hqw]
          simp only [List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append]
          rw [Nat.mod_eq_of_lt (by omega)]
        · have hb := ind_ne.1 hb
          exact .stop ⟨by unfold log7; rw [ite_eq_right (by omega)], by rw [e]⟩ (rest _ _).2
  · rw [hP.1]; intro e he
    unfold log7 at he; split at he
    · rw [List.mem_singleton.1 he]; exact ⟨wd_nodup, fun l hl => ⟨_, by omega, hl⟩⟩
    · cases he
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1, log7] at hx; rw [(hP q' hq').1, log7] at hy
      split at hx
      · split at hy
        · obtain rfl := List.mem_singleton.1 hx; obtain rfl := List.mem_singleton.1 hy
          by_cases he : q = q'
          · subst he; exact .inr ⟨rfl, rfl⟩
          · exact .inl (wd_disj (by omega))
        · cases hy
      · cases hx
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨9802, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM', fun w hw => ?_, hM.zero.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t3019 T3019; exact ⟨_, rfl⟩
    · have hx : .put (wd (blk h hρ 0) (149264 + 4 * w)) (cumD C s (32 * w + 32) - cumD C s (32 * w)) ∈ es (32 * w + 31) := by
        rw [(hP _ (by omega)).1, log7, ite_eq_left (by omega), List.mem_singleton, show (32 * w + 31) / 32 = w by omega]
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · rw [(hP q hq).1, log7] at hx
      split at hx
      · rw [List.mem_singleton.1 hx] at hl'
        exact wd_disj (o := 148096) (o' := 149264 + 4 * (q / 32)) (by omega) l hl hl'
      · cases hx
    · rw [hT'' q hq, (hP q hq).2]
end
instance (C s m b) : Decidable (IsDg C s m b) := by unfold IsDg; infer_instance
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- The digit found, how many lie above it, how many of its own are still to be chosen. -/
structure DFound (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (C : Cand) (s m b : Nat) (M : Mem) : Prop extends Kept k d ρ c W M where
  dg : b < 256 ∧ IsDg C s m b
  zero : Holds4 M c 148096 0
  w0 : Holds4 M c 148224 b
  w1 : Holds4 M c 148228 (allD C - cumD C s (b + 1))
  w2 : Holds4 M c 148232 (m - (allD C - cumD C s (b + 1)))

noncomputable def log8 (c : Nat) (C : Cand) (s m q : Nat) : List Eff :=
  if q < 256 ∧ IsDg C s m q then [.put (wd c 148224) q, .put (wd c 148228) (allD C - cumD C s (q + 1)), .put (wd c 148232) (m - (allD C - cumD C s (q + 1))), .put (wd c 148236) 0] else []

theorem radix4 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} (hR : Rok C S) (hM : DSum k d ρ (blk h hρ 0) W C (sh S) M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t3019 (th h (blk h hρ 0) q) F N C q S (dcnt C (sh S) q)).next [])
    (next : ∀ M Ts b', DFound k d ρ (blk h hρ 0) W C (sh S) S.m b' M → (∀ q < 1024, Ts q = (t3059 (th h (blk h hρ 0) q) F N C q S).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize sh S = s at *
  obtain ⟨dg, hdg, hdg'⟩ := dg_exists (s := s) hR.some hR.left
  have hal := allD_le C
  have hcl' (n : Nat) : cumD C s n ≤ allD C := cumD_le C s n
  have hcl (n : Nat) : cumD C s n < 2 ^ 32 := (hcl' n).trans_lt (by omega)
  have hm := hR.left
  have rest (q : Nat) : (t3059 (th h (blk h hρ 0) q) F N C q S).halts ∧ (t3059 (th h (blk h hρ 0) q) F N C q S).rests := by unfold t3059 T3059; exact ⟨rfl, rfl⟩
  have hmem {q : Nat} {e : Eff} (he : e ∈ log8 (blk h hρ 0) C s S.m q) : q = dg ∧ ∃ i < 4, ∃ v, e = .put (wd (blk h hρ 0) (148224 + 4 * i)) v ∧ v = [dg, allD C - cumD C s (dg + 1), S.m - (allD C - cumD C s (dg + 1)), 0].getD i 0 := by
    unfold log8 at he; split at he
    · rename_i hc
      obtain rfl := dg_unique hc.2 hdg'
      refine ⟨rfl, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      exacts [⟨0, by omega, _, rfl, by simp⟩, ⟨1, by omega, _, rfl, by simp⟩, ⟨2, by omega, _, rfl, by simp⟩, ⟨3, by omega, _, rfl, by simp⟩]
    · cases he
  refine Solo.phaseK h hρ (R := fun _ l => ∃ i < 4, l ∈ wd (blk h hρ 0) (148224 + 4 * i)) (A := fun _ => False) (B := B + 46)
    (fun q es T => es = log8 (blk h hρ 0) C s S.m q ∧ T = t3059 (th h (blk h hρ 0) q) F N C q S) hM.toKept (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, t3019_next]
    have fX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ 0) (148224 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (t3059 (th h (blk h hρ 0) q) F N C q S) := by
      unfold t3059 T3059; exact .inl rfl
    have fY (c x : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ 0) (148224 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (t3026 (th h (blk h hρ 0) q) F N C q S c x) :=
      .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun _ => Free.st' (st_into h hρ (o := 148224) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ⟨i, hi, hl⟩) fun _ => fX) fun _ => fX⟩)⟩)
    exact Free.br' (fun _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => fY _ _⟩)) fun _ => fY _ _) fun _ => fX
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hv {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    by_cases hw8 : 8 ≤ w
    · refine Ww.lanes (P := fun q es T => es = log8 (blk h hρ 0) C s S.m q ∧ T = t3059 (th h (blk h hρ 0) q) F N C q S) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
      rw [hT _ (hq0 hq), t3019_next, (v1158_ h hρ (hq0 hq)).2.1, br_pos (ind_ne.2 (by omega))]
      exact .stop ⟨by unfold log8; rw [ite_eq_right (by omega)], rfl⟩ (rest _).2
    · let x (t : Nat) : Nat := if t % 32 < 8 then cumD C s (32 * (t % 32) + 32) - cumD C s (32 * (t % 32)) else 0
      have hx (t : Nat) : x t < 2 ^ 32 := by have := hcl (32 * (t % 32) + 32); simp only [x]; split <;> omega
      let D8 (n : Nat) : Nat := cumD C s (32 * n)
      have hD8 (i : Nat) : D8 i ≤ D8 (i + 1) := cumD_mono C s (by omega)
      have h80 : D8 0 = 0 := cumD_zero C s
      let K2 (q' : Nat) (a a_1 : List Nat) : Tree := sc 9817 1 (q' % 32) (v393 k (th h (blk h hρ 0) q')) (dcnt C s q') fun x1 => sc 9820 2 (q' % 32) (v398 k (th h (blk h hρ 0) q')) x1 fun x2 => sc 9823 4 (q' % 32) (v403 k (th h (blk h hρ 0) q')) x2 fun x3 => sc 9826 8 (q' % 32) (v408 k (th h (blk h hρ 0) q')) x3 fun x4 => sc 9829 16 (q' % 32) (v413 k (th h (blk h hρ 0) q')) x4 fun x5 =>
        br (AluOp.apply (.or 1) [leU S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), AluOp.apply (.setp .lt 32 false) [ad (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)) (dcnt C s q'), S.m]])
          (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q') + 149504) [v2 k (th h (blk h hρ 0) q'), sb (a.getD 0 0) (ad (a_1.getD 0 0) x5), sb S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), 0]) fun _ => t3059 (th h (blk h hρ 0) q') F N C q' S) (t3059 (th h (blk h hρ 0) q') F N C q' S)
      let K1 (q' : Nat) (a : List Nat) : Tree := .act (.coll 9816 (if q' % 32 < w then x q' else 0) (reduxF (.add 32) 0)) (K2 q' a)
      refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll 9814 (x (32 * w + q)) (reduxF (.add 32) 0)) (K1 (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
      · rw [hT _ (hq0 hq), t3019_next, (v1158_ h hρ (hq0 hq)).2.1, br_zero (ind_eq.2 (by omega))]
        have hq1 := hq0 hq
        have hqw : (32 * w + q) / 32 = w := by omega
        generalize 32 * w + q = q' at *
        have h1187 : v1187 k (th h (blk h hρ 0) q') = ind (7 < q' % 32) := by rw [v1187, (v41s h hρ (r := 0) hq1).1, a_gtu, Nat.mod_eq_of_lt (show q' % 32 < 2 ^ 32 by omega)]; rfl
        have h1189 : v423 k (th h (blk h hρ 0) q') = ind (q' % 32 < w) := by rw [v423, (v41s h hρ (r := 0) hq1).1, (v41s h hρ (r := 0) hq1).2, hqw]; exact c_ltu h hρ (by omega) (by omega)
        have e (y : Nat) (hy : y = x q') : t3026 (th h (blk h hρ 0) q') F N C q' S (dcnt C s q') y = .act (.coll 9814 (x q') (reduxF (.add 32) 0)) (K1 q') := by
          subst hy
          unfold t3026
          rw [h1189, a_sel_ind, Nat.mod_eq_of_lt (hx q')]
          have : (if q' % 32 < w then x q' else 0) % 2 ^ 32 = if q' % 32 < w then x q' else 0 := Nat.mod_eq_of_lt (by split; exacts [hx q', by omega])
          rw [this, show (th h (blk h hρ 0) q').2.val = q' from th_val h hq1]
        rw [h1187]
        refine Lw.br' (fun hc => ?_) fun hc => ?_
        · have hc := ind_eq.1 hc
          refine Lw.ldS h hρ (n := B + 44) (x := fun _ => cumD C s (32 * (q' % 32) + 32) - cumD C s (32 * (q' % 32))) (adr421' h hρ hq1) (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, by have := hcl (32 * (q' % 32) + 32); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ ⟨j, hj, hr⟩ => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
          · obtain rfl : i = 0 := by simpa using hi
            exact hM.warp (q' % 32) (by omega)
          · obtain rfl : i = 0 := by simpa using hi
            exact wd_disj (o := 149264 + 4 * (q' % 32) + 4 * 0) (o' := 148224 + 4 * j) (by omega) l hl hr
          · exact e _ (by simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, x]; rw [ite_eq_left (by omega)])
        · have hc := ind_ne.1 hc
          exact .stop ⟨rfl, e _ (by simp only [x]; rw [ite_eq_right (by omega)])⟩ rfl
      refine .coll (n := B + 44) (s := 9814) (arg := x) (f := fun _ => reduxF (.add 32) 0) (K := K1) (x := fun _ => allD C) (fun q hq => (hP q hq).2) (fun q hq => ?_) fun T1 h1 => ?_
      · rw [redux_lt h hρ (n := 8) hD8 h80 (fun n => hcl _) (by omega) fun q hq => ?_]
        · simp only [D8]; rw [cumD_all C s (by omega)]
        · simp only [x, D8]; rw [show (32 * w + q) % 32 = q by omega]; rfl
      refine .coll (n := B + 43) (s := 9816) (arg := fun t => if t % 32 < w then x t else 0) (f := fun _ => reduxF (.add 32) 0) (K := fun t => K2 t [allD C]) (x := fun _ => cumD C s (32 * w)) (fun q hq => h1 q hq) (fun q hq => ?_) fun T2 h2 => ?_
      · refine redux_lt h hρ (n := w) (D := D8) hD8 h80 (fun n => hcl _) (by omega) fun q hq => ?_
        simp only [x, D8]; rw [show (32 * w + q) % 32 = q by omega]
        split
        · rw [ite_eq_left (by omega)]; rfl
        · rfl
      have hl {q : Nat} (hq : q < 32) := lanes_v h hρ (hq0 hq)
      have hdc {q : Nat} (hq : q < 32) : dcnt C s (32 * w + q) = cntD C s (32 * w + q) := by unfold dcnt; rw [ite_eq_left (by omega)]
      let K3 (q x5 : Nat) : Tree := br (AluOp.apply (.or 1) [leU S.m (sb (allD C) (ad (cumD C s (32 * w)) x5)), AluOp.apply (.setp .lt 32 false) [ad (sb (allD C) (ad (cumD C s (32 * w)) x5)) (dcnt C s (32 * w + q)), S.m]])
          (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) (32 * w + q)) + 149504) [v2 k (th h (blk h hρ 0) (32 * w + q)), sb (allD C) (ad (cumD C s (32 * w)) x5), sb S.m (sb (allD C) (ad (cumD C s (32 * w)) x5)), 0]) fun _ => t3059 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S) (t3059 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S)
      refine Ww.scan5 (n := B + 38) (s1 := 9817) (s2 := 9820) (s3 := 9823) (s4 := 9826) (s5 := 9829) (D := cumD C s) (K := K3) (x0 := fun q => dcnt C s (32 * w + q)) (v1 := fun q => v393 k (th h (blk h hρ 0) (32 * w + q))) (v2 := fun q => v398 k (th h (blk h hρ 0) (32 * w + q))) (v3 := fun q => v403 k (th h (blk h hρ 0) (32 * w + q))) (v4 := fun q => v408 k (th h (blk h hρ 0) (32 * w + q))) (v5 := fun q => v413 k (th h (blk h hρ 0) (32 * w + q)))
        (fun _ _ => cumD_mono C s) hcl (fun q hq => ?_) (fun q hq => by have := cumD_succ C s (32 * w + q); rw [hdc hq]; omega) (fun q hq => ?_) fun T3 h3 => ?_
      · rw [h2 q hq]; simp only [K2, show (32 * w + q) % 32 = q by omega]; rfl
      · have := hl hq; rw [show (32 * w + q) % 32 = q by omega] at this
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
      refine Ww.lanes (P := fun q es T => es = log8 (blk h hρ 0) C s S.m q ∧ T = t3059 (th h (blk h hρ 0) q) F N C q S) (n := B + 37) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
      rw [h3 q hq, (hP q hq).1]
      simp only [K3]
      have hq1 := hq0 hq
      have hlt : 32 * w + q < 256 := by omega
      have a1 := cumD_succ C s (32 * w + q)
      have a2 := cumD_mono C s (show 32 * w ≤ 32 * w + q + 1 by omega)
      have a3 := hcl' (32 * w + q + 1)
      rw [hdc hq, ad_eq (by omega), show cumD C s (32 * w) + (cumD C s (32 * w + q + 1) - cumD C s (32 * w)) = cumD C s (32 * w + q + 1) by omega, sb_eq (by omega) (by omega), ad_eq (by omega)]
      generalize 32 * w + q = q' at *
      have ec : AluOp.apply (.or 1) [leU S.m (allD C - cumD C s (q' + 1)), AluOp.apply (.setp .lt 32 false) [allD C - cumD C s (q' + 1) + cntD C s q', S.m]] = ind (¬IsDg C s S.m q') := by
        rw [leU, c_leu h hρ (by omega) (by omega), c_ltu h hρ (by omega) (by omega), c_or1]
        unfold ind IsDg; split <;> split <;> first | rfl | omega
      rw [ec]
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · have hb := not_not.1 (ind_eq.1 hb)
        rw [show v2 k (th h (blk h hρ 0) q') = q' from th_val h hq1, sb_eq (by have := hb.1; omega) (by omega)]
        refine Lw.stS h hρ (n := B + 36) (o := 148224) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (.stop ⟨?_, rfl⟩ (rest _).2)
        unfold log8; rw [ite_eq_left ⟨hlt, hb⟩]
        simp only [List.length_cons, List.length_nil, show List.range (0 + 1 + 1 + 1 + 1) = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero, List.nil_append, Nat.zero_mod]
        rw [Nat.mod_eq_of_lt (show q' < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show allD C - cumD C s (q' + 1) < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show S.m - (allD C - cumD C s (q' + 1)) < 2 ^ 32 by omega)]
      · have hb := ind_ne.1 hb
        exact .stop ⟨by unfold log8; rw [ite_eq_right fun h => hb h.2], rfl⟩ (rest _).2
  · rw [hP.1]; intro e he
    obtain ⟨-, i, hi, v, rfl, -⟩ := hmem he
    exact ⟨wd_nodup, fun l hl => ⟨_, by omega, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨-, i, hi, v, rfl, hv⟩ := hmem hx
      obtain ⟨-, i', hi', v', rfl, hv'⟩ := hmem hy
      by_cases he : i = i'
      · subst he; exact .inr ⟨rfl, hv.trans hv'.symm⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have here {o v : Nat} (hx : .put (wd (blk h hρ 0) o) v ∈ log8 (blk h hρ 0) C s S.m dg) : Holds4 M' (blk h hρ 0) o v := by
      rw [← (hP dg (by omega)).1] at hx
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    have hl8 : log8 (blk h hρ 0) C s S.m dg = [.put (wd (blk h hρ 0) 148224) dg, .put (wd (blk h hρ 0) 148228) (allD C - cumD C s (dg + 1)), .put (wd (blk h hρ 0) 148232) (S.m - (allD C - cumD C s (dg + 1))), .put (wd (blk h hρ 0) 148236) 0] := by unfold log8; rw [ite_eq_left ⟨hdg, hdg'⟩]
    refine ⟨⟨9842, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' dg ⟨hM', ⟨hdg, hdg'⟩, hM.zero.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_, here (by rw [hl8]; simp), here (by rw [hl8]; simp), here (by rw [hl8]; simp)⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t3059 T3059; exact ⟨_, rfl⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨-, i, hi, v, rfl, -⟩ := hmem hx
      exact wd_disj (o := 148096) (o' := 148224 + 4 * i) (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2]
end

/-- What one candidate does in its turn, told `x`. -/
def ev5 (k : KLaunch) (ρ c : Nat) (C : Cand) (s a r dg j x : Nat) : List Eff :=
  if C.ac j = 1 ∧ dg < dig (C.ke j) s then .tick (wd c 148096) (.alu (.add 32)) 1 x :: if (x + a) % 2 ^ 32 < 2048 then [.put (outw k ρ ((x + a) % 2 ^ 32)) (C.id j)] else []
  else if (C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0 then .tick (wd c 148232) (.alu (.add 32)) 4294967295 x :: if sb 2048 x < 2048 then [.put (outw k ρ (sb 2048 x)) (C.id j)] else []
  else []
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem Lw.turn {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n b z a r s dg j : Nat} {C : Cand} {es : List Eff} {Y : Nat → Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hz : z = win k (th h (blk h hρ 0) q)) (hj : C.ac j ≤ 1) (hid : C.id j < 2 ^ 32) (hr : r < 2 ^ 32) (hdg : dg < 256)
    (h0 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 148096 x) (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 148232 x)
    (hX : ∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ ev5 k ρ (blk h hρ 0) C s a r dg j x) (Y ((C.nx s dg).ac j))) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 2) es (turnT b z a (neU r 0) (fl (C.ac j)) (C.id j) (C.ke j) s dg Y) := by
  have hd := dig_lt (C.ke j) s
  have hz' : z = 0 := by rw [hz, win0 h _ (rk0 h hρ)]
  subst hz'
  unfold turnT
  rw [(fl_eq hj).1, (fl_eq hj).2]
  simp only [Cand.nx] at hX
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  swap
  · have h1 : ¬C.ac j = 1 := by have := ind_ne.1 hc; omega
    have := hX 0 (by decide)
    unfold ev5 at this
    rw [ite_eq_right fun h => h1 h.1, ite_eq_right fun h => h1 h.1.1, ite_eq_right fun h => h1 h.1, List.append_nil] at this
    exact this.mono (by omega)
  have ha : C.ac j = 1 := by have := ind_eq.1 hc; omega
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · rw [leU, c_leu h hρ (by omega) (by omega)] at hc
    have hc := ind_eq.1 hc
    refine Lw.atomS h hρ (n := n + 1) (o := 148096) (by omega) (by omega) (by omega) h0 fun x hx => ?_
    have := hX x hx
    unfold ev5 at this
    rw [ite_eq_left ⟨ha, by omega⟩, ite_eq_right (show ¬(C.ac j = 1 ∧ dig (C.ke j) s = dg) by omega)] at this
    refine Lw.out h hρ (n := n) hb hid (by rw [ad, a_add]; exact Nat.mod_lt _ (by decide)) ?_
    rw [List.getD_cons_zero, ad, a_add]
    simpa using this
  · rw [leU, c_leu h hρ (by omega) (by omega)] at hc
    have hc := ind_ne.1 hc
    have e2 : AluOp.apply (.setp .lt 32 false) [dig (C.ke j) s, dg] = ind (dig (C.ke j) s < dg) := c_ltu h hρ (by omega) (by omega)
    have e3 : neU r 0 = ind (¬r = 0) := by rw [neU, a_ne, Nat.mod_eq_of_lt hr, Nat.zero_mod]
    have e4 : AluOp.apply (.setp .ge 32 false) [dig (C.ke j) s, dg] = ind (dg ≤ dig (C.ke j) s) := c_geu h hρ (by omega) (by omega)
    rw [e2, e3, e4, c_or1, a_sel_ind]
    refine Lw.br' (fun hc' => ?_) fun hc' => ?_
    · have hc' := ind_eq.1 hc'
      refine Lw.atomS h hρ (n := n + 1) (o := 148232) (by omega) (by omega) (by omega) h1 fun x hx => ?_
      have := hX x hx
      unfold ev5 at this
      rw [ite_eq_right (by omega), ite_eq_left ⟨⟨ha, by omega⟩, by omega⟩, ite_eq_left (show C.ac j = 1 ∧ dig (C.ke j) s = dg from ⟨ha, by omega⟩)] at this
      refine Lw.out h hρ (n := n) hb hid (by rw [List.getD_cons_zero, sb, a_sub]; exact ofInt_lt) ?_
      rw [List.getD_cons_zero]
      simpa using this
    · have hc' := ind_ne.1 hc'
      have := hX 0 (by decide)
      unfold ev5 at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega), List.append_nil] at this
      have e : (if C.ac j = 1 ∧ dig (C.ke j) s = dg then 1 else 0) = if dg ≤ dig (C.ke j) s then 1 else 0 := by split <;> split <;> omega
      rw [e] at this
      exact this.mono (by omega)

theorem Free.turn {q b z a r fa id K s dg : Nat} {Y : Nat → Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hz : z = win k (th h (blk h hρ 0) q))
    (hY : ∀ f, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 148096 ∨ l ∈ wd (blk h hρ 0) 148232) [] (0 + 1024 * 0) 0 (Y f)) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 148096 ∨ l ∈ wd (blk h hρ 0) 148232) [] (0 + 1024 * 0) 0 (turnT b z a r fa id K s dg Y) := by
  have hz' : z = 0 := by rw [hz, win0 h _ (rk0 h hρ)]
  subst hz'
  have fo {c g : Nat} {X : Tree} (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 148096 ∨ l ∈ wd (blk h hρ 0) 148232) [] (0 + 1024 * 0) 0 X) :
      Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 148096 ∨ l ∈ wd (blk h hρ 0) 148232) [] (0 + 1024 * 0) 0 (TopK.outS b c g X) := by
    refine Free.br' (fun hg => Free.st' ?_ fun _ => hX) fun _ => hX
    rw [gtU, a_gtu, show 2047 % 2 ^ 32 = 2047 from rfl, ind_eq] at hg
    have e : AluOp.apply (.mulWide 32 false) [g, 4] = AluOp.apply (.mulWide 32 false) [g % 2 ^ 32, 4] := by rw [a_mulWide, a_mulWide, Nat.mod_mod]
    intro fps he fp hf l hl
    rw [e, out_adr h hρ hb (by omega), show [c].length = 1 from rfl, out_elems h _ hρ (show g % 2 ^ 32 < 2048 by omega) rfl] at he
    cases he
    rw [List.mem_singleton.1 hf] at hl
    exact outw_mine h hρ (by omega) l hl
  exact Free.br' (fun _ => Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 148096) (by omega) (by omega) (by omega) fun l hl => ⟨.inl hl, by simp⟩, fun _ _ => fo (hY _)⟩)) fun _ =>
    Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 148232) (by omega) (by omega) (by omega) fun l hl => ⟨.inr hl, by simp⟩, fun _ _ => fo (hY _)⟩)) fun _ => hY _) fun _ => hY _
end
attribute [local irreducible] two
theorem ticks_ev5 {ρ c s a r dg j x : Nat} {C : Cand} :
    ticksAt (wd c 148096) (ev5 k ρ c C s a r dg j x) = (if C.ac j = 1 ∧ dg < dig (C.ke j) s then [(.alu (.add 32), 1, x)] else []) ∧
      ticksAt (wd c 148232) (ev5 k ρ c C s a r dg j x) = if (C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0 then [(.alu (.add 32), 4294967295, x)] else [] := by
  classical
  have h1 : wd c 148232 ≠ wd c 148096 := fun h => by have := wd_inj h; omega
  unfold ev5 ticksAt
  by_cases hb : C.ac j = 1 ∧ dg < dig (C.ke j) s
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_right (show ¬((C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0) by omega)]
    constructor <;> split <;> simp [h1.symm]
  · rw [ite_eq_right hb, ite_eq_right hb]
    by_cases hb' : (C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0
    · rw [ite_eq_left hb', ite_eq_left hb']; constructor <;> split <;> simp [h1]
    · rw [ite_eq_right hb', ite_eq_right hb']; simp

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem picks {C : Cand} {s dg a r m U n : Nat} {x y : Nat → Nat} {es : Nat → List Eff} (hU : U < m) (ham : a + m = 2048)
    (hxy : ∀ q < 1024, es q = ev5 k ρ (blk h hρ 0) C s a r dg q (x q) ++ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) (y q))
    (a0 : ∀ p ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), (if p.2 = 0 then x p.1 else y p.1) < U)
    (b0 : ∀ p ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), ∀ p' ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), (if p.2 = 0 then x p.1 else y p.1) = (if p'.2 = 0 then x p'.1 else y p'.1) → p = p')
    (c0 : ∀ j < U, ∃ p ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), (if p.2 = 0 then x p.1 else y p.1) = j) (hcn : m ≤ U + n)
    (ht : r = 0 → ∀ i < n, ∃ p ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg), (if p.2 = 0 then x p.1 else y p.1) = (m - U + i * 4294967295) % 2 ^ 32) : Picks (fun g v => ∃ q < 1024, .put (outw k ρ g) v ∈ es q) C s a m U r dg := by
  have key {q i : Nat} (hq : q < 1024) (hi : i < 2) : ∀ e ∈ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024 * i) (if i = 0 then x q else y q), e ∈ es q := fun e he => by
    rw [hxy q hq]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ he
  have inj {p p' : Nat × Nat} (h1 : p.1 < 1024) (h2 : p'.1 < 1024) (e : p.1 + 1024 * p.2 = p'.1 + 1024 * p'.2) : p = p' := Prod.ext (by omega) (by omega)
  choose! p0 g0 g1 using c0
  have : ∀ i, ∃ p : Nat × Nat, r = 0 → i < n → p ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ (if p.2 = 0 then x p.1 else y p.1) = (m - (U) + i * 4294967295) % 2 ^ 32 := fun i => by
    by_cases hc : r = 0 ∧ i < n
    · obtain ⟨p, h1, h2⟩ := ht hc.1 i hc.2; exact ⟨p, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h1 h2 => (hc ⟨h1, h2⟩).elim⟩
  choose p1 g2 using this
  have m0 {j : Nat} (hj : j < U) := mem_pairs.1 (g0 j hj)
  have m1 {j : Nat} (hr : r = 0) (h1 : ¬j < U) (h2 : j < m) := g2 (j - (U)) hr (by omega)
  refine ⟨fun j => if j < U then (p0 j).1 + 1024 * (p0 j).2 else (p1 (j - (U))).1 + 1024 * (p1 (j - (U))).2, fun j hj => ?_, fun i hi hc => ?_, fun hr j hj1 hj2 => ?_, fun i j hi hj e => ?_⟩
  · beta_reduce; rw [ite_eq_left hj]
    obtain ⟨h1, h2, h3⟩ := m0 hj
    refine ⟨by omega, h3, _, h1, key h1 h2 _ ?_⟩
    unfold ev5; rw [ite_eq_left h3, g1 j hj, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), Nat.add_comm j]; exact .tail _ (.head _)
  · have hp : (i % 1024, i / 1024) ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) := mem_pairs.2 ⟨by omega, by omega, by rw [show i % 1024 + 1024 * (i / 1024) = i by omega]; exact hc⟩
    refine ⟨_, a0 _ hp, ?_⟩
    beta_reduce; rw [ite_eq_left (a0 _ hp), b0 _ (g0 _ (a0 _ hp)) _ hp (g1 _ (a0 _ hp))]; simp only; omega
  · beta_reduce; rw [ite_eq_right (by omega)]
    obtain ⟨h0', h4⟩ := m1 hr (by omega) hj2
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 h0'
    refine ⟨by omega, h3, _, h1, key h1 h2 _ ?_⟩
    have hpl := back_place (v := m - (U)) (i := j - (U)) (by omega) (by omega)
    unfold ev5; rw [ite_eq_right (by omega), ite_eq_left ⟨h3, hr⟩, h4, hpl, ite_eq_left (by omega), show 2048 - (m - (U)) + (j - (U)) = a + j by omega]; exact .tail _ (.head _)
  · beta_reduce at e
    have near {i : Nat} (hi : r = 0 ∧ i < m ∨ i < U) (h1 : ¬i < U) := m1 (j := i) (by omega) h1 (by omega)
    split at e <;> split at e
    · rename_i h1 h2
      rw [← g1 i h1, ← g1 j h2, inj (m0 h1).1 (m0 h2).1 e]
    · rename_i h1 h2
      have h3 := (mem_pairs.1 (near hj h2).1); have h4 := m0 h1
      rw [e] at h4; omega
    · rename_i h1 h2
      have h3 := (mem_pairs.1 (near hi h1).1); have h4 := m0 h2
      rw [← e] at h4; omega
    · rename_i h1 h2
      obtain ⟨g3, g4⟩ := near hi h1; obtain ⟨g5, g6⟩ := near hj h2
      have e' := inj (mem_pairs.1 g3).1 (mem_pairs.1 g5).1 e
      have h4 := congrArg (sb 2048) (g4.symm.trans ((congrArg (fun p : Nat × Nat => if p.2 = 0 then x p.1 else y p.1) e').trans g6))
      have hpl := back_place (v := m - (U)) (i := i - (U)) (by omega) (by omega)
      have hpl' := back_place (v := m - (U)) (i := j - (U)) (by omega) (by omega)
      have := hpl.symm.trans (h4.trans hpl'); omega

theorem chosen {C : Cand} {s dg a r m : Nat} {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} (hf : Linear M es fin) (hdg : IsDg C s m dg) (ham : a + m = 2048) (hm : 0 < m)
    (h0 : Holds4 M (blk h hρ 0) 148096 0) (h1 : Holds4 M (blk h hρ 0) 148232 (m - (allD C - cumD C s (dg + 1)))) (hes : ∀ q < 1024, ∃ x < 2 ^ 32, ∃ y < 2 ^ 32, es q = ev5 k ρ (blk h hρ 0) C s a r dg q x ++ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) y) :
    (∀ q < 1024, ∀ q' < 1024, ∀ e ∈ es q, ∀ e' ∈ es q', Agree e e') ∧ Picks (fun g v => ∃ q < 1024, .put (outw k ρ g) v ∈ es q) C s a m (allD C - cumD C s (dg + 1)) r dg ∧
      ∀ q < 1024, ∀ e ∈ es q, ∀ l ∈ e.locs, (∃ o, l ∈ wd (blk h hρ 0) o) ∨ ∃ g, a ≤ g ∧ g < 2048 ∧ l ∈ outw k ρ g := by
  classical
  have : ∀ q, ∃ x y : Nat, q < 1024 → es q = ev5 k ρ (blk h hρ 0) C s a r dg q x ++ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) y := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨x, _, y, _, h⟩ := hes q hq; exact ⟨x, y, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hq⟩
  choose x y hxy using this
  obtain ⟨hc0, hc1⟩ := above_two (C := C) (s := s) (dg := dg)
  have hal := allD_le C
  have hcnt : cntD C s dg ≤ 2048 := by have := cumD_succ C s dg; have := cumD_le C s (dg + 1); omega
  have hup := hdg.1
  let X (q i : Nat) : Nat := if i = 0 then x q else y q
  have tk {o : Nat} {q : Nat} (hq : q < 1024) : ticksAt (wd (blk h hρ 0) o) (es q) = ticksAt (wd (blk h hρ 0) o) (ev5 k ρ (blk h hρ 0) C s a r dg q (x q)) ++ ticksAt (wd (blk h hρ 0) o) (ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) (y q)) := by
    rw [hxy q hq]; unfold ticksAt; exact List.filterMap_append ..
  obtain ⟨a0, b0, c0⟩ := tickets hf h0 (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) X (fun q => (List.range 2).filter fun i => C.ac (q + 1024 * i) = 1 ∧ dg < dig (C.ke (q + 1024 * i)) s) (fun q hq => by
      rw [tk hq, (ticks_ev5).1, (ticks_ev5).1]; exact filter_two (P := fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s)) (fun q => List.nodup_range.filter _) (fun q i => by rw [mem_pairs]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]) (by rw [hc0]; omega)
  have t1 (hr : r = 0) := tickets_by (u := 4294967295) hf h1 (by omega) (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) X (fun q => (List.range 2).filter fun i => C.ac (q + 1024 * i) = 1 ∧ dig (C.ke (q + 1024 * i)) s = dg) (fun q hq => by
      rw [tk hq, (ticks_ev5).2, (ticks_ev5).2]; simp only [hr, and_true]; exact filter_two (P := fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg)) (fun q => List.nodup_range.filter _) (fun q i => by rw [mem_pairs]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq])
      (fun i hi j hj he => by
        rw [hc1] at hi hj
        have := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := i) (by omega) (by omega)
        have := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
        rw [he] at *; omega)
  rw [hc0] at a0 c0
  -- what an effect is
  have mem {q : Nat} (hq : q < 1024) {e : Eff} (he : e ∈ es q) : ∃ i, ((q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) ∧ (e = .tick (wd (blk h hρ 0) 148096) (.alu (.add 32)) 1 (X q i) ∨ X q i + a < 2048 ∧ e = .put (outw k ρ (X q i + a)) (C.id (q + 1024 * i)))) ∨
      r = 0 ∧ (q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ (e = .tick (wd (blk h hρ 0) 148232) (.alu (.add 32)) 4294967295 (X q i) ∨ sb 2048 (X q i) < 2048 ∧ e = .put (outw k ρ (sb 2048 (X q i))) (C.id (q + 1024 * i))) := by
    have go {i z : Nat} (hi : i < 2) (hz : z = X q i) (he : e ∈ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024 * i) z) : ((q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) ∧ (e = .tick (wd (blk h hρ 0) 148096) (.alu (.add 32)) 1 (X q i) ∨ X q i + a < 2048 ∧ e = .put (outw k ρ (X q i + a)) (C.id (q + 1024 * i)))) ∨
        r = 0 ∧ (q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ (e = .tick (wd (blk h hρ 0) 148232) (.alu (.add 32)) 4294967295 (X q i) ∨ sb 2048 (X q i) < 2048 ∧ e = .put (outw k ρ (sb 2048 (X q i))) (C.id (q + 1024 * i))) := by
      subst hz
      unfold ev5 at he
      split at he
      · rename_i hc
        have hp := (mem_pairs (P := fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s)).2 ⟨hq, hi, hc⟩
        have hxl := a0 _ hp
        simp only at hxl
        rw [Nat.mod_eq_of_lt (by omega)] at he
        refine .inl ⟨hp, ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact .inl rfl
        · split at he
          · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
          · cases he
      · split at he
        · rename_i hc
          refine .inr ⟨hc.2, (mem_pairs (P := fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg)).2 ⟨hq, hi, hc.1⟩, ?_⟩
          rcases List.mem_cons.1 he with rfl | he
          · exact .inl rfl
          · split at he
            · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
            · cases he
        · cases he
    rw [hxy q hq] at he
    rcases List.mem_append.1 he with he | he
    · exact ⟨0, go (by omega) rfl he⟩
    · exact ⟨1, go (by omega) rfl he⟩
  refine ⟨?_, picks h hρ (n := cntD C s dg) (by omega) ham (fun q hq => hxy q hq) a0 b0 c0 (by have := hdg.2; have := cumD_succ C s dg; omega) fun hr i hi => (t1 hr).2.2 i (by rw [hc1]; exact hi), fun q hq e he l hl => ?_⟩
  swap
  · obtain ⟨i, ⟨hC, rfl | ⟨h2, rfl⟩⟩ | ⟨hr, hC, rfl | ⟨h2, rfl⟩⟩⟩ := mem hq he
    · exact .inl ⟨_, hl⟩
    · exact .inr ⟨_, by omega, h2, hl⟩
    · exact .inl ⟨_, hl⟩
    · obtain ⟨j, hj, hj'⟩ := (t1 hr).1 _ hC
      simp only at hj'
      rw [hc1] at hj
      have := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
      rw [← hj'] at this
      exact .inr ⟨_, by omega, h2, hl⟩
  intro q hq q' hq' e he e' he'
  have oo {g g' c c' : Nat} (hg : g < 2048) (hg' : g' < 2048) (hc : g = g' → c = c') : Agree (.put (outw k ρ g) c) (.put (outw k ρ g') c') := by
    by_cases he : g = g'
    · exact .inr ⟨by rw [he], hc he⟩
    · exact .inl (outw_disj h hρ hg hg' he)
  have ow {g o : Nat} {op a v c} (hg : g < 2048) : Agree (.put (outw k ρ g) c) (.tick (wd (blk h hρ 0) o) op a v) := outw_wd h hρ hg
  have tt {o : Nat} {op a v op' a' v'} : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o) op' a' v') := .inl rfl
  have tt' {o o' : Nat} {op a v op' a' v'} (ho : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o') op' a' v') := .inr (wd_disj ho)
  obtain ⟨i, hi⟩ := mem hq he
  obtain ⟨i', hi'⟩ := mem hq' he'
  rcases hi with ⟨hC, hi⟩ | ⟨hr, hC, hi⟩ <;> rcases hi' with ⟨hC', hi'⟩ | ⟨hr', hC', hi'⟩
  · rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt
    · exact (ow h2').symm
    · exact ow h2
    · exact oo h2 h2' fun e => by cases b0 _ hC _ hC' (by simp only; omega); rfl
  · have hlt := a0 _ hC
    obtain ⟨j, hj, hj'⟩ := (t1 hr').1 _ hC'
    simp only at hlt hj'
    rw [hc1] at hj
    have hpl := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
    rw [← hj'] at hpl
    rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt' (by omega)
    · exact (ow h2').symm
    · exact ow h2
    · exact oo h2 h2' fun e => by omega
  · have hlt := a0 _ hC'
    obtain ⟨j, hj, hj'⟩ := (t1 hr).1 _ hC
    simp only at hlt hj'
    rw [hc1] at hj
    have hpl := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
    rw [← hj'] at hpl
    rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt' (by omega)
    · exact (ow h2').symm
    · exact ow h2
    · exact oo h2 h2' fun e => by omega
  · obtain ⟨t2, t3, -⟩ := t1 hr
    obtain ⟨j, hj, hj1⟩ := t2 _ hC
    obtain ⟨j', hj', hj1'⟩ := t2 _ hC'
    simp only at hj1 hj1'
    rw [hc1] at hj hj'
    have hpl := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
    have hpl' := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j') (by omega) (by omega)
    rw [← hj1] at hpl
    rw [← hj1'] at hpl'
    rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt
    · exact (ow h2').symm
    · exact ow h2
    · refine oo h2 h2' fun e => ?_
      have : j = j' := by omega
      subst this
      cases t3 _ hC _ hC' (by simp only; rw [hj1, hj1']); rfl

theorem ev5_own {C : Cand} {s a r dg j x : Nat} {e : Eff} (he : e ∈ ev5 k ρ (blk h hρ 0) C s a r dg j x) : Wordy e ∧ ∀ l ∈ e.locs, Own0 k ρ (blk h hρ 0) l := by
  have wo {o : Nat} (ho : 32 ≤ o) : (wd (blk h hρ 0) o).Nodup ∧ ∀ l ∈ wd (blk h hρ 0) o, Own0 k ρ (blk h hρ 0) l := ⟨wd_nodup, fun l hl => wd_own hl⟩
  have ou {g : Nat} (hg : g < 2048) : (outw k ρ g).Nodup ∧ ∀ l ∈ outw k ρ g, Own0 k ρ (blk h hρ 0) l := ⟨outw_nodup h hρ hg, fun l hl => .inr (outw_mine h hρ hg l hl)⟩
  unfold ev5 at he
  split at he
  · rcases List.mem_cons.1 he with rfl | he
    · exact wo (by omega)
    · split at he
      · rw [List.mem_singleton.1 he]; exact ou ‹_›
      · cases he
  · split at he
    · rcases List.mem_cons.1 he with rfl | he
      · exact wo (by omega)
      · split at he
        · rw [List.mem_singleton.1 he]; exact ou ‹_›
        · cases he
    · cases he

theorem radix5 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} {dg : Nat} (hR : Rok C S) (hr : S.r < 2 ^ 32) (hon : neU S.fb S.lb = neU S.r 0) (hM : DFound k d ρ (blk h hρ 0) W C (sh S) S.m dg M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t3059 (th h (blk h hρ 0) q) F N C q S).next [])
    (next : ∀ M' Ts, Mid k d ρ (blk h hρ 0) M' → (∀ i < S.a, ∀ l ∈ outw k ρ i, M' l = M l) → Picks (fun g v => M'.Has (outw k ρ g) v) C (sh S) S.a S.m (allD C - cumD C (sh S) (dg + 1)) S.r dg →
      (∀ q < 1024, Ts q = (t3119 (th h (blk h hρ 0) q) F N C q S ((C.nx (sh S) dg).ac q) ((C.nx (sh S) dg).ac (q + 1024)) (allD C - cumD C (sh S) (dg + 1))).next []) → Solo h hρ (B + 46) n (b + 1) M' Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize hs0 : sh S = s at *
  obtain ⟨hdg, hdg'⟩ := hM.dg
  have hal := allD_le C
  have ham := hR.fill
  have hm := hR.some
  have hup := hdg'.1
  have rest (q fA fB up : Nat) : (t3119 (th h (blk h hρ 0) q) F N C q S fA fB up).halts ∧ (t3119 (th h (blk h hρ 0) q) F N C q S fA fB up).rests := by unfold t3119 T3119; exact ⟨rfl, rfl⟩
  refine Solo.phase h hρ (R := fun _ => Mine k ρ) (A := fun l => l ∈ wd (blk h hρ 0) 148096 ∨ l ∈ wd (blk h hρ 0) 148232) (B := B + 46)
    (fun q es T => (∃ x < 2 ^ 32, ∃ y < 2 ^ 32, es = ev5 k ρ (blk h hρ 0) C s S.a S.r dg q x ++ ev5 k ρ (blk h hρ 0) C s S.a S.r dg (q + 1024) y) ∧ T = t3119 (th h (blk h hρ 0) q) F N C q S ((C.nx s dg).ac q) ((C.nx s dg).ac (q + 1024)) (allD C - cumD C s (dg + 1)))
    hM.toMid (fun l hl => ⟨?_, fun _ _ hm => ?_⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rcases hl with hl | hl <;> exact wd_own hl
  · obtain ⟨_, _, e⟩ := mine_heap h hm
    rcases hl with hl | hl <;> obtain ⟨_, _, e'⟩ := wd_mem.1 hl <;> rw [e'] at e <;> cases e
  · rw [hT q hq, t3059_next]
    refine .inr (.inl ⟨trivial, fun a _ => Free.turn h hρ rfl rfl fun fA => Free.turn h hρ rfl rfl fun fB => ?_⟩)
    unfold t3119 T3119; exact .inl rfl
  · refine Ww.lanes (P := fun q es T => (∃ x < 2 ^ 32, ∃ y < 2 ^ 32, es = ev5 k ρ (blk h hρ 0) C s S.a S.r dg q x ++ ev5 k ρ (blk h hρ 0) C s S.a S.r dg (q + 1024) y) ∧ T = t3119 (th h (blk h hρ 0) q) F N C q S ((C.nx s dg).ac q) ((C.nx s dg).ac (q + 1024)) (allD C - cumD C s (dg + 1))) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _ _ _ _).1
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, t3059_next, hs0, hon]
    refine Lw.ldS h hρ (n := B + 44) (o := 148224) (x := fun i => [dg, allD C - cumD C s (dg + 1)].getD i 0) (by rw [win0 h _ (rk0 h hρ)]) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, ?_, by simp, fun t' ht' _ hm => ?_⟩, by simp⟩) ?_
    · interval_cases i
      · exact ⟨by simpa using hM.w0, by simp; omega⟩
      · exact ⟨by simpa using hM.w1, by simp; omega⟩
    · rintro (hl' | hl')
      · exact wd_disj (by omega) l hl hl'
      · exact wd_disj (by omega) l hl hl'
    · obtain ⟨_, _, e⟩ := mine_heap h hm
      obtain ⟨_, _, e'⟩ := wd_mem.1 hl; rw [e'] at e; cases e
    · simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      have hz : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 148096 x := ⟨0, by decide, hM.zero⟩
      have hz1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 148232 x := ⟨_, by omega, hM.w2⟩
      refine Lw.turn h hρ (n := B + 42) rfl rfl (hR.mark _ (by omega)) (hR.id _ (by omega)) hr hdg hz hz1 fun x hx => ?_
      refine Lw.turn h hρ (n := B + 40) rfl rfl (hR.mark _ (by omega)) (hR.id _ (by omega)) hr hdg hz hz1 fun y hy => ?_
      exact .stop ⟨⟨x, hx, y, hy, by simp⟩, rfl⟩ (rest _ _ _ _).2
  · obtain ⟨⟨x, _, y, _, rfl⟩, _⟩ := hP
    exact fun e he => (List.mem_append.1 he).elim (ev5_own h hρ) (ev5_own h hρ)
  · have := (chosen h hρ hf hdg' ham hm hM.zero hM.w2 fun q hq => (hP q hq).1).1
    exact ⟨fun q hq q' hq' _ x hx y hy => this q hq q' hq' x hx y hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => this q hq q hq x hx y hy⟩
  · right
    obtain ⟨-, ⟨P, p1, p2, p3, p4⟩, own⟩ := chosen h hρ hf hdg' ham hm hM.zero hM.w2 fun q hq => (hP q hq).1
    have has {g v : Nat} (hv : ∃ q < 1024, .put (outw k ρ g) v ∈ es q) : M'.Has (outw k ρ g) v := by
      obtain ⟨q, hq, hx⟩ := hv; exact fun i l hl => hput q hq _ _ hx i l hl
    refine ⟨⟨9942, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun i hi l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) ⟨P, fun j hj => ⟨(p1 j hj).1, (p1 j hj).2.1, has (p1 j hj).2.2⟩, p2, fun hr j h1 h2 => ⟨(p3 hr j h1 h2).1, (p3 hr j h1 h2).2.1, has (p3 hr j h1 h2).2.2⟩, p4⟩ fun q hq => ?_⟩
    rotate_left
    · rcases own q hq x hx l hl' with ⟨o, ho⟩ | ⟨g, h1, h2, hg⟩
      · exact outw_wd h hρ (by omega) l hl ho
      · exact outw_disj h hρ (by omega) h2 (by omega) l hl hg
    rotate_right
    · rw [(hP q hq).2]; unfold t3119 T3119; exact ⟨_, rfl⟩
    · rw [hT'' q hq, (hP q hq).2]

end
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **A phase in which every thread stores one word, or none**, and comes to a barrier or its end. -/
theorem stores1 {n B b : Nat} {W M : Mem} {Ts Tn : Nat → Tree} {ad_ val : Nat → Nat} {on : Nat → Prop} [DecidablePred on] {site : Nat} {tau : Bool} (hM : Kept k d ρ (blk h hρ 0) W M)
    (hT : ∀ q < 1024, Ts q = (match tau with | true => Tree.tau | false => id) (if on q then .act (.st (.sp .shared) 4 (1280 + ad_ q) [val q]) fun _ => Tn q else Tn q)) (ha : ∀ q < 1024, on q → 32 ≤ ad_ q ∧ ad_ q + 4 ≤ 156416 ∧ ad_ q % 4 = 0) (hv : ∀ q < 1024, on q → val q < 2 ^ 32)
    (hdis : ∀ q < 1024, ∀ q' < 1024, on q → on q' → ad_ q = ad_ q' ∧ val q = val q' ∨ ad_ q + 4 ≤ ad_ q' ∨ ad_ q' + 4 ≤ ad_ q) (hbar : ∀ q < 1024, ∃ K, Tn q = .act (.bar site) K)
    (next : ∀ M' Ts, Kept k d ρ (blk h hρ 0) W M' → (∀ o, (∀ q < 1024, on q → ad_ q + 4 ≤ o ∨ o + 4 ≤ ad_ q) → ∀ v, Holds4 M (blk h hρ 0) o v → Holds4 M' (blk h hρ 0) o v) → (∀ q < 1024, on q → Holds4 M' (blk h hρ 0) (ad_ q) (val q)) →
      (∀ q < 1024, Ts q = (Tn q).next []) → Solo h hρ (B + 46) n (b + 1) M' Ts) : Solo h hρ (B + 46) (n + 1) b M Ts := by
  have hrest (q : Nat) (hq : q < 1024) : (Tn q).rests ∧ (Tn q).halts := by obtain ⟨K, e⟩ := hbar q hq; rw [e]; exact ⟨rfl, rfl⟩
  have mem {q : Nat} {e : Eff} (he : e ∈ if on q then [Eff.put (wd (blk h hρ 0) (ad_ q)) (val q)] else []) : on q ∧ e = .put (wd (blk h hρ 0) (ad_ q)) (val q) := by
    split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  refine Solo.phaseK h hρ (R := fun q l => on q ∧ l ∈ wd (blk h hρ 0) (ad_ q)) (A := fun _ => False) (B := B + 46) (fun q es T => q < 1024 ∧ es = (if on q then [.put (wd (blk h hρ 0) (ad_ q)) (val q)] else []) ∧ T = Tn q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    obtain ⟨K, e⟩ := hbar q hq
    suffices hg : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => on q ∧ l ∈ wd (blk h hρ 0) (ad_ q)) (fun _ => False) [] (0 + 1024 * 0) 0 (if on q then .act (.st (.sp .shared) 4 (1280 + ad_ q) [val q]) fun _ => Tn q else Tn q) by cases tau <;> exact hg
    split
    · refine Free.st' (st_into h hρ rfl (by have := ha q hq ‹_›; simp; omega) (by simp) (by have := ha q hq ‹_›; simp <;> omega) fun i hi l hl => ⟨‹_›, ?_⟩) fun _ => by rw [e]; exact .inl rfl
      obtain rfl : i = 0 := by simpa using hi
      exact hl
    · rw [e]; exact .inl rfl
  · refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = (if on q then [.put (wd (blk h hρ 0) (ad_ q)) (val q)] else []) ∧ T = Tn q) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hrest q hT.1).2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    suffices hg : ∀ {rd}, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q' (fun es T => q' < 1024 ∧ es = (if on q' then [.put (wd (blk h hρ 0) (ad_ q')) (val q')] else []) ∧ T = Tn q') (B + 44) [] (if on q' then .act (.st (.sp .shared) 4 (1280 + ad_ q') [val q']) fun _ => Tn q' else Tn q') by
      cases tau
      · exact hg.mono (by omega)
      · exact .tau hg
    intro rd
    by_cases ho : on q'
    · simp only [ho, ↓reduceIte]
      have := ha q' hq1 ho
      refine Lw.stS h hρ (n := B + 43) rfl (by simp; omega) (by simp) (by simp <;> omega) (.stop ⟨hq1, ?_, rfl⟩ (hrest q' hq1).1)
      simp only [List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append, Nat.mod_eq_of_lt (hv q' hq1 ho)]
    · simp only [ho, ↓reduceIte]
      exact .stop ⟨hq1, rfl, rfl⟩ (hrest q' hq1).1
  · rw [hP.2.1]; intro e he
    obtain ⟨hon, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => ⟨_, (ha q hq hon).1, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      rcases hdis q hq q' hq' h1 h2 with ⟨e1, e2⟩ | e
      · exact .inr ⟨by rw [e1], e2⟩
      · exact .inl (wd_disj e)
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨site, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun o ho v hv => hv.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun q hq hon => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2.2]; exact hbar q hq
    · rw [(hP q hq).2.1] at hx
      obtain ⟨h1, rfl⟩ := mem hx
      exact wd_disj (o := o) (o' := ad_ q) (by have := ho q hq h1; omega) l hl hl'
    · have hx : .put (wd (blk h hρ 0) (ad_ q)) (val q) ∈ es q := by rw [(hP q hq).2.1, ite_eq_left hon]; exact .head _
      exact fun j hj => hput q hq _ _ hx j _ (by simp [wd, hj])
    · rw [hT'' q hq, (hP q hq).2.2]
end
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem Solo.done {B n b : Nat} {M : Mem} {Ts : Nat → Tree} (hT : ∀ q < 1024, Ts q = .done) (hW : Won k d ρ M) : Solo h hρ B n b M Ts := by
  cases n
  · exact ⟨.inl hT, hT, hW⟩
  · exact .inl ⟨.inl hT, hT, hW⟩

/-- What a number of rounds asks, from the clearing of the counts on. -/
def Rounds (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (F B n j : Nat) : Prop := ∀ (b N : Nat) (C : Cand) (S : Rou) (f : Nat → Nat) (M : Mem) (Ts : Nat → Tree), Rok C S → Fair k d ρ C S f M → 0 < j → S.fb + j = S.lb + 1 → S.lb < 2 ^ 31 → j ≤ N → Mid k d ρ (blk h hρ 0) M → Holds4 M (blk h hρ 0) 148096 0 →
    (∀ q < 1024, Ts q = hd (th h (blk h hρ 0) q) F N C q S) → Solo h hρ (B + 46) (6 * j + n) b M Ts

/-- A round with its counts cleared, and those after it. -/
theorem round_from {F B n j b N : Nat} {C : Cand} {S : Rou} {f : Nat → Nat} {W M1 : Mem} {T1 : Nat → Tree} (ih : Rounds h hρ F B n j) (hR : Rok C S) (hF : Fair k d ρ C S f W) (hj : S.fb + (j + 1) = S.lb + 1) (hlb : S.lb < 2 ^ 31) (hN : j ≤ N) (hM1 : DZero k d ρ (blk h hρ 0) W M1)
    (hT1 : ∀ q < 1024, T1 q = (t2972 (th h (blk h hρ 0) q) F N C q S).next []) : Solo h hρ (B + 46) (6 * j + n + 5) b M1 T1 := by
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hF.byte
  have hsh : sh S = ad S.s 24 := by
    rw [sh, a_sub, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]; unfold ad; rw [a_add]; unfold ofInt; omega
  have hon : neU S.fb S.lb = neU S.r 0 := by unfold neU; rw [a_ne, a_ne]; exact ind_iff (by omega)
  refine radix2 h hρ hR hM1 hT1 fun M2 T2 hM2 hT2 => ?_
  refine radix3 h hρ hM2 hT2 fun M3 T3 hM3 hT3 => ?_
  refine radix4 h hρ hR hM3 hT3 fun M4 T4 dg hM4 hT4 => ?_
  refine radix5 h hρ hR y6 hon hM4 hT4 fun M5 T5 hM5 hk5 hp5 hT5 => ?_
  rw [hsh] at hM4 hp5 hT5
  have hR' := hR.nx h hρ hM4.dg.2
  have hst := hF.step (M' := M5) hR.fill hM4.dg.2.1 (fun i hi l hl => (hk5 i hi l hl).trans (hM4.out l (outw_mine h hρ (by have := hR.fill; omega) l hl))) hp5
  generalize allD C - cumD C (ad S.s 24) (dg + 1) = up at *
  refine stores1 h hρ (tau := false) (site := 9944) (on := fun _ => True) (ad_ := fun _ => 148096) (val := fun _ => 0) (Tn := fun q => .act (.bar 9944) fun _ => br (gtU (ad S.fb 1) S.lb) (hd (th h (blk h hρ 0) q) F N (C.nx (ad S.s 24) dg) q (S.nx up)) .done) ⟨hM5, fun _ _ => rfl⟩ (fun q hq => ?_)
    (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ _ _ _ => .inl ⟨rfl, rfl⟩) (fun q _ => ⟨_, rfl⟩) fun M6 T6 hM6 _ hw6 hT6 => ?_
  · rw [hT5 q hq, t3119_next, win0 h _ (rk0 h hρ)]; rfl
  have hfb : ad S.fb 1 = S.fb + 1 := ad_eq (by omega)
  have hgt : gtU (ad S.fb 1) S.lb = ind (S.lb < S.fb + 1) := by rw [hfb, gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  cases j with
  | zero =>
    refine Solo.done h hρ (fun q hq => ?_) ?_
    swap
    · obtain ⟨f', hl⟩ := hst.1 (by omega)
      exact (hl.won hl.len_le).mono fun i hi l hl b hb => (hM6.out l (outw_mine h hρ hi l hl)).trans hb
    rw [hT6 q hq]; change br _ _ _ = _
    rw [hgt, br_pos (ind_ne.2 (by omega))]
  | succ j =>
    obtain ⟨f', hF'⟩ := hst.2 (by omega)
    refine ih _ N _ _ f' _ _ hR' (hF'.same (fun i hi l hl => hM6.out l (outw_mine h hρ hi l hl)) (by have := hR'.fill; omega)) (by omega) (show ad S.fb 1 + (j + 1) = S.lb + 1 by rw [hfb]; omega) hlb (by omega) hM6.toMid (hw6 0 (by omega) trivial) fun q hq => ?_
    rw [hT6 q hq]; change br _ _ _ = _
    rw [hgt, br_zero (ind_eq.2 (by omega))]

theorem rounds {F B n : Nat} : ∀ j : Nat, Rounds h hρ F B n j
  | 0 => by unfold Rounds; intro _ _ _ _ _ _ _ _ _ h0; omega
  | j + 1 => by
    unfold Rounds; intro b N C S f M Ts hR hF _ hj hlb hN hM hz hT
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [show 6 * (j + 1) + n = 6 * j + n + 5 + 1 by omega]
    -- clear the digits' counts
    refine stores1 h hρ (tau := true) (site := 9754) (on := fun q => q < 256) (ad_ := fun q => 148240 + 4 * q) (val := fun _ => 0) (Tn := fun q => t2972 (th h (blk h hρ 0) q) F N C q S) ⟨hM, fun _ _ => rfl⟩ (fun q hq => ?_) (fun q _ hq => by beta_reduce at *; omega) (fun _ _ _ => by decide) (fun q _ q' _ _ _ => by beta_reduce; omega)
      (fun q _ => by unfold t2972 T2972; exact ⟨_, rfl⟩) fun M1 T1 hM1 hk1 hw1 hT1 => ?_
    · rw [hT q hq, hd_succ, (v1158_ h hρ hq).2.2, br_ind, adr1135 h hρ hq]
      change Tree.tau _ = Tree.tau _
      congr 1
      by_cases hc : 255 < q
      · rw [ite_eq_left hc, ite_eq_right (by omega)]
      · rw [ite_eq_right hc, ite_eq_left (by omega)]
    exact round_from h hρ (rounds j) hR hF hj hlb (by omega) ⟨hM1, fun b hb => hw1 b (by omega) hb, hk1 148096 (fun q _ _ => by beta_reduce; omega) 0 hz⟩ hT1
end
section
variable {t : Thread k}
/-- After the ties are loaded: `e` says where the thread's keys differ from the first. -/
noncomputable def t2945 (t : Thread k) (F ab : Nat) (C : Cand) (q : Nat) : Tree := T2945 (t := t) F ab (C.ac q) (C.id q) (C.ke q) (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024))
noncomputable def t2940 (t : Thread k) (F ab : Nat) (C : Cand) (q e : Nat) : Tree := .act (.bar 9724) fun _ => .act (.coll 9726 (e % 2 ^ 32) (reduxF (.or 32) 0)) fun a =>
  br (v1009 k t) (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 149264) [a.getD 0 0]) fun _ => t2945 t F ab C q) (t2945 t F ab C q)
theorem T2938_eq (F ab : Nat) (C : Cand) (q e : Nat) : T2938 (t := t) F ab (C.ac q) (C.id q) (C.ke q) e (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024)) = .act (.st (.sp .shared) 4 (win k t + 149376) [0]) fun _ => t2940 t F ab C q e := by
  unfold T2938; rfl

theorem t2945_next (F ab : Nat) (C : Cand) (q : Nat) : (t2945 t F ab C q).next [] = .act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 149264)) fun a => .act (.coll 9732 (a.getD 0 0 % 2 ^ 32) (reduxF (.or 32) 0)) fun a =>
    br (AluOp.apply (.setp .eq 32 false) [a.getD 0 0, 0]) (br (gtU (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0))) (hd t F F C q (rou0 ab (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0)))) .done) (br (gtU 0 0) (hd t F F C q (rou0 ab 0 0)) .done) := by
  unfold t2945 T2945 T2962 T9460; rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem many1 {n F B ab b : Nat} {W M : Mem} {Ts : Nat → Tree} {C : Cand} {e : Nat → Nat} (hM : Kept k d ρ (blk h hρ 0) W M) (hz : Holds4 M (blk h hρ 0) 148096 0) (hT : ∀ q < 1024, Ts q = (t2940 (th h (blk h hρ 0) q) F ab C q (e q)).next [])
    (next : ∀ (M : Mem) (Ts : Nat → Tree) (X : Nat → Nat), Kept k d ρ (blk h hρ 0) W M → Holds4 M (blk h hρ 0) 148096 0 → (∀ w < 32, X w < 2 ^ 32 ∧ Holds4 M (blk h hρ 0) (149264 + 4 * w) (X w)) → (∀ q < 1024, ∀ i < 32, (X (q / 32)).testBit i = false → (e q).testBit i = false) → (∀ q < 1024, Ts q = (t2945 (th h (blk h hρ 0) q) F ab C q).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  have : ∀ w, ∃ x < 2 ^ 32, reduxF (.or 32) 0 (offers 9726 w fun t => e t % 2 ^ 32) = some x ∧ ∀ b < 32, x.testBit b = false → ∀ q < 32, (e (32 * w + q) % 2 ^ 32).testBit b = false := fun w => redux_or
  choose X hX1 hX2 hX3 using this
  have rest (q : Nat) : (t2945 (th h (blk h hρ 0) q) F ab C q).halts ∧ (t2945 (th h (blk h hρ 0) q) F ab C q).rests := by unfold t2945 T2945; exact ⟨rfl, rfl⟩
  let lg (q : Nat) : List Eff := if q % 32 = 0 then [.put (wd (blk h hρ 0) (149264 + 4 * (q / 32))) (X (q / 32))] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q % 32 = 0 ∧ e = .put (wd (blk h hρ 0) (149264 + 4 * (q / 32))) (X (q / 32)) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have h1118 {q : Nat} (hq : q < 1024) : v1009 k (th h (blk h hρ 0) q) = ind (¬q % 32 = 0) := by rw [v1009, (v41s h hρ (r := 0) hq).1, a_ne]; unfold ind; congr 1; simp; omega
  refine Solo.phaseK h hρ (R := fun q l => q % 32 = 0 ∧ l ∈ wd (blk h hρ 0) (149264 + 4 * (q / 32))) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = t2945 (th h (blk h hρ 0) q) F ab C q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    have fX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => q % 32 = 0 ∧ l ∈ wd (blk h hρ 0) (149264 + 4 * (q / 32))) (fun _ => False) [] (0 + 1024 * 0) 0 (t2945 (th h (blk h hρ 0) q) F ab C q) := by unfold t2945 T2945; exact .inl rfl
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun hb => ?_) fun _ => fX⟩)
    rw [h1118 hq, ind_eq, not_not] at hb
    refine Free.st' (st_into h hρ (adr418' h hρ hq) (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨hb, ?_⟩) fun _ => fX
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    refine .coll (n := B + 45) (s := 9726) (arg := fun t => e t % 2 ^ 32) (f := fun _ => reduxF (.or 32) 0) (K := fun q a => br (v1009 k (th h (blk h hρ 0) q)) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (th h (blk h hρ 0) q)) 149264) [a.getD 0 0]) fun _ => t2945 (th h (blk h hρ 0) q) F ab C q) (t2945 (th h (blk h hρ 0) q) F ab C q)) (x := fun _ => X w)
      (fun q hq => by rw [hT _ (hq0 hq)]; rfl) (fun q hq => hX2 w) fun T1 h1 => ?_
    refine Ww.lanes (P := fun q es T => es = lg q ∧ T = t2945 (th h (blk h hρ 0) q) F ab C q) (n := B + 44) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
    rw [h1 q hq]
    have hq1 := hq0 hq
    have hqw : (32 * w + q) / 32 = w := by omega
    generalize 32 * w + q = q' at *
    rw [h1118 hq1]
    refine Lw.br' (fun hb => ?_) fun hb => ?_
    · have hb := not_not.1 (ind_eq.1 hb)
      refine Lw.stS h hρ (n := B + 43) (adr418' h hρ hq1) (by simp <;> omega) (by simp) (by simp <;> omega) (.stop ⟨?_, rfl⟩ (rest _).2)
      simp only [lg, hb, ↓reduceIte, List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append, hqw, Nat.mod_eq_of_lt (hX1 w)]
    · have hb := ind_ne.1 hb
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right hb], rfl⟩ (rest _).2
  · rw [hP.1]; intro e he
    obtain ⟨hon, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => ⟨_, by omega, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨9729, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' X hM' (hz.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun w hw => ⟨hX1 w, ?_⟩) (fun q hq b hb h0 => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t2945 T2945; exact ⟨_, rfl⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨_, rfl⟩ := mem hx
      exact wd_disj (o := 148096) (o' := 149264 + 4 * (q / 32)) (by omega) l hl hl'
    · have hx : .put (wd (blk h hρ 0) (149264 + 4 * w)) (X w) ∈ es (32 * w) := by
        rw [(hP _ (by omega)).1]; simp only [lg]; rw [ite_eq_left (by omega), show 32 * w / 32 = w by omega]; exact .head _
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · have := hX3 _ b hb h0 (q % 32) (by omega)
      rwa [show 32 * (q / 32) + q % 32 = q by omega, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and] at this
    · rw [hT'' q hq, (hP q hq).2]

/-- The bytes in question are known to all, and the first round begins, or none is needed. -/
theorem many2 {n F B ab b : Nat} {g : Nat → Nat} {W M : Mem} {Ts : Nat → Tree} {C : Cand} {X : Nat → Nat} (hF : 6 ≤ F) (hR : ∀ f l, Rok C (rou0 ab f l)) (hL : Lead k d ρ ab g W) (hPl : Pool k d ρ ab g (fun j => j < 2048 ∧ C.ac j = 1) C.id) (hK : ∀ j, j < 2048 ∧ C.ac j = 1 → C.ke j = ek (sco k d ρ (C.id j)))
    (hM : Kept k d ρ (blk h hρ 0) W M) (hz : Holds4 M (blk h hρ 0) 148096 0) (hX : ∀ w < 32, X w < 2 ^ 32 ∧ Holds4 M (blk h hρ 0) (149264 + 4 * w) (X w)) (hD : ∀ b < 32, (∀ w < 32, (X w).testBit b = false) → ∀ i j, i < 2048 ∧ C.ac i = 1 → j < 2048 ∧ C.ac j = 1 → (C.ke i).testBit b = (C.ke j).testBit b)
    (hT : ∀ q < 1024, Ts q = (t2945 (th h (blk h hρ 0) q) F ab C q).next []) :
    Solo h hρ (B + 46) (n + 30) b M Ts := by
  classical
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  -- the same word for every warp
  obtain ⟨y, hy, hy', hy0⟩ := redux_or (s := 9732) (w := 0) (arg := fun t => X (t % 32))
  have hy2 (w : Nat) : reduxF (.or 32) 0 (offers 9732 w fun t => X (t % 32)) = some y := by
    rw [← hy']; congr 1; funext q; unfold offers; simp only; rw [show (32 * w + q.val) % 32 = (32 * 0 + q.val) % 32 by omega]
  let f := if y = 0 then 0 else fbyte y
  let l := if y = 0 then 0 else lbyte y
  have hfl : f ≤ l ∧ l ≤ 3 ∧ ∀ b < 32, 32 ≤ b + 8 * f ∨ b + 8 * l < 24 → y.testBit b = false := by
    by_cases h0 : y = 0
    · simp [f, l, h0]
    · simp only [f, l, h0, ↓reduceIte]; exact byte_spec h0 hy
  have way (q : Nat) : br (AluOp.apply (.setp .eq 32 false) [y, 0]) (br (gtU (fbyte y) (lbyte y)) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab (fbyte y) (lbyte y))) .done) (br (gtU 0 0) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab 0 0)) .done) =
      hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab f l) := by
    rw [a_eq, Nat.mod_eq_of_lt hy, Nat.zero_mod, br_ind]
    by_cases h0 : y = 0
    · simp only [f, l, h0, ↓reduceIte]; rfl
    · obtain ⟨b1, b2, -⟩ := byte_spec h0 hy
      simp only [f, l, h0, ↓reduceIte]
      exact br_zero (by rw [gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ind_eq]; omega) _ _
  let S := rou0 ab f l
  let lg (q : Nat) : List Eff := if q < 256 then [.put (wd (blk h hρ 0) (148240 + 4 * q)) 0] else []
  let Te (q : Nat) : Tree := t2972 (th h (blk h hρ 0) q) (F + 1) F C q S
  have rest (q : Nat) : (Te q).halts ∧ (Te q).rests := by
    simp only [Te]; unfold t2972 T2972; exact ⟨rfl, rfl⟩
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 256 ∧ e = .put (wd (blk h hρ 0) (148240 + 4 * q)) 0 := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hhd {q : Nat} (hq : q < 1024) : hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q S = .tau (if q < 256 then .act (.st (.sp .shared) 4 (1280 + (148240 + 4 * q)) [0]) fun _ => Te q else Te q) := by
    rw [hd_succ, (v1158_ h hρ hq).2.2, br_ind, adr1135 h hρ hq]
    congr 1
    by_cases hc : 255 < q
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_left (by omega)]
  -- whatever is told, only the counts are cleared
  have ffX (q : Nat) (C : Cand) (S : Rou) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l' => ∃ b < 256, b = q ∧ l' ∈ wd (blk h hρ 0) (148240 + 4 * b)) (fun _ => False) [] (0 + 1024 * 0) 0 (t2972 (th h (blk h hρ 0) q) (F + 1) F C q S) := by unfold t2972 T2972; exact .inl rfl
  have ffh {q : Nat} (hq : q < 1024) (S : Rou) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l' => ∃ b < 256, b = q ∧ l' ∈ wd (blk h hρ 0) (148240 + 4 * b)) (fun _ => False) [] (0 + 1024 * 0) 0 (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q S) := by
    rw [hd_succ, (v1158_ h hρ hq).2.2]
    refine Free.br' (fun hc => ?_) fun _ => ffX q C S
    have hc := ind_eq.1 hc
    refine Free.st' (st_into h hρ (adr1135 h hρ hq) (by simp; omega) (by simp) (by simp <;> omega) fun i hi l' hl => ⟨q, by omega, rfl, ?_⟩) fun _ => ffX q C S
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  rw [show n + 30 = (n + 29) + 1 from rfl]
  refine Solo.phaseK h hρ (R := fun q l' => ∃ b < 256, b = q ∧ l' ∈ wd (blk h hρ 0) (148240 + 4 * b)) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = Te q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, t2945_next]
    exact .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => Free.br' (fun _ => ffh hq _) fun _ => trivial) fun _ => Free.br' (fun _ => ffh hq _) fun _ => trivial⟩)⟩)
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll 9732 (X ((32 * w + q) % 32)) (reduxF (.or 32) 0)) fun a =>
      br (AluOp.apply (.setp .eq 32 false) [a.getD 0 0, 0]) (br (gtU (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0))) (hd (th h (blk h hρ 0) (32 * w + q)) (F + 1) (F + 1) C (32 * w + q) (rou0 ab (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0)))) .done) (br (gtU 0 0) (hd (th h (blk h hρ 0) (32 * w + q)) (F + 1) (F + 1) C (32 * w + q) (rou0 ab 0 0)) .done)) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq), t2945_next]
      have hq1 := hq0 hq
      generalize 32 * w + q = q' at *
      have hx := hX (q' % 32) (by omega)
      refine Lw.ldS h hρ (n := B + 44) (x := fun _ => X (q' % 32)) (adr421' h hρ hq1) (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, hx.1⟩) (fun i hi l' hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ ⟨b, hb, _, hr⟩ => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
      · obtain rfl : i = 0 := by simpa using hi
        exact hx.2
      · obtain rfl : i = 0 := by simpa using hi
        exact wd_disj (o := 149264 + 4 * (q' % 32) + 4 * 0) (o' := 148240 + 4 * b) (by omega) l' hl hr
      · simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mod_eq_of_lt hx.1]
    refine .coll (n := B + 44) (s := 9732) (arg := fun t => X (t % 32)) (f := fun _ => reduxF (.or 32) 0) (K := fun q a => br (AluOp.apply (.setp .eq 32 false) [a.getD 0 0, 0]) (br (gtU (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0))) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0)))) .done) (br (gtU 0 0) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab 0 0)) .done))
      (x := fun _ => y) (fun q hq => (hP q hq).2) (fun q hq => hy2 w) fun T1 h1 => ?_
    refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 43) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
    rw [h1 q hq, (hP q hq).1]
    have hq1 := hq0 hq
    generalize 32 * w + q = q' at *
    simp only [List.getD_cons_zero]
    rw [way q']
    rw [hhd hq1]
    refine .tau (n := B + 42) ?_
    by_cases hc : q' < 256
    · rw [ite_eq_left hc]
      refine Lw.stS h hρ (n := B + 41) rfl (by simp; omega) (by simp) (by simp <;> omega) (.stop ⟨?_, rfl⟩ (rest _).2)
      simp only [lg]; rw [ite_eq_left hc]; simp
    · rw [ite_eq_right hc]
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right hc], rfl⟩ (rest _).2
  · rw [hP.1]; intro e he
    obtain ⟨hon, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => ⟨_, by omega, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨9754, fun q hq => ?_⟩, fun Ts'' hT'' => ?_⟩
    · rw [(hP q hq).2]; simp only [Te]; unfold t2972 T2972; exact ⟨_, rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, f + (j + 1) = l + 1 := ⟨l - f, by omega⟩
      have hF : Fair k d ρ C S g W := ⟨hL, hPl, hK, fun i j hi hj b hb h' => hD b hb (fun w hw => by have := hy0 b hb (hfl.2.2 b hb h') w hw; rwa [show (32 * 0 + w) % 32 = w by omega] at this) i j hi hj, hfl.1, hfl.2.1, by
        have hs : ∀ f ≤ 3, (AluOp.apply (.neg 32) [AluOp.apply (.shl 32) [f, 3]] + 8 * f) % 2 ^ 32 = 0 ∧ AluOp.apply (.neg 32) [AluOp.apply (.shl 32) [f, 3]] < 2 ^ 32 := by decide +kernel
        have hr : ∀ f ≤ 3, ∀ l ≤ 3, (sb f l + l) % 2 ^ 32 = f := by decide +kernel
        exact ⟨(hs f (by omega)).1, (hs f (by omega)).2, hr f (by omega) l hfl.2.1, ofInt_lt_sb⟩⟩
      rw [show n + 29 = 6 * j + (n + 24 - 6 * j) + 5 by omega]
      refine round_from h hρ (F := F + 1) (N := F) (S := S) (C := C) (rounds h hρ j) (hR f l) hF hj (by change l < _; omega) (by omega) ⟨hM', fun b hb => ?_, hz.same fun l' hl => hs l' fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => by rw [hT'' q hq, (hP q hq).2]
      · have hx : .put (wd (blk h hρ 0) (148240 + 4 * b)) 0 ∈ es b := by rw [(hP _ (by omega)).1]; simp only [lg]; rw [ite_eq_left hb]; exact .head _
        exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
      · rw [(hP q hq).1] at hx
        obtain ⟨_, rfl⟩ := mem hx
        exact wd_disj (o := 148096) (o' := 148240 + 4 * q) (by omega) l' hl hl'
end
end Lachesis.TopK.Far
#print axioms Lachesis.TopK.Far.many2
