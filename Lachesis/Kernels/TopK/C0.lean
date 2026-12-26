import Kernels.TopK.Mid

/-! # A phase of any block, and words of any block's shared memory -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- One phase of a block, and what comes after it. -/
def Ph (e : Nat → Env Reg Loc) (M0 : Mem) (Inp rd O D : Loc → Prop) (first : Bool) (B : Nat) (Fin After : Mem → (Nat → Tree) → Prop) (b : Nat) (M : Mem) (Ts : Nat → Tree) : Prop := ∃ R A x v r Q, Phase e M0 Inp rd O D first B Fin After b M Ts R A x v r Q

/-- **One phase of stores and atomics** of any block: thread `t` ends it with a log and a tree of which `P t` holds. -/
theorem Ph.phase {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D : Loc → Prop} {first : Bool} {B b : Nat} {Fin After : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {R : Nat → Loc → Prop} {A : Loc → Prop} (P : Nat → List Eff → Tree → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, O l → first = true → b ≤ 1 → ¬D l) (hA : ∀ l, A l → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (e t) M0 Inp (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ w < 32, Ww e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, O l)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ l, O l → (M' l).plain) → (∀ l, ¬Wrote es l → M' l = M l) → (∀ l, ¬O l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → After M' Ts'') :
    Ph e M0 Inp rd O D first B Fin After b M Ts := by
  refine ⟨R, A, [], 0, 0, fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q)), ?_⟩
  have hw' {es : Nat → List Eff} {Ts' : Nat → Tree} (hP : ∀ t < 1024, P t (es t) (Ts' t)) : ∀ l, Wrote es l → O l := fun l ⟨t, ht, x, hx, hl⟩ => (own t ht _ _ (hP t ht) x hx).2 l hl
  constructor
  · exact .inl rfl
  · intro l hl
    exact hA l (by simpa using hl)
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, free⟩
  · exact ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, run⟩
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
theorem Cta.phase {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D : Loc → Prop} {first : Bool} {B n b : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {R : Nat → Loc → Prop} {A : Loc → Prop} (P : Nat → List Eff → Tree → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, O l → first = true → b ≤ 1 → ¬D l) (hA : ∀ l, A l → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (e t) M0 Inp (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ w < 32, Ww e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, O l)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ l, O l → (M' l).plain) → (∀ l, ¬Wrote es l → M' l = M l) → (∀ l, ¬O l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta e M0 Inp rd O D first B Fin n (b + 1) M' Ts'') :
    Cta e M0 Inp rd O D first B Fin (n + 1) b M Ts :=
  .inr (Ph.phase P hO hD hA free run own agree next)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
/-- Thread `q` of block `r` of row `ρ`. -/
abbrev tb (r q : Nat) : Thread k := th h (blk h hρ r) q
/-- What it runs in. -/
abbrev eb (r q : Nat) : Env Reg Loc := env k d (tb h hρ r q)

variable {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}

theorem elems_r {m a o : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 * m ≤ 156416) (h3 : m = 1 ∨ m = 2 ∨ m = 4) (h4 : o % (4 * m) = 0) :
    (eb h hρ r q).elems (.sp .shared) 4 m a = some ((List.range m).map fun i => wd (blk h hρ r) (o + 4 * i)) := by
  rw [h.elems_sr _ (o := o) ha h2 (by rcases h3 with rfl | rfl | rfl <;> rfl) h4 (by omega)]
  simp only [wd, Nat.mul_comm 4]; rfl

theorem Lw.stR {a o : Nat} {vs : List Nat} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 * vs.length ≤ 156416) (h3 : vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 4) (h4 : o % (4 * vs.length) = 0)
    (hK : Lw (eb h hρ r) M rd q Q n (es ++ (List.range vs.length).map fun i => .put (wd (blk h hρ r) (o + 4 * i)) (vs.getD i 0 % 2 ^ 32)) (K [])) :
    Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.st (.sp .shared) 4 a vs) K) := by
  refine .st (elems_r h hρ ha h2 h3 h4) ?_ ?_
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hij => wd_disj (by omega)
  · convert hK using 3
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp at h1 h2
    simp [List.getElem?_eq_getElem h2]

theorem Lw.ldR {a o m : Nat} {x : Nat → Nat} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 * m ≤ 156416) (h3 : m = 1 ∨ m = 2 ∨ m = 4) (h4 : o % (4 * m) = 0)
    (hx : ∀ i < m, Holds4 M (blk h hρ r) (o + 4 * i) (x i) ∧ x i < 2 ^ 32) (hr : ∀ i < m, ∀ l ∈ wd (blk h hρ r) (o + 4 * i), rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hK : Lw (eb h hρ r) M rd q Q n es (K ((List.range m).map x))) :
    Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 4 m a) K) := by
  refine .ld (elems_r h hρ ha h2 h3 h4) (vs := (List.range m).map x) ?_ (fun fp hf l hl => ?_) hK
  · rw [List.mapM_map]
    exact mapM_some fun i hi => (hx i (List.mem_range.1 hi)).1.word (hx i (List.mem_range.1 hi)).2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    exact hr i (List.mem_range.1 hi) l hl

theorem Lw.atomR {a o v : Nat} {op : AtomOp} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) (hv : ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) o x)
    (hK : ∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ [.tick (wd (blk h hρ r) o) op (v % 2 ^ 32) x]) (K [x])) :
    Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.atom op a v) K) := by
  refine .atom (h.bytes_sr _ (o := o) ha h2 rfl h4 (by omega)) ?_ hK
  obtain ⟨x, hx, hv⟩ := hv
  have := hv.word hx (ps := [])
  unfold wd at this
  rw [show ((tb h hρ r q).1 : Nat) = blk h hρ r from rfl, this]; rfl

theorem st_intoR {R : Loc → Prop} {a o : Nat} {vs : List Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 * vs.length ≤ 156416) (h3 : vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 4) (h4 : o % (4 * vs.length) = 0)
    (hR : ∀ i < vs.length, ∀ l ∈ wd (blk h hρ r) (o + 4 * i), R l) : (Act.st (.sp .shared) 4 a vs).into (eb h hρ r q) R := by
  intro fps he fp hf l hl
  rw [elems_r h hρ ha h2 h3 h4] at he
  cases he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  exact hR i (List.mem_range.1 hi) l hl
theorem atom_intoR {R : Loc → Prop} {a o v : Nat} {op : AtomOp} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0)
    (hR : ∀ l ∈ wd (blk h hρ r) o, R l) : (Act.atom op a v).into (eb h hρ r q) R := by
  intro fp he l hl
  rw [h.bytes_sr _ (o := o) ha h2 rfl h4 (by omega)] at he
  cases he; exact hR l hl
end
end Lachesis.TopK
