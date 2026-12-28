import Kernels.TopK.H4

/-! # Loops over a block's staged scores one by one, and phases that only count

Five of RECOVER1's loops visit the scores of a block singly, thread `q` those at `q`, `q + 1024`, …, sixteen a stage; three more visit them in the global memory. A phase that only adds ones to a table's words, whatever loop leads there, leaves in each word how many of the scores go there.
-/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The threads' visits `V` go through `n` places, each once. -/
structure Cover (n : Nat) (V : Nat → List Nat) : Prop where
  nodup : ∀ q < 1024, (V q).Nodup
  perm : ((List.range 1024).flatMap V).Perm (List.range n)
omit [Behind] in
theorem Cover.num {n : Nat} {V : Nat → List Nat} (hV : Cover n V) (P : Nat → Prop) [DecidablePred P] : ((List.range 1024).map fun q => ((V q).filter fun p => P p).length).sum = num n P := by
  unfold TopK.num
  rw [← (hV.perm.filter _).length_eq, List.filter_flatMap, List.length_flatMap]
omit [Behind] in
theorem Cover.lt {n : Nat} {V : Nat → List Nat} (hV : Cover n V) {q p : Nat} (hq : q < 1024) (hp : p ∈ V q) : p < n :=
  List.mem_range.1 (hV.perm.subset (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, hp⟩))

/-- The visits of stage `i` from the `j`-th on; all. -/
def sg1 (n i q j : Nat) : List Nat := ((List.range (16 - j)).map fun e => 16384 * i + 1024 * (j + e) + q).filter (· < n)
def vz (s n q : Nat) : List Nat := (List.range s).flatMap fun i => sg1 n i q 0
omit [Behind] in
theorem sg1_mem {n i q j p : Nat} : p ∈ sg1 n i q j ↔ p < n ∧ ∃ e < 16 - j, p = 16384 * i + 1024 * (j + e) + q := by
  unfold sg1; simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨⟨e, he, h⟩, h'⟩ => ⟨h', e, he, h.symm⟩, fun ⟨h', e, he, h⟩ => ⟨⟨e, he, h.symm⟩, h'⟩⟩
omit [Behind] in
theorem sg1_step {n i q j : Nat} (hj : j < 16) (h : 16384 * i + 1024 * j + q < n) : sg1 n i q j = (16384 * i + 1024 * j + q) :: sg1 n i q (j + 1) := by
  unfold sg1
  rw [show 16 - j = (16 - (j + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simpa using h), List.map_map]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp]; omega
theorem vz_mem {s n q p : Nat} : p ∈ vz s n q ↔ p < n ∧ ∃ i < s, ∃ e < 16, p = 16384 * i + 1024 * e + q := by
  unfold vz; simp only [List.mem_flatMap, List.mem_range, sg1_mem, Nat.zero_add, Nat.sub_zero]
  exact ⟨fun ⟨i, hi, h, e⟩ => ⟨h, i, hi, e⟩, fun ⟨h, i, hi, e⟩ => ⟨i, hi, h, e⟩⟩
theorem vz_cover {s n : Nat} (hn : n ≤ 16384 * s) : Cover n (vz s n) := by
  have nd : ∀ q < 1024, (vz s n q).Nodup := fun q hq => by
    refine List.nodup_flatMap.2 ⟨fun i _ => (List.Nodup.map (fun a b h => by simpa using h) List.nodup_range).filter _, ?_⟩
    refine List.nodup_range.imp fun {a b} hab x h1 h2 => ?_
    obtain ⟨_, e, he, h1⟩ := sg1_mem.1 h1; obtain ⟨_, e', he', h2⟩ := sg1_mem.1 h2; omega
  refine ⟨nd, (List.perm_ext_iff_of_nodup (List.nodup_flatMap.2 ⟨fun q hq => nd q (List.mem_range.1 hq), ?_⟩) List.nodup_range).2 fun p => ?_⟩
  · refine List.nodup_range.imp_of_mem fun {a b} ha hb hab x h1 h2 => ?_
    have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
    obtain ⟨_, _, _, _, _, h1⟩ := vz_mem.1 h1; obtain ⟨_, _, _, _, _, h2⟩ := vz_mem.1 h2; omega
  · simp only [List.mem_flatMap, List.mem_range, vz_mem]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨p % 1024, by omega, h, p / 16384, by omega, p % 16384 / 1024, by omega, by omega⟩⟩

/-- The visits of one stage of `m` scores, as the text has them: `E j u` is the turn of the score `u` found at the `j`-th. -/
def vT (E : Nat → Nat → Tree → Tree) (a : Nat → Nat) (q m : Nat) (X : Tree) : Nat → Nat → Tree
  | 0, _ => X
  | n + 1, j => br (ind (m ≤ q + 1024 * j)) (.act (.ld (.sp .shared) 2 1 (a j)) fun u => E j (u.getD 0 0) (vT E a q m X n (j + 1))) X

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ

/-- The staged half word at place `p`. -/
theorem staged1 {L p : Nat} {ps : List Fp} (hM : S3 k d h hρ L r M) (hp : p < 8 * ((ln L r + 7) / 8)) : M.word ps (hw (blk h hρ r) (17024 + 2 * p)) = some (val k d ρ L (st L r + p)) ∧ ∀ l ∈ hw (blk h hρ r) (17024 + 2 * p), Ixs k d h hρ L r l := by
  constructor
  · have v0 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + p)
    have := hM.score p hp
    unfold hw Mem.word
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, this 0 (by decide), this 1 (by decide), Cell.get]
    simp
    omega
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := hw_mem.1 hl; exact ⟨p, hp, j, hj, rfl⟩

omit [Behind] in
theorem Lw.ldH {a o x n : Nat} {es : List Eff} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 2 ≤ 156416) (h4 : o % 2 = 0) (hv : M.word (polled es) (hw (blk h hρ r) o) = some x) (hr : ∀ l ∈ hw (blk h hρ r) o, rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hK : Lw (eb h hρ r) M rd q Q n es (K [x])) : Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 2 1 a) K) := by
  have he : (eb h hρ r q).elems (.sp .shared) 2 1 a = some [hw (blk h hρ r) o] := by
    rw [h.elems_sr _ (o := o) ha (by omega) rfl (by omega) (by omega)]; simp only [hw, Nat.mul_zero, Nat.add_zero, List.range_one, List.map_cons, List.map_nil]; try simp
    try exact fun _ _ => rfl
  exact .ld he (vs := [x]) (by simp [hv]) (fun fp hf l hl => by rw [List.mem_singleton.1 hf] at hl; exact hr l hl) hK

/-- The visits of a stage from the `j`-th on: `g` is what a visit logs. -/
theorem Lw.vT {E : Nat → Nat → Tree → Tree} {a : Nat → Nat} {g : Nat → Nat → List Eff} {Pd : List Eff → Prop} {L i m c0 n0 : Nat} {X : Tree} (hq : q < 1024) (hi : i < 4) (ha : ∀ j < 16, a j = win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + 1024 * j + q)))) (hm : m = min (ln L r - 16384 * i) 16384)
    (hM : S3 k d h hρ L r M) (hPd : ∀ es p x, p < ln L r → Pd es → Pd (es ++ g p x)) (hrd : ∀ l, Ixs k d h hρ L r l → rd q l ∧ ∀ es, Pd es → ∀ x ∈ es, l ∉ x.locs)
    (hE : ∀ j < 16, 16384 * i + 1024 * j + q < ln L r → ∀ n' es X, Pd es → (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n' (es ++ g (16384 * i + 1024 * j + q) x) X) → Lw (eb h hρ r) M rd q Q (n' + c0) es (E j (val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))) X)) :
    ∀ (n' j : Nat) (l : List Nat) (es : List Eff), n' + j = 16 → Pd es → Vs g l es → (∀ p ∈ l, p ∉ sg1 (ln L r) i q j) → (∀ es, Pd es → Vs g (l ++ sg1 (ln L r) i q j) es → Lw (eb h hρ r) M rd q Q n0 es X) →
      Lw (eb h hρ r) M rd q Q (n0 + (c0 + 1) * n') es (TopK.vT E a q m X n' j)
  | 0, j, l, es, hj, hP, hs, hl, hX => by
    rw [show j = 16 by omega, show sg1 (ln L r) i q 16 = [] from rfl, List.append_nil] at hX
    exact (hX es hP hs).mono (by omega)
  | n' + 1, j, l, es, hj, hP, hs, hl, hX => by
    unfold TopK.vT
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      have hp1 : 16384 * i + 1024 * j + q < ln L r := by omega
      have e := sg1_step (q := q) (show j < 16 by omega) hp1
      rw [e] at hl hX
      obtain ⟨g1, g2⟩ := staged1 h hρ (ps := polled es) hM (p := 16384 * i + 1024 * j + q) (by omega)
      rw [show n0 + (c0 + 1) * (n' + 1) = n0 + (c0 + 1) * n' + c0 + 1 by ring]
      refine Lw.ldH h hρ (ha j (by omega)) (by omega) (by omega) g1 (fun l' hl' => ⟨(hrd l' (g2 l' hl')).1, (hrd l' (g2 l' hl')).2 es hP⟩) ?_
      refine hE j (by omega) hp1 _ es _ hP fun x hx => ?_
      refine Lw.vT hq hi ha hm hM hPd hrd hE n' (j + 1) _ _ (by omega) (hPd _ _ _ hp1 hP) (hs.step (fun hm => hl _ hm (.head _)) hx) (fun p hp h3 => ?_) fun es' hP' hs' => hX es' hP' (by simpa using hs')
      rcases List.mem_append.1 hp with hp | hp
      · exact hl p hp (.tail _ h3)
      · have := List.mem_singleton.1 hp
        obtain ⟨_, _, _, h3⟩ := sg1_mem.1 h3; omega
    · have hc := ind_ne.1 hc
      have e : sg1 (ln L r) i q j = [] := List.filter_eq_nil_iff.2 fun p hp => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; have := List.mem_range.1 he; simp; omega
      rw [e, List.append_nil] at hX
      exact (hX es hP hs).mono (by omega)

omit h hρ in
omit [Behind] in
/-- Less may be said of where a run ends. -/
theorem Lw.imp {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {q n : Nat} {Q Q' : List Eff → Tree → Prop} (hQ : ∀ es T, Q es T → Q' es T) {es : List Eff} {T : Tree} (h : Lw e M rd q Q n es T) : Lw e M rd q Q' n es T := by
  induction h with
  | stop h hr => exact .stop (hQ _ _ h) hr
  | tau _ ih => exact .tau ih
  | ld a b c _ ih => exact .ld a b c ih
  | st a b _ ih => exact .st a b ih
  | atom a b _ ih => exact .atom a b ih
  | pick a _ ih => exact .pick a ih
  | mapa a _ ih => exact .mapa a ih
  | mbInit a b c _ ih => exact .mbInit a b c ih
  | expect a b c _ ih => exact .expect a b c ih
  | copy a b c d e f g i _ ih => exact .copy a b c d e f g i ih
  | poll a b c _ ih => exact .poll a b c ih

omit h hρ in
/-- What a visit logs of a table from `o` on: one more in the word `f p`, if the score counts. -/
def gc (c o : Nat) (cnd : Nat → Prop) [DecidablePred cnd] (f : Nat → Nat) (p y : Nat) : List Eff := if cnd p then [.tick (wd c (o + 4 * f p)) (.alu (.add 32)) 1 y] else []

omit h hρ [Behind] in
theorem ticks_gc {c o t : Nat} {cnd : Nat → Prop} [DecidablePred cnd] {f y : Nat → Nat} : ∀ {l : List Nat}, (ticksAt (wd c (o + 4 * t)) (l.flatMap fun p => gc c o cnd f p (y p))).length = (l.filter fun p => cnd p ∧ f p = t).length ∧
    ∀ z ∈ ticksAt (wd c (o + 4 * t)) (l.flatMap fun p => gc c o cnd f p (y p)), z.1 = .alu (.add 32) ∧ z.2.1 = 1
  | [] => ⟨rfl, by intro z hz; cases hz⟩
  | p :: l => by
    classical
    have ih := ticks_gc (c := c) (o := o) (t := t) (cnd := cnd) (f := f) (y := y) (l := l)
    have e : ticksAt (wd c (o + 4 * t)) ((p :: l).flatMap fun p => gc c o cnd f p (y p)) = ticksAt (wd c (o + 4 * t)) (gc c o cnd f p (y p)) ++ ticksAt (wd c (o + 4 * t)) (l.flatMap fun p => gc c o cnd f p (y p)) := by
      rw [List.flatMap_cons]; unfold ticksAt; exact List.filterMap_append
    rw [e]
    by_cases hp : cnd p
    · by_cases hb : f p = t
      · have : ticksAt (wd c (o + 4 * t)) (gc c o cnd f p (y p)) = [(.alu (.add 32), 1, y p)] := by unfold gc ticksAt; rw [ite_eq_left hp, hb]; simp
        rw [this, List.filter_cons_of_pos (by simp [hb, hp])]
        refine ⟨by simp [ih.1], fun z hz => ?_⟩
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.mem_singleton.1 hz]; exact ⟨rfl, rfl⟩
        · exact ih.2 z hz
      · have hne : wd c (o + 4 * f p) ≠ wd c (o + 4 * t) := fun h => hb (by have := wd_inj h; omega)
        have : ticksAt (wd c (o + 4 * t)) (gc c o cnd f p (y p)) = [] := by unfold gc ticksAt; rw [ite_eq_left hp]; simp [hne]
        rw [this, List.nil_append, List.filter_cons_of_neg (by simp [hb])]; exact ih
    · have : ticksAt (wd c (o + 4 * t)) (gc c o cnd f p (y p)) = [] := by unfold gc ticksAt; rw [ite_eq_right hp]; rfl
      rw [this, List.nil_append, List.filter_cons_of_neg (by simp [hp])]; exact ih

/-- **A phase that only counts.** -/
theorem Cta.count {o K n B N b : Nat} {V : Nat → List Nat} (hV : Cover n V) (hn : n < 2 ^ 32) {cnd : Nat → Prop} [DecidablePred cnd] {f : Nat → Nat} (hf : ∀ p < n, cnd p → f p < K) (ho : o + 4 * K ≤ 156416)
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, O l → first = true → b ≤ 1 → ¬D l) (hOt : ∀ t < K, ∀ l ∈ wd (blk h hρ r) (o + 4 * t), O l ∧ rdU l) (h0 : ∀ t < K, Holds4 M (blk h hρ r) (o + 4 * t) 0)
    (PT : Nat → Tree → Prop) (hPT : ∀ q T, PT q T → T.halts)
    {M1 : Mem} {I1 : Loc → Prop} (hsh : Shown (eb h hρ r) (mem0 k d) (Given k) M rdU D first b Ts [] 0 0 M1 I1)
    (free : ∀ q < 1024, Free (eb h hρ r q) M1 I1 (fun _ => False) (fun l => ∃ t < K, l ∈ wd (blk h hρ r) (o + 4 * t)) [] (0 + 1024 * 0) 0 (Ts q))
    (run : ∀ q < 1024, ∀ rd' : Nat → Loc → Prop, (∀ l, rdU l → (first = true → b ≤ 1 → ¬D l) → (∀ t < K, l ∉ wd (blk h hρ r) (o + 4 * t)) → rd' q l) → Lw (eb h hρ r) M rd' q (fun es T => Vs (gc (blk h hρ r) o cnd f) (V q) es ∧ PT q T) B [] (Ts q))
    (next : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < K, l ∉ wd (blk h hρ r) (o + 4 * t)) → M' l = M l) → (∀ t < K, Holds4 M' (blk h hρ r) (o + 4 * t) (num n fun p => cnd p ∧ f p = t)) → (∀ q < 1024, PT q (Ts' q)) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 1) Fin N (b + 1) M' Ts'') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 1) Fin (N + 1) b M Ts := by
  let P (q : Nat) (es : List Eff) (T : Tree) : Prop := (q < 1024 ∧ Vs (gc (blk h hρ r) o cnd f) (V q) es) ∧ PT q T
  have hk {q : Nat} {es : List Eff} {T : Tree} (hP : P q es T) {x : Eff} (hx : x ∈ es) : ∃ t < K, ∃ y, x = .tick (wd (blk h hρ r) (o + 4 * t)) (.alu (.add 32)) 1 y := by
    obtain ⟨⟨hq, y, _, rfl⟩, _⟩ := hP
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    unfold gc at hx; split at hx
    · exact ⟨_, hf p (hV.lt hq hp) ‹_›, _, List.mem_singleton.1 hx⟩
    · cases hx
  refine Cta.phaseX (B := B + 1) (R := fun _ _ => False) (A := fun l => ∃ t < K, l ∈ wd (blk h hρ r) (o + 4 * t)) (x := []) (v0 := 0) (r0 := 0) (bd := fun _ _ => True) (cp := fun _ T => T) P hO hD (.inl rfl) (fun l hl => by
    obtain ⟨t, ht, hl⟩ := hl.resolve_right (by simp); exact ⟨(hOt t ht l hl).2, hD l (hOt t ht l hl).1, fun _ _ => id⟩) hsh free (fun _ _ => .id) (.inl fun _ _ => trivial) (fun w hw => ?_) (fun q hq es T hP x hx => ?_) (fun es fin Ts' hP hf' => ?_) fun es fin Ts' M' hP hf' hpl hs hO' hput htick => ?_
  · refine Ww.lanes (P := P) (n := B) (fun q hq => ?_) fun q es T hT => hPT _ _ hT.2
    have hq1 : 32 * w + q < 1024 := by omega
    refine Lw.imp (fun es T hT => ⟨⟨hq1, hT.1⟩, hT.2⟩) (run (32 * w + q) hq1 _ fun l h1 h2 h3 => ⟨h1, h2, fun ⟨t, ht, hl⟩ => h3 t ht hl, by simp, fun _ _ _ => id⟩)
  · obtain ⟨t, ht, y, rfl⟩ := hk hP hx; exact ⟨wd_nodup, fun l hl => (hOt t ht l hl).1⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      obtain ⟨t, _, _, rfl⟩ := hk (hP q hq) hx; obtain ⟨t', _, _, rfl⟩ := hk (hP q' hq') hy
      by_cases e : t = t'
      · rw [e]; exact .inl rfl
      · exact .inr (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine next M' Ts' hpl (fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun t ht => ?_) fun q hq => (hP q hq).2
    · obtain ⟨t, ht, y, rfl⟩ := hk (hP q hq) hx; exact hl t ht hl'
    · have := settled_ones (M' := M') (n := fun q => ((V q).filter fun p => cnd p ∧ f p = t).length) hf' (h0 t ht) (fun q hq => by
        obtain ⟨y, _, e⟩ := (hP q hq).1.2; rw [e]; exact ticks_gc) (by rw [hV.num]; have := num_le n fun p => cnd p ∧ f p = t; omega) (fun q hq x hx => by
        obtain ⟨t', _, y, rfl⟩ := hk (hP q hq) hx
        by_cases e : t' = t
        · subst e; exact .inl ⟨_, _, _, rfl⟩
        · exact .inr fun l hl => wd_disj (by omega) l hl) hs htick
      rwa [hV.num, Nat.zero_add] at this
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.count
#print axioms Lachesis.TopK.vz_cover
