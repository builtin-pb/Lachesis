import Kernels.TopK.E5

/-! # The fourth step's second phase, whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The tree only loads, and stores to global memory, until it comes to the cluster's barrier at line 2888. -/
def Glob : Tree → Prop
  | .done | .more => True
  | .tau T => Glob T
  | .act a K => (a = .arr 9672 ∧ ∃ K', K [] = .act (.await 9673) K') ∨ (match a with | .ld .. | .st (.sp .global) .. => True | _ => False) ∧ ∀ as, Glob (K as)

theorem Glob.br' {w : Nat} {T0 T1 : Tree} (h0 : Glob T0) (h1 : Glob T1) : Glob (br w T0 T1) := by
  unfold br; split <;> assumption

section
variable {t : Thread k}
theorem gl2888 {F : Nat} : Glob (T2888 (t := t) F) := .inl ⟨rfl, _, rfl⟩
set_option maxRecDepth 100000 in
theorem gl2868 {F s e' : Nat} : ∀ {m i pe pt : Nat}, Glob (T2868 (t := t) F m s e' i pe pt)
  | 0, _, _, _ => trivial
  | m + 1, i, pe, pt => by
    have h0 := gl2888 (t := t) (F := F)
    rw [T2868_eq]; refine Or.inr ⟨trivial, fun a => ?_⟩
    have hZ : Glob (br (AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [i, 1024], e']) (T2888 (t := t) F) (T2868 (t := t) F m s e' (AluOp.apply (.add 32) [i, 1024]) pe pt)) := Glob.br' h0 gl2868
    exact Glob.br' (.inr ⟨trivial, fun _ => Glob.br' (.inr ⟨trivial, fun _ => hZ⟩) hZ⟩) (Glob.br' (.inr ⟨trivial, fun _ => hZ⟩) hZ)
theorem gl2853 {F s E e' P : Nat} : Glob (T2853 (t := t) F s E e' P) := by
  rw [T2853_eq]; exact Glob.br' (.inr ⟨trivial, fun _ => gl2868⟩) gl2888
set_option maxRecDepth 100000 in
theorem gl2815 {F s A E e' P b : Nat} : ∀ {m g : Nat}, Glob (T2815 (t := t) F m s A E e' P g b)
  | 0, _ => trivial
  | m + 1, g => by
    have st {w a sp' w' n' a'} {v : List Nat → List Nat} {X : Tree} (hX : Glob X) : Glob (br w (.act (.ld sp' w' n' a') fun x => .act (.st (.sp .global) 4 a (v x)) fun _ => X) X) := Glob.br' (.inr ⟨trivial, fun _ => .inr ⟨trivial, fun _ => hX⟩⟩) hX
    exact st (st (st (st (Glob.br' gl2853 gl2815))))
set_option maxRecDepth 100000 in
theorem gl2807 {F s A E e' P b y z : Nat} : Glob (T2807 (t := t) F s A E e' P b y z) := by
  unfold T2807; exact Glob.br' gl2815 gl2853
set_option maxRecDepth 100000 in
theorem gl2795 {F s A E e' P b y : Nat} : ∀ {m z c : Nat}, Glob (T2795 (t := t) F m s A E e' P b y z c)
  | 0, _, _ => trivial
  | m + 1, z, c => by
    rw [T2795_eq]
    have hX (w : Nat) := Glob.br' (w := w) (gl2807 (t := t) (F := F) (s := s) (A := A) (E := E) (e' := e') (P := P) (b := b) (y := y) (z := AluOp.apply (.add 32) [z, 1024])) (gl2795 (F := F) (s := s) (A := A) (E := E) (e' := e') (P := P) (b := b) (y := y) (m := m) (z := AluOp.apply (.add 32) [z, 1024]) (c := AluOp.apply (.add 32) [c, 1]))
    exact Glob.br' (.inr ⟨trivial, fun _ => .inr ⟨trivial, fun _ => hX _⟩⟩) (hX _)
set_option maxRecDepth 100000 in
theorem gl2773 {F s A E e' : Nat} : Glob ((T2773 (t := t) F s A E e').next []) := by
  rw [T2773_next]; exact .inr ⟨trivial, fun _ => Glob.br' (Glob.br' gl2795 gl2807) gl2853⟩
end

theorem into_mine {t : Thread k} {ρ w a : Nat} {vs : List Nat} (h : Setup k d) (hw : rw_ k t.1 = ρ) (h1 : (Act.st (.sp .global) w a vs).into (env k d t) (Rg k t)) : (Act.st (.sp .global) w a vs).into (env k d t) (Mine k ρ) := by
  intro fps he fp hf l hl
  refine hw ▸ (h1 fps he fp hf l hl).2.2.2 ?_
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨_, -, he⟩ := he
  obtain ⟨i, -, hi⟩ := mapM_mem he fp hf
  obtain ⟨j, -, hj⟩ := mapM_mem hi l hl
  rw [h.locate_gl] at hj
  obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap hj
  exact .inl ⟨_, _, e⟩

/-- Where such a tree may store at all, by what is known of it whatever it is told. -/
theorem Whole.glob {t : Thread k} {ρ : Nat} (h : Setup k d) (hw : rw_ k t.1 = ρ) {T : Tree} : Whole (env k d t) (Rg k t) T → Glob T → Free (env k d t) (mem0 k d) (Given k) (Mine k ρ) (fun _ => False) [] (0 + 1024 * 0) 0 T := by
  induction T with
  | done => intros; trivial
  | more => intros; trivial
  | tau T ih => exact fun h1 h2 => ih h1 h2
  | act a K ih =>
    intro h1 h2
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .inl (by rw [h2.1]; rfl)
    refine .inr (.inl ⟨?_, fun as ha => ih as (h1.2.2 as ha.1) (h3 as)⟩)
    split at h2
    · trivial
    · exact into_mine h hw h1.2.1
    · exact h2.elim

theorem Whole.stay {t : Thread k} {ρ : Nat} {R : Loc → Prop} {G : Nat → Option (List Nat)} (h : Setup k d) (hw : rw_ k t.1 = ρ) (hR : ∀ l, Mine k ρ l → R l) (hG : G 9672 = none) {T : Tree} : Whole (env k d t) (Rg k t) T → Glob T → Stay (env k d t) (mem0 k d) (Given k) R G [9672] T := by
  induction T with
  | done => intros; trivial
  | more => intros; trivial
  | tau T ih => exact fun h1 h2 => ih h1 h2
  | act a K ih =>
    intro h1 h2
    rcases h2 with ⟨rfl, h2⟩ | ⟨h2, h3⟩
    · exact ⟨rfl, hG, h2⟩
    split at h2
    · exact ⟨trivial, fun as ha => ih as (h1.2.2 as ha.1) (h3 as)⟩
    · exact ⟨fun fps he fp hf l hl => hR l (into_mine h hw h1.2.1 fps he fp hf l hl), fun as ha => ih as (h1.2.2 as ha.1) (h3 as)⟩
    · exact h2.elim

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r A pa TA pe te s : Nat} {I J V : Nat → Nat}
include h hρ

omit h hρ in
/-- One of the block's stores of the phase. -/
def Em (k : KLaunch) (ρ A pa TA pe te s : Nat) (I J V : Nat → Nat) (e : Eff) : Prop :=
  (∃ i < A, e = .put (outw k ρ (pa + i)) (I i + s)) ∨ (∃ i < te, TA + (pe + i) < 2048 ∧ e = .put (outw k ρ (TA + (pe + i))) (J i + s)) ∨
    ∃ i < te, pe + i < 2048 ∧ (e = .put (wsw k ρ (pe + i) 0) (J i + s) ∨ e = .put (wsw k ρ (pe + i) 1) (V i))

omit h hρ in
theorem em_of {q : Nat} {e : Eff} (he : e ∈ chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q) : Em k ρ A pa TA pe te s I J V e := by
  have t1 {i : Nat} (hi : i < te) (h1 : e ∈ t1L k ρ (pe + i) (TA + (pe + i)) (J i + s) (V i)) : Em k ρ A pa TA pe te s I J V e := by
    unfold t1L at h1
    rcases List.mem_append.1 h1 with h1 | h1 <;> split at h1
    · exact .inr (.inl ⟨i, hi, ‹_›, List.mem_singleton.1 h1⟩)
    · cases h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; exact .inr (.inr ⟨i, hi, ‹_›, h1⟩)
    · cases h1
  unfold chL tiL at he
  rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he with he | he <;> split at he
  · exact .inl ⟨q, ‹_›, List.mem_singleton.1 he⟩
  · exact absurd he List.not_mem_nil
  · exact .inl ⟨q + 1024, ‹_›, List.mem_singleton.1 he⟩
  · exact absurd he List.not_mem_nil
  · exact t1 ‹_› he
  · exact absurd he List.not_mem_nil
  · exact t1 ‹_› he
  · exact absurd he List.not_mem_nil

/-- Words of the workspace, and of the output, lie apart. -/
theorem wsw_disj {g j g' j' : Nat} (hg : g < 2048) (hg' : g' < 2048) (hj : j < 2) (hj' : j' < 2) (hne : ¬(g = g' ∧ j = j')) : Disj (wsw k ρ g j) (wsw k ρ g' j') := fun l h1 h2 => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1; obtain ⟨b, hb, he⟩ := List.mem_map.1 h2
  have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
  have hbuf := (h.host.arrays .workspace).2
  simp only [Arr.size] at hbuf
  have : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
  have := h.gb_inj hbuf hbuf ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he
  omega
theorem outw_wsw {g g' j' : Nat} (hg : g < 2048) (hg' : g' < 2048) (hj' : j' < 2) : Disj (outw k ρ g) (wsw k ρ g' j') := fun l h1 h2 => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1; obtain ⟨b, hb, he⟩ := List.mem_map.1 h2
  have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
  have h3 := (h.host.arrays .workspace).2
  have h4 := h.host.apart .output .workspace (by decide)
  simp only [Arr.size, Apart] at h3 h4
  have : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
  have := h.gb_inj (buf_out h hρ) h3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he.symm
  omega

theorem em_agree (hA : pa + A ≤ TA) (hTA : TA ≤ 2047) {x y : Eff} (hx : Em k ρ A pa TA pe te s I J V x) (hy : Em k ρ A pa TA pe te s I J V y) : Agree x y := by
  have oo {a b u v : Nat} (ha : a < 2048) (hb : b < 2048) (hv : a = b → u = v) : Agree (.put (outw k ρ a) u) (.put (outw k ρ b) v) := by
    by_cases e : a = b
    · exact .inr ⟨by rw [e], hv e⟩
    · exact .inl (outw_disj h hρ ha hb e)
  have ww {a b j j' u v : Nat} (ha : a < 2048) (hb : b < 2048) (hj : j < 2) (hj' : j' < 2) (hv : a = b → j = j' → u = v) : Agree (.put (wsw k ρ a j) u) (.put (wsw k ρ b j') v) := by
    by_cases e : a = b ∧ j = j'
    · exact .inr ⟨by rw [e.1, e.2], hv e.1 e.2⟩
    · exact .inl (wsw_disj h hρ ha hb hj hj' e)
  have ow {a b j u v : Nat} (ha : a < 2048) (hb : b < 2048) (hj : j < 2) : Agree (.put (outw k ρ a) u) (.put (wsw k ρ b j) v) := .inl (outw_wsw h hρ ha hb hj)
  have wo {a b j u v : Nat} (ha : a < 2048) (hb : b < 2048) (hj : j < 2) : Agree (.put (wsw k ρ b j) v) (.put (outw k ρ a) u) := .inl fun l h1 h2 => outw_wsw h hρ ha hb hj l h2 h1
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, h2, rfl⟩ | ⟨i, hi, h2, rfl | rfl⟩ <;> rcases hy with ⟨i', hi', rfl⟩ | ⟨i', hi', h2', rfl⟩ | ⟨i', hi', h2', rfl | rfl⟩
  · exact oo (by omega) (by omega) fun e => by obtain rfl : i = i' := by omega
                                               rfl
  · exact oo (by omega) (by omega) fun e => by omega
  · exact ow (by omega) (by omega) (by omega)
  · exact ow (by omega) (by omega) (by omega)
  · exact oo (by omega) (by omega) fun e => by omega
  · exact oo (by omega) (by omega) fun e => by obtain rfl : i = i' := by omega
                                               rfl
  · exact ow (by omega) (by omega) (by omega)
  · exact ow (by omega) (by omega) (by omega)
  · exact wo (by omega) (by omega) (by omega)
  · exact wo (by omega) (by omega) (by omega)
  · exact ww (by omega) (by omega) (by omega) (by omega) fun e _ => by obtain rfl : i = i' := by omega
                                                                       rfl
  · exact ww (by omega) (by omega) (by omega) (by omega) fun _ e => by omega
  · exact wo (by omega) (by omega) (by omega)
  · exact wo (by omega) (by omega) (by omega)
  · exact ww (by omega) (by omega) (by omega) (by omega) fun _ e => by omega
  · exact ww (by omega) (by omega) (by omega) (by omega) fun e _ => by obtain rfl : i = i' := by omega
                                                                       rfl

theorem em_own (hA : pa + A ≤ TA) (hTA : TA ≤ 2047) {x : Eff} (hx : Em k ρ A pa TA pe te s I J V x) : Wordy x ∧ ∀ l ∈ x.locs, Mine k ρ l := by
  have hn {g j : Nat} (hg : g < 2048) (hj : j < 2) : (wsw k ρ g j).Nodup := by
    have := (t1L_mine h hρ (g1 := g) (g2 := g) (x := 0) (v := 0) (.put (wsw k ρ g j) 0) (by
      unfold t1L; rw [ite_eq_left hg, ite_eq_left hg]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp
      · simp)).1
    exact this
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, h2, rfl⟩ | ⟨i, hi, h2, rfl | rfl⟩
  · exact ⟨outw_nodup h hρ (by omega), outw_mine h hρ (by omega)⟩
  · exact ⟨outw_nodup h hρ h2, outw_mine h hρ h2⟩
  · exact ⟨hn h2 (by omega), wsw_mine h hρ h2 (by omega)⟩
  · exact ⟨hn h2 (by omega), wsw_mine h hρ h2 (by omega)⟩

/-- Where the block's stores of the phase go. -/
def Own4 (k : KLaunch) (ρ A pa TA pe te : Nat) (l : Loc) : Prop :=
  (∃ i < A, l ∈ outw k ρ (pa + i)) ∨ (∃ i < te, TA + (pe + i) < 2048 ∧ l ∈ outw k ρ (TA + (pe + i))) ∨ ∃ i < te, pe + i < 2048 ∧ (l ∈ wsw k ρ (pe + i) 0 ∨ l ∈ wsw k ρ (pe + i) 1)

omit h hρ in
theorem em_locs {x : Eff} (hx : Em k ρ A pa TA pe te s I J V x) : ∀ l ∈ x.locs, Own4 k ρ A pa TA pe te l := by
  intro l hl
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, h2, rfl⟩ | ⟨i, hi, h2, rfl | rfl⟩
  · exact .inl ⟨i, hi, hl⟩
  · exact .inr (.inl ⟨i, hi, h2, hl⟩)
  · exact .inr (.inr ⟨i, hi, h2, .inl hl⟩)
  · exact .inr (.inr ⟨i, hi, h2, .inr hl⟩)

omit h hρ in
/-- Every tie with a place in the workspace is stored there by some thread. -/
theorem em_ws {i : Nat} (hte : te ≤ 2048) (hi : i < te) (h2 : pe + i < 2048) : ∃ q < 1024, .put (wsw k ρ (pe + i) 0) (J i + s) ∈ chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q ∧ .put (wsw k ρ (pe + i) 1) (V i) ∈ chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q := by
  have t1 : ∀ e, e = Eff.put (wsw k ρ (pe + i) 0) (J i + s) ∨ e = .put (wsw k ρ (pe + i) 1) (V i) → e ∈ t1L k ρ (pe + i) (TA + (pe + i)) (J i + s) (V i) := fun e he => by
    unfold t1L; rw [ite_eq_left h2]
    exact List.mem_append_right _ (by simpa using he)
  by_cases h1 : i < 1024
  · have hh : ∀ e ∈ t1L k ρ (pe + i) (TA + (pe + i)) (J i + s) (V i), e ∈ chL k ρ A pa s I i ++ tiL k ρ te pe TA s J V i := fun e he =>
      List.mem_append_right _ (by unfold tiL; rw [ite_eq_left hi]; exact List.mem_append_left _ he)
    exact ⟨i, h1, hh _ (t1 _ (.inl rfl)), hh _ (t1 _ (.inr rfl))⟩
  · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1024 := ⟨i - 1024, by omega⟩
    have hh : ∀ e ∈ t1L k ρ (pe + (q + 1024)) (TA + (pe + (q + 1024))) (J (q + 1024) + s) (V (q + 1024)), e ∈ chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q := fun e he =>
      List.mem_append_right _ (by unfold tiL; rw [ite_eq_left hi]; exact List.mem_append_right _ he)
    exact ⟨q, by omega, hh _ (t1 _ (.inl rfl)), hh _ (t1 _ (.inr rfl))⟩

omit h hρ in
/-- So is every chosen one's index, and every tie's that finds room, to the output. -/
theorem em_out : (∀ i < A, A ≤ 2048 → ∃ q < 1024, .put (outw k ρ (pa + i)) (I i + s) ∈ chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q) ∧
    ∀ i < te, te ≤ 2048 → TA + (pe + i) < 2048 → ∃ q < 1024, .put (outw k ρ (TA + (pe + i))) (J i + s) ∈ chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q := by
  refine ⟨fun i hi hA => ?_, fun i hi hte h2 => ?_⟩ <;> by_cases h1 : i < 1024
  · exact ⟨i, h1, List.mem_append_left _ (by unfold chL; rw [ite_eq_left hi]; exact List.mem_append_left _ (.head _))⟩
  · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1024 := ⟨i - 1024, by omega⟩
    exact ⟨q, by omega, List.mem_append_left _ (by unfold chL; rw [ite_eq_left (show q + 1024 < A from hi)]; exact List.mem_append_right _ (.head _))⟩
  · exact ⟨i, h1, List.mem_append_right _ (by unfold tiL t1L; rw [ite_eq_left hi, ite_eq_left h2]; exact List.mem_append_left _ (List.mem_append_left _ (.head _)))⟩
  · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1024 := ⟨i - 1024, by omega⟩
    exact ⟨q, by omega, List.mem_append_right _ (by unfold tiL t1L; rw [ite_eq_left (show q + 1024 < te from hi), ite_eq_left h2]; exact List.mem_append_right _ (List.mem_append_left _ (.head _)))⟩

/-- **The emission's phase on block `r`**: the chosen go out from the place `pa` on, the ties behind all the chosen, and as many as have room to the workspace; the block stores nowhere else, and comes to the cluster's barrier. -/
theorem emit4 {F B n b E P : Nat} {first : Bool} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hP : HoldsV M (blk h hρ r) nmP 0 P) (hP2 : P < 2 ^ 32) (hpa : P % 65536 = pa) (hpe : P / 65536 = pe)
    (hTA : HoldsV M (blk h hρ r) nmA 0 TA) (hTA2 : TA ≤ 2047) (hA : pa + A ≤ TA) (hte : te = min E 2048) (hE : E < 2 ^ 32) (hp2 : pe + te ≤ 16384)
    (hI : ∀ i < A, Holds4 M (blk h hρ r) (148096 + 4 * i) (I i) ∧ I i + s < 2 ^ 32) (hJ : ∀ i < te, Holds4 M (blk h hρ r) (528 + 8 * i) (J i) ∧ J i + s < 2 ^ 32 ∧ Holds4 M (blk h hρ r) (532 + 8 * i) (V i) ∧ V i < 2 ^ 32)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ l, Own4 k ρ A pa TA pe te l → O l)
    (hrd : ∀ l, (∃ nm o, l ∈ wv (blk h hρ r) nm o) ∨ (∃ o, l ∈ wd (blk h hρ r) o) → rd l)
    (hT : ∀ q < 1024, Ts q = (T2773 (t := tb h hρ r q) F s A E te).next [])
    (fin : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, ¬Own4 k ρ A pa TA pe te l → M' l = M l) →
      (∀ i < A, M'.Has (outw k ρ (pa + i)) (I i + s)) → (∀ i < te, TA + (pe + i) < 2048 → M'.Has (outw k ρ (TA + (pe + i))) (J i + s)) → (∀ i < te, pe + i < 2048 → M'.Has (wsw k ρ (pe + i) 0) (J i + s) ∧ M'.Has (wsw k ρ (pe + i) 1) (V i)) →
      (∀ q < 1024, Ts q = T2888 (t := tb h hρ r q) F) → Fin M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D first (B + 18) Fin (n + 1) b M Ts := by
  have hbar {q : Nat} : (T2888 (t := tb h hρ r q) F).rests ∧ (T2888 (t := tb h hρ r q) F).halts := ⟨rfl, rfl⟩
  have rdok (q : Nat) {l : Loc} (hl : (∃ nm o, l ∈ wv (blk h hρ r) nm o) ∨ ∃ o, l ∈ wd (blk h hρ r) o) : rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬Mine k ρ l :=
    ⟨hrd l hl, hD l, id, by simp, fun _ _ _ => hl.elim (fun ⟨_, _, h1⟩ => mine_offV h hρ h1) fun ⟨_, h1⟩ => mine_off h hρ h1⟩
  refine Cta.phase (B := B + 18) (R := fun _ => Mine k ρ) (A := fun _ => False) (fun q es T => es = chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q ∧ T = T2888 (t := tb h hρ r q) F) hO (fun l _ h1 h2 => hD l h1 h2) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP' => ?_) (fun es fn Ts' hP' _ => ?_) fun es fn Ts' M' hP' hf hpl hs hO' hput htick => ?_
  · rw [hT q hq]
    exact Whole.glob h (blk_row h hρ r) ((wh2773 h F s A E te).2.2 [] rfl) gl2773
  · refine Ww.lanes (P := fun q es T => es = chL k ρ A pa s I q ++ tiL k ρ te pe TA s J V q ∧ T = T2888 (t := tb h hρ r q) F) (n := B + 17) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact hbar.2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    refine (Lw.chosen h hρ (n := 9) hF hr hq1 ⟨hP, hP2⟩ (by omega) hI (fun l hl => rdok q' (.inl ⟨_, _, hl⟩)) (fun i _ l hl => rdok q' (.inr ⟨_, hl⟩)) ?_).mono (by omega)
    rw [hpa]
    refine Lw.ties h hρ (n := 0) hF hr hq1 hP2 hpe hte hE hp2 ⟨hTA, hTA2⟩ hJ (fun l hl => rdok q' (.inl ⟨_, _, hl⟩)) (fun i _ l hl => rdok q' (.inr (hl.elim (fun h1 => ⟨_, h1⟩) fun h1 => ⟨_, h1⟩))) (fun y hy => ?_) (.stop ⟨rfl, rfl⟩ hbar.1)
    exact (em_own h hρ hA hTA2 (em_of (te := te) (pe := pe) (TA := TA) (J := J) (V := V) (List.mem_append_left _ hy))).2
  · rw [hP'.1]; intro e he
    exact ⟨(em_own h hρ hA hTA2 (em_of he)).1, fun l hl => hOw l (em_locs (em_of he) l hl)⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP' q hq).1] at hx; rw [(hP' q' hq').1] at hy
      exact em_agree h hρ hA hTA2 (em_of hx) (em_of hy)
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inl ⟨.inr ⟨9672, fun q hq => by rw [(hP' q hq).2]; exact T2888_arr⟩, fin M' Ts' hpl (fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun i hi => ?_) (fun i hi h2 => ?_) (fun i hi h2 => ?_) fun q hq => (hP' q hq).2⟩
    · rw [(hP' q hq).1] at hx; exact hl (em_locs (em_of hx) l hl')
    · obtain ⟨q, hq, h3⟩ := (em_out (k := k) (ρ := ρ) (te := te) (pe := pe) (TA := TA) (J := J) (V := V)).1 i hi (by omega)
      exact hput q hq _ _ (by rw [(hP' q hq).1]; exact h3)
    · obtain ⟨q, hq, h3⟩ := (em_out (k := k) (ρ := ρ) (A := A) (pa := pa) (I := I) (V := V)).2 i hi (by omega) h2
      exact hput q hq _ _ (by rw [(hP' q hq).1]; exact h3)
    · obtain ⟨q, hq, h3, h4⟩ := em_ws (k := k) (ρ := ρ) (A := A) (pa := pa) (TA := TA) (s := s) (I := I) (J := J) (V := V) (by omega : te ≤ 2048) hi h2
      exact ⟨hput q hq _ _ (by rw [(hP' q hq).1]; exact h3), hput q hq _ _ (by rw [(hP' q hq).1]; exact h4)⟩
end
end Lachesis.TopK
#print axioms Lachesis.TopK.emit4
