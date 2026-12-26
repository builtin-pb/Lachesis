import Kernels.TopK.D8

/-! # The scatter of a long row's block: what its threads may do, and how often they add -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem Free.up {e : Env Reg Loc} {M0 : Mem} {Inp R A : Loc → Prop} {x : Fp} {B : Nat} {T : Tree} : ∀ {r r' : Nat}, r ≤ r' → Free e M0 Inp R A x B r T → Free e M0 Inp R A x B r' T := by
  induction T with
  | done | more => intros; trivial
  | tau T ih => exact fun h h' => ih h h'
  | act a K ih =>
    intro r r' hr h
    rcases h with h | ⟨h1, h2⟩ | ⟨p, h1, h2, h3, h4⟩
    · exact .inl h
    · exact .inr (.inl ⟨h1, fun as ha => ih as hr (h2 as ha)⟩)
    · exact .inr (.inr ⟨p, h1, h2, by omega, fun y hy => ih _ (by omega) (h4 y hy)⟩)

/-- No variable lies behind the kernel's own shared memory. -/
theorem shLoc_out {al c o : Nat} (ho : 156416 ≤ o) : shLoc al c (1280 + o) = none := by
  have hs : shVarsD.all (fun v => v.base + v.size ≤ 157696) = true := by decide +kernel
  refine List.findSome?_eq_none_iff.2 fun v hv => ?_
  have := List.all_eq_true.1 hs v hv
  simp only [decide_eq_true_eq] at this
  simp; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

/-- A word stored at any place of the block's shared memory goes there, or nowhere. -/
theorem st_any {R : Loc → Prop} {o p : Nat} (ho : o < 2 ^ 20) (h4 : o % 4 = 0) (hR : o + 4 ≤ 156416 → ∀ l ∈ wd (blk h hρ r) o, R l) : (Act.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + o)) [p]).into (eb h hρ r q) R := by
  by_cases h2 : o + 4 ≤ 156416
  · refine st_intoR h hρ (o := o) rfl (by simpa using h2) (by simp) (by simpa using h4) fun i hi l hl => ?_
    obtain rfl : i = 0 := by simpa using hi
    exact hR h2 l hl
  · intro fps he
    exfalso
    replace he : (eb h hρ r q).elems (.sp .shared) 4 1 _ = some fps := he
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨_, h3, -⟩ := he
    have h5 : (eb h hρ r q).locate (.sp .shared) (4 * 1) (win k (tb h hρ r q) + (1280 + o)) = none := by
      rw [h.locate_sh]
      obtain ⟨g1, g2⟩ := win_div (tb h hρ r q) (a := 1280 + o) (by change _ < 2 ^ 24; omega)
      rw [g1, g2, ite_eq_left rfl]; exact shLoc_out (by omega)
    rw [h5] at h3; simp [guard] at h3

/-- The turn's two stores' addresses. -/
theorem sT_adr {y : Nat} (hr : r < 8) (hy : y < 65536) : dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + 1280, AluOp.apply (.shl 32) [y, 2]]) 148096 = win k (tb h hρ r q) + (1280 + (148096 + 4 * y)) ∧ dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + 1280, AluOp.apply (.shl 32) [y, 3]]) 528 = win k (tb h hρ r q) + (1280 + (528 + 8 * y)) := by
  have hw := win_r h hρ (q := q) hr
  rw [a_shl, a_shl, a_add, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, Nat.mod_eq_of_lt (show y * 2 ^ 2 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show y * 2 ^ 3 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨(disp (j := 148096) (by omega)).trans (by omega), (disp (j := 528) (by omega)).trans (by omega)⟩

/-- Where the scatter's stores go. -/
def Rs (c : Nat) (l : Loc) : Prop := ∃ o, (528 ≤ o ∧ o < 17024 ∨ 148096 ≤ o ∧ o < 156416) ∧ l = sr c o

/-- **A turn, whatever the thread is told**: it takes one of what it may add only where the bin is above. -/
theorem Free.turn3 {M1 : Mem} {I1 R A : Loc → Prop} {B r' b0 bn p v : Nat} {X : Tree} (hr : r < 8) (hB : B ≤ 65536) (hR : ∀ l, Rs (blk h hρ r) l → R l) (hA : ∀ l ∈ wd (blk h hρ r) 256, A l)
    (h1 : b0 < bn → 0 < r' ∧ Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) B (r' - 1) X) (h2 : ¬b0 < bn → Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) B r' X) :
    Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) B r' (sT id (win k (tb h hρ r q) + 1280) b0 bn p v X) := by
  unfold sT
  refine Free.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    obtain ⟨g1, g2⟩ := h1 (by omega)
    refine .inr (.inr ⟨_, rfl, byt h hρ (o := 128) (by omega) (by omega) (by omega), g1, fun y hy => .inr (.inl ⟨?_, fun _ _ => g2⟩)⟩)
    rw [List.getD_cons_zero, id, (sT_adr h hρ (q := q) hr (show y < 65536 by omega)).1]
    exact st_any h hρ (by omega) (by omega) fun ho l hl => hR l (by obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact ⟨_, by omega, rfl⟩)
  · have hc := ind_ne.1 hc
    have g := h2 (by omega)
    refine Free.br' (fun _ => .inr (.inl ⟨atom_intoR h hρ (o := 256) (by omega) (by omega) (by omega) fun l hl => ⟨hA l hl, wd_disj (by omega) l hl⟩, fun y _ => Free.br' (fun hy => .inr (.inl ⟨?_, fun _ _ => g⟩)) fun _ => g⟩)) fun _ => g
    generalize y.getD 0 0 = y0 at *
    have hy := ind_eq.1 ((a_gtu y0 2047).symm.trans hy)
    have e : AluOp.apply (.shl 32) [y0, 3] = AluOp.apply (.shl 32) [y0 % 2 ^ 32, 3] := by rw [a_shl, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]; omega
    rw [e, (sT_adr h hρ (q := q) hr (show y0 % 2 ^ 32 < 65536 by omega)).2]
    refine st_intoR h hρ (o := 528 + 8 * (y0 % 2 ^ 32)) rfl (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => hR l ?_
    have : i < 2 := hi
    obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact ⟨_, by omega, rfl⟩

/-- How many of the places `l` lie above the margin's bin. -/
noncomputable def abv (k : KLaunch) (d : KDecoded) (ρ L r b0 : Nat) (l : List Nat) : Nat := (l.filter fun p => p < 65536 ∧ b0 < kb k d ρ L r p).length
omit h hρ in
theorem abv_append {L b0 : Nat} (l l' : List Nat) : abv k d ρ L r b0 (l ++ l') = abv k d ρ L r b0 l + abv k d ρ L r b0 l' := by unfold abv; rw [List.filter_append, List.length_append]

/-- A stage's visits, whatever the thread is told. -/
theorem Free.sv {M1 : Mem} {I1 R A : Loc → Prop} {b0 s0 a0 m r0 : Nat} {X : Tree} (hr : r < 8) (hR : ∀ l, Rs (blk h hρ r) l → R l) (hA : ∀ l ∈ wd (blk h hρ r) 256, A l) (hX : Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) 65536 r0 X) :
    ∀ n j, Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) 65536 (r0 + 2 * n) (v8G (sE id (win k (tb h hρ r q) + 1280) b0 s0 q) a0 q m X n j)
  | 0, _ => hX
  | n + 1, j => by
    have ih := Free.sv (b0 := b0) (s0 := s0) (a0 := a0) (m := m) hr hR hA hX n (j + 1)
    refine Free.br' (fun _ => .inr (.inl ⟨trivial, fun u _ => .inr (.inl ⟨trivial, fun x _ => ?_⟩)⟩)) fun _ => hX.up (by omega)
    refine Free.turn3 h hρ hr le_rfl hR hA (fun _ => ⟨by omega, ?_⟩) fun _ => ?_
    all_goals
      refine Free.br' (fun _ => Free.turn3 h hρ hr le_rfl hR hA (fun _ => ⟨by omega, ih.up (by omega)⟩) fun _ => ih.up (by omega)) fun _ => ih.up (by omega)

/-- The whole loop. -/
theorem Free.lps {M1 : Mem} {I1 R A : Loc → Prop} {F L b0 : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hR : ∀ l, Rs (blk h hρ r) l → R l) (hA : ∀ l ∈ wd (blk h hρ r) 256, A l) :
    ∀ (F' i : Nat), i < sg L r → Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) 65536 (16 * (sg L r - i)) (TopK.lps k d h hρ r q F F' L b0 i) := by
  intro F'
  induction F' with
  | zero => intro i _; exact (show Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) 65536 (16 * (sg L r - i)) .more from trivial)
  | succ F' ih =>
    intro i hi
    have hX : Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) 65536 (16 * (sg L r - (i + 1))) (if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else TopK.lps k d h hρ r q F F' L b0 (i + 1)) := by
      split
      · exact .inl rfl
      · exact ih (i + 1) (by omega)
    rw [lps_eq0 h hρ hr hq hL2 hi]
    generalize (if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else TopK.lps k d h hρ r q F F' L b0 (i + 1)) = X at *
    have := Free.sv (b0 := b0 % 2 ^ 32) (s0 := 16384 * i) (a0 := win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) (m := lm L r i) h hρ hr hR hA hX 8 0
    exact Free.tau' (Free.up (by omega) this)

/-- The staged bytes. -/
def Ixs (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r : Nat) (l : Loc) : Prop := ∃ p < 8 * ((ln L r + 7) / 8), ∃ j < 2, l = sr (blk h hρ r) (17024 + 2 * p + j)

/-- The staged word at place `a`. -/
theorem staged3 {L a : Nat} {M : Mem} {ps : List Fp} (hM : S3 k d h hρ L r M) (ha : 2 * a < 8 * ((ln L r + 7) / 8)) : M.word ps (wd (blk h hρ r) (17024 + 4 * a)) = some (pw k d ρ L r a) ∧ ∀ l ∈ wd (blk h hρ r) (17024 + 4 * a), Ixs k d h hρ L r l := by
  constructor
  · unfold wd
    have := word_get (M := M) (ps := ps) (f := fun j => sr (blk h hρ r) (17024 + 4 * a + j)) (v := fun j => val k d ρ L (st L r + (2 * a + j / 2)) / 256 ^ (j % 2) % 256) fun j hj => by
      have := hM.score (2 * a + j / 2) (by omega) (j % 2) (by omega)
      rw [show 17024 + 2 * (2 * a + j / 2) + j % 2 = 17024 + 4 * a + j by omega] at this
      rw [this]; rfl
    rw [this]
    have v0 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * a); have v1 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * a + 1)
    unfold pw
    simp only [Nat.zero_div, Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one, Nat.div_one, Nat.add_zero, ← Nat.add_assoc]
    congr 1; omega
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl
    exact ⟨2 * a + j / 2, by omega, j % 2, by omega, by congr 1; omega⟩

/-- **How often a thread adds to the first counter**, by the scores it loads. -/
theorem Free.sv' {M : Mem} {N L i b0 r0 : Nat} {X : Tree} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : S3 k d h hρ L r M) (hN : N ≤ 65536) (hi : i < sg L r) (hX : Free (eb h hρ r q) M (Ixs k d h hρ L r) (fun _ => True) (fun _ => True) (wd (blk h hρ r) 128) N r0 X) :
    ∀ n j, n + j = 8 → Free (eb h hρ r q) M (Ixs k d h hρ L r) (fun _ => True) (fun _ => True) (wd (blk h hρ r) 128) N (abv k d ρ L r b0 (st3 (ln L r) i q j) + r0) (v8G (sE id (win k (tb h hρ r q) + 1280) b0 (16384 * i) q) (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) q (lm L r i) X n j)
  | 0, j, hj => by rw [show j = 8 by omega]; exact hX.up (by omega)
  | n + 1, j, hj => by
    have h4 := sg_le (r := r) hL2.2
    have hn := ln_le (r := r) hL2.2
    have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
    have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
    have ih := Free.sv' (b0 := b0) hr hq hL2 hM hN hi hX n (j + 1) (by omega)
    refine Free.br' (fun hc => ?_) fun _ => hX.up (by omega)
    have hc := ind_eq.1 hc
    obtain ⟨g1, g2⟩ := staged3 h hρ (ps := []) hM (a := 8192 * i + 1024 * j + q) (by omega)
    refine .inr (.inl ⟨trivial, fun u hu => .inr (.inl ⟨trivial, fun x hx => ?_⟩)⟩)
    have hu1 := hu.2 [wd (blk h hρ r) (17024 + 4 * (8192 * i + 1024 * j + q))] (elems_r h hρ (m := 1) (o := 17024 + 4 * (8192 * i + 1024 * j + q)) (by omega) (by omega) (by omega) (by omega)) (fun fp hf l hl => by rw [List.mem_singleton.1 hf] at hl; exact g2 l hl)
    have hu2 : u = [pw k d ρ L r (8192 * i + 1024 * j + q)] := by
      simp only [List.mapM_cons, List.mapM_nil, g1] at hu1
      exact (Option.some.inj hu1).symm
    subst hu2
    obtain ⟨x0, hx0, hgv⟩ := hx.2
    subst hx0
    have hk := key_eq hgv
    have hk0 : kb k d ρ L r (16384 * i + 2048 * j + 2 * q) = cb 0 (key (pw k d ρ L r (8192 * i + 1024 * j + q))) := by
      unfold kb; rw [show (16384 * i + 2048 * j + 2 * q) % 2 = 0 by omega, show (16384 * i + 2048 * j + 2 * q) / 2 = 8192 * i + 1024 * j + q by omega]
    have hk1 : kb k d ρ L r (16384 * i + 2048 * j + 2 * q + 1) = cb 1 (key (pw k d ρ L r (8192 * i + 1024 * j + q))) := by
      unfold kb; rw [show (16384 * i + 2048 * j + 2 * q + 1) % 2 = 1 by omega, show (16384 * i + 2048 * j + 2 * q + 1) / 2 = 8192 * i + 1024 * j + q by omega]
    beta_reduce
    simp only [List.getD_cons_zero] at hk ⊢
    rw [hk]
    have hp1 : 16384 * i + 2048 * j + 2 * q < ln L r := by omega
    have one (p : Nat) (hp : p < 65536) : abv k d ρ L r b0 [p] = if b0 < kb k d ρ L r p then 1 else 0 := by unfold abv; by_cases hb : b0 < kb k d ρ L r p <;> simp [hb, hp]
    have hall {bn p v r' : Nat} {X : Tree} := Free.turn3 (q := q) (M1 := M) (I1 := Ixs k d h hρ L r) (R := fun _ => True) (A := fun _ => True) (B := N) (r' := r') (b0 := b0) (bn := bn) (p := p) (v := v) (X := X) h hρ hr hN (fun _ _ => trivial) (fun _ _ => trivial)
    rw [st3_step (by omega), abv_append]
    unfold pos3
    rw [ite_eq_left hp1]
    split
    · rename_i hp2
      rw [show [16384 * i + 2048 * j + 2 * q + 1] = ([] : List Nat) ++ [16384 * i + 2048 * j + 2 * q + 1] from rfl, ← List.singleton_append, List.nil_append, abv_append, one _ (by omega), one _ (by omega), hk0, hk1]
      refine hall (fun hb => ?_) fun hb => ?_
      · rw [ite_eq_left hb]
        refine ⟨by omega, Free.br' (fun _ => hall (fun hb2 => ?_) fun hb2 => ?_) fun hc2 => ?_⟩
        · rw [ite_eq_left hb2]; exact ⟨by omega, ih.up (by omega)⟩
        · exact ih.up (by omega)
        · exact ih.up (by omega)
      · refine Free.br' (fun _ => hall (fun hb2 => ?_) fun hb2 => ?_) fun hc2 => ?_
        · rw [ite_eq_left hb2]; exact ⟨by omega, ih.up (by omega)⟩
        · exact ih.up (by omega)
        · exact ih.up (by omega)
    · rename_i hp2
      rw [one _ (by omega), hk0]
      have ho : ¬ind (lm L r i ≤ 2 * q + 2048 * j + 1) = 0 := ind_ne.2 (by omega)
      refine hall (fun hb => ?_) fun hb => ?_
      · rw [ite_eq_left hb]
        exact ⟨by omega, Free.br' (fun h0 => (ho h0).elim) fun _ => ih.up (by omega)⟩
      · exact Free.br' (fun h0 => (ho h0).elim) fun _ => ih.up (by omega)
end
end Lachesis.TopK
