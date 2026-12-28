import Kernels.TopK.E2

/-! # The third step's last phase: each block sends its counts round -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- A word of a shared variable holds `v`. -/
def HoldsV (M : Mem) (c : Nat) (n : String) (o v : Nat) : Prop := ∀ j < 4, M (.byte n (some (c, none)) (o + j)) = .num (v / 256 ^ j % 256)
omit [Behind] in
theorem HoldsV.word {M : Mem} {c o v : Nat} {n : String} (h : HoldsV M c n o v) (hv : v < 2 ^ 32) {ps : List Fp} : M.word ps (wv c n o) = some v := by
  have := word_get (M := M) (ps := ps) (f := fun j => .byte n (some (c, none)) (o + j)) (v := fun j => v / 256 ^ j % 256) fun j hj => by rw [h j hj]; rfl
  unfold wv; rw [this]; congr 1
  simp only [pow_zero, Nat.div_one, pow_one, Nat.reducePow]; omega
omit [Behind] in
theorem wv_nodup {c o : Nat} {n : String} : (wv c n o).Nodup := List.Nodup.map (fun a b h => by simp only [Loc.byte.injEq] at h; omega) List.nodup_range

omit [Behind] in
/-- A byte of a variable that lies behind all those before it. -/
theorem shLoc_var {i al c o : Nat} {v : Var} (hv : shVarsD[i]? = some v) (hi : (shVarsD.take i).all (fun w => w.base + w.size ≤ v.base) = true) (ho : o < v.size) (hal : v.align % al = 0) (ha : o % al = 0) : shLoc al c (v.base + o) = some (.byte v.name (some (c, none)) o) := by
  have hs : shVarsD = shVarsD.take i ++ v :: shVarsD.drop (i + 1) := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hv
    rw [← h2, List.getElem_cons_drop, List.take_append_drop]
  unfold shLoc
  rw [hs, List.findSome?_append, List.findSome?_eq_none_iff.2, Option.none_or, List.findSome?_cons, pick ho hal ha]
  intro w hw
  have := List.all_eq_true.1 hi w hw
  simp only [decide_eq_true_eq] at this
  simp; omega

omit [Behind] in
theorem shLoc_C {al c o : Nat} (ho : o < 32) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1144 + o) = some (.byte nmC (some (c, none)) o) :=
  shLoc_var (i := 9) (v := var nmC .shared 1144 32 4) (by decide +kernel) (by decide +kernel) ho hal ha

/-- What block `r` sends: how many are chosen, and how many tie, at most 2,048, in the upper half. -/
noncomputable def pk (k : KLaunch) (d : KDecoded) (ρ L b0 r : Nat) : Nat := (num (ln L r) fun p => b0 < kb k d ρ L r p) + 65536 * min (num (ln L r) fun p => kb k d ρ L r p = b0) 2048

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}

omit [Behind] in
set_option maxRecDepth 100000 in
theorem T2686_next {t : Thread k} (F s : Nat) : (T2686 (t := t) F s).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 1408)) fun a => .act (.ld (.sp .shared) 4 1 (win k t + 1536)) fun a1 =>
    br (v2089 k t) (.act (.mapa (v2092 k t) (v2 k t)) fun a2 => .act (.st .cluster 4 (dis 32 (AluOp.apply (.add 32) [a2.getD 0 0, v2094 k t]) 0) [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [AluOp.apply (.min 32 false) [a1.getD 0 0, 2048], 16], a.getD 0 0]]) fun _ =>
      T2699 (t := t) F s (a.getD 0 0) (a1.getD 0 0) (AluOp.apply (.min 32 false) [a1.getD 0 0, 2048])) (T2699 (t := t) F s (a.getD 0 0) (a1.getD 0 0) (AluOp.apply (.min 32 false) [a1.getD 0 0, 2048])) := by
  unfold T2686; rfl
omit [Behind] in
set_option maxRecDepth 100000 in
theorem T2699_arr {t : Thread k} {F s a b c : Nat} : ∃ K K', T2699 (t := t) F s a b c = .act (.arr 9500) K ∧ K [] = .act (.await 9501) K' := ⟨_, _, rfl, rfl⟩

include h hρ
omit [Behind] in
/-- A word of the counts of block `R`, from any block of the cluster. -/
theorem elems_cv {R o : Nat} (hR : R < 8) (h2 : o + 4 ≤ 32) (h4 : o % 4 = 0) : (eb h hρ r q).elems .cluster 4 1 (R * 2 ^ 24 + (1144 + o)) = some [wv (blk h hρ R) nmC o] := by
  have loc {al o' : Nat} (h6 : o' < 32) (h7 : 4 % al = 0) (h8 : o' % al = 0) : (eb h hρ r q).locate .cluster al (R * 2 ^ 24 + (1144 + o')) = some (.byte nmC (some (blk h hρ R, none)) o') := by
    have g1 : (R * 2 ^ 24 + (1144 + o')) / W24 = R := by change _ / 2 ^ 24 = _; omega
    have g2 : (R * 2 ^ 24 + (1144 + o')) % W24 = 1144 + o' := by change _ % 2 ^ 24 = _; omega
    rw [h.locate_clu, g1, g2, ite_eq_left hR, shLoc_C h6 h7 h8, show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r]
    have : ctaOf k ρ R = blk h hρ R := by change _ = ctaOf k ρ (R % 8); rw [Nat.mod_eq_of_lt hR]
    rw [this]
  unfold Env.elems
  rw [loc (by omega) rfl (by omega)]
  have e : ∀ j ∈ List.range 4, (eb h hρ r q).locate .cluster 1 (R * 2 ^ 24 + (1144 + o) + 0 * 4 + j) = some (.byte nmC (some (blk h hρ R, none)) (o + j)) := fun j hj => by
    have := List.mem_range.1 hj
    rw [show R * 2 ^ 24 + (1144 + o) + 0 * 4 + j = R * 2 ^ 24 + (1144 + (o + j)) by omega]; exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)
  simp only [Option.isSome_some, guard, Option.pure_def, ite_true, Option.bind_eq_bind, Option.bind_some, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil, mapM_some e]
  rfl

/-- **The counts go round**: the first eight threads store the block's in every block. -/
theorem snd3r {F L B n b b0 : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {rd : Loc → Prop} (hrd : OwnR (blk h hρ r) rd) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hM : Sc3 k d h hρ L r b0 M)
    (hT : ∀ q < 1024, Ts q = (T2686 (t := tb h hρ r q) F (st L r)).next [])
    (fin : ∀ M Ts, Sc3 k d h hρ L r b0 M → (∀ R < 8, HoldsV M (blk h hρ R) nmC (4 * r) (pk k d ρ L b0 r)) →
      (∀ q < 1024, Ts q = T2699 (t := tb h hρ r q) F (st L r) (num (ln L r) fun p => b0 < kb k d ρ L r p) (num (ln L r) fun p => kb k d ρ L r p = b0) (min (num (ln L r) fun p => kb k d ρ L r p = b0) 2048)) → Fin M Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd (X3 k d h hρ r) (Dl k (blk h hρ r)) false (B + 6) Fin (n + 1) b M Ts := by
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have h19 {q : Nat} (hq : q < 1024) : v2 k (tb h hρ r q) = q := th_val h hq
  have h17 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have hN := above_lt (k := k) (d := d) (ρ := ρ) hr hL2.1 hb0 hbin
  have hE : (num (ln L r) fun p => kb k d ρ L r p = b0) ≤ 65536 := (num_le _ _).trans (ln_le hL2.2)
  have hpk : pk k d ρ L b0 r = (num (ln L r) fun p => b0 < kb k d ρ L r p) + 65536 * min (num (ln L r) fun p => kb k d ρ L r p = b0) 2048 := rfl
  have hna := hM.na; have hne := hM.ne
  generalize (num (ln L r) fun p => b0 < kb k d ρ L r p) = na at *
  generalize (num (ln L r) fun p => kb k d ρ L r p = b0) = ne at *
  let Te (q : Nat) : Tree := T2699 (t := tb h hρ r q) F (st L r) na ne (min ne 2048)
  let lg (q : Nat) : List Eff := if q < 8 then [.put (wv (blk h hρ q) nmC (4 * r)) (pk k d ρ L b0 r)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 8 ∧ e = .put (wv (blk h hρ q) nmC (4 * r)) (pk k d ρ L b0 r) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hTe {q : Nat} : (Te q).rests ∧ (Te q).halts := by obtain ⟨K, _, e, _⟩ := T2699_arr (t := tb h hρ r q) (F := F) (s := st L r) (a := na) (b := ne) (c := min ne 2048); simp only [Te]; rw [e]; exact ⟨rfl, rfl⟩
  have hbr {q : Nat} (hq : q < 1024) : v2089 k (tb h hρ r q) = ind (7 < q) := by rw [v2089, h19 hq, a_gtu]; exact ind_iff (by omega)
  have hmp {q : Nat} (hq : q < 1024) (hq8 : q < 8) : (eb h hρ r q).mapa (v2092 k (tb h hρ r q)) (v2 k (tb h hρ r q)) = some (q * 2 ^ 24 + 1144) := by
    rw [show v2092 k (tb h hρ r q) = win k (tb h hρ r q) + 1144 from rfl, h19 hq, h.mapa, hw]
    have g1 : (r * 2 ^ 24 + 1144) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + 1144) % W24 = 1144 := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, hq8⟩]
  have had {q : Nat} (hq8 : q < 8) : dis 32 (AluOp.apply (.add 32) [q * 2 ^ 24 + 1144, v2094 k (tb h hρ r q)]) 0 = q * 2 ^ 24 + (1144 + 4 * r) := by
    rw [v2094, h17, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
  have hval : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [min ne 2048, 16], na] = pk k d ρ L b0 r := by
    rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, a_or, Nat.mod_eq_of_lt (show min ne 2048 * 2 ^ 16 < 2 ^ 32 by omega), or_add (by omega), hpk]; omega
  have hmin : AluOp.apply (.min 32 false) [ne, 2048] = min ne 2048 := min_eq h hρ (by omega) (by omega)
  have hwx {q : Nat} (hq8 : q < 8) {l : Loc} (hl : l ∈ wv (blk h hρ q) nmC (4 * r)) : X3 k d h hρ r l := .inr (.inr ⟨q, hq8, hl⟩)
  have hws {q o : Nat} {l : Loc} (hl : l ∈ wd (blk h hρ r) o) (hl' : l ∈ wv (blk h hρ q) nmC (4 * r)) : False := by
    obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; obtain ⟨_, _, e⟩ := wv_mem.1 hl'
    simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1.symm
  refine Cta.phase (B := B + 6) (R := fun q l => q < 8 ∧ l ∈ wv (blk h hρ q) nmC (4 * r)) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q) hM.plain (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw' => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin' Ts' M' hP hf hpl hs hO hput htick => ?_
  · rw [hT q hq, T2686_next, hbr hq]
    have fX (a a1 : List Nat) : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q < 8 ∧ l ∈ wv (blk h hρ q) nmC (4 * r)) (fun _ => False) [] (0 + 1024 * 0) 0 (T2699 (t := tb h hρ r q) F (st L r) (a.getD 0 0) (a1.getD 0 0) (AluOp.apply (.min 32 false) [a1.getD 0 0, 2048])) := by
      obtain ⟨K, _, e, _⟩ := T2699_arr (t := tb h hρ r q) (F := F) (s := st L r) (a := a.getD 0 0) (b := a1.getD 0 0) (c := AluOp.apply (.min 32 false) [a1.getD 0 0, 2048]); rw [e]; exact .inl rfl
    refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun a1 _ => Free.br' (fun hc => ?_) fun _ => fX a a1⟩)⟩)
    have hc := ind_eq.1 hc
    refine .inr (.inl ⟨trivial, fun a2 ha2 => .inr (.inl ⟨fun fps he fp hf l hl => ?_, fun _ _ => fX a a1⟩)⟩)
    have := ha2.2 _ (hmp hq (by omega)); subst this
    replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
    rw [List.getD_cons_zero, had (by omega), elems_cv h hρ (by omega) (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨by omega, hl⟩
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 5) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact hTe.2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, T2686_next, hbr hq1]
    refine Lw.ldR h hρ (n := B + 4) (o := 128) (x := fun _ => na) rfl (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨⟨hrd.wd (by omega) hl, (fun h => by cases h), id, by simp, fun t' ht' _ hr' => hws hl hr'.2⟩, by simp⟩) ?_
    · obtain rfl : i = 0 := by omega
      exact hna
    refine Lw.ldR h hρ (n := B + 3) (o := 256) (x := fun _ => ne) rfl (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨⟨hrd.wd (by omega) hl, (fun h => by cases h), id, by simp, fun t' ht' _ hr' => hws hl hr'.2⟩, by simp⟩) ?_
    · obtain rfl : i = 0 := by omega
      exact hne
    simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, hmin, hval]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      refine .mapa (n := B + 2) (hmp hq1 (by omega)) ?_
      rw [List.getD_cons_zero, had (by omega)]
      refine .st (n := B + 1) (fps := [wv (blk h hρ q') nmC (4 * r)]) (elems_cv h hρ (by omega) (by omega) (by omega)) (List.pairwise_singleton _ _) (.stop ⟨?_, rfl⟩ hTe.1)
      simp only [lg]; rw [ite_eq_left (by omega)]
      simp [Nat.mod_eq_of_lt (show pk k d ρ L b0 r < 4294967296 by omega)]
    · have hc := ind_ne.1 hc
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right (by omega)], rfl⟩ hTe.1
  · rw [hP.1]; intro e he
    obtain ⟨h8, rfl⟩ := mem he; exact ⟨wv_nodup, fun l hl => hwx h8 hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · refine .inl fun l h3 h5 => he ?_
        obtain ⟨_, _, rfl⟩ := wv_mem.1 h3; obtain ⟨_, _, e⟩ := wv_mem.1 h5
        simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact blk_inj h hρ h1 h2 e.2.1.1
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · have keep {o v : Nat} (hv : Holds4 M (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := hv.eq_of fun l hl _ => hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      rw [(hP q hq).1] at hx; obtain ⟨_, rfl⟩ := mem hx; exact hws hl hl'
    refine .inl ⟨.inr ⟨9500, fun q hq => by rw [(hP q hq).2]; exact T2699_arr⟩, fin M' Ts' ⟨hM.toS3.next h hρ hpl hO fun p hp j hj => hs _ fun ⟨q, hq, x, hx, hl⟩ => ?_, keep hM.na, keep hM.ne, ?_, ?_⟩ (fun R hR j hj => ?_) fun q hq => (hP q hq).2⟩
    · rw [(hP q hq).1] at hx; obtain ⟨_, rfl⟩ := mem hx
      obtain ⟨_, _, e⟩ := wv_mem.1 hl
      simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1.symm
    · obtain ⟨I, h1, h2⟩ := hM.chosen; exact ⟨I, fun y hy => let ⟨a, b, c⟩ := h1 y hy; ⟨a, b, keep c⟩, h2⟩
    · obtain ⟨J, h1, h2⟩ := hM.tied; exact ⟨J, fun y hy => let ⟨a, b, c, e⟩ := h1 y hy; ⟨a, b, keep c, keep e⟩, h2⟩
    · exact hput R (by omega) (wv (blk h hρ R) nmC (4 * r)) _ (by rw [(hP R (by omega)).1]; simp only [lg]; rw [ite_eq_left hR]; exact .head _) j _ (by simp [wv, hj])
end
end Lachesis.TopK
