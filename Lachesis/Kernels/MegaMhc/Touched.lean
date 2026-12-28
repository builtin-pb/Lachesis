import Kernels.MegaMhc.PlaceTerms

/-! # Where a step of an item is: its place in numbers -/

namespace Lachesis.MegaMhc
open Front Flow

/-- A word of the machine that the text uses: of a named barrier, a warp's meeting, a warp group's registers, or an allocator. -/
def Wordy : Front.Loc → Prop
  | .bar .. | .meet .. | .wg .. => True
  | .alloc _ n => n = 1
  | _ => False
def Plain (k : Job) (l : Loc) : Prop := ∃ l0 : Front.Loc, l = k.own l0 ∧ Wordy l0
theorem Plain.apart {k : Job} {l : Loc} (h : Plain k l) : ∃ l0 : Front.Loc, l = k.own l0 ∧ (∀ i o, l0 ≠ .heap i o) ∧ (∀ c q j, l0 ≠ .cell c q j) ∧ ∀ x y z, l0 ≠ .byte x y z := by
  obtain ⟨l0, e, h⟩ := h
  exact ⟨l0, e, by rintro _ _ rfl; exact h, by rintro _ _ _ rfl; exact h, by rintro _ _ _ rfl; exact h⟩

/-- What a place says of an access that writes or not (`wr`) and names `l`, by a thread of block `c`, warp `w` and lane `L`, at split `d` and with the first column `B`; `ρ` are the numbers of the leg. -/
def Place.Hits (k : Job) (ρ : Valuation) (c w L d B : Nat) (wr : Bool) (l : Loc) : Place → Prop
  | quiet => Plain k l ∨ ∃ y ∈ text.program.params, ∃ b, l = k.own (.byte y.name none b)
  | sm st n o r => wr = st ∧ ∃ q < n, l = MegaMhc.sm k c (o + r.at w L + q)
  | gl st n a => wr = st ∧ ∃ q < n, ∃ b : Buf, ∃ o < b.bytes k.rows, a.eval ρ + q = b.addr k.ℓ + o ∧ l = MegaMhc.gl k b o
  | scale => wr = false ∧ ∃ q < 4, l = MegaMhc.gl k .scales (4 * (if L < 4 then 0 else if L < 8 then 1 else 2) + q)
  | fill b o q x => (wr = true ∧ ((∃ u < b.box, l = MegaMhc.sm k c (put b o u)) ∨ ∃ v < 8, l = MegaMhc.sm k c (q + v))) ∨ wr = false ∧ ∃ u < b.box, ∃ g, b.at k.rows (x.coords c d) u = some g ∧ l = MegaMhc.gl k b g
  | save b o x => ∃ u < b.box, ∃ g, b.at k.rows (x.coords c d) u = some g ∧ (wr = false ∧ l = MegaMhc.sm k c (put b o u) ∨ wr = true ∧ l = MegaMhc.gl k b g)
  | mma q r o x acc => ∃ v < 64, (wr = false ∧ ∃ j < 8, l = cl k c (rowAt v) (B + 8 * r + j)) ∨ (wr = false ∧ ∃ m < 24, ∃ j < 32, l = MegaMhc.sm k c (put .fn o (x + 128 * m + j))) ∨
      ((wr = true ∨ acc = true) ∧ ∃ j < 24, l = cl k c (rowAt v) (B + 128 + 24 * q + j))
  | tcSt m => Plain k l ∨ wr = true ∧ ∃ j < 16, l = cl k c (32 * (w % 4) + (L / 4 + 8 * (j % 4 / 2))) (B + 32 * m + (8 * (j / 4) + 2 * (L % 4) + j % 2))
  | tcLd q more => Plain k l ∨ wr = false ∧ ∃ j < (if more then 4 else 8), l = cl k c (32 * (w % 4) + (L / 4 + 8 * (j % 4 / 2))) (B + 128 + 24 * q + (if more then 16 else 0) + (8 * (j / 4) + 2 * (L % 4) + j % 2))
  | alloc => Plain k l ∨ wr = true ∧ ((∃ q < 4, l = MegaMhc.sm k c (226584 + q)) ∨ ∃ q < 128, ∃ b, ∃ j < 256, b + 8 ≤ 16 ∧ l = cl k c q (32 * b + j))
  | dealloc => Plain k l ∨ wr = true ∧ L = 0 ∧ ∃ q < 128, ∃ j < 256, l = cl k c q (B + j)

section
variable {k : Job} {t : Thread k} (h : Setup k)
include h

theorem still_plain {s s' : State} {i : Instr Nat} {ns : List Nat} {r : StepOut Loc} {wr : Bool} {l : Loc} (A : At (env k t) s i ns r s') (H : r.Hits wr l) (hs : still i = true) : Plain k l := by
  rcases At.hits_still (h.pair t) A H hs with ⟨b, rfl⟩ | e | ⟨μ, m, rfl⟩
  · rw [env_bar]; exact ⟨_, rfl, trivial⟩
  · rw [env_wg] at e; cases e; exact ⟨_, rfl, trivial⟩
  · rw [env_meet]; exact ⟨_, rfl, trivial⟩

omit h in
/-- A meeting's record names its word, and what follows it. -/
theorem Meets.hits {s s' : State} {x : Nat} {ord agree : Bool} {good : Offers → List (List (Ev Loc)) → Prop} {r : StepOut Loc} (M : Meets k t s s' x ord agree good r) {wr : Bool} {l : Loc} (H : r.Hits wr l) :
    Plain k l ∨ ∃ ins rest, good ins rest ∧ ∃ st ∈ rest, ∃ b, Ev.acc b ∈ st ∧ l ∈ b.fp ∧ b.op.writes = wr := by
  have hp : Plain k (k.own (.meet t.1.val (t.2.val / 32) full s.meets)) := ⟨_, rfl, trivial⟩
  obtain ⟨-, ins, h1 | h1⟩ := M
  · obtain ⟨-, u, v, rest, rfl, hg⟩ := h1
    rcases H with ⟨st, hst, b, hb, hl, hw⟩ | ⟨_, h, _⟩
    · rcases List.mem_append.1 hst with hst | hst
      · left
        simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> simp at hb <;> subst hb <;> simp at hl <;> exact hl ▸ hp
      · exact .inr ⟨ins, rest, hg, st, hst, b, hb, hl, hw⟩
    · cases h
  · obtain ⟨-, rfl⟩ := h1
    rcases H with ⟨st, hst, b, hb, hl, hw⟩ | ⟨_, h, _⟩
    · simp [missed] at hst
      rcases hst with rfl | rfl <;> simp at hb
    · cases h

/-- The numbers of a leg that the places go by. -/
structure Nums (k : Job) (t : Thread k) (ρ : Valuation) (w L d B : Nat) : Prop where
  lane : ρ 1 = L ∧ L < 32
  warp : ρ 3 = w ∧ w < 24
  block : ρ 2 = t.1.val
  base : ρ 4 = B ∧ B + 256 ≤ 512
  split : ρ 9 = d ∧ d < 2 ^ 20 ∧ ρ 13 = d / 20 ∧ ρ 14 = d % 20
  tid : t.2.val = 32 * w + L
  scales : ρ 200 = Buf.scales.addr k.ℓ

section
variable {ρ : Valuation} {w L d B : Nat}
omit h in
theorem colA_eval (n : Nums k t ρ w L d B) {r : Nat} (hr : r < 16) : (colA r).eval ρ = 2 ^ 16 * 0 + (B + 8 * r) := by
  have h1 := n.base
  unfold colA; split
  · next h => subst h; change ρ 4 = _; omega
  · change (ρ 4 + 8 * r) % 2 ^ 32 = _; omega
omit h in
theorem colD_eval (n : Nums k t ρ w L d B) {q : Nat} (hq : q < 2) : (colD q).eval ρ = 2 ^ 16 * 0 + (B + 128 + 24 * q) := by
  have h1 := n.base
  change (q * 24 + (ρ 4 + 128) % 2 ^ 32) % 2 ^ 32 = _; omega
omit h in
private theorem warp_and : ∀ w < 24, (w * 2097152 % 2 ^ 32) &&& 6291456 = 2097152 * (w % 4) ∧ w &&& 3 = w % 4 := by decide +kernel
omit h in
theorem colS_eval (n : Nums k t ρ w L d B) {m : Nat} (hm : m < 4) : (colS m).eval ρ = 2 ^ 16 * (32 * (w % 4)) + (B + 32 * m) := by
  obtain ⟨h1, h2⟩ := n.base
  obtain ⟨h3, h4⟩ := n.warp
  have h5 := (warp_and w h4).1
  have h6 : (t32 .and (t32 .shl (.var 3) (.lit 21)) (.lit 6291456)).eval ρ = 2097152 * (w % 4) := by
    change AluOp.apply (.and 32) [AluOp.apply (.shl 32) [ρ 3, 21], 6291456] = _
    rw [h3, a_shl (P := 2097152) (by decide), a_and (by rw [h5]; omega), h5]
  have h7 : (t32 .add (.var 4) (t32 .and (t32 .shl (.var 3) (.lit 21)) (.lit 6291456))).eval ρ = B + 2097152 * (w % 4) := by
    rw [add_eval, h6]; change (ρ 4 + _) % _ = _; omega
  unfold colS; dsimp only; split
  · next h => rw [h7]; omega
  · rw [add_eval, h7]; change (_ + 32 * m) % _ = _; omega
omit h in
theorem colL_eval (n : Nums k t ρ w L d B) {q : Nat} (hq : q < 2) (more : Bool) : (colL q more).eval ρ = 2 ^ 16 * (32 * (w % 4)) + (B + 128 + 24 * q + if more then 16 else 0) := by
  obtain ⟨h1, h2⟩ := n.base
  obtain ⟨h3, h4⟩ := n.warp
  have h5 := (warp_and w h4).2
  have h6 : (t32 .shl (t32 .and (.var 3) (.lit 3)) (.lit 21)).eval ρ = 2097152 * (w % 4) := by
    change AluOp.apply (.shl 32) [AluOp.apply (.and 32) [ρ 3, 3], 21] = _
    rw [h3, a_shl (P := 2097152) (by decide), a_and (by rw [h5]; omega), h5]; omega
  have h7 : (t32 .add (t32 .shl (t32 .and (.var 3) (.lit 3)) (.lit 21)) (.var 4)).eval ρ = B + 2097152 * (w % 4) := by
    rw [add_eval, h6]; change (_ + ρ 4) % _ = _; omega
  unfold colL; rw [add_eval]
  change (AluOp.apply (.madLo 32) [q, 24, _] + (if more then 144 else 128)) % _ = _
  rw [a_mad, h7]; split <;> omega
omit h in
private theorem scale_sel : ∀ L < 32, (Term.binary (.shl 64) (.ternary .selp (.lit 0) (.ternary .selp (.lit 2) (.lit 1) (.binary (.setp .gt 32 false) (.var 1) (.lit 7))) (.binary (.setp .lt 32 false) (.var 1) (.lit 4))) (.lit 2)).eval (fun _ => L) = 4 * (if L < 4 then 0 else if L < 8 then 1 else 2) := by decide +kernel
theorem scaleT_eval (n : Nums k t ρ w L d B) : scaleT.eval ρ = Buf.scales.addr k.ℓ + 4 * (if L < 4 then 0 else if L < 8 then 1 else 2) := by
  have h1 := scale_sel L n.lane.2
  rw [← n.lane.1] at h1
  have h2 := h.below .scales
  have h3 : Buf.scales.bytes k.rows = 12 := rfl
  have h4 : (if ρ 1 < 4 then 0 else if ρ 1 < 8 then 1 else 2) ≤ 2 := by split_ifs <;> omega
  unfold scaleT
  rw [← n.lane.1]
  change ofInt 64 ((((ρ 200 + (Term.binary (.shl 64) _ _).eval ρ) % 2 ^ 64 : Nat) : Int) + 0) = _
  rw [Int.add_zero, ofInt_natCast, n.scales]
  have h5 : (Term.binary (.shl 64) (.ternary .selp (.lit 0) (.ternary .selp (.lit 2) (.lit 1) (.binary (.setp .gt 32 false) (.var 1) (.lit 7))) (.binary (.setp .lt 32 false) (.var 1) (.lit 4))) (.lit 2)).eval ρ = _ := h1
  rw [h5]; omega

private theorem sm_hits (n : Nums k t ρ w L d B) {i : Instr Nat} {as : List Term} {wr : Bool} {l : Loc} {n' : Nat} {W : Win} (hW : Setup.Near W) (H : wr = stores i ∧ ∃ q < n', (env k t).locate W 1 ((as.headD (.lit 0)).eval ρ + q) = some l)
    {p : Place} (hp : ((shAt (as.headD (.lit 0))).bind fun (o, r) => if n' ≤ r.size.2 ∧ o + r.size.1 ≤ smBytes then some (Place.sm (stores i) n' o r) else none) = some p) : p.Hits k ρ t.1.val w L d B wr l := by
  obtain ⟨⟨o, r⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
  dsimp only at h2
  split at h2 <;> cases h2
  next hs =>
  obtain ⟨h3, q, hq, hl⟩ := H
  obtain ⟨e, e'⟩ := shAt_eval h1 n.lane.1 n.warp.1 n.lane.2 n.warp.2 hs.2
  obtain ⟨o', ho', h4, -, rfl⟩ := h.shared_inv t hW hl
  exact ⟨h3, q, hq, by rw [show o' = o + r.at w L + q by omega]⟩

omit h in
theorem tileOf_eq {a i : Nat} {b : Buf} (h : tileOf a = some (i, b)) : a = paramGeneric + (i + 1) * slotSize ∧ tiled[i]? = some b := by
  unfold tileOf at h
  dsimp only at h
  split at h
  · next ha =>
    obtain ⟨b', hb, h'⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ : _ = i ∧ b' = b := by simpa only [Prod.mk.injEq] using h'
    exact ⟨ha, hb⟩
  · cases h
omit h in
private theorem boxes_ok : ∀ b ∈ tiled, ∀ x ∈ boxes b, ∀ c < 148, (x.coords c 0).length = (axesOf 0 b).length := by decide +kernel
omit h in
theorem coords_ok {b : Buf} (hb : b ∈ tiled) {x : Box} (hx : x ∈ boxes b) {c d T : Nat} (hc : c < 148) (hd : d < 2 ^ 20) : (x.coords c d).length = (axesOf T b).length ∧ (x.coords c d).headD 0 % 8 = 0 ∧ ∀ y ∈ x.coords c d, y < 2 ^ 31 := by
  have h1 := boxes_ok b hb x hx c hc
  have h2 : (axesOf T b).length = (axesOf 0 b).length := by cases b <;> rfl
  have h3 : (x.coords c d).length = (x.coords c 0).length := by rcases x with ⟨_, _ | _⟩ | _ | _ | _ <;> rfl
  refine ⟨by omega, ?_⟩
  have h4 : ∀ {k three}, x = .big k three → k < 4 := by rintro k three rfl; cases b <;> simp [boxes] at hx <;> omega
  have h5 : ∀ {k half}, x = .wt k half → k < 4 ∧ half < 2 := by rintro k half rfl; cases b <;> simp [boxes] at hx <;> omega
  rcases x with ⟨k, _ | _⟩ | ⟨k, half⟩ | _ | _ <;> simp only [Box.coords, List.headD_cons, List.mem_cons, List.not_mem_nil, or_false, ite_true, ite_false, Bool.false_eq_true, forall_eq_or_imp, forall_eq]
  · have := h4 rfl; omega
  · have := h4 rfl; omega
  · have := h5 rfl; omega
  · exact ⟨trivial, by norm_num, by omega⟩
  · exact ⟨trivial, by norm_num, by omega⟩

private theorem fill_hits (n : Nums k t ρ w L d B) {s s' : State} {i' : Nat} {D a m : Src Nat} {bs : List (Src Nat)} {b : Buf} {o q : Nat} {cs : List Term} {x : Box} {r : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.cpBulk .cluster (.sp .global) D a (.tile [bs]) (some m) none false) ((1024 + o) :: (paramGeneric + (i' + 1) * slotSize) :: cs.map (Term.eval ρ)) r s') (H : r.Hits wr l) (hb : tiled[i']? = some b)
    (hc : o + b.box ≤ smBytes ∧ o % 128 = 0 ∧ q + 8 ≤ smBytes ∧ q % 8 = 0) (hx : x ∈ boxes b) (hcs : x.terms ++ [.lit (1024 + q)] = cs) : (Place.fill b o q x).Hits k ρ t.1.val w L d B wr l := by
  have hm := List.mem_of_getElem? hb
  obtain ⟨h1, h2, h3⟩ := coords_ok (T := k.rows) hm hx (h.cta t) n.split.2.1
  subst hcs
  rw [List.map_append, Box.eval n.block n.split.1 n.split.2.2.1 n.split.2.2.2 (h.cta t) n.split.2.1 hx] at A
  obtain ⟨v, z, rfl⟩ := At.load h hb A hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 h1 h2 h3
  have hf : ∀ {l : Loc} {u : Nat → Bool}, l ∈ ((List.range b.box).filter u).map (fun u => sm k t.1 (put b o u)) → ∃ u < b.box, l = sm k t.1.val (put b o u) := fun h => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    exact ⟨u, List.mem_range.1 (List.mem_of_mem_filter hu), rfl⟩
  rcases H with ⟨st, hst, b', hb', -⟩ | ⟨us, hus, b', hb', hl, hw⟩
  · simp [tileRec] at hst; subst hst; simp at hb'
  · simp only [tileRec, List.mem_singleton] at hus
    subst hus
    rcases List.mem_append.1 hb' with hb' | hb'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl | rfl
      · right
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
        obtain ⟨u, hu, hg⟩ := List.mem_filterMap.1 hg
        exact ⟨hw.symm, u, List.mem_range.1 hu, g, hg, rfl⟩
      · exact .inl ⟨hw.symm, .inl (hf hl)⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
        exact .inl ⟨hw.symm, .inr ⟨v, List.mem_range.1 hv, rfl⟩⟩
    · split at hb'
      · cases hb'
      · rw [List.mem_singleton] at hb'; subst hb'
        exact .inl ⟨hw.symm, .inl (hf hl)⟩

private theorem save_hits (n : Nums k t ρ w L d B) {s s' : State} {i' : Nat} {D a : Src Nat} {bs : List (Src Nat)} {b : Buf} {o : Nat} {cs : List Term} {x : Box} {r : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.cpBulk (.sp .global) (.sp .shared) D a (.tile [bs]) none none false) ((paramGeneric + (i' + 1) * slotSize) :: (1024 + o) :: cs.map (Term.eval ρ)) r s') (H : r.Hits wr l) (hb : tiled[i']? = some b)
    (hc : o + b.box ≤ smBytes ∧ o % 128 = 0) (hx : x ∈ boxes b) (hcs : x.terms = cs) : (Place.save b o x).Hits k ρ t.1.val w L d B wr l := by
  have hm := List.mem_of_getElem? hb
  obtain ⟨h1, h2, h3⟩ := coords_ok (T := k.rows) hm hx (h.cta t) n.split.2.1
  subst hcs
  rw [Box.eval n.block n.split.1 n.split.2.2.1 n.split.2.2.2 (h.cta t) n.split.2.1 hx] at A
  obtain ⟨v, rfl⟩ := At.store h hb A hc.1 hc.2 h1 h2 h3
  rcases H with ⟨st, hst, b', hb', -⟩ | ⟨us, hus, b', hb', hl, hw⟩
  · simp [storeRec] at hst; subst hst; simp at hb'
  · simp only [storeRec, List.mem_singleton] at hus
    subst hus
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h4, h5⟩ := List.mem_filter.1 hu
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h5
      exact ⟨u, List.mem_range.1 h4, g, hg, .inl ⟨hw.symm, rfl⟩⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
      obtain ⟨u, hu, hg⟩ := List.mem_filterMap.1 hg
      exact ⟨u, List.mem_range.1 hu, g, hg, .inr ⟨hw.symm, rfl⟩⟩

omit h in
theorem rowsOf_mem {c b n : Nat} {l : Loc} (h : l ∈ rowsOf k c 0 b n) : ∃ v < 64, ∃ j < n, l = cl k c (rowAt v) (b + j) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at hv
  have hn : 0 < n := by rcases n with _ | n <;> omega
  exact ⟨v / n, Nat.div_lt_of_lt_mul hv, v % n, Nat.mod_lt _ hn, by rw [Nat.zero_add]⟩

private theorem mma_hits (n : Nums k t ρ w L d B) {s s' : State} {D a b i : Src Nat} {ms : List (Src Nat)} {e : Src Nat} {q r o x en : Nat} {r' : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.mma .tf32 D 0 a (some 0) b i ms none e) ((colD q).eval ρ :: (colA r).eval ρ :: (4611756662049472512 + (1024 + o + x) / 16) :: 67504400 :: en :: [0, 0, 0, 0]) r' s') (H : r'.Hits wr l)
    (hq : q < 2) (hr : r < 16) (ho : o % 128 = 0) (hx : x % 32 = 0) (hs : o + x + 2976 ≤ smBytes) : (Place.mma q r o x (en != 0)).Hits k ρ t.1.val w L d B wr l := by
  rw [colD_eval n hq, colA_eval n hr] at A
  have hB := n.base.2
  obtain ⟨u, V, rfl, -⟩ := At.mma h A (.inl rfl) (by omega) (by omega) ho hx hs
  rcases H with ⟨st, hst, b', hb', -⟩ | ⟨us, hus, b', hb', hl, hw⟩
  · simp at hst; subst hst; simp at hb'
  · simp only [List.mem_singleton] at hus
    subst hus
    rcases List.mem_append.1 hb' with hb' | hb'
    · rcases List.mem_append.1 hb' with hb' | hb'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · dsimp only at hl; obtain ⟨v, hv, j, hj, e⟩ := rowsOf_mem hl
          exact ⟨v, hv, .inl ⟨hw.symm, j, hj, e⟩⟩
        · dsimp only at hl; obtain ⟨v, hv, e⟩ := List.mem_map.1 hl
          have hv := List.mem_range.1 hv
          exact ⟨0, by omega, .inr (.inl ⟨hw.symm, v / 32, by omega, v % 32, by omega, e.symm⟩)⟩
      · split at hb'
        · cases hb'
        · next h0 =>
          rw [List.mem_singleton] at hb'; subst hb'
          dsimp only at hl; obtain ⟨v, hv, j, hj, e⟩ := rowsOf_mem hl
          exact ⟨v, hv, .inr (.inr ⟨.inr (by simpa using h0), j, hj, e⟩)⟩
    · rw [List.mem_singleton] at hb'; subst hb'
      dsimp only at hl; obtain ⟨v, hv, j, hj, e⟩ := rowsOf_mem hl
      exact ⟨v, hv, .inr (.inr ⟨.inl hw.symm, j, hj, e⟩)⟩

theorem cellOf_eq (n : Nums k t ρ w L d B) (q c j : Nat) : cellOf k t q c j = cl k t.1.val (q + (L / 4 + 8 * (j % 4 / 2))) (c + (8 * (j / 4) + 2 * (L % 4) + j % 2)) := by
  have := n.lane.2
  have : t.2.val % 32 = L := by have := n.tid; omega
  unfold cellOf; rw [this]
private theorem reach (n : Nums k t ρ w L d B) {c m : Nat} (hm : m % 4 = 0 ∧ c + 2 * m ≤ 512) : Reach t (32 * (w % 4)) c m := by
  have := n.lane.2; have := n.tid
  exact ⟨⟨by omega, by omega⟩, hm⟩
private theorem tcSt_hits (n : Nums k t ρ w L d B) {s s' : State} {xs : List (Src Nat)} {ys : List Nat} {a : Src Nat} {m : Nat} {r : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.tcSt .s16x256b false a 0 0 xs) ((colS m).eval ρ :: ys) r s') (H : r.Hits wr l) (hm : m < 4) (hx : xs.length = 16) : (Place.tcSt m).Hits k ρ t.1.val w L d B wr l := by
  rw [colS_eval n hm] at A
  have hB := n.base.2
  have hy : ys.length = 16 := by have := vals_length A.args; simp [Instr.srcs, hx] at this; omega
  obtain ⟨r0, rfl, M⟩ := At.tcSt h A (reach h n (by omega))
  rcases H with ⟨st, hst, b', hb', hl, hw⟩ | ⟨us, hus, b', hb', hl, hw⟩
  · rcases List.mem_cons.1 hst with rfl | hst
    · simp at hb'
    · rcases M.hits (.inl ⟨st, hst, b', hb', hl, hw⟩) with hp | ⟨_, rest, rfl, _, h, _⟩
      · exact .inl hp
      · cases h
  · simp only [List.mem_singleton] at hus
    subst hus
    obtain ⟨⟨y, j⟩, hj, rfl⟩ := List.mem_map.1 hb'
    rw [List.mem_singleton] at hl
    have hj := (List.mem_zipIdx hj).2.1
    exact .inr ⟨hw.symm, j, by omega, by rw [hl, cellOf_eq h n]⟩
private theorem tcLd_hits (n : Nums k t ρ w L d B) {s s' : State} {ds : List Nat} {a : Src Nat} {q : Nat} {more : Bool} {r : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.tcLd .s16x256b false ds a 0 0) [(colL q more).eval ρ] r s') (H : r.Hits wr l) (hq : q < 2) (hx : ds.length = if more then 4 else 8) (hd : ds.Nodup) : (Place.tcLd q more).Hits k ρ t.1.val w L d B wr l := by
  rw [colL_eval n hq] at A
  have hB := n.base.2
  obtain ⟨u, p, r0, rfl, M⟩ := At.tcLd h A hd (reach h n (by rw [hx]; split <;> omega))
  rcases H with ⟨st, hst, b', hb', hl, hw⟩ | ⟨us, hus, b', hb', hl, hw⟩
  · rcases List.mem_cons.1 hst with rfl | hst
    · simp at hb'
    · rcases M.hits (.inl ⟨st, hst, b', hb', hl, hw⟩) with hp | ⟨_, rest, ⟨rfl, -⟩, _, h, _⟩
      · exact .inl hp
      · cases h
  · simp only [List.mem_singleton] at hus
    subst hus
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb'
    rw [List.mem_singleton] at hl
    rw [List.mem_range, hx] at hj
    exact .inr ⟨hw.symm, j, hj, by rw [hl, cellOf_eq h n]⟩
omit h in
theorem cols_mem {c b n : Nat} {l : Loc} (h : l ∈ cols k c b n) : ∃ q < 128, ∃ j < n, l = cl k c q (b + j) := by
  obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exact ⟨q, List.mem_range.1 hq, j, List.mem_range.1 hj, rfl⟩
private theorem dealloc_hits (n : Nums k t ρ w L d B) {s s' : State} {a a1 : Src Nat} {r : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.dealloc a a1) [ρ 4, 256] r s') (H : r.Hits wr l) : Place.dealloc.Hits k ρ t.1.val w L d B wr l := by
  rw [n.base.1] at A
  rcases (At.dealloc h A n.base.2).hits H with hp | ⟨_, rest, hr, st, hst, b, hb, hl, hw⟩
  · exact .inl hp
  · split at hr
    · next h0 =>
      obtain ⟨u, v, rfl⟩ := hr
      have hL : L = 0 := by have := n.tid; have := n.lane.2; omega
      rw [List.mem_singleton] at hst; subst hst
      simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at hb
      rcases hb with rfl | rfl
      · rw [List.mem_singleton] at hl; exact .inl (hl ▸ ⟨_, rfl, rfl⟩)
      · obtain ⟨q, hq, j, hj, e⟩ := cols_mem hl
        exact .inr ⟨hw.symm, hL, q, hq, j, hj, e⟩
    · subst hr; cases hst
/-- The allocation as `At.alloc` has it, with the cells that it names: those of the columns granted, whatever they are. -/
private theorem alloc_span {a a1 : Src Nat} {o : Nat} (A : At (env k t) s (.alloc a a1) [1024 + o, 256] r s') (ho : o + 4 ≤ smBytes) (ha : o % 4 = 0) :
    Meets k t s s' (Nat.pair 256 (1024 + o)) false true (fun _ rest => ∃ rest' v, rest = rest' ++ [[.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .read .weak (.wait (.reached 33)) v⟩]] ∧
      if t.2.val % 32 = 0 then (∃ b l u v w, (env k t).span (32 * b) tmemLanes 256 = some l ∧ rest' = [[.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) u⟩], [.acc ⟨l, .rmw .weak (.alloc b 8) none v⟩],
      [.acc ⟨smw k t.1 o 4, .write .weak (32 * b)⟩], [.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .rmw .weak .rendezvousArrive none w⟩]]) else rest' = []) r := by
  obtain ⟨hv, q⟩ := vals_cons.1 A.args
  have hv' := (vals_cons.1 q).1
  obtain ⟨h1, h2⟩ := at_full (i := .alloc a a1) (s := s) (t := t) rfl
  obtain ⟨m, hm, vm, hvm, hvf⟩ : ∃ m, (Instr.alloc a a1).mask = some m ∧ ∃ v, s.val (env k t) m = some v ∧ v % 2 ^ 32 = full := ⟨_, rfl, _, rfl, rfl⟩
  have hu : nUnits 256 = some 8 := by decide
  have hb := h.shared_bytes t (.inl rfl) (n := 4) ho (by omega) ha rfl
  have hz : ((0 : Nat) == 1) = false := rfl
  have hstep : ∀ told pick, (Instr.alloc a a1).step (env k t) s told pick = tcStep (env k t) s (.alloc a a1) (Nat.pair 256 (1024 + o)) told pick (fun _ => do
        guard ((Cond.room 8).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 8)
        let l ← (env k t).span (32 * pick.num 0) tmemLanes 256
        pure [[.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.alloc (pick.num 0) 8) (some (.wait (.room 8))) (told.own 2)⟩], [.acc ⟨l, .rmw .weak (.alloc (pick.num 0) 8) none (told.own 4)⟩],
          [.acc ⟨smw k t.1 o 4, .write .weak (32 * pick.num 0)⟩], [.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .rmw .weak .rendezvousArrive none (told.own 5)⟩]])
      [[.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .read .weak (.wait (.reached 33)) (told.own 6)⟩]] := fun told pick => by
    simp only [Instr.step, hv, hv', hu, hb, h.alloc t, (side_zero (h.pair t)).1, (side_zero (h.pair t)).2, h.pair t, env_meet, h.peers t, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hz, Bool.false_eq_true, ite_false, Option.toList_none, List.map_nil, List.append_nil, ite_self]
    refine congrArg (fun f => tcStep (env k t) s (.alloc a a1) (Nat.pair 256 (1024 + o)) told pick f [[.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .read .weak (.wait (.reached 33)) (told.own 6)⟩]]) (funext fun _ => ?_)
    cases hsp : (env k t).span (32 * pick.num 0) tmemLanes 256 with
    | none => simp [hsp]
    | some l =>
      have e : l.mapM (some : Loc → Option Loc) = some l := by simpa using Front.mapM_some (f := (some : Loc → Option Loc)) (g := id) (l := l) fun _ _ => rfl
      simp [hsp, e]
  obtain ⟨told, pick, rs, h3, h4, h5⟩ := h.tc A h1 h2 hstep ⟨told0, .all, by
    have hsp : (env k t).span (32 * Pick.all.num 0) tmemLanes 256 = some (cols k t.1 0 256) := h.span (b := 0) (by decide)
    simp only [hsp, guard]; rfl⟩
  refine ⟨h3, told.ins, ?_⟩
  rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · refine .inl ⟨by simpa using h5, _, _, _, h6, rs, _, rfl, ?_⟩
    split at h4 <;> rename_i h0
    · rw [ite_eq_left h0]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq] at h4
      obtain ⟨_, hg, l, hl, rfl⟩ := h4
      exact ⟨pick.num 0, l, told.own 2, told.own 4, told.own 5, hl, rfl⟩
    · rw [ite_eq_right h0]; exact h4
  · exact .inr ⟨by simpa using h5, h6⟩

private theorem span_inv {b : Nat} {l : List Loc} (hl : (env k t).span (32 * b) tmemLanes 256 = some l) : ∃ b', b' + 8 ≤ 16 ∧ l = cols k t.1 (32 * b') 256 := by
  have e : (env k t).span (32 * (b % 2 ^ 27)) tmemLanes 256 = (env k t).span (32 * b) tmemLanes 256 := by
    unfold Env.span
    congr 2; funext r; congr 1; funext c
    unfold tmemAt; omega
  have at_ : ∀ q < 128, ∀ j < 256, ∃ l0, (env k t).locate (.sp .tmem) 1 (tmemAt (32 * b) q j) = some l0 := by
    intro q hq j hj
    unfold Env.span at hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩ : tmemAt (32 * b) q j ∈ (List.range tmemLanes).flatMap fun r => (List.range 256).map (tmemAt (32 * b) r))
    obtain ⟨h2, h3⟩ := Front.mapM_getElem? hl
    have h4 := h3 i
    rw [hi] at h4
    have hlt : i < l.length := by rw [h2]; exact (List.getElem?_eq_some_iff.1 hi).1
    exact ⟨l[i], by simpa [List.getElem?_eq_getElem hlt] using h4⟩
  have cell_ : ∀ q < 128, ∀ j < 256, tmemLane (tmemAt (32 * b) q j) < 128 ∧ tmemCol (tmemAt (32 * b) q j) < 512 := by
    intro q hq j hj
    obtain ⟨l0, h1⟩ := at_ q hq j hj
    rw [env_locate] at h1
    change ((k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) 1 _).map _ = _ at h1
    simp only [Vars.locateIn] at h1
    split at h1
    · next h2 => exact h2
    · cases h1
  have key : b % 2 ^ 27 + 8 ≤ 16 := by
    have h1 := cell_ 0 (by norm_num) 0 (by norm_num)
    have h2 := cell_ 0 (by norm_num) 255 (by norm_num)
    have h3 := cell_ 127 (by norm_num) 0 (by norm_num)
    unfold tmemLane tmemCol tmemAt at h1 h2 h3
    omega
  exact ⟨_, key, Option.some.inj ((e.trans hl).symm.trans (h.span (by omega)))⟩
private theorem alloc_hits {s s' : State} {a a1 : Src Nat} {r : StepOut Loc} {wr : Bool} {l : Loc}
    (A : At (env k t) s (.alloc a a1) [1024 + 226584, 256] r s') (H : r.Hits wr l) : Place.alloc.Hits k ρ t.1.val w L d B wr l := by
  rcases (alloc_span h A (by decide) (by decide)).hits H with hp | ⟨_, _, ⟨rest, z, rfl, hr⟩, st, hst, b, hb, hl, hw⟩
  · exact .inl hp
  have hp : Plain k (k.own (.meet t.1.val (t.2.val / 32) full s.meets)) := ⟨_, rfl, trivial⟩
  rcases List.mem_append.1 hst with hst | hst
  · split at hr
    · obtain ⟨b0, l0, u, v, y, hs, rfl⟩ := hr
      obtain ⟨b1, h8, rfl⟩ := span_inv h hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb
      · rw [List.mem_singleton] at hl; exact .inl (hl ▸ ⟨_, rfl, rfl⟩)
      · obtain ⟨q, hq, j, hj, e⟩ := cols_mem hl
        exact .inr ⟨hw.symm, .inr ⟨q, hq, b1, j, hj, h8, e⟩⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        exact .inr ⟨hw.symm, .inl ⟨q, List.mem_range.1 hq, rfl⟩⟩
      · rw [List.mem_singleton] at hl; exact .inl (hl ▸ hp)
    · subst hr; cases hst
  · rw [List.mem_singleton] at hst; subst hst
    rw [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    rw [List.mem_singleton] at hl; exact .inl (hl ▸ hp)

/-- **The places of a step are its item's.** -/
theorem place_hits (n : Nums k t ρ w L d B) {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc} {wr : Bool} {l : Loc} (A : At (env k t) s i (as.map (Term.eval ρ)) r s') (H : r.Hits wr l) {p : Place} (hp : place i as = some p) : p.Hits k ρ t.1.val w L d B wr l := by
  have hh : (as.map (Term.eval ρ)).headD 0 = (as.headD (.lit 0)).eval ρ := by cases as <;> rfl
  unfold place at hp
  split at hp
  · next hs => cases hp; exact .inl (still_plain h A H hs)
  split at hp
  · next n' hs =>
    cases hp
    obtain ⟨-, q, -, hl⟩ := A.hits_simple H hs
    obtain ⟨x, hx, b, rfl⟩ := h.param_inv t hl
    exact .inr ⟨x, hx, b, rfl⟩
  · next n' hs => exact sm_hits h n (.inl rfl) (hh ▸ A.hits_simple H hs) hp
  · next n' hs => exact sm_hits h n (.inr rfl) (hh ▸ A.hits_simple H hs) hp
  · next hs =>
    split at hp <;> cases hp
    next h1 =>
    obtain ⟨e, q, hq, hl⟩ := A.hits_simple H hs
    rw [hh, h1.1] at hl
    have hlt : (4 * (if L < 4 then 0 else if L < 8 then 1 else 2) + q) + 1 ≤ Buf.scales.bytes k.rows := by change _ ≤ 12; split_ifs <;> omega
    rw [show ([scaleT].headD (.lit 0)).eval ρ = _ from scaleT_eval h n, Nat.add_assoc, h.generic t hlt Nat.one_pos (Nat.mod_one _)] at hl
    cases hl
    exact ⟨e.trans h1.2, q, hq, rfl⟩
  · next n' hs =>
    cases hp
    obtain ⟨e, q, hq, hl⟩ := A.hits_simple H hs
    rw [hh] at hl
    obtain ⟨b, o, ho, h1, h2⟩ := h.global_inv t hl
    exact ⟨e, q, hq, b, o, ho, h1, h2⟩
  · cases hp
  · next hs =>
    split at hp
    · next x1 x2 x3 D a cs _ =>
      obtain ⟨⟨i', b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨rfl, hb⟩ := tileOf_eq h1
      dsimp only at h2
      split at h2
      · next hc =>
        obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have hcs : x.terms ++ [Term.lit (lead (cs.getLastD (.lit 0)))] = cs := by simpa using List.find?_some hx
        have hx := List.mem_of_find?_eq_some hx
        rw [show lead (cs.getLastD (.lit 0)) = 1024 + (lead (cs.getLastD (.lit 0)) - 1024) by omega] at hcs
        rw [List.map_cons, List.map_cons, show (Term.lit D).eval ρ = 1024 + (D - 1024) by change D = _; omega] at A
        exact fill_hits h n A H hb hc.2.2 hx hcs
      · cases h2
    · next x1 x2 a D cs _ =>
      obtain ⟨⟨i', b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨rfl, hb⟩ := tileOf_eq h1
      dsimp only at h2
      split at h2
      · next hc =>
        obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have hcs : x.terms = cs := by simpa using List.find?_some hx
        have hx := List.mem_of_find?_eq_some hx
        rw [List.map_cons, List.map_cons, show (Term.lit D).eval ρ = 1024 + (D - 1024) by change D = _; omega] at A
        exact save_hits h n A H hb hc.2 hx hcs
      · cases h2
    · dsimp only at hp
      split at hp
      · next hc =>
        rename_i D a y en _
        obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨r, hr, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have e1 : colD q = D := by simpa using List.find?_some hq
        have e2 : colA r = a := by simpa using List.find?_some hr
        replace hq := List.mem_range.1 (List.mem_of_find?_eq_some hq)
        replace hr := List.mem_range.1 (List.mem_of_find?_eq_some hr)
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
        obtain ⟨hy, hx, hx', ho⟩ := hc
        clear hp h2 hh
        replace hy : y = 4611756662049472512 + _ / 16 := Term.lit.inj (Option.some.inj hy)
        generalize h4 : (16 * (y - 4611756662049472512) - 1024 - 163840) = z at *
        subst e1 e2
        simp only [List.map_cons, List.map_nil, show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl] at A
        rw [hy] at A
        exact mma_hits h n A H hq hr (by omega) hx (by simp only [smBytes]; omega)
      · cases hp
    · split at hp
      · next hx =>
        obtain ⟨m, hm, h1⟩ := Option.map_eq_some_iff.1 hp
        cases h1
        have hc := List.find?_some hm
        have hm := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        rw [← of_decide_eq_true hc] at A
        exact tcSt_hits h n A H hm hx
      · cases hp
    · split at hp
      · next hx =>
        obtain ⟨m, hm, h1⟩ := Option.map_eq_some_iff.1 hp
        cases h1
        have hc := List.find?_some hm
        have hm := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        rw [← of_decide_eq_true hc] at A
        exact tcLd_hits h n A H hm (by rcases hx.1 with h | h <;> simp [h]) hx.2
      · cases hp
    · cases hp; exact alloc_hits h A H
    · cases hp; exact dealloc_hits h n A H
    · cases hp
end
end

/-- What is touched is a word of the machine, a parameter's byte, or a byte of the array, of a buffer or of a cell. -/
theorem Place.Hits.sort {k : Job} {ρ : Valuation} {c w L d B : Nat} {wr : Bool} {l : Loc} {p : Place} (H : p.Hits k ρ c w L d B wr l) :
    Plain k l ∨ (∃ y ∈ text.program.params, ∃ b, l = k.own (.byte y.name none b)) ∨ (∃ o, l = MegaMhc.sm k c o) ∨ (∃ b o, l = MegaMhc.gl k b o) ∨ ∃ q j, l = cl k c q j := by
  cases p with
  | quiet => exact H.imp_right .inl
  | sm => obtain ⟨-, q, -, e⟩ := H; exact .inr (.inr (.inl ⟨_, e⟩))
  | gl => obtain ⟨-, q, -, b, o, -, -, e⟩ := H; exact .inr (.inr (.inr (.inl ⟨_, _, e⟩)))
  | scale => obtain ⟨-, q, -, e⟩ := H; exact .inr (.inr (.inr (.inl ⟨_, _, e⟩)))
  | fill =>
    obtain ⟨-, ⟨u, -, e⟩ | ⟨u, -, e⟩⟩ | ⟨-, u, -, g, -, e⟩ := H
    exacts [.inr (.inr (.inl ⟨_, e⟩)), .inr (.inr (.inl ⟨_, e⟩)), .inr (.inr (.inr (.inl ⟨_, _, e⟩)))]
  | save =>
    obtain ⟨u, -, g, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := H
    exacts [.inr (.inr (.inl ⟨_, e⟩)), .inr (.inr (.inr (.inl ⟨_, _, e⟩)))]
  | mma =>
    obtain ⟨v, -, ⟨-, j, -, e⟩ | ⟨-, m, -, j, -, e⟩ | ⟨-, j, -, e⟩⟩ := H
    exacts [.inr (.inr (.inr (.inr ⟨_, _, e⟩))), .inr (.inr (.inl ⟨_, e⟩)), .inr (.inr (.inr (.inr ⟨_, _, e⟩)))]
  | tcSt | tcLd => obtain h | ⟨-, j, -, e⟩ := H; exacts [.inl h, .inr (.inr (.inr (.inr ⟨_, _, e⟩)))]
  | alloc =>
    obtain h | ⟨-, ⟨q, -, e⟩ | ⟨q, -, b, j, -, -, e⟩⟩ := H
    exacts [.inl h, .inr (.inr (.inl ⟨_, e⟩)), .inr (.inr (.inr (.inr ⟨_, _, e⟩)))]
  | dealloc => obtain h | ⟨-, -, q, -, j, -, e⟩ := H; exacts [.inl h, .inr (.inr (.inr (.inr ⟨_, _, e⟩)))]
theorem Place.Hits.kind {k : Job} {ρ : Valuation} {c w L d B : Nat} {wr : Bool} {l : Loc} {p : Place} (H : p.Hits k ρ c w L d B wr l) :
    (∃ l0 : Front.Loc, l = k.own l0 ∧ (∀ i o, l0 ≠ .heap i o) ∧ (∀ c q j, l0 ≠ .cell c q j) ∧ ∀ c o, k.own l0 ≠ MegaMhc.sm k c o) ∨ (∃ o, l = MegaMhc.sm k c o) ∨ (∃ b o, l = MegaMhc.gl k b o) ∨ ∃ q j, l = cl k c q j := by
  rcases H.sort with h | ⟨y, -, b, e⟩ | h
  · obtain ⟨l0, e, h1, h2, h3⟩ := h.apart
    exact .inl ⟨l0, e, h1, h2, fun _ _ e => h3 _ _ _ (Prod.mk.inj e).2⟩
  · exact .inl ⟨_, e, nofun, nofun, fun c o e => by simp [MegaMhc.sm] at e⟩
  · exact .inr h
end Lachesis.MegaMhc
