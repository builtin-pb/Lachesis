import Kernels.MoeGemmSecond.Products2

/-! # The rule for a copy of scales into Tensor Memory -/

namespace Lachesis.MoeGemmSecond
open Front Flow

abbrev words : List (Nat × Nat) := (List.range 32).flatMap fun r => (List.range 4).map (r, ·)

/-- What a copy reads through a side, and where it writes its copy `q`. -/
def cpRead (env : Env Reg Loc) (dc : Desc) (c : Side Loc) : Option Fp := (words.mapM fun p => (c.sh (env.window + dc.address false 4 p.1 p.2)).bind fun z => env.bytes z.1 4 4 z.2).map List.flatten
def cpWrite (env : Env Reg Loc) (a : Nat) (c : Side Loc) (q : Nat) : Option Fp := ((words.map fun p => tmemAt a (32 * q + p.1) p.2).mapM (env.locate (.sp .tmem) 1)).bind (·.mapM c.tm)

def cpUnits (env : Env Reg Loc) (dc : Desc) (a : Nat) (x : (Side Loc × Nat) × Val) : Option (List (Access Loc Nat .unit)) :=
  (cpRead env dc x.1.1).bind fun ls => ((words.map fun p => tmemAt a (32 * x.1.2 + p.1) p.2).mapM (env.locate (.sp .tmem) 1)).bind fun u => (u.mapM x.1.1.tm).bind fun cs => some [⟨ls, .read .weak (.feed .src) x.2⟩, ⟨cs, .copy 0⟩]

theorem mapM8 {α β : Type} {g : α → Option β} {a0 a1 a2 a3 a4 a5 a6 a7 : α} {b0 b1 b2 b3 b4 b5 b6 b7 : β} (h0 : g a0 = some b0) (h1 : g a1 = some b1) (h2 : g a2 = some b2) (h3 : g a3 = some b3) (h4 : g a4 = some b4) (h5 : g a5 = some b5) (h6 : g a6 = some b6) (h7 : g a7 = some b7) :
    [a0, a1, a2, a3, a4, a5, a6, a7].mapM g = some [b0, b1, b2, b3, b4, b5, b6, b7] := by simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem cp_step {env : Env Reg Loc} {s : State} {dd ss : Src Reg} {D V : Nat} {dc : Desc} {s0 s1 : Side Loc} {S0 S1 : Fp} {C0 C1 : Nat → Fp} (hd : s.val env dd = some D) (hv : s.val env ss = some V) (hdc : Desc.of V = some dc) (hs : env.sides = some [s0, s1])
    (h4 : tmemCol (tmemAt D 0 0) % 4 = 0) (hr0 : cpRead env dc s0 = some S0) (hr1 : cpRead env dc s1 = some S1) (hw0 : ∀ q < 4, cpWrite env (tmemAt D 0 0) s0 q = some (C0 q)) (hw1 : ∀ q < 4, cpWrite env (tmemAt D 0 0) s1 q = some (C1 q)) :
    ∀ told pick, Instr.step env s told pick (.tcCp .s32x128b dd 0 ss) = some (⟨[[.issue (.tcCp true), .issue (.tcCp true), .issue (.tcCp true), .issue (.tcCp true), .issue (.tcCp true), .issue (.tcCp true), .issue (.tcCp true), .issue (.tcCp true)]],
        [[⟨S0, .read .weak (.feed .src) (told.unit 0 0)⟩, ⟨C0 0, .copy 0⟩], [⟨S0, .read .weak (.feed .src) (told.unit 1 0)⟩, ⟨C0 1, .copy 0⟩], [⟨S0, .read .weak (.feed .src) (told.unit 2 0)⟩, ⟨C0 2, .copy 0⟩], [⟨S0, .read .weak (.feed .src) (told.unit 3 0)⟩, ⟨C0 3, .copy 0⟩], [⟨S1, .read .weak (.feed .src) (told.unit 4 0)⟩, ⟨C1 0, .copy 0⟩], [⟨S1, .read .weak (.feed .src) (told.unit 5 0)⟩, ⟨C1 1, .copy 0⟩], [⟨S1, .read .weak (.feed .src) (told.unit 6 0)⟩, ⟨C1 2, .copy 0⟩], [⟨S1, .read .weak (.feed .src) (told.unit 7 0)⟩, ⟨C1 3, .copy 0⟩]]⟩, s.adv) := by
  intro told pick
  have hU : Instr.step env s told pick (.tcCp .s32x128b dd 0 ss) = (s.val env dd).bind fun D => (s.val env ss).bind fun V => (Desc.of V).bind fun dc =>
        (guard (tmemCol (tmemAt D 0 0) % 4 = 0) : Option Unit).bind fun _ => (env.sides.bind fun ss =>
        ((ss.flatMap fun c => CpShape.s32x128b.copies.map (c, ·)).zipIdx).mapM fun x => cpUnits env dc (tmemAt D 0 0) (x.1, told.unit x.2 0)).bind fun us => some (⟨[us.map fun _ => .issue (.tcCp true)], us⟩, s.adv) := by
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_assoc]; rfl
  have f (c : Side Loc) (S : Fp) (C : Nat → Fp) (hr : cpRead env dc c = some S) (hw : ∀ q < 4, cpWrite env (tmemAt D 0 0) c q = some (C q)) (q : Nat) (hq : q < 4) (v : Val) :
      cpUnits env dc (tmemAt D 0 0) ((c, q), v) = some [⟨S, .read .weak (.feed .src) v⟩, ⟨C q, .copy 0⟩] := by
    have := hw q hq; unfold cpWrite at this; unfold cpUnits; rw [hr, Option.bind_some, ← Option.bind_assoc, this, Option.bind_some]
  have hg : (guard (tmemCol (tmemAt D 0 0) % 4 = 0) : Option Unit) = some () := ite_eq_left h4
  rw [hU, hd, Option.bind_some, hv, Option.bind_some, hdc, Option.bind_some, hg, Option.bind_some, hs, Option.bind_some,
    show (([s0, s1].flatMap fun c => CpShape.s32x128b.copies.map (c, ·)).zipIdx) = [((s0, 0), 0), ((s0, 1), 1), ((s0, 2), 2), ((s0, 3), 3), ((s1, 0), 4), ((s1, 1), 5), ((s1, 2), 6), ((s1, 3), 7)] from rfl,
    mapM8 (g := fun x : (Side Loc × Nat) × Nat => cpUnits env dc (tmemAt D 0 0) (x.1, told.unit x.2 0)) (f s0 S0 C0 hr0 hw0 0 (by decide) _) (f s0 S0 C0 hr0 hw0 1 (by decide) _) (f s0 S0 C0 hr0 hw0 2 (by decide) _) (f s0 S0 C0 hr0 hw0 3 (by decide) _)
      (f s1 S1 C1 hr1 hw1 0 (by decide) _) (f s1 S1 C1 hr1 hw1 1 (by decide) _) (f s1 S1 C1 hr1 hw1 2 (by decide) _) (f s1 S1 C1 hr1 hw1 3 (by decide) _)]
  rfl

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem sf_desc : ∀ s < 8, Desc.of (12864 + 32 * s + 70403103916032) = some ⟨16 * (12864 + 32 * s), 0, 128, 0, 0⟩ ∧ Desc.of (13120 + 32 * s + 70403103916032) = some ⟨16 * (13120 + 32 * s), 0, 128, 0, 0⟩ := by decide +kernel

theorem mem_words {p : Nat × Nat} (hp : p ∈ words) : p.1 < 32 ∧ p.2 < 4 := by
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  exact ⟨List.mem_range.1 hr, List.mem_range.1 hj⟩

theorem cp_read (h : Setup k d) {σ : Side Loc} {c' o st : Nat} (hc : ld c' = ld t.1) (hσ : ∀ o < 213820, σ.sh (adr t.1 o) = some (.cluster, adr c' o)) (hst : st = 1024 + o) (ho : o + 512 ≤ 213820 ∧ o % 4 = 0) :
    ∃ S : Fp, cpRead (env k d t) ⟨st, 0, 128, 0, 0⟩ σ = some S ∧ S ≠ [] ∧ (∀ l ∈ S, l ∈ by_ c' o 512) ∧ ∀ p < 512, S[p]? = some (sm c' (o + p)) := by
  have key (p) (hp : p ∈ words) : ((σ.sh ((env k d t).window + (⟨st, 0, 128, 0, 0⟩ : Desc).address false 4 p.1 p.2)).bind fun z => (env k d t).bytes z.1 4 4 z.2) = some (by_ c' (o + 16 * p.1 + 4 * p.2) 4) := by
    obtain ⟨h1, h2⟩ := mem_words hp
    have e : (⟨st, 0, 128, 0, 0⟩ : Desc).address false 4 p.1 p.2 = 1024 + (o + 16 * p.1 + 4 * p.2) := by
      change st + 128 * (p.1 / 8) + 16 * (p.1 % 8) + 0 * (4 * p.2 / 16) + 4 * p.2 % 16 = _; omega
    rw [e, h.window t, ← adr_own, hσ _ (by omega), Option.bind_some, by_]
    exact h.bytesBoth t hc (by change _ ≤ 213820; omega) (by decide) (by omega) (by decide)
  have hm : words.mapM (fun p => (σ.sh ((env k d t).window + (⟨st, 0, 128, 0, 0⟩ : Desc).address false 4 p.1 p.2)).bind fun z => (env k d t).bytes z.1 4 4 z.2) = some (words.map fun p => by_ c' (o + 16 * p.1 + 4 * p.2) 4) := mapM_all key
  refine ⟨_, by unfold cpRead; rw [hm, Option.map_some], ?_, ?_, ?_⟩
  · refine List.ne_nil_of_mem (a := sm c' o) (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨(0, 0), by decide, rfl⟩, mem_by.2 ⟨o, rfl, by simp only; omega, by simp only; omega⟩⟩)
  · intro l hl
    obtain ⟨fp, hfp, hl⟩ := List.mem_flatten.1 hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hfp
    obtain ⟨h1, h2⟩ := mem_words hp
    obtain ⟨q, rfl, h3, h4⟩ := mem_by.1 hl
    exact mem_by.2 ⟨q, rfl, by omega, by omega⟩
  · intro p hp
    have e : p = 4 * (p / 4) + p % 4 := by omega
    have hw : words[p / 4]? = some (p / 16, p / 4 % 4) := by
      have := range_flatMap_at (m := 32) (n := 4) (i := p / 16) (j := p / 4 % 4) (f := fun r => (List.range 4).map (r, ·)) (fun _ => by simp) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 4 * (p / 16) + p / 4 % 4 = p / 4 by omega] at this
      rw [this, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide))]; rfl
    rw [e, flatten_getElem? (n := 4) (fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; simp [by_]) (Nat.mod_lt _ (by decide)), List.getElem?_map, hw]
    simp only [Option.map_some, Option.bind_some, by_, List.getElem?_map, List.getElem?_range (Nat.mod_lt p (show 0 < 4 by decide))]
    congr 2; omega

theorem cp_write {σ : Side Loc} {c' col q : Nat} (hσ : ∀ r q, σ.tm (.cell t.1 r q) = some (.cell c' r q)) (hq : q < 4) (hcol : col + 4 ≤ 512) :
    cpWrite (env k d t) (tmemAt col 0 0) σ q = some ((List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c' (32 * q + r) (col + j)) := by
  have e0 : tmemAt col 0 0 = col := by unfold tmemAt; omega
  have h1 : words.mapM (((env k d t).locate (.sp .tmem) 1) ∘ fun p => tmemAt col (32 * q + p.1) p.2) = some (words.map fun p => Loc.cell t.1 (32 * q + p.1) (col + p.2)) := mapM_all fun p hp => by
    obtain ⟨h1, h2⟩ := mem_words hp
    exact tmem_at (by omega) (by omega)
  unfold cpWrite
  rw [e0, List.mapM_map, h1, Option.bind_some, List.mapM_map]
  have h2 : words.mapM (σ.tm ∘ fun p => Loc.cell t.1 (32 * q + p.1) (col + p.2)) = some (words.map fun p => Loc.cell c' (32 * q + p.1) (col + p.2)) := mapM_all fun p _ => hσ _ _
  rw [h2]; rfl

theorem Go.cp (h : Setup k d) {ph q mm o o' col col' st V : Nat} {dd ss : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .tcCp .s32x128b dd 0 ss)) (hm : mm = m) (hd : opd (win t) b dd = some col) (hv : opd (win t) b ss = some V)
    (hdc : Desc.of V = some ⟨st, 0, 128, 0, 0⟩) (hst : st = 1024 + o) (ho : o + 512 ≤ 213820 ∧ o % 4 = 0) (hcol : col + 4 ≤ 512 ∧ col % 4 = 0) (e1 : o' = o) (e2 : col' = col)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .cp o' col'⟩ :: F) := by
  subst e1 e2
  obtain ⟨s0, s1, hss, hsh, htm⟩ := sides_eq (t := t) h
  obtain ⟨S0, r0, n0, m0, p0⟩ := cp_read h (c' := MoeGemmSecond.ld t.1) (by unfold MoeGemmSecond.ld; omega) (fun o ho => (hsh t.1 rfl o ho).1) hst ho
  obtain ⟨S1, r1, n1, m1, p1⟩ := cp_read h (c' := MoeGemmSecond.ld t.1 + 1) (by unfold MoeGemmSecond.ld; omega) (fun o ho => (hsh t.1 rfl o ho).2) hst ho
  have w0 (q : Nat) (hq : q < 4) := cp_write (k := k) (d := d) (t := t) (fun r q => (htm r q).1) hq hcol.1
  have w1 (q : Nat) (hq : q < 4) := cp_write (k := k) (d := d) (t := t) (fun r q => (htm r q).2) hq hcol.1
  have key (s : State) (hs : At s pc m cl b) := cp_step (hs.kn.opd (h.text t) hd) (hs.kn.opd (h.text t) hv) hdc hss (by unfold tmemAt tmemCol; omega) r0 r1 w0 w1
  refine .one h hp hc hm rfl (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  cases (key s hs told pick).symm.trans hr
  refine ⟨.cp (us := [_, _, _, _, _, _, _, _]) rfl fun h' hh q hq => ?_, _, hs.next, cont⟩
  obtain rfl | rfl : h' = 0 ∨ h' = 1 := by omega
  · obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals exact ⟨_, S0, rfl, n0, m0, p0⟩
  · obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals exact ⟨_, S1, rfl, n1, m1, p1⟩

end
end Lachesis.MoeGemmSecond
