import Kernels.TopK.L2
import Kernels.TopK.L3
import Kernels.TopK.K8
import Kernels.TopK.R1

/-! # SINGLE1's step after its reductions: one key, or the rounds -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The least, or the greatest, of eight numbers. -/
def m8 (f : Nat → Nat → Nat) (x : Nat → Nat) : Nat := f (f (f (f (f (f (f (x 0) (x 1)) (x 2)) (x 3)) (x 4)) (x 5)) (x 6)) (x 7)
omit [Behind] in
theorem m8_min (x : Nat → Nat) : (∀ j < 8, m8 min x ≤ x j) ∧ ∃ j < 8, m8 min x = x j := by
  unfold m8
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    all_goals omega
  · have pk := fun {a b : Nat} (ha : ∃ j < 8, a = x j) (hb : ∃ j < 8, b = x j) => (min_or a b).elim (fun e => (by rw [e]; exact ha : ∃ j < 8, min a b = x j)) fun e => by rw [e]; exact hb
    exact pk (pk (pk (pk (pk (pk (pk ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩) ⟨2, by omega, rfl⟩) ⟨3, by omega, rfl⟩) ⟨4, by omega, rfl⟩) ⟨5, by omega, rfl⟩) ⟨6, by omega, rfl⟩) ⟨7, by omega, rfl⟩
omit [Behind] in
theorem m8_max (x : Nat → Nat) : (∀ j < 8, x j ≤ m8 max x) ∧ ∃ j < 8, m8 max x = x j := by
  unfold m8
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    all_goals omega
  · have pk := fun {a b : Nat} (ha : ∃ j < 8, a = x j) (hb : ∃ j < 8, b = x j) => (max_or a b).elim (fun e => (by rw [e]; exact ha : ∃ j < 8, max a b = x j)) fun e => by rw [e]; exact hb
    exact pk (pk (pk (pk (pk (pk (pk ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩) ⟨2, by omega, rfl⟩) ⟨3, by omega, rfl⟩) ⟨4, by omega, rfl⟩) ⟨5, by omega, rfl⟩) ⟨6, by omega, rfl⟩) ⟨7, by omega, rfl⟩
omit [Behind] in
theorem w8_min {x : Nat → Nat} (hx : ∀ j < 8, x j < 2 ^ 32) : w8 (.min 32 false) ((List.range 4).map x) ((List.range 4).map fun i => x (4 + i)) = m8 min x := by
  have := hx 0 (by omega); have := hx 1 (by omega); have := hx 2 (by omega); have := hx 3 (by omega); have := hx 4 (by omega); have := hx 5 (by omega); have := hx 6 (by omega); have := hx 7 (by omega)
  simp only [w8, m8, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
  rw [minU (y := x 1) (by omega) (by omega), minU (y := x 2) (by omega) (by omega), minU (y := x 3) (by omega) (by omega), minU (y := x 4) (by omega) (by omega), minU (y := x 5) (by omega) (by omega), minU (y := x 6) (by omega) (by omega), minU (y := x 7) (by omega) (by omega)]
omit [Behind] in
theorem w8_max {x : Nat → Nat} (hx : ∀ j < 8, x j < 2 ^ 32) : w8 (.max 32 false) ((List.range 4).map x) ((List.range 4).map fun i => x (4 + i)) = m8 max x := by
  have := hx 0 (by omega); have := hx 1 (by omega); have := hx 2 (by omega); have := hx 3 (by omega); have := hx 4 (by omega); have := hx 5 (by omega); have := hx 6 (by omega); have := hx 7 (by omega)
  simp only [w8, m8, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
  rw [maxU (y := x 1) (by omega) (by omega), maxU (y := x 2) (by omega) (by omega), maxU (y := x 3) (by omega) (by omega), maxU (y := x 4) (by omega) (by omega), maxU (y := x 5) (by omega) (by omega), maxU (y := x 6) (by omega) (by omega), maxU (y := x 7) (by omega) (by omega)]

section
variable {t : Thread k} {c : RsP}
omit [Behind] in
set_option maxRecDepth 100000 in
theorem T12969_z (F m i p rm c1 c2 u : Nat) : ∃ X Y, rsA t c i p rm c1 c2 (T12969 (t := t) F (T12956 (t := t) F m)) (nz1 i) u c.nl = br (AluOp.apply (.not 1) [c.pb]) X (br u Y (rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl)) := ⟨_, _, rfl⟩
/-- The first round of three has been counted by SINGLE1's first phase. -/
theorem T12956_0 {F m p rm c1 c2 : Nat} (hpb : c.pb = 0) : rsA t c 0 p rm c1 c2 (T12956 (t := t) F (m + 1)) c.nl = .tau (rsA t c 0 p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl) := by
  have h1 : cl1 c.pb 0 ≠ 0 := by rw [hpb]; decide +kernel
  obtain ⟨X, Y, e⟩ := T12969_z (t := t) (c := c) F m 0 p rm c1 c2 (cl1 c.pb 0)
  rw [T12956_eq, br_pos h1, e, br_pos (by rw [hpb]; decide +kernel), br_pos h1]
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

omit h hρ in
omit [Behind] in
/-- A phase in which nothing is done. -/
theorem Cta.idle {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rdU O D : Loc → Prop} {first : Bool} {B N b : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l)
    (hT : ∀ q < 1024, (Ts q).rests ∧ (Ts q).halts ∧ Free (e q) M0 Inp (fun _ => False) (fun _ => False) [] (0 + 1024 * 0) 0 (Ts q))
    (next : ∀ M' Ts', (∀ l, M' l = M l) → (∀ q < 1024, Ts' q = Ts q) → (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta e M0 Inp rdU O D first (B + 1) Fin N (b + 1) M' Ts'') :
    Cta e M0 Inp rdU O D first (B + 1) Fin (N + 1) b M Ts :=
  Cta.fixed (Z := Ts) (lg := fun _ => []) (fun _ _ => False) hO hD (fun _ _ _ hx => by cases hx) (fun _ _ _ _ _ hx => by cases hx) (fun q hq => (hT q hq).2.1) (fun q hq => (hT q hq).2.2) (fun q hq => .stop ⟨rfl, rfl⟩ (hT q hq).1)
    fun M' _ hs _ Ts' hT' => next M' Ts' (fun l => hs l fun _ _ _ hx => by cases hx) hT'

/-- The eight least and the eight greatest, loaded. -/
theorem Lw.sg8 {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {lo hi : Nat → Nat} {G : Nat → Nat → Tree} (hlo : ∀ j < 8, Holds4 M (blk h hρ r) (148352 + 4 * j) (lo j) ∧ lo j < 2 ^ 32) (hhi : ∀ j < 8, Holds4 M (blk h hρ r) (148384 + 4 * j) (hi j) ∧ hi j < 2 ^ 32)
    (hr : ∀ o, 148352 ≤ o → o < 148416 → rd q (sr (blk h hρ r) o)) (hG : Lw (eb h hρ r) M rd q Q n [] (G (m8 min lo) (m8 max hi))) :
    Lw (eb h hρ r) M rd q Q (n + 4) [] (.act (.ld (.sp .shared) 4 4 (win k (tb h hρ r q) + (1280 + 148352))) fun a => .act (.ld (.sp .shared) 4 4 (win k (tb h hρ r q) + (1280 + 148384))) fun a1 => .act (.ld (.sp .shared) 4 4 (win k (tb h hρ r q) + (1280 + 148368))) fun a2 => .act (.ld (.sp .shared) 4 4 (win k (tb h hρ r q) + (1280 + 148400))) fun a3 =>
      G (w8 (.min 32 false) a a2) (w8 (.max 32 false) a1 a3)) := by
  have rr {o : Nat} (h1 : 148352 ≤ o) (h2 : o + 4 ≤ 148416) : ∀ l ∈ wd (blk h hρ r) o, rd q l ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs := fun l hl => by obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact ⟨hr _ (by omega) (by omega), by simp⟩
  refine Lw.ldR h hρ (n := n + 3) (o := 148352) (m := 4) (x := lo) rfl (by omega) (by omega) (by omega) (fun i hi => hlo i (by omega)) (fun i hi => rr (by omega) (by omega)) ?_
  refine Lw.ldR h hρ (n := n + 2) (o := 148384) (m := 4) (x := hi) rfl (by omega) (by omega) (by omega) (fun i hi => hhi i (by omega)) (fun i hi => rr (by omega) (by omega)) ?_
  refine Lw.ldR h hρ (n := n + 1) (o := 148368) (m := 4) (x := fun i => lo (4 + i)) rfl (by omega) (by omega) (by omega) (fun i hi => by have := hlo (4 + i) (by omega); rwa [show 148368 + 4 * i = 148352 + 4 * (4 + i) by omega]) (fun i hi => rr (by omega) (by omega)) ?_
  refine Lw.ldR h hρ (n := n) (o := 148400) (m := 4) (x := fun i => hi (4 + i)) rfl (by omega) (by omega) (by omega) (fun i hi => by have := hhi (4 + i) (by omega); rwa [show 148400 + 4 * i = 148384 + 4 * (4 + i) by omega]) (fun i hi => rr (by omega) (by omega)) ?_
  rw [w8_min fun j hj => (hlo j hj).2, w8_max fun j hj => (hhi j hj).2]; exact hG

/-- The trees after the cluster's barrier. -/
def sg0 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r F q : Nat) (a : SgA) : Tree := ((a.on (T12156 (t := tb h hρ r q) F)).next []).next []

/-- The rounds' record from SINGLE1's. -/
def SgA.rs (r q : Nat) (a : SgA) : RsP := rsc r q a.s a.n a.b0 a.bz a.pb a.g a.bs (AluOp.apply (.not 1) [a.nl])

/-- Whatever is told, a thread's way there: it clears the two counters, or goes to the rounds. -/
theorem Free.sg0 {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r0 F q : Nat} {a : SgA} (hr : r < 8) (hq : q < 1024) (hF : 1 ≤ F) (hp0 : a.pb = 0 ∧ a.i = 0) (hR : q = 0 → ∀ l, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → R l) : Free (eb h hρ r q) M1 I1 R A x B r0 (TopK.sg0 k d h hρ r F q a) := by
  obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
  unfold TopK.sg0; rw [T12156_next]
  refine .inr (.inl ⟨trivial, fun a0 _ => .inr (.inl ⟨trivial, fun a1 _ => .inr (.inl ⟨trivial, fun a2 _ => .inr (.inl ⟨trivial, fun a3 _ => ?_⟩)⟩)⟩)⟩)
  unfold sgG
  refine Free.br' (fun _ => ?_) fun _ => ?_
  · refine Free.br' (fun hc => ?_) fun _ => .inl rfl
    rw [show v2 k (tb h hρ r q) = q from th_val h hq, a_ne] at hc
    have h0 : q = 0 := by have := not_not.1 (ind_eq.1 hc); omega
    exact .inr (.inl ⟨st_intoR h hρ (o := 128) (by omega) (by simp) (by simp) (by simp) fun j hj l hl => hR h0 l (.inl (by simpa [Nat.lt_one_iff.1 hj] using hl)), fun _ _ => .inr (.inl ⟨st_intoR h hρ (o := 256) (by omega) (by simp) (by simp) (by simp) fun j hj l hl => hR h0 l (.inr (by simpa [Nat.lt_one_iff.1 hj] using hl)), fun _ _ => .inl rfl⟩)⟩)
  · obtain ⟨U, u1, u2⟩ := T12855_mp h hρ (F := m + 1) (s := a.s) (n := a.n) (b0 := a.b0) (bz := a.bz) (pb := a.pb) (i := a.i) (p := a.p) (rm := a.rm) (g := a.g) (lg := a.nl) (bs := a.bs) hr hq
    refine u1.free (u2.free ?_)
    change Free _ _ _ _ _ _ _ _ (rsA (tb h hρ r q) (a.rs r q) a.i a.p a.rm 0 0 (T12956 (t := tb h hρ r q) (m + 1) (m + 1)) (a.rs r q).nl)
    rw [hp0.2, T12956_0 hp0.1]
    obtain ⟨K, e⟩ := rs_arr0 (t := tb h hρ r q) (c := a.rs r q) (F := m + 1) (m := m) (i := 0) (p := a.p) (rm := a.rm) (c1 := 0) (c2 := 0)
    rw [e]; exact .inl rfl

/-- **More than one key in the pivot's part**: on to the three rounds, the first of them counted. -/
theorem Cta.differ {F B N b : Nat} {a : Nat → SgA} {lo hi : Nat → Nat} (hp0 : ∀ q < 1024, (a q).pb = 0 ∧ (a q).i = 0) (hr : r < 8) (hF : 1 ≤ F) (hlo : ∀ j < 8, Holds4 M (blk h hρ r) (148352 + 4 * j) (lo j) ∧ lo j < 2 ^ 32) (hhi : ∀ j < 8, Holds4 M (blk h hρ r) (148384 + 4 * j) (hi j) ∧ hi j < 2 ^ 32) (hne : m8 min lo ≠ m8 max hi)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hrd : ∀ o, 32 ≤ o → rdU (sr (blk h hρ r) o))
    (hT : ∀ q < 1024, Ts q = sg0 k d h hρ r F q (a q))
    (fin : ∀ M' Ts', (∀ l, M' l = M l) → (∀ q < 1024, Ts' q = (rsA (tb h hρ r q) ((a q).rs r q) 0 (a q).p (a q).rm 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) ((a q).rs r q).nl).next []) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 20) Fin (N + 2) b M Ts := by
  obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
  let Z (q : Nat) : Tree := rsA (tb h hρ r q) ((a q).rs r q) 0 (a q).p (a q).rm 0 0 (T14632 (t := tb h hρ r q) (m + 1) (T12956 (t := tb h hρ r q) (m + 1) m)) ((a q).rs r q).nl
  have hZ (q : Nat) : ∃ K, Z q = .act (.bar 7784) K := rs_arr0
  have hm1 : m8 min lo < 2 ^ 32 := by obtain ⟨j, hj, e⟩ := (m8_min lo).2; rw [e]; exact (hlo j hj).2
  have hm2 : m8 max hi < 2 ^ 32 := by obtain ⟨j, hj, e⟩ := (m8_max hi).2; rw [e]; exact (hhi j hj).2
  refine Cta.fixed (Z := Z) (lg := fun _ => []) (B := B + 19) (fun q l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) hO (fun _ h => by cases h) (fun _ _ _ hx => by cases hx) (fun _ _ _ _ _ hx => by cases hx) (fun q _ => by obtain ⟨K, e⟩ := hZ q; rw [e]; exact rfl) (fun q hq => ?_) (fun q hq => ?_)
    fun M1 hpl1 hs1 _ Ts1 hT1 => .inr ⟨⟨7784, fun q hq => by rw [hT1 q hq]; exact hZ q⟩, fun Ts2 hT2 => ?_⟩
  · rw [hT q hq]; exact Free.sg0 h hρ hr hq (by omega) (hp0 q hq) fun h0 l hl => ⟨h0, hl⟩
  · rw [hT q hq]; unfold sg0; rw [T12156_next]
    refine (Lw.sg8 h hρ (n := 10) (lo := lo) (hi := hi) hlo hhi (fun o h1 h2 => ⟨hrd o (by omega), (fun h => by cases h), id, by simp, fun t' _ _ h' => by rcases h'.2 with h' | h' <;> · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega⟩) (G := sgG (tb h hρ r q) (m + 1) (a q)) ?_).mono (by omega)
    rw [sgG, a_ne, br_yes (by omega)]
    obtain ⟨U, u1, u2⟩ := T12855_mp h hρ (F := m + 1) (s := (a q).s) (n := (a q).n) (b0 := (a q).b0) (bz := (a q).bz) (pb := (a q).pb) (i := (a q).i) (p := (a q).p) (rm := (a q).rm) (g := (a q).g) (lg := (a q).nl) (bs := (a q).bs) hr hq
    refine (u1.run (u2.run (n := 1) ?_)).mono (by omega)
    change Lw _ _ _ _ _ _ _ (rsA (tb h hρ r q) ((a q).rs r q) (a q).i (a q).p (a q).rm 0 0 (T12956 (t := tb h hρ r q) (m + 1) (m + 1)) ((a q).rs r q).nl)
    rw [(hp0 q hq).2, T12956_0 (hp0 q hq).1]
    exact .tau (.stop ⟨rfl, rfl⟩ (by obtain ⟨K, e⟩ := hZ q; change (Z q).rests; rw [e]; exact rfl))
  · have hA {q : Nat} (hq : q < 1024) : ∃ K K', Ts2 q = .act (.arr 7785) K ∧ K [] = .act (.await 7786) K' := by rw [hT2 q hq, hT1 q hq]; exact rs_arr
    refine Cta.idle (B := B + 19) hpl1 (fun _ h => by cases h) (fun q hq => by obtain ⟨K, _, e, _⟩ := hA hq; rw [e]; exact ⟨rfl, rfl, .inl rfl⟩) fun M2 Ts3 hs2 hT3 => .inl ⟨.inr ⟨7785, fun q hq => by rw [hT3 q hq]; exact hA hq⟩, fin M2 Ts3 (fun l => (hs2 l).trans (hs1 l fun _ _ _ hx => by cases hx)) fun q hq => by rw [hT3 q hq, hT2 q hq, hT1 q hq]; rfl⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.differ
