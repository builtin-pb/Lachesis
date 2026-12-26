import Kernels.SparseScores.RulesSeg
import Kernels.SparseScores.RulesOwn
import Proofs.Kit.Copy

/-! # The copies of tiles -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

/-! ## A map of two axes -/

theorem range_mul {α : Type} (f : Nat → α) (B : Nat) : ∀ A : Nat, ((List.range A).flatMap fun i => (List.range B).map fun j => f (B * i + j)) = (List.range (A * B)).map f
  | 0 => by simp
  | A + 1 => by
    rw [List.range_succ, List.flatMap_append, range_mul f B A, Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.map_map, List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [Nat.mul_comm]

theorem zipIdx_range {α : Type} (g : Nat → α) (n : Nat) : ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) :=
  List.ext_getElem (by simp) (by intros; simp)

/-- The swizzle: bits 4 to 6 of a byte's address are changed by the three above. -/
def sw (q l : Nat) : Nat := l ^^^ l / 128 % q * 16
theorem sw_div {q : Nat} (hq : q ≤ 8 ∧ 0 < q) (l : Nat) : sw q l / 128 = l / 128 := by
  have h1 := Nat.mod_lt (l / 128) hq.2
  have hm : l / 128 % q * 16 < 2 ^ 7 := by omega
  change (l ^^^ _) / 2 ^ 7 = l / 2 ^ 7
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hm, Nat.xor_zero]
theorem sw_sw {q : Nat} (hq : q ≤ 8 ∧ 0 < q) (l : Nat) : sw q (sw q l) = l := by
  have h := sw_div hq l
  unfold sw at h ⊢
  rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- **The bytes of a tile** through a map of two axes: in the tile each place once, from the tensor or from nowhere. -/
theorem bytes_flat {base S0 st B0 S1 R B1 sp x y sh : Nat} (hP : sp ≤ B0 * st) (h0 : 0 < B0 * st) {m : Tmap} (hm : m = { base := base, axes := [⟨S0, st, B0, 1⟩, ⟨S1, R, B1, 1⟩], span := sp, atom := 16 }) (hok : m.Ok) (hal : (base + (x * st + y * R)) % 16 = 0) :
    ∃ G : Nat → Option Nat, m.bytes [(x : Int), (y : Int)] sh = some ((List.range (B1 * B0 * st)).map fun j => (G j, sw (sp / 16) (sh + j))) ∧ ∀ j a, G j = some a → ∃ i < S0, ∃ i' < S1, ∃ b, a = base + (i * st + i' * R) + b ∧ (0 < st → b < st) := by
  have hB : 0 < B0 := Nat.pos_of_mul_pos_right h0
  have hst : 0 < st := Nat.pos_of_mul_pos_left h0
  let g := fun i : Nat => if x + i % B0 < S0 ∧ y + i / B0 < S1 then some (base + ((x + i % B0) * st + (y + i / B0) * R)) else none
  refine ⟨fun j => (g (j / st)).map (· + j % st), ?_, ?_⟩
  · unfold Tmap.bytes
    have hpitch : m.pitch = B0 * st := by subst hm; simp [Tmap.pitch, hP]
    have hguard : m.Ok ∧ ([(x : Int), (y : Int)].modifyHead (· / (m.pack : Int))).length = m.axes.length ∧ ((m.base : Int) + ((([(x : Int), (y : Int)].modifyHead (· / (m.pack : Int))).zip m.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0 := by
      refine ⟨hok, by subst hm; rfl, ?_⟩
      subst hm; simp; exact_mod_cast Nat.dvd_of_mod_eq_zero hal
    rw [show m.axes.head? = some ⟨S0, st, B0, 1⟩ by subst hm; rfl, Option.bind_eq_bind, Option.bind_some,
      show (guard (([(x : Int), (y : Int)].headD 0) % (m.pack : Int) = 0 ∧ (m.pad = 0 ∨ ([(x : Int), (y : Int)].headD 0) % 128 = 0)) : Option Unit) = some () by exact ite_eq_left ⟨by subst hm; simp, .inl (by subst hm; rfl)⟩, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [show (guard (m.Ok ∧ _ ∧ _) : Option Unit) = some () from ite_eq_left hguard, Option.bind_some, hpitch]
    subst hm
    simp only [Option.pure_def, Option.some.injEq, List.foldr_cons, List.foldr_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_sub_cancel, Nat.div_one, List.flatMap_map]
    rw [show ((List.range B1).flatMap fun a => (List.range B0).map (· :: [a])) = (List.range (B1 * B0)).map fun i => [i % B0, i / B0] by
      rw [← range_mul (fun i => [i % B0, i / B0]) B0 B1]
      refine List.flatMap_congr fun r _ => List.map_congr_left fun e he => ?_
      have := List.mem_range.1 he
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div hB, Nat.div_eq_of_lt this, Nat.add_zero], zipIdx_range, List.flatMap_map, ← range_mul _ st]
    refine List.flatMap_congr fun i _ => List.map_congr_left fun b hb => ?_
    have hb := List.mem_range.1 hb
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_div hst, Nat.div_eq_of_lt hb, Nat.add_zero]
      simp only [g]
      generalize i % B0 = e; generalize i / B0 = r
      by_cases hin : x + e < S0 ∧ y + r < S1
      · rw [ite_eq_left hin, ite_eq_left (by simp; omega)]
        simp
        rw [show ((x : Int) + (e : Int)).toNat = x + e by omega, show ((y : Int) + (r : Int)).toNat = y + r by omega]
      · rw [ite_eq_right hin, ite_eq_right (by simp; omega)]
    · dsimp only
      have e : sh + i / B0 * (B0 * st) + i % B0 * (st + 0) + b = sh + (st * i + b) := by
        have h1 := Nat.div_add_mod i B0
        have h2 : (B0 * (i / B0) + i % B0) * st = i * st := by rw [h1]
        rw [Nat.add_mul] at h2
        have h3 : i / B0 * (B0 * st) = B0 * (i / B0) * st := by ring
        have h4 : st * i = i * st := Nat.mul_comm _ _
        rw [h3, Nat.add_zero]; omega
      rw [e]; rfl
  · intro j a ha
    simp only [g, Option.map_eq_some_iff] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    split at ha'
    · rename_i hin; cases ha'
      exact ⟨_, hin.1, _, hin.2, _, rfl, fun h => Nat.mod_lt _ h⟩
    · cases ha'

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m ph q mm : Nat} {b : Regs} {F : List Entry}

theorem rank0 (h : Setup k d) {o : Nat} (ho : o < smBytes) : (env k d t).rank (adr o) = some 0 := by
  have : (env k d t).mapa (adr o) 0 = some (adr o) := h.mapa t (by rw [adr_eq]; have : smBytes = 203776 := rfl; omega)
  unfold Env.rank
  rw [show List.range 32 = 0 :: (List.range 32).tail from rfl, List.find?_cons, this]
  simp

/-- The host's place of a byte of a map's array, no byte of the output. -/
theorem host_at (h : Setup k d) {X : Arr} (hX : X ≠ .out) {j : Nat} (hj : j < X.size k) : ∃ l, k.allocLoc 1 (X.addr k + j) = some l ∧ (∃ i b, l = .heap i b) ∧ ¬OutByte k l := by
  obtain ⟨l, h1, -, i, b, rfl⟩ := h.allocAt (h.host.buffers X) (a := X.addr k + j) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
  refine ⟨_, h1, ⟨_, _, rfl⟩, ?_⟩
  rintro ⟨j', hj', h2⟩
  have := KLaunch.allocLoc_inj h1 h2
  have h3 := h.host.apart X hX
  unfold Apart at h3; omega

/-- **A tile's copy** from one of the five maps, at coordinates `x`, `y`: `N` bytes to `o`. -/
theorem Go.load (h : Setup k d) {N o o1 o' o1' x y v S0 st B0 S1 R B1 sp : Nat} (X : Arr) {a a' mbr c0 c1 : Src Reg} (hp : Nat.blt pc 1848 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some v) (hmb : opd 0 b mbr = some (adr o')) (h0 : opd 0 b c0 = some x) (h1 : opd 0 b c1 = some y)
    (hv : (v, ({ base := X.addr k, axes := [⟨S0, st, B0, 1⟩, ⟨S1, R, B1, 1⟩], span := sp, atom := 16 } : Tmap)) ∈ maps_ k) (hl : (maps_ k).lookup v = some { base := X.addr k, axes := [⟨S0, st, B0, 1⟩, ⟨S1, R, B1, 1⟩], span := sp, atom := 16 })
    (hX : X ≠ .out) (hsize : ∀ i < S0, ∀ i' < S1, i * st + i' * R + st ≤ X.size k) (hP : sp ≤ B0 * st ∧ 0 < B0 * st ∧ (sp = 16 ∨ sp = 128)) (hN : N = B1 * B0 * st) (hal : (X.addr k + (x * st + y * R)) % 16 = 0) (hx : x < 2 ^ 31 ∧ y < 2 ^ 31)
    (ho : o + N ≤ smBytes ∧ o % 128 = 0 ∧ N % 128 = 0 ∧ 0 < N) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o')
    (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .load N o1 o1'⟩ :: F) := by
  subst e e'
  generalize hmp : ({ base := X.addr k, axes := [⟨S0, st, B0, 1⟩, ⟨S1, R, B1, 1⟩], span := sp, atom := 16 } : Tmap) = mp at hv hl
  have htm : (env k d t).tmap v = some mp := h.tmap t hl
  have hsm : smBytes = 203776 := rfl
  obtain ⟨hok, hbase⟩ : mp.Ok ∧ (k.allocLoc mp.align mp.base).isSome := by
    have hv := hv
    unfold maps_ at hv
    rw [← h.host.maps] at hv
    obtain ⟨hok, -, hl⟩ := h.admits.maps _ hv
    exact ⟨hok, hl⟩
  have hst : 0 < st := Nat.pos_of_mul_pos_left hP.2.1
  obtain ⟨G, hbytes, hG⟩ := bytes_flat (x := x) (y := y) (sh := adr o1) hP.1 hP.2.1 hmp.symm hok hal
  rw [← hN] at hbytes
  have hq : sp / 16 ≤ 8 ∧ 0 < sp / 16 := by omega
  generalize sp / 16 = Q at hbytes hq
  let ps := (List.range N).map fun j => (G j, sw Q (adr o1 + j))
  have hloc : ∀ j a, G j = some a → ∃ l, (env k d t).locate (.sp .global) 1 a = some l ∧ (∃ i b, l = .heap i b) ∧ ¬OutByte k l := fun j a hj => by
    obtain ⟨i, hi, i', hi', b, rfl, hb⟩ := hG j a hj
    have := hsize i hi i' hi'
    have hb := hb hst
    rw [h.global, Nat.add_assoc]
    exact host_at h hX (by omega)
  have hsw : ∀ j < N, ∃ j' < N, sw Q (adr o1 + j) = adr o1 + j' := fun j hj => by
    have := sw_div hq (adr o1 + j)
    rw [adr_eq] at this ⊢
    exact ⟨sw Q (1024 + o1 + j) - (1024 + o1), by omega, by omega⟩
  have hsh : ∀ j < N, (env k d t).locate .cluster 1 (sw Q (adr o1 + j)) = some (sm t.1 (sw Q (adr o1 + j) - 1024)) := fun j hj => by
    obtain ⟨j', hj', e⟩ := hsw j hj
    rw [e, adr_add]; have := h.own t (w := .cluster) (.inr rfl) (al := 1) (o := o1 + j') (by omega) (Nat.mod_one _) (Nat.mod_one _)
    rw [this, adr_eq, Nat.add_sub_cancel_left]
  obtain ⟨ls, hls, hlsm⟩ : ∃ ls, (ps.filterMap (·.1)).mapM ((env k d t).locate (.sp .global) 1) = some ls ∧ ∀ l ∈ ls, (∃ i b, l = .heap i b) ∧ ¬OutByte k l := by
    have hmem : ∀ a ∈ ps.filterMap (·.1), ∃ j, G j = some a := fun a ha => by
      obtain ⟨p, hp, ha⟩ := List.mem_filterMap.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨j, ha⟩
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := (env k d t).locate (.sp .global) 1) fun a ha => by obtain ⟨j, hj⟩ := hmem a ha; obtain ⟨l, h1, -⟩ := hloc j a hj; rw [h1]; rfl)
    refine ⟨ls, hls, fun l hl => ?_⟩
    obtain ⟨a, ha, h2⟩ := mapM_mem hls l hl
    obtain ⟨j, hj⟩ := hmem a ha; obtain ⟨l', h1, h3⟩ := hloc j a hj
    cases h1.symm.trans h2; exact h3
  let D := fun p : Option Nat × Nat => sm t.1 (p.2 - 1024)
  have hD : ∀ (f : Option Nat × Nat → Bool), (ps.filter f).mapM (fun p => (env k d t).locate .cluster 1 p.2) = some ((ps.filter f).map D) := fun f => mapM_all fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
    exact hsh j (List.mem_range.1 hj)
  have inD : ∀ (f : Option Nat × Nat → Bool) l, l ∈ (ps.filter f).map D ↔ ∃ j < N, f (G j, sw Q (adr o1 + j)) = true ∧ l = sm t.1 (sw Q (adr o1 + j) - 1024) := fun f l => by
    simp only [List.mem_map, List.mem_filter, ps, List.mem_range]
    constructor
    · rintro ⟨_, ⟨⟨j, hj, rfl⟩, hf⟩, rfl⟩; exact ⟨j, hj, hf, rfl⟩
    · rintro ⟨j, hj, hf, rfl⟩; exact ⟨_, ⟨⟨j, hj, rfl⟩, hf⟩, rfl⟩
  have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false) =
      some (tileRec ls ((ps.filter (·.1.isSome)).map D) (mb t.1 o1') ((ps.filter (·.1.isNone)).map D) N (told.unit 0 1) (told.unit 0 2), s.adv) := fun s hs told pick => by
    have va := hs.kn.opd (h.text t) ha; have va' := hs.kn.opd (h.text t) ha'; have vm := hs.kn.opd (h.text t) hmb
    have v0 := hs.kn.opd (h.text t) h0; have v1 := hs.kn.opd (h.text t) h1
    have hlm : (env k d t).bytes .cluster 8 8 (adr o1') = some (mb t.1 o1') := eightOwn h t (.inr rfl) rfl ho'
    have hcs : ([c0, c1].map fun y => toInt 32 (s.num (env k d t) y)) = [(x : Int), (y : Int)] := by
      simp only [List.map_cons, List.map_nil, TState.num_of_val v0, TState.num_of_val v1, toInt_small hx.1, toInt_small hx.2]
    have st := step_cpTile_some (env := env k d t) (s := s) (dw := .cluster) (dst := a) (src := a') (mb := mbr) (cs := [c0, c1]) (m := mp) told pick
      (ls := ls) (ld := (ps.filter (·.1.isSome)).map D) (lm := mb t.1 o1') (lf := (ps.filter (·.1.isNone)).map D) (ps := ps)
      (by rw [TState.num_of_val va']; exact htm) (by rw [h.global]; exact hbase) (by rw [← hmp]) (by rw [TState.num_of_val va, h.own t (.inr rfl) (by omega) (al := 128) (by omega) (by decide)]; rfl)
      (by rw [hcs, TState.num_of_val va]; exact hbytes) hls (hD _) (hD _)
      (by rw [TState.num_of_val vm]; exact hlm) (by rw [TState.num_of_val va, TState.num_of_val vm, rank0 h (by omega), rank0 h (by omega)])
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [*])
    rw [show ps.length = N by simp [ps]] at st
    exact st
  refine .one h hp hc hm rfl (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs told pick).symm.trans hr))
  refine ⟨.load hlsm (fun l => ?_) (fun l hl hl' => ?_), _, hs.next, cont⟩
  · rw [inD, inD, mem_by]
    constructor
    · rintro (⟨j, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩) <;> obtain ⟨j', hj', e⟩ := hsw j hj <;> rw [e, adr_eq] <;> exact ⟨_, rfl, by omega, by omega⟩
    · rintro ⟨p, rfl, h1, h2⟩
      obtain ⟨j', hj', e⟩ := hsw (p - o1) (by omega)
      have e2 : sw Q (adr o1 + j') = adr p := by rw [← e, sw_sw hq, adr_eq, adr_eq]; omega
      cases hG : G j' with
      | none => exact .inr ⟨j', hj', by rw [hG]; rfl, by rw [e2, adr_eq, Nat.add_sub_cancel_left]⟩
      | some => exact .inl ⟨j', hj', by rw [hG]; rfl, by rw [e2, adr_eq, Nat.add_sub_cancel_left]⟩
  · rw [inD] at hl hl'
    obtain ⟨j, hj, hf, rfl⟩ := hl
    obtain ⟨j1, hj1, hf1, e⟩ := hl'
    rw [sm_eq, sm_eq] at e
    have e : sw Q (adr o1 + j) - 1024 = sw Q (adr o1 + j1) - 1024 := by simpa using e
    obtain ⟨j', -, e1⟩ := hsw j hj; obtain ⟨j1', -, e1'⟩ := hsw j1 hj1
    have : sw Q (sw Q (adr o1 + j)) = sw Q (sw Q (adr o1 + j1)) := congrArg _ (by rw [adr_eq] at *; omega)
    rw [sw_sw hq, sw_sw hq] at this
    obtain rfl : j = j1 := by omega
    revert hf hf1; cases G j <;> simp
end Lachesis.SparseScores.Pf.Trip
