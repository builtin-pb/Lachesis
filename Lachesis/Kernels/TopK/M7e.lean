import Kernels.TopK.M7d

/-! # A radix round: who is chosen -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem chain_steps {u : Nat} : ∀ {L : List (AtomOp × Nat × Nat)} {v z : Nat}, Chain v L z → v < 2 ^ 32 → (∀ x ∈ L, x.1 = .alu (.add 32) ∧ x.2.1 = u) → L.map (·.2.2) = (List.range L.length).map fun i => (v + i * u) % 2 ^ 32
  | [], _, _, _, _, _ => rfl
  | (op, a, x) :: L, v, z, ⟨hx, h⟩, hv, hL => by
    obtain ⟨rfl, rfl⟩ : op = .alu (.add 32) ∧ a = u := hL _ (.head _)
    rw [show AtomOp.apply (.alu (.add 32)) v [a] % 2 ^ 32 = (v + a) % 2 ^ 32 by change (v + a) % 2 ^ 32 % 2 ^ 32 = _; omega] at h
    rw [List.map_cons, chain_steps h (Nat.mod_lt _ (by decide)) fun x hx => hL x (.tail _ hx), List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [hx, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hv]
    exact congrArg _ (List.map_congr_left fun i _ => by simp only [Function.comp]; rw [Nat.mod_add_mod, Nat.succ_mul]; congr 1; omega)

/-- Tickets of a counter that is added `u` to. -/
theorem tickets_by {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} {c o v u : Nat} (hf : Linear M es fin) (hv : Holds4 M c o v) (hv' : v < 2 ^ 32) (C : Finset (Nat × Nat)) (x : Nat → Nat → Nat) (S : Nat → List Nat)
    (hes : ∀ q < 1024, ticksAt (wd c o) (es q) = (S q).map fun i => (.alu (.add 32), u, x q i)) (hnd : ∀ q, (S q).Nodup) (hC : ∀ q i, (q, i) ∈ C ↔ q < 1024 ∧ i ∈ S q)
    (hu : ∀ i < C.card, ∀ j < C.card, (v + i * u) % 2 ^ 32 = (v + j * u) % 2 ^ 32 → i = j) :
    (∀ p ∈ C, ∃ i < C.card, x p.1 p.2 = (v + i * u) % 2 ^ 32) ∧ (∀ p ∈ C, ∀ p' ∈ C, x p.1 p.2 = x p'.1 p'.2 → p = p') ∧ ∀ i < C.card, ∃ p ∈ C, x p.1 p.2 = (v + i * u) % 2 ^ 32 := by
  obtain ⟨L, hp, hc⟩ := hf (wd c o) v (by simp [wd]) (hv.word hv')
  let ℓ := (List.range 1024).flatMap fun q => (S q).map fun i => (q, i)
  have hmem (p : Nat × Nat) : p ∈ ℓ ↔ p ∈ C := by
    obtain ⟨q, i⟩ := p
    rw [hC]; simp [ℓ]
  have hℓ : ℓ.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun q _ => (hnd q).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab p h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h3).1.symm
  have hcard : ℓ.length = C.card := by
    rw [← List.toFinset_card_of_nodup hℓ]; congr 1; ext p; rw [List.mem_toFinset, hmem]
  have hticks : ((List.range 1024).flatMap fun t => ticksAt (wd c o) (es t)) = ℓ.map fun p => (.alu (.add 32), u, x p.1 p.2) := by
    simp only [ℓ, List.map_flatMap, List.map_map]
    exact List.flatMap_congr fun q hq => by rw [hes q (List.mem_range.1 hq)]; rfl
  rw [hticks] at hp
  have hL : L.length = C.card := by rw [hp.length_eq, List.length_map, hcard]
  have ha := chain_steps (u := u) hc hv' fun y hy => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (hp.subset hy); exact ⟨rfl, rfl⟩
  have hperm : (ℓ.map fun p => x p.1 p.2).Perm ((List.range C.card).map fun i => (v + i * u) % 2 ^ 32) := by
    have h1 := (hp.map (·.2.2)).symm
    rw [ha, hL, List.map_map] at h1
    simpa [Function.comp_def] using h1
  have hnd2 : ((List.range C.card).map fun i => (v + i * u) % 2 ^ 32).Nodup := List.Nodup.map_on (fun i hi j hj h => hu i (List.mem_range.1 hi) j (List.mem_range.1 hj) h) List.nodup_range
  have hinj := List.inj_on_of_nodup_map (hperm.nodup_iff.2 hnd2)
  refine ⟨fun p hp => ?_, fun p hp p' hp' h => hinj ((hmem p).2 hp) ((hmem p').2 hp') h, fun i hi => ?_⟩
  swap
  · obtain ⟨p, hp, h⟩ := List.mem_map.1 (hperm.symm.subset (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)); exact ⟨p, (hmem p).1 hp, h⟩
  obtain ⟨i, hi, h⟩ := List.mem_map.1 (hperm.subset (List.mem_map.2 ⟨p, (hmem p).2 hp, rfl⟩))
  exact ⟨i, List.mem_range.1 hi, h.symm⟩

theorem ofInt_lt {w : Nat} {x : Int} : ofInt w x < 2 ^ w := by
  unfold ofInt
  have h1 : (0 : Int) < 2 ^ w := by positivity
  have := Int.emod_lt_of_pos x h1; have := Int.emod_nonneg x h1.ne'
  zify; omega

/-- The candidates of which `P` holds, as thread and half. -/
def pairs (P : Nat → Prop) [DecidablePred P] : Finset (Nat × Nat) := (Finset.range 1024 ×ˢ Finset.range 2).filter fun p => P (p.1 + 1024 * p.2)
theorem mem_pairs {P : Nat → Prop} [DecidablePred P] {q i : Nat} : (q, i) ∈ pairs P ↔ q < 1024 ∧ i < 2 ∧ P (q + 1024 * i) := by
  unfold pairs; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]
theorem pairs_card (P : Nat → Prop) [DecidablePred P] : (pairs P).card = two fun j => if P j then 1 else 0 := by
  unfold pairs two
  rw [Finset.card_filter, Finset.sum_product, ← List.sum_toFinset _ (List.nodup_range (n := 1024)), show (List.range 1024).toFinset = Finset.range 1024 by ext; simp]
  exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp
attribute [irreducible] pairs

/-- What one candidate does in its turn, told `x`. -/
def ev5 (k : KLaunch) (ρ c : Nat) (C : Cand) (s a r dg j x : Nat) : List Eff :=
  if C.ac j = 1 ∧ dg < dig (C.ke j) s then .tick (wd c 0) (.alu (.add 32)) 1 x :: if (x + a) % 2 ^ 32 < 2048 then [.put (outw k ρ ((x + a) % 2 ^ 32)) (C.id j)] else []
  else if (C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0 then .tick (wd c 136) (.alu (.add 32)) 4294967295 x :: if sb 2048 x < 2048 then [.put (outw k ρ (sb 2048 x)) (C.id j)] else []
  else []
/-- Those still in question after the round. -/
def Cand.nx (C : Cand) (s dg : Nat) : Cand := ⟨C.id, C.ke, fun j => if C.ac j = 1 ∧ dig (C.ke j) s = dg then 1 else 0⟩

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem Lw.turn {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n b z a r s dg j : Nat} {C : Cand} {es : List Eff} {Y : Nat → Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hz : z = win k (th h (blk h hρ 0) q)) (hj : C.ac j ≤ 1) (hid : C.id j < 2 ^ 32) (hr : r < 2 ^ 32) (hdg : dg < 256)
    (h0 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 0 x) (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 136 x)
    (hX : ∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ ev5 k ρ (blk h hρ 0) C s a r dg j x) (Y ((C.nx s dg).ac j))) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 2) es (turnT b z a r (fl (C.ac j)) (C.id j) (C.ke j) s dg Y) := by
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
    refine Lw.atomS h hρ (n := n + 1) (o := 0) (by omega) (by omega) (by omega) h0 fun x hx => ?_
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
      refine Lw.atomS h hρ (n := n + 1) (o := 136) (by omega) (by omega) (by omega) h1 fun x hx => ?_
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
    (hY : ∀ f, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 0 ∨ l ∈ wd (blk h hρ 0) 136) [] (0 + 1024 * 0) 0 (Y f)) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 0 ∨ l ∈ wd (blk h hρ 0) 136) [] (0 + 1024 * 0) 0 (turnT b z a r fa id K s dg Y) := by
  have hz' : z = 0 := by rw [hz, win0 h _ (rk0 h hρ)]
  subst hz'
  have fo {c g : Nat} {X : Tree} (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 0 ∨ l ∈ wd (blk h hρ 0) 136) [] (0 + 1024 * 0) 0 X) :
      Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ 0) 0 ∨ l ∈ wd (blk h hρ 0) 136) [] (0 + 1024 * 0) 0 (TopK.outS b c g X) := by
    refine Free.br' (fun hg => Free.st' ?_ fun _ => hX) fun _ => hX
    rw [gtU, a_gtu, show 2047 % 2 ^ 32 = 2047 from rfl, ind_eq] at hg
    have e : AluOp.apply (.mulWide 32 false) [g, 4] = AluOp.apply (.mulWide 32 false) [g % 2 ^ 32, 4] := by rw [a_mulWide, a_mulWide, Nat.mod_mod]
    intro fps he fp hf l hl
    rw [e, out_adr h hρ hb (by omega), show [c].length = 1 from rfl, out_elems h _ hρ (show g % 2 ^ 32 < 2048 by omega) rfl] at he
    cases he
    rw [List.mem_singleton.1 hf] at hl
    exact outw_mine h hρ (by omega) l hl
  exact Free.br' (fun _ => Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 0) (by omega) (by omega) (by omega) fun l hl => ⟨.inl hl, by simp⟩, fun _ _ => fo (hY _)⟩)) fun _ =>
    Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 136) (by omega) (by omega) (by omega) fun l hl => ⟨.inr hl, by simp⟩, fun _ _ => fo (hY _)⟩)) fun _ => hY _) fun _ => hY _
end
end Lachesis.TopK
