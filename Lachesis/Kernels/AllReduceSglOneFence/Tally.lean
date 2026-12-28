import Kernels.AllReduceSglOneFence.Word
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Whose arrival, and whose take

Every change of a word adds one, an arrival, or takes away what a call adds. An arrival has a call and a number among those that its word gets in each call (`slot`), and no two have the same (`Comes`); of a call's launch on one rank one thread takes (`Takes`). So up to any change the word holds the arrivals less so much for each take (`leaves_num`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Host
variable {S : Launches} {t u : S.Thread} {a q c n θ : Nat} {ord : Wr}

/-- The arrivals of one call at word `c` of rank `q`, by number: of word 0, each other rank's first and then every rank's last; of word 1, the blocks'. And those that a wait for `θ` is for. -/
def slot (t : S.Thread) (a c : Nat) : Nat := if c = 0 then (if a = 21 then t.1.val % 8 else 8 + t.1.val % 8) else t.2.1.val
def nums (q c : Nat) : Finset Nat := if c = 0 then (Finset.range 16).erase q else Finset.range 32
def want (q c θ : Nat) : Finset Nat := if θ = 7 then (Finset.range 8).erase q else nums q c

theorem Sends.kind (d : Sends t a q c ord n) : Host.isSum t ∧ (n = 1 ∧ (a = 21 ∧ c = 0 ∧ t.2.1.val = 0 ∧ t.2.2.val = q ∧ q ≠ t.1.val % 8 ∧ q < 8 ∧ ord = .release ∨
    a = far + 11 ∧ c = 1 ∧ t.1.val % 8 = q ∧ Leads t ∧ ord = .release ∨ a = far + 21 + 2 * q ∧ c = 0 ∧ q < 8 ∧ Heads t) ∨ n ≠ 1 ∧ a = Host.pay c ∧ t.1.val % 8 = q ∧ Heads t ∧ c < 2 ∧ n = 2 ^ 32 - due c) := by
  refine ⟨d.isSum.1, ?_⟩
  cases d with
  | enter s z l ne => exact .inl ⟨rfl, .inl ⟨rfl, rfl, z, rfl, ne, l, rfl⟩⟩
  | done l => exact .inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl, l, rfl⟩)⟩
  | tell l hq => exact .inl ⟨rfl, .inr (.inr ⟨rfl, rfl, hq, l⟩)⟩
  | pay l hc => exact .inr ⟨by unfold due; split <;> decide, rfl, rfl, l, hc, rfl⟩

theorem Looks.kind (d : Looks t a c θ) : a = 31 ∧ c = 0 ∧ θ = 7 ∨ a = pay c - 1 ∧ θ = due c ∧ Heads t := by
  cases d with
  | enter => exact .inl ⟨rfl, rfl, rfl⟩
  | call l => exact .inr ⟨rfl, rfl, l⟩
/-- Where a thread waits, so does the one that speaks for its rank. -/
theorem Looks.head (d : Looks t a c θ) (u1 : Heads u) : Looks u a c θ := by
  cases d with
  | enter => exact .enter u1.1
  | call _ hc => exact .call u1 hc
theorem Looks.lt (d : Looks t a c θ) : 10 < a ∧ a < pay c ∧ 0 < θ ∧ θ < 2 ^ 32 := by
  have f : far = 2 ^ 40 := rfl
  rcases d.kind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> simp only [pay, due] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split) <;> omega

theorem card_nums (hq : q < 8) : (nums q c).card = due c := by
  unfold nums due; split
  · rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
  · simp
theorem card_want (hq : q < 8) (d : Looks t a c θ) : (want q c θ).card = θ ∧ want q c θ ⊆ nums q c := by
  rcases d.kind with ⟨-, rfl, rfl⟩ | ⟨-, rfl, -⟩
  · refine ⟨by simp [want, Finset.card_erase_of_mem (Finset.mem_range.2 hq)], fun b hb => ?_⟩
    simp only [want, nums, ite_true, Finset.mem_erase, Finset.mem_range] at hb ⊢; omega
  · have : want q c (due c) = nums q c := ite_eq_right (by unfold due; split <;> decide)
    rw [this]; exact ⟨card_nums hq, subset_rfl⟩
end Host

namespace Hist
open Host (pay due Sends Looks Leads Heads isSum slot nums want)
variable {S : Launches} {h : Hist S} {t u v : S.Thread} {e e' p s T : h.E} {a b i j k n m q c θ : Nat} {x y : Ev (Option Nat × Loc)}

theorem short_num {v θ : Nat} (hv : v < 2 ^ 32) (hθ : θ < 2 ^ 32) : (short θ).eval (.num v) = some true ↔ θ ≤ v := by
  unfold short
  rw [Cond.eval_cmp]
  have e : Cmp.on .lt 32 false v θ = decide (((v % 2 ^ 32 : Nat) : Int) < ((θ % 2 ^ 32 : Nat) : Int)) := rfl
  rw [e, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hθ]; simp

/-! ## A rank's launches, one after another -/

theorem sum_at (s : isSum t) : t.1.val = 24 * (t.1.val / 24) + 8 + t.1.val % 8 := by unfold Host.isSum at s; omega
theorem heads_eq (ht : Heads t) (hu : Heads u) (e : t.1.val = u.1.val) : t = u := same_thread (Fin.ext e) (ht.2.trans hu.2.symm) (by rw [ht.1.2, hu.1.2, e])

/-- A thread of a call's sum. -/
theorem sum_thread (h : Hist S) {j r c v : Nat} (hr : r < 8) (hc : c < 32) (hv : v < 512) (lt : 24 * j + 8 + r < S.launches.length) :
    ∃ u : S.Thread, isSum u ∧ u.1.val = 24 * j + 8 + r ∧ u.2.1.val = c ∧ u.2.2.val = v := by
  have s : (24 * j + 8 + r) % 24 / 8 = 1 := by omega
  obtain ⟨u, h1, h2, h3⟩ := h.thread ⟨_, lt⟩ (c := c) (u := v) (by unfold Host.blocks; rw [ite_eq_left s]; exact hc) (by unfold Host.threads; rw [ite_eq_left s]; exact hv)
  have h1 := congrArg Fin.val h1
  exact ⟨u, by unfold Host.isSum; rw [h1]; exact s, h1, h2, h3⟩
theorem head (h : Hist S) {j r : Nat} (hr : r < 8) (lt : 24 * j + 8 + r < S.launches.length) : ∃ u : S.Thread, Heads u ∧ u.1.val = 24 * j + 8 + r := by
  obtain ⟨u, s, h1, h2, h3⟩ := h.sum_thread hr (c := 0) (v := r) (by decide) (by omega) lt
  exact ⟨u, ⟨⟨s, by omega⟩, h2⟩, h1⟩

/-- What a rank did before is there if something later is: a launch before, or in the same thread. -/
theorem ago (he : h.At e u b n y) (big : 10 < b) (same : t.1.val % 8 = u.1.val % 8) (lt : t.1.val < u.1.val ∨ t = u ∧ a < b) {r : Rec} {st} (m : (a, r) ∈ h.script t (h.o t)) (hs : r.own[k]? = some st) (hx : x ∈ st) :
    ∃ e', h.At e' t a k x := by
  rcases lt with lt | ⟨rfl, lt⟩
  · exact ended (past he big lt same) m hs hx
  · exact he.before (.inl lt) m hs hx
/-- So whoever is past a wait passed it. -/
theorem went_on (d : Looks t a c θ) (he : h.At e u b n y) (big : 10 < b) (same : t.1.val % 8 = u.1.val % 8) (lt : t.1.val < u.1.val ∨ t = u ∧ a < b) : ∃ p, h.Pass t a c θ p :=
  let ⟨p, hp⟩ := ago he big same lt (d.mem h.toHost) (k := 1) rfl (List.mem_singleton_self _); ⟨p, d, _, hp⟩

/-- An earlier change of a word by its rank is known to a later operation. -/
theorem led (he : h.At e t a k x) (he' : h.At e' u b n y) (ax : S.host.address x.fp = S.host.address y.fp) (big : 10 < b) (same : t.1.val % 8 = u.1.val % 8) (lt : t.1.val < u.1.val ∨ t = u ∧ a < b) : h.X.Cause e e' := by
  rcases lt with lt | ⟨rfl, lt⟩
  · exact seen he.thOf he' big lt same
  · exact h.ok.base_cause (he.path he' (.inl lt)) he.plain.2 he'.plain.2 (by rw [address_own he.ev, address_own he'.ev, ax])

/-! ## The changes, by kind and call -/

/-- `e` is arrival `b` of call `i`; `e` is what the rank takes in call `i`. -/
def Comes (h : Hist S) (q c i b : Nat) (e : h.E) : Prop := ∃ t a, t.1.val / 24 = i ∧ slot t a c = b ∧ h.Adds t a q c 1 e
def Takes (h : Hist S) (q c i : Nat) (e : h.E) : Prop := ∃ t, t.1.val / 24 = i ∧ Heads t ∧ t.1.val % 8 = q ∧ h.Adds t (pay c) q c (2 ^ 32 - due c) e

theorem Adds.same {q' c' n' : Nat} (h1 : h.Adds t a q c n e) (h2 : h.Adds t a q' c' n' e') : e = e' := by
  obtain ⟨_, _, d, h1⟩ := h1; obtain ⟨_, _, -, h2⟩ := h2
  have only : ∀ {x e}, h.At e t a 0 x → x = _ := fun he => by
    obtain ⟨r, m, st, hs, hx⟩ := he.script
    obtain rfl := unique m (d.mem h.toHost)
    simp only [add, one, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs; exact List.mem_singleton.1 hx
  rw [only h1] at h1; rw [only h2] at h2
  refine h1.same h2 fun r m st hs => ?_
  obtain rfl := unique m (d.mem h.toHost)
  simp only [add, one, List.getElem?_cons_zero, Option.some.injEq] at hs
  subst hs; simp

theorem Comes.fn {i' b' : Nat} (h1 : h.Comes q c i b e) (h2 : h.Comes q c i' b' e) : i = i' ∧ b = b' := by
  obtain ⟨t, a, rfl, rfl, _, _, _, h1⟩ := h1; obtain ⟨u, a', rfl, rfl, _, _, _, h2⟩ := h2
  obtain ⟨rfl, rfl, -⟩ := h1.is h2
  exact ⟨rfl, rfl⟩
theorem Takes.fn {i' : Nat} (h1 : h.Takes q c i e) (h2 : h.Takes q c i' e) : i = i' := by
  obtain ⟨t, rfl, -, -, _, _, _, h1⟩ := h1; obtain ⟨u, rfl, -, -, _, _, _, h2⟩ := h2
  obtain ⟨rfl, -⟩ := h1.is h2; rfl
theorem Comes.not_takes (h1 : h.Comes q c i b e) (h2 : h.Takes q c j e) : False := by
  obtain ⟨t, a, -, -, _, _, d, h1⟩ := h1; obtain ⟨u, -, -, -, _, _, d', h2⟩ := h2
  obtain ⟨rfl, rfl, -, eq⟩ := h1.is h2
  simp at eq
  have e := eq.2.1
  unfold due at e; split at e <;> omega

theorem Comes.inj (h1 : h.Comes q c i b e) (h2 : h.Comes q c i b e') : e = e' := by
  obtain ⟨t, a, rfl, sl, A⟩ := h1; obtain ⟨u, a', eq, sl', A'⟩ := h2
  obtain ⟨_, _, d, -⟩ := id A; obtain ⟨_, _, d', -⟩ := id A'
  obtain ⟨s, ⟨-, k⟩ | ⟨ne, -⟩⟩ := d.kind
  swap; · exact absurd rfl ne
  obtain ⟨s', ⟨-, k'⟩ | ⟨ne, -⟩⟩ := d'.kind
  swap; · exact absurd rfl ne
  have a1 := sum_at s; have a2 := sum_at s'
  have f : far = 2 ^ 40 := rfl
  unfold slot at sl sl'
  have : t = u ∧ a = a' := by
    have ne : far + 21 + 2 * q ≠ 21 := by omega
    rcases k with ⟨rfl, rfl, k1, k2, k3, -⟩ | ⟨rfl, rfl, k1, k2, -⟩ | ⟨rfl, rfl, -, k1⟩ <;> rcases k' with ⟨rfl, e, l1, l2, l3, -⟩ | ⟨rfl, e, l1, l2, -⟩ | ⟨rfl, e, -, l1⟩ <;> cases e <;>
      simp [ne] at sl sl' <;> try omega
    · exact ⟨same_thread (Fin.ext (by omega)) (by omega) (by omega), rfl⟩
    · exact ⟨same_thread (Fin.ext (by omega)) (by omega) (by rw [k2.2, l2.2]; omega), rfl⟩
    · exact ⟨heads_eq k1 l1 (by omega), rfl⟩
  obtain ⟨rfl, rfl⟩ := this
  exact A.same A'
theorem Takes.inj (h1 : h.Takes q c i e) (h2 : h.Takes q c i e') : e = e' := by
  obtain ⟨t, rfl, H, r, A⟩ := h1; obtain ⟨u, eq, H', r', A'⟩ := h2
  have a1 := sum_at H.1.1; have a2 := sum_at H'.1.1
  obtain rfl := heads_eq H H' (by omega)
  exact A.same A'

theorem Comes.mem (h1 : h.Comes q c i b e) : b ∈ nums q c := by
  obtain ⟨t, a, -, rfl, _, _, d, -⟩ := h1
  have f : far = 2 ^ 40 := rfl
  obtain ⟨s, ⟨-, ⟨rfl, rfl, k1, k2, k3, -⟩ | ⟨rfl, rfl, k1, k2, -⟩ | ⟨rfl, rfl, -, k1⟩⟩ | ⟨ne, -⟩⟩ := d.kind
  · simp [slot, nums]; omega
  · simpa [slot, nums] using h.toHost.block_lt t s
  · simp only [slot, nums, ite_true, Finset.mem_erase, Finset.mem_range]; rw [ite_eq_right (by omega)]; have := d.isSum.2.1; omega
  · exact absurd rfl ne

theorem Step.kind (hs : h.Step q c e) : (∃ i b, h.Comes q c i b e) ∨ ∃ i, h.Takes q c i e := by
  obtain ⟨t, a, n, ord, v, d, he⟩ := hs
  obtain ⟨-, ⟨rfl, -⟩ | ⟨-, rfl, k2, k3, -, rfl⟩⟩ := d.kind
  · exact .inl ⟨_, _, t, a, rfl, rfl, ord, v, d, he⟩
  · exact .inr ⟨_, t, rfl, k3, k2, ord, v, d, he⟩
theorem Comes.step (h1 : h.Comes q c i b e) : h.Step q c e := let ⟨t, a, _, _, A⟩ := h1; ⟨t, a, _, A⟩
theorem Takes.step (h1 : h.Takes q c i e) : h.Step q c e := let ⟨t, _, _, _, A⟩ := h1; ⟨t, _, _, A⟩

theorem upto_trans (hs : e ∈ h.upto q c e') (hs' : e' ∈ h.upto q c s) (st : h.Step q c s) : e ∈ h.upto q c s := by
  obtain ⟨a, l⟩ := mem_upto.1 hs
  obtain ⟨a', l'⟩ := mem_upto.1 hs'
  rcases l' with rfl | l'
  · exact hs
  rcases l with rfl | l
  · exact hs'
  · exact mem_upto.2 ⟨a, .inr (h.ok.wf.co_trans _ _ _ l l' (a.overlap st))⟩

open Classical in
noncomputable def arrs (h : Hist S) (q c : Nat) (s : h.E) : Finset h.E := (h.upto q c s).filter fun e => ∃ i b, h.Comes q c i b e
open Classical in
noncomputable def tks (h : Hist S) (q c : Nat) (s : h.E) : Finset h.E := (h.upto q c s).filter fun e => ∃ i, h.Takes q c i e
theorem mem_arrs : e ∈ h.arrs q c s ↔ e ∈ h.upto q c s ∧ ∃ i b, h.Comes q c i b e := by simp [arrs]
theorem mem_tks : e ∈ h.tks q c s ↔ e ∈ h.upto q c s ∧ ∃ i, h.Takes q c i e := by simp [tks]

/-- What a change leaves, by the two kinds. -/
theorem leaves_num (hq : q < 8) (st : h.Step q c s) : h.X.wv s = .num (((h.arrs q c s).card + (h.tks q c s).card * (2 ^ 32 - due c)) % 2 ^ 32) := by
  classical
  obtain ⟨_, _, _, _, _, -, -, hc, -⟩ := st.ev
  have eq : h.tks q c s = (h.upto q c s).filter fun e => ¬∃ i b, h.Comes q c i b e :=
    Finset.filter_congr fun a ha => ⟨fun ⟨_, hT⟩ ⟨_, _, hA⟩ => hA.not_takes hT, (mem_upto.1 ha).1.kind.resolve_left⟩
  rw [leaves hq (by omega) st, ← Finset.sum_filter_add_sum_filter_not _ (fun e => ∃ i b, h.Comes q c i b e), ← eq]
  rw [Finset.sum_congr (g := fun _ => 1) rfl fun a ha => ?_, Finset.sum_congr (s₁ := h.tks q c s) (g := fun _ => 2 ^ 32 - due c) rfl fun a ha => ?_]
  · simp only [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  · obtain ⟨-, _, _, _, _, _, _, _, _, hT⟩ := Finset.mem_filter.1 ha
    simp only [adding, hT.ev]
  · obtain ⟨-, _, _, _, _, _, _, _, _, _, hA⟩ := Finset.mem_filter.1 ha
    simp only [adding, hA.ev]

/-- So many arrivals at most, if each is one of these; and so many at least, if all of these are there. -/
theorem arrs_le {V : Finset (Nat × Nat)} (hV : ∀ e ∈ h.upto q c s, ∀ i b, h.Comes q c i b e → (i, b) ∈ V) : (h.arrs q c s).card ≤ V.card :=
  Finset.card_le_card_of_forall_subsingleton (fun e w => h.Comes q c w.1 w.2 e) (fun e he => let ⟨m, i, b, hA⟩ := mem_arrs.1 he; ⟨(i, b), hV e m i b hA, hA⟩)
    fun _ _ _ h1 _ h2 => h1.2.inj h2.2
theorem arrs_ge {V : Finset (Nat × Nat)} (hV : ∀ i b, (i, b) ∈ V → ∃ e ∈ h.upto q c s, h.Comes q c i b e) : V.card ≤ (h.arrs q c s).card :=
  Finset.card_le_card_of_forall_subsingleton (fun w e => h.Comes q c w.1 w.2 e) (fun _ hw => let ⟨e, m, hA⟩ := hV _ _ hw; ⟨e, mem_arrs.2 ⟨m, _, _, hA⟩, hA⟩)
    fun _ _ _ h1 _ h2 => Prod.ext (h1.2.fn h2.2).1 (h1.2.fn h2.2).2
theorem tks_le (hV : ∀ e ∈ h.upto q c s, ∀ i, h.Takes q c i e → i < n) : (h.tks q c s).card ≤ n := by
  simpa using Finset.card_le_card_of_forall_subsingleton (t := Finset.range n) (fun e i => h.Takes q c i e) (fun e he => let ⟨m, i, hT⟩ := mem_tks.1 he; ⟨i, Finset.mem_range.2 (hV e m i hT), hT⟩)
    fun _ _ _ h1 _ h2 => h1.2.inj h2.2
theorem tks_ge (hV : ∀ i < n, ∃ e ∈ h.upto q c s, h.Takes q c i e) : n ≤ (h.tks q c s).card := by
  simpa using Finset.card_le_card_of_forall_subsingleton (s := Finset.range n) (fun i e => h.Takes q c i e) (fun i hi => let ⟨e, m, hT⟩ := hV i (Finset.mem_range.1 hi); ⟨e, mem_tks.2 ⟨m, _, hT⟩, hT⟩)
    fun _ _ _ h1 _ h2 => h1.2.fn h2.2

end Hist
end Lachesis.AllReduceSglOneFence
